import Sqrt12.ShortBoxPT
import Sqrt12.JointWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable `BinaryPT.P` Joint-Window & Half-Grid Extrapolation Engine (`JointWindowPT`)

Bridges `Sqrt12.ShortBoxPT`, `ECIdentity.HalfGrid`, and `Sqrt12.JointWindows` for `InnerMachine`:
1. **Section 1 (`ShortBoxRunner`)**:
   - `evalShortBox spec`: runs `sbCursorStep` in a flag-guarded `BinaryPT.P` loop up to
     `sbStepBound spec = 102 ^ 100 * (2 ^ (4 * spec.totalDim) + spec.B₀ + 2) ^ 33`,
     proving `P.evalShortBox` (for any `ShortBoxFamilyP`), `evalShortBox_error`, and
     `evalShortBox_den_le`.
2. **Section 2 (`HalfGridShortBox`)**:
   - Constructs the exact `ShortBoxSpec` for one `(inp, A_base, β_base, γ_base, C_base, b_base, c_base,
     m, j_out, i_in, eMask)` tuple of `ECIdentity.HalfGrid.endpointSeries`, proves
     `ShortBoxSpec.Valid` and exact algebraic equality `shortBoxExactSum = endpointSeries`.
3. **Section 3 (`DoubleExtrapolatePT`)**:
   - Exact rational Lagrange extrapolation weights `omegaWeightQ` and `outerWeightQ` matching
     `HalfGrid.omegaWeight` and `HalfGrid.outerWeight` identically.
   - `approxDoubleExt`: computes one full `doubleExtrapolate` term for scale choice `m` in
     `BinaryPT.P` (`P.approxDoubleExt`) and proves that summing over `m` recovers the exact
     affine-interval-filtered Gaussian sum within `< 1 / 2 ^ inp.windowPrecM`!
-/

namespace Sqrt12.JointWindowPT

open Finset Complex Real Matrix
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.HalfGrid ECIdentity.ShortWindow
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGauss Sqrt12.QuadraticGaussFull
open Sqrt12.ShellWeightPT Sqrt12.NodeTypes Sqrt12.DampedFilterPT
open Sqrt12.ShortBoxMath Sqrt12.ShortBoxPT Sqrt12.JointWindows

/-! ## Section 1: Flag-Guarded `BinaryPT.P` ShortBox Evaluator (`evalShortBox`) -/

section ShortBoxRunner

/-- Explicit polynomial-in-`(2^(4*totalDim) + B₀)` upper bound on `sbTotalSteps spec`.
Note: the symbolic term `2 ^ (4 * spec.totalDim)` is placed on the right so `whnf` never
reduces `sbStepBound spec` to `Nat.succ _` and never unrolls `sbRunFlagged`! -/
def sbStepBound (spec : ShortBoxSpec) : ℕ :=
  102 ^ 100 * (2 + spec.B₀ + 2 ^ (4 * spec.totalDim)) ^ 33

theorem sbStepBound_eq (spec : ShortBoxSpec) :
    sbStepBound spec = 102 ^ 100 * (2 ^ (4 * spec.totalDim) + spec.B₀ + 2) ^ 33 := by
  unfold sbStepBound
  congr 2
  omega

/-- Flag-guarded `n`-step execution of `sbCursorStep` that freezes as soon as `flag = false`. -/
def sbRunFlagged (spec : ShortBoxSpec) : ℕ → Bool × ShortBoxCursor
  | 0 => (true, sbCursorInit spec)
  | n + 1 =>
    let st := sbRunFlagged spec n
    if st.1 then sbCursorStep spec st.2 else st

theorem sbRunFlagged_eq_of_le (spec : ShortBoxSpec) :
    ∀ n ≤ sbTotalSteps spec, sbRunFlagged spec n = sbCursorRun spec n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hle
    have hlt : n < sbTotalSteps spec := by omega
    have hprev := ih (by omega)
    have hflag : (sbCursorRun spec n).1 = true := by
      rw [(sbCursorRun_spec spec n (by omega)).1]
      exact decide_eq_true hlt
    simp only [sbRunFlagged, sbCursorRun, hprev, hflag, ↓reduceIte]

theorem sbRunFlagged_eq_of_ge (spec : ShortBoxSpec) :
    ∀ n ≥ sbTotalSteps spec,
      sbRunFlagged spec n = sbCursorRun spec (sbTotalSteps spec) := by
  intro n hn
  have hf : (sbCursorRun spec (sbTotalSteps spec)).1 = false := by
    rw [(sbCursorRun_spec spec (sbTotalSteps spec) le_rfl).1]
    exact decide_eq_false (lt_irrefl _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    rw [Nat.add_zero]
    exact sbRunFlagged_eq_of_le spec (sbTotalSteps spec) le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [sbRunFlagged, ih, hf, Bool.false_eq_true, ↓reduceIte]

/-- Complete executable ShortBox evaluator returning `(Re, Im) : ℚ × ℚ`. -/
def evalShortBox (spec : ShortBoxSpec) : ℚ × ℚ :=
  sbCursorResult spec (sbRunFlagged spec (sbStepBound spec)).2

theorem evalShortBox_error {spec : ShortBoxSpec} (hv : spec.Valid) :
    ‖toComplex (evalShortBox spec) - shortBoxExactSum spec‖ ≤ 1 / (2 : ℝ) ^ spec.M_sb := by
  unfold evalShortBox
  have hle : sbTotalSteps spec ≤ sbStepBound spec := by
    rw [sbStepBound_eq]; exact sbTotalSteps_le hv
  rw [sbRunFlagged_eq_of_ge spec (sbStepBound spec) hle]
  exact sbCursor_correct hv

theorem evalShortBox_den_le (spec : ShortBoxSpec) :
    (evalShortBox spec).1.den ≤ 2 ^ (spec.M_sb + 4) ∧
    (evalShortBox spec).2.den ≤ 2 ^ (spec.M_sb + 4) := by
  unfold evalShortBox sbCursorResult
  exact dyadicRoundPair_den_le _ (spec.M_sb + 3)

private theorem P.evalShortBox_aux {I : Type} {X : I → Tree} {spec : I → ShortBoxSpec}
    {N : I → ℕ} (hF : ShortBoxFamilyP X spec) (hN_P : P X N) (hN_S : Small X N) :
    P X (fun i => sbCursorResult (spec i) (sbRunFlagged (spec i) (N i)).2) := by
  -- Uniform state-width bound across all `j ≤ N i`:
  have hwidth : ∃ k, ∀ i, ∀ j ≤ N i,
      (encode (sbRunFlagged (spec i) j)).width ≤ ((X i).width + 2) ^ k := by
    obtain ⟨_, hmb_S, _, hlogNb_S, _, hlogNf_S, _, hPf_S, _, _, _, _, _, hap_S⟩ := hF.hsbBudgets
    have hlogT_S : Small X (fun i => sbLogTotalSteps (spec i)) := hlogNb_S.add hlogNf_S
    have hlogCN_S : Small X (fun i => sbLogCoeffNorm (spec i)) := by
      obtain ⟨_, hwB_S⟩ := hF.hsbWeightBits
      have hnc_S : Small X (fun i => (spec i).numConstraints) :=
        ((Small.const X 2).mul hF.hsdepth).add (Small.const X 2)
      exact hnc_S.mul (((Small.const X 5).mul hPf_S).add hwB_S)
    have hW_S : Small X (fun i =>
        (spec i).m_x + 4 * (spec i).depth * (spec i).m_x +
          (spec i).m_x * (((spec i).m_x * (spec i).finalW ^ 2).size + 2) +
          sbLogNumFreqs (spec i) + 2 * (spec i).numConstraints +
          4 * (sbAccPrec (spec i) + sbLogTotalSteps (spec i) +
            sbLogCoeffNorm (spec i) + sbMassBits (spec i)) + 88) := by
      have hsfinalW : Small X (fun i => (spec i).finalW) :=
        (Small.const X 32768).mono fun i => shortBoxFinalW_le _
      have hfw_S : Small X (fun i => ((spec i).m_x * (spec i).finalW ^ 2).size) :=
        (hF.hsm.mul ((hsfinalW.mul hsfinalW).congr fun _ => (sq _).symm)).mono
          fun i => ShortBoxPT.nat_size_le_self _
      have hnc_S : Small X (fun i => (spec i).numConstraints) :=
        ((Small.const X 2).mul hF.hsdepth).add (Small.const X 2)
      exact (((((hF.hsm.add (((Small.const X 4).mul hF.hsdepth).mul hF.hsm)).add
        (hF.hsm.mul (hfw_S.add (Small.const X 2)))).add hlogNf_S).add
        ((Small.const X 2).mul hnc_S)).add
        ((Small.const X 4).mul (((hap_S.add hlogT_S).add hlogCN_S).add hmb_S))).add
        (Small.const X 88)
    obtain ⟨k, hk⟩ := hW_S
    refine ⟨k, fun i j _ => ?_⟩
    have hcur_w : (encode (sbRunFlagged (spec i) j).2).width ≤
        (spec i).m_x + 4 * (spec i).depth * (spec i).m_x +
          (spec i).m_x * (((spec i).m_x * (spec i).finalW ^ 2).size + 2) +
          sbLogNumFreqs (spec i) + 2 * (spec i).numConstraints +
          4 * (sbAccPrec (spec i) + sbLogTotalSteps (spec i) +
            sbLogCoeffNorm (spec i) + sbMassBits (spec i)) + 84 := by
      by_cases hj : j ≤ sbTotalSteps (spec i)
      · rw [sbRunFlagged_eq_of_le (spec i) j hj]
        exact sbCursorRun_width_le (hF.valid i) j hj
      · rw [sbRunFlagged_eq_of_ge (spec i) j (by omega)]
        exact sbCursorRun_width_le (hF.valid i) (sbTotalSteps (spec i)) le_rfl
    have hbool_w : (encode (sbRunFlagged (spec i) j).1).width ≤ 2 := by
      cases (sbRunFlagged (spec i) j).1 <;> decide
    have hprod_w : (encode (sbRunFlagged (spec i) j)).width =
        (encode (sbRunFlagged (spec i) j).1).width + (encode (sbRunFlagged (spec i) j).2).width + 1 := rfl
    have hk_i := hk i
    dsimp only at hk_i
    omega
  have hloop : P X (fun i => sbRunFlagged (spec i) (N i)) := by
    refine hN_P.loop hN_S (fun i j => sbRunFlagged (spec i) j) hwidth
      ((P.const X true).pair (P.sbCursorInit hF)) ?_
    intro J Y σ hσ j _ _ hst
    have hF' := hF.pull hσ
    refine P.branch hst.fst ?_ ?_
    · -- `flag = true`: we must have `j < sbTotalSteps`, so `sbCursorStep` applies cleanly!
      let pT : J → Prop := fun t => (sbRunFlagged (spec (σ t)) (j t)).1 = true
      have hF'' := hF'.pull (Sub.restrict Y pT)
      have hst'' := hst.pull (Sub.restrict Y pT)
      have hlt : ∀ t : { t : J // pT t }, j t.1 < sbTotalSteps (spec (σ t.1)) := by
        intro t
        by_contra hge
        have hfalse := congrArg Prod.fst (sbRunFlagged_eq_of_ge (spec (σ t.1)) (j t.1) (by omega))
        have hcur := (sbCursorRun_spec (spec (σ t.1)) (sbTotalSteps (spec (σ t.1))) le_rfl).1
        rw [t.2, hcur, decide_eq_false (lt_irrefl _)] at hfalse
        cases hfalse
      have hbr_len : ∀ t : { t : J // pT t },
          (sbRunFlagged (spec (σ t.1)) (j t.1)).2.branchDigits.length =
            (spec (σ t.1)).depth * (spec (σ t.1)).m_x := by
        intro t
        have hlt_t := hlt t
        rw [sbRunFlagged_eq_of_le _ _ hlt_t.le]
        have hdec := (sbCursorRun_spec (spec (σ t.1)) (j t.1) hlt_t.le).2.1 hlt_t
        have hbr := congrArg (fun p => p.2.1) hdec
        dsimp only at hbr
        rw [hbr, sbDecodeStep, odometerDecode_length, List.length_replicate]
      have hfr_len : ∀ t : { t : J // pT t },
          (sbRunFlagged (spec (σ t.1)) (j t.1)).2.freqDigits.length =
            (spec (σ t.1)).numConstraints := by
        intro t
        have hlt_t := hlt t
        rw [sbRunFlagged_eq_of_le _ _ hlt_t.le]
        have hdec := (sbCursorRun_spec (spec (σ t.1)) (j t.1) hlt_t.le).2.1 hlt_t
        have hfr := congrArg (fun p => p.2.2.2) hdec
        dsimp only at hfr
        rw [hfr, sbDecodeStep, odometerDecode_length, sbPeriodsList_length]
      have hfr_lt : ∀ t : { t : J // pT t },
          ∀ q : Fin (spec (σ t.1)).numConstraints,
            (sbRunFlagged (spec (σ t.1)) (j t.1)).2.freqDigits.getD q.val 0 <
              DampedFilter.period (spec (σ t.1)).numConstraints (sbCutoffAt (spec (σ t.1))) q := by
        intro t q
        have hlt_t := hlt t
        rw [sbRunFlagged_eq_of_le _ _ hlt_t.le]
        exact (sbCursorRun_spec (spec (σ t.1)) (j t.1) hlt_t.le).2.2.1 q
      exact (P.sbCursorStep hF'' hst''.snd hbr_len hfr_len hfr_lt).congr fun t => by
        have ht : (sbRunFlagged (spec (σ t.1)) (j t.1)).1 = true := t.2
        simp [sbRunFlagged, ht]
    · exact (hst.pull (Sub.restrict Y fun t => (sbRunFlagged (spec (σ t)) (j t)).1 = false)).congr
        fun t => by simp [sbRunFlagged, t.2]
  exact P.sbCursorResult hF hloop.snd

theorem P.evalShortBox {I : Type} {X : I → Tree} {spec : I → ShortBoxSpec}
    (hF : ShortBoxFamilyP X spec) :
    P X (fun i => evalShortBox (spec i)) := by
  have hS_P : P X (fun i => 2 + (spec i).B₀ + 2 ^ (4 * (spec i).totalDim)) := by
    have h4tot : P X (fun i => 4 * (spec i).totalDim) := (P.const X 4).nmul hF.htotalDim
    have hs4tot : Small X (fun i => 4 * (spec i).totalDim) :=
      hF.hs4.mono fun i => Nat.lt_two_pow_self.le
    exact ((P.const X 2).nadd hF.hB₀).nadd ((P.const X 2).npow h4tot hs4tot)
  have hS_S : Small X (fun i => 2 + (spec i).B₀ + 2 ^ (4 * (spec i).totalDim)) :=
    ((Small.const X 2).add hF.hsB₀).add hF.hs4
  have hN_P : P X (fun i => sbStepBound (spec i)) :=
    (P.const X (102 ^ 100)).nmul (hS_P.npow (P.const X 33) (Small.const X 33))
  have hN_S : Small X (fun i => sbStepBound (spec i)) := by
    have hpow : Small X (fun i => (2 + (spec i).B₀ + 2 ^ (4 * (spec i).totalDim)) ^ 33) := by
      obtain ⟨k, hk⟩ := hS_S
      refine ⟨33 * k, fun i => ?_⟩
      calc (2 + (spec i).B₀ + 2 ^ (4 * (spec i).totalDim)) ^ 33
          ≤ (((X i).width + 2) ^ k) ^ 33 := Nat.pow_le_pow_left (hk i) 33
        _ = ((X i).width + 2) ^ (33 * k) := by rw [← pow_mul, mul_comm]
    exact (Small.const X (102 ^ 100)).mul hpow
  exact P.evalShortBox_aux hF hN_P hN_S

end ShortBoxRunner

/-! ## Section 2: Half-Grid Parameter Schedule & `ShortBoxSpec` Builder (`HalfGridShortBox`) -/

section HalfGridShortBox

private theorem P.dite {I : Type} {X : I → Tree} {p : I → Prop} [∀ i, Decidable (p i)]
    {A : I → Type} [∀ i, Pack (A i)]
    {f : ∀ i, p i → A i} {g : ∀ i, ¬ p i → A i}
    (hp : P X (fun i => decide (p i)))
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ → (h : ∀ j, p (σ j)) →
      P Y (fun j => f (σ j) (h j)))
    (hg : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ → (h : ∀ j, ¬ p (σ j)) →
      P Y (fun j => g (σ j) (h j))) :
    P X (fun i => if h : p i then f i h else g i h) := by
  refine P.branch hp ?_ ?_
  · exact (hf (Sub.restrict X _) (fun i => of_decide_eq_true i.2)).congr fun i => by
      simp [of_decide_eq_true i.2]
  · exact (hg (Sub.restrict X _) (fun i => of_decide_eq_false i.2)).congr fun i => by
      simp [of_decide_eq_false i.2]

/-- Exact equality `Nat.clog 2 n = (n - 1).size` for all `n : ℕ`. -/
theorem nat_clog_two_eq_pred_size (n : ℕ) : Nat.clog 2 n = (n - 1).size := by
  rcases n with _ | _ | n
  · simp
  · simp
  · apply le_antisymm
    · refine Nat.clog_le_of_le_pow ?_
      have h := Nat.lt_size_self (n + 1)
      simpa only [Nat.add_sub_cancel] using (by omega : n + 2 ≤ 2 ^ (n + 1).size)
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
      simpa only [Nat.add_sub_cancel] using (by omega : n + 1 < 2 ^ Nat.clog 2 (n + 2))

/-- Safe default `AffIntervalData` with positive length `1`. -/
def defaultAffInterval : AffIntervalData := ⟨0, [], 0, 1⟩

/-- Executable Section 9 half-grid parameters derived from `inp : NodeInput`. -/
def jwT (inp : NodeInput) : ℕ :=
  inp.windowPrecM + inp.massBits + inp.affIntervals.length + 32

def jwA0 (inp : NodeInput) : ℕ :=
  2 ^ (((4 * jwT inp - 1).size + 1) / 2)

theorem jwA0_eq_cutoff (inp : NodeInput) : jwA0 inp = ECIdentity.HalfGrid.cutoff (jwT inp) := by
  unfold jwA0 ECIdentity.HalfGrid.cutoff
  rw [nat_clog_two_eq_pred_size]

def jwLevelAt (inp : NodeInput) (L : ℕ) : ℕ :=
  (2 * jwA0 inp * L).size

def jwLevels (inp : NodeInput) (i : Fin inp.affIntervals.length) : ℕ :=
  jwLevelAt inp (inp.affIntervals[i.val]).len

def jwScaleRadices (inp : NodeInput) : List ℕ :=
  inp.affIntervals.map fun iv => 1 + 2 * jwLevelAt inp iv.len

def jwLogNG (inp : NodeInput) : ℕ :=
  (inp.affIntervals.map fun iv => (1 + 2 * jwLevelAt inp iv.len).size).sum

def jwLambda (inp : NodeInput) : ℕ :=
  inp.windowPrecM + inp.massBits + 5 * inp.affIntervals.length + jwLogNG inp + 32

def jwL0 (inp : NodeInput) : ℕ := 1024 * jwLambda inp

def jwR (inp : NodeInput) : ℕ :=
  16 * jwL0 inp + inp.massBits + 20 * inp.affIntervals.length + 32

def jwJGrid (inp : NodeInput) : ℕ := 8 * jwR inp * jwR inp

def jwL1 (inp : NodeInput) : ℕ :=
  8 * (16 * jwL0 inp + inp.massBits + inp.affIntervals.length * (8 * jwJGrid inp).size + 32)

def jwA (inp : NodeInput) : ℕ := 64 * jwJGrid inp + 4 * jwL1 inp

def jwMsb (inp : NodeInput) : ℕ :=
  16 * jwL0 inp + 12 + jwL1 inp * (2 * (jwA inp + jwL1 inp)).size

def jwRoundPrec (inp : NodeInput) : ℕ :=
  inp.windowPrecM + jwLogNG inp + 4

private theorem P.nmax {I : Type} {X : I → Tree} {a b : I → ℕ}
    (ha : P X a) (hb : P X b) : P X (fun i => max (a i) (b i)) :=
  ((ha.nle hb).ite hb ha).congr fun i => by
    by_cases h : a i ≤ b i <;> simp [h, Nat.le_of_not_le]

theorem jwBoxBound_eq (inp : NodeInput) :
    inp.jwBoxBound = max (jwJGrid inp) (jwA inp + jwL1 inp) := by
  have h1 : jwA0 inp = ECIdentity.HalfGrid.cutoff (jwT inp) := jwA0_eq_cutoff inp
  unfold NodeInput.jwBoxBound jwA jwL1 jwJGrid jwR jwL0 jwLambda jwLogNG jwLevelAt
  simp only [h1, jwT]

theorem jwScaleRadices_length (inp : NodeInput) :
    (jwScaleRadices inp).length = inp.affIntervals.length := by
  simp [jwScaleRadices]

theorem jwScaleRadices_pos (inp : NodeInput) :
    ∀ r ∈ jwScaleRadices inp, 0 < r := by
  intro r hr
  simp only [jwScaleRadices, List.mem_map] at hr
  obtain ⟨iv, _, rfl⟩ := hr
  omega

theorem jwScaleRadices_getD (inp : NodeInput) (i : Fin inp.affIntervals.length) :
    (jwScaleRadices inp).getD i.val 1 = 1 + 2 * jwLevels inp i := by
  rw [List.getD_eq_getElem _ _ (by rw [jwScaleRadices_length]; exact i.isLt)]
  simp [jwScaleRadices, jwLevels]

theorem card_choices_jwLevels_eq (inp : NodeInput) :
    Fintype.card (ECIdentity.HalfGrid.Choices (jwLevels inp)) = (jwScaleRadices inp).prod := by
  rw [ECIdentity.HalfGrid.choices_card, jwScaleRadices]
  have h : (inp.affIntervals.map fun iv => 1 + 2 * jwLevelAt inp iv.len) =
      List.ofFn (fun i : Fin inp.affIntervals.length => 1 + 2 * jwLevels inp i) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp [jwLevels]
  rw [h, List.prod_ofFn]

theorem card_choices_jwLevels_lt_pow (inp : NodeInput) :
    Fintype.card (ECIdentity.HalfGrid.Choices (jwLevels inp)) ≤ 2 ^ jwLogNG inp := by
  rw [card_choices_jwLevels_eq]
  unfold jwScaleRadices jwLogNG
  suffices ∀ (ls : List AffIntervalData),
      (ls.map fun iv => 1 + 2 * jwLevelAt inp iv.len).prod ≤
        2 ^ (ls.map fun iv => (1 + 2 * jwLevelAt inp iv.len).size).sum from this _
  intro ls
  induction ls with
  | nil => simp
  | cons iv rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le ih

/-- All parameter inequalities required by `ECIdentity.HalfGrid.windows_error` and `guard`. -/
theorem jwParams_valid (inp : NodeInput) :
    let d' := inp.affIntervals.length
    inp.windowPrecM + inp.massBits + d' + 32 ≤ jwT inp ∧
    4 * jwT inp ≤ (jwA0 inp) ^ 2 ∧
    (∀ i : Fin d', 2 * jwA0 inp * (inp.affIntervals[i.val]).len ≤ 2 ^ jwLevels inp i) ∧
    inp.windowPrecM + inp.massBits + 5 * d' +
      Nat.clog 2 (Fintype.card (ECIdentity.HalfGrid.Choices (jwLevels inp))) + 32 ≤ jwLambda inp ∧
    1024 * jwLambda inp ≤ jwL0 inp ∧
    16 * jwL0 inp + inp.massBits + 20 * d' + 32 ≤ jwR inp ∧
    ECIdentity.HalfGrid.depth (16 * jwL0 inp) inp.massBits (jwJGrid inp) d' ≤ jwL1 inp ∧
    ECIdentity.HalfGrid.firstDenominator (jwJGrid inp) (jwL1 inp) ≤ jwA inp ∧
    ECIdentity.HalfGrid.guard (16 * jwL0 inp) (jwA inp) (jwL1 inp) ≤ jwMsb inp := by
  intro d'
  refine ⟨le_rfl, ?_, ?_, ?_, le_rfl, le_rfl, ?_, le_rfl, ?_⟩
  · rw [jwA0_eq_cutoff]; exact ECIdentity.HalfGrid.cutoff_bound (jwT inp)
  · intro i
    exact (Nat.lt_size_self (2 * jwA0 inp * (inp.affIntervals[i.val]).len)).le
  · have hcl : Nat.clog 2 (Fintype.card (ECIdentity.HalfGrid.Choices (jwLevels inp))) ≤ jwLogNG inp :=
      Nat.clog_le_of_le_pow (card_choices_jwLevels_lt_pow inp)
    unfold jwLambda; omega
  · unfold ECIdentity.HalfGrid.depth ECIdentity.HalfGrid.sizeBound jwL1
    have hsb : 2 ^ inp.massBits * (8 * jwJGrid inp) ^ inp.affIntervals.length ≤
        2 ^ (inp.massBits + inp.affIntervals.length * (8 * jwJGrid inp).size) := by
      rw [pow_add]
      refine Nat.mul_le_mul_left _ ?_
      rw [mul_comm inp.affIntervals.length, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    have hcl := Nat.clog_le_of_le_pow hsb
    refine Nat.mul_le_mul_left 8 ?_
    refine Nat.add_le_add_right ?_ 32
    change 16 * jwL0 inp + Nat.clog 2 (2 ^ inp.massBits * (8 * jwJGrid inp) ^ inp.affIntervals.length) ≤
      16 * jwL0 inp + inp.massBits + inp.affIntervals.length * (8 * jwJGrid inp).size
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left hcl _
  · unfold ECIdentity.HalfGrid.guard jwMsb
    have hpw : (2 * (jwA inp + jwL1 inp)) ^ jwL1 inp ≤
        2 ^ (jwL1 inp * (2 * (jwA inp + jwL1 inp)).size) := by
      rw [mul_comm (jwL1 inp), pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    have hcl := Nat.clog_le_of_le_pow hpw
    omega

/-! ### Bijection Between `Choice J` and `Fin (1 + 2 * J)` & Rational Affine Coordinates -/

def decodeChoice (J u : ℕ) (hu : u < 1 + 2 * J) : ECIdentity.HalfGrid.Choice J :=
  if h0 : u = 0 then none
  else some (⟨(u - 1) / 2, by omega⟩, decide ((u - 1) % 2 = 1))

def encodeChoice {J : ℕ} : ECIdentity.HalfGrid.Choice J → ℕ
  | none => 0
  | some (j, b) => 1 + 2 * j.val + if b then 1 else 0

theorem encodeChoice_lt {J : ℕ} (c : ECIdentity.HalfGrid.Choice J) :
    encodeChoice c < 1 + 2 * J := by
  rcases c with _ | ⟨j, b⟩
  · simp [encodeChoice]
  · cases b
    · simp only [encodeChoice, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
    · simp only [encodeChoice, ↓reduceIte]; omega

theorem encodeChoice_decodeChoice (J u : ℕ) (hu : u < 1 + 2 * J) :
    encodeChoice (decodeChoice J u hu) = u := by
  unfold decodeChoice
  split_ifs with h0
  · simp [encodeChoice, h0]
  · simp only [encodeChoice]
    by_cases hp : (u - 1) % 2 = 1
    · simp [hp]; omega
    · simp [hp]; omega

theorem decodeChoice_encodeChoice {J : ℕ} (c : ECIdentity.HalfGrid.Choice J) :
    decodeChoice J (encodeChoice c) (encodeChoice_lt c) = c := by
  rcases c with _ | ⟨j, b⟩
  · simp [encodeChoice, decodeChoice]
  · cases b
    · simp only [encodeChoice, decodeChoice, Bool.false_eq_true, ↓reduceIte, add_zero,
        Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceDIte, Option.some.injEq,
        Prod.mk.injEq, Fin.ext_iff, decide_eq_false_iff_not]
      constructor <;> omega
    · simp only [encodeChoice, decodeChoice, ↓reduceIte,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Option.some.injEq,
        Prod.mk.injEq, Fin.ext_iff, decide_eq_true_eq]
      constructor <;> omega

/-- Rational sign, scale, shift, and affine coordinates for digit `u : ℕ`. -/
def choiceSignQ (u : ℕ) : ℚ :=
  if u = 0 then 1 else if (u - 1) % 2 = 1 then -1 else 1

def choiceScaleQ (u : ℕ) : ℚ :=
  if u = 0 then 1 else ((2 ^ ((u - 1) / 2 + 1) : ℕ) : ℚ)

def choiceShiftQ (u : ℕ) : ℚ :=
  if u = 0 then 0 else if (u - 1) % 2 = 1 then -1 else 0

def choiceSignProdQ (mDigits : List ℕ) : ℚ :=
  (mDigits.map choiceSignQ).prod

def coordConstQ (iv : AffIntervalData) : ℚ :=
  (((iv.const - iv.lo : ℤ) : ℚ) + 1 / 2) / (iv.len : ℚ)

def coordCoeffQ (iv : AffIntervalData) (r : ℕ) : ℚ :=
  ((iv.coeffs.getD r 0 : ℤ) : ℚ) / (iv.len : ℚ)

def selXConstQ (iv : AffIntervalData) (u : ℕ) : ℚ :=
  choiceScaleQ u * (coordConstQ iv + choiceShiftQ u)

def selXCoeffQ (iv : AffIntervalData) (u r : ℕ) : ℚ :=
  choiceScaleQ u * coordCoeffQ iv r

def selYConstQ (iv : AffIntervalData) (u : ℕ) : ℚ :=
  if u = 0 then coordConstQ iv - 1 else selXConstQ iv u / 2

def selYCoeffQ (iv : AffIntervalData) (u r : ℕ) : ℚ :=
  if u = 0 then coordCoeffQ iv r else selXCoeffQ iv u r / 2

def endConstQ (iv : AffIntervalData) (u : ℕ) (b : Bool) : ℚ :=
  if b then selYConstQ iv u else selXConstQ iv u

def endCoeffQ (iv : AffIntervalData) (u : ℕ) (b : Bool) (r : ℕ) : ℚ :=
  if b then selYCoeffQ iv u r else selXCoeffQ iv u r

theorem choiceSignQ_cast (J u : ℕ) (hu : u < 1 + 2 * J) :
    ((choiceSignQ u : ℚ) : ℝ) = ECIdentity.HalfGrid.choiceSign (decodeChoice J u hu) := by
  unfold choiceSignQ decodeChoice
  split_ifs <;> simp [ECIdentity.HalfGrid.choiceSign, *]

theorem coord_eval_eq (dim : ℕ) (iv : AffIntervalData) (z : Fin dim → ℤ) :
    ((coordConstQ iv : ℚ) : ℝ) + ∑ r : Fin dim, ((coordCoeffQ iv r.val : ℚ) : ℝ) * (z r : ℝ) =
      ECIdentity.HalfGrid.coordinate (iv.evalZ dim z) iv.lo iv.len := by
  unfold coordConstQ coordCoeffQ AffIntervalData.evalZ ECIdentity.HalfGrid.coordinate
  push_cast
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  ring

theorem selX_eval_eq (dim : ℕ) (iv : AffIntervalData) (J u : ℕ) (hu : u < 1 + 2 * J)
    (z : Fin dim → ℤ) :
    ((selXConstQ iv u : ℚ) : ℝ) + ∑ r : Fin dim, ((selXCoeffQ iv u r.val : ℚ) : ℝ) * (z r : ℝ) =
      ECIdentity.HalfGrid.leftEnd (ECIdentity.HalfGrid.coordinate (iv.evalZ dim z) iv.lo iv.len)
        (decodeChoice J u hu) := by
  rw [← coord_eval_eq dim iv z]
  unfold selXConstQ selXCoeffQ choiceScaleQ choiceShiftQ decodeChoice
  by_cases h0 : u = 0
  · subst h0
    simp [ECIdentity.HalfGrid.leftEnd]
  · by_cases hp : (u - 1) % 2 = 1
    · simp only [h0, ↓reduceIte, ↓reduceDIte, hp, ECIdentity.HalfGrid.leftEnd, decide_true]
      push_cast
      simp_rw [mul_sub, mul_add, Finset.mul_sum, mul_assoc]
      ring
    · simp only [h0, ↓reduceIte, ↓reduceDIte, hp, ECIdentity.HalfGrid.leftEnd, decide_false,
        Bool.false_eq_true]
      push_cast
      simp_rw [mul_add, Finset.mul_sum, mul_assoc]
      ring

theorem selY_eval_eq (dim : ℕ) (iv : AffIntervalData) (J u : ℕ) (hu : u < 1 + 2 * J)
    (z : Fin dim → ℤ) :
    ((selYConstQ iv u : ℚ) : ℝ) + ∑ r : Fin dim, ((selYCoeffQ iv u r.val : ℚ) : ℝ) * (z r : ℝ) =
      ECIdentity.HalfGrid.rightEnd (ECIdentity.HalfGrid.coordinate (iv.evalZ dim z) iv.lo iv.len)
        (decodeChoice J u hu) := by
  have hx := selX_eval_eq dim iv J u hu z
  have hc := coord_eval_eq dim iv z
  unfold selYConstQ selYCoeffQ ECIdentity.HalfGrid.rightEnd
  by_cases h0 : u = 0
  · subst h0
    have hdec : decodeChoice J 0 hu = none := by unfold decodeChoice; simp
    rw [hdec]
    simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, ECIdentity.HalfGrid.leftEnd]
    push_cast
    linarith
  · have hdec : decodeChoice J u hu = some (⟨(u - 1) / 2, by omega⟩, decide ((u - 1) % 2 = 1)) := by
      unfold decodeChoice; rw [dif_neg h0]
    have hsome : (decodeChoice J u hu).isSome = true := by rw [hdec]; rfl
    simp only [h0, ↓reduceIte, hsome]
    rw [← hx]
    push_cast
    rw [add_div, Finset.sum_div]
    simp_rw [div_mul_eq_mul_div]

theorem end_eval_eq (dim : ℕ) (iv : AffIntervalData) (J u : ℕ) (hu : u < 1 + 2 * J)
    (b : Bool) (z : Fin dim → ℤ) :
    ((endConstQ iv u b : ℚ) : ℝ) + ∑ r : Fin dim, ((endCoeffQ iv u b r.val : ℚ) : ℝ) * (z r : ℝ) =
      if b then
        ECIdentity.HalfGrid.rightEnd (ECIdentity.HalfGrid.coordinate (iv.evalZ dim z) iv.lo iv.len)
          (decodeChoice J u hu)
      else
        ECIdentity.HalfGrid.leftEnd (ECIdentity.HalfGrid.coordinate (iv.evalZ dim z) iv.lo iv.len)
          (decodeChoice J u hu) := by
  cases b
  · exact selX_eval_eq dim iv J u hu z
  · exact selY_eval_eq dim iv J u hu z

/-- Rational outer extrapolation damping offset `ε = 2 + j / (64 * l₀)`. -/
def offsetQ (l₀ j : ℕ) : ℚ := 2 + (j : ℚ) / (64 * (l₀ : ℚ))

theorem offsetQ_cast (l₀ j : ℕ) :
    ((offsetQ l₀ j : ℚ) : ℝ) = ECIdentity.HalfGrid.offset l₀ j := by
  unfold offsetQ ECIdentity.HalfGrid.offset
  push_cast; rfl

theorem offsetQ_nonneg (l₀ j : ℕ) : 0 ≤ ((offsetQ l₀ j : ℚ) : ℝ) := by
  rw [offsetQ_cast]; linarith [ECIdentity.HalfGrid.offset_ge l₀ j]

/-- Extract bit `i` of `eMask` as a `Bool`. -/
def maskBit (eMask i : ℕ) : Bool := decide ((eMask / 2 ^ i) % 2 = 1)

/-- Construct the exact `ShortBoxSpec` for one `(j_out, i_in, eMask)` evaluation of
`ECIdentity.HalfGrid.endpointSeries` on `inp` with base Gaussian `(A_base, β_base, γ_base)`
and base phase `(C_base, b_base, c_base)`. -/
def jwBuildSpec (inp : NodeInput)
    (A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (β_base : Fin inp.dim → ℚ) (γ_base : ℚ)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (mDigits : List ℕ) (j_out i_in eMask : ℕ) : ShortBoxSpec :=
  let s := inp.dim
  let d' := inp.affIntervals.length
  let ε := offsetQ (jwL0 inp) j_out
  let Dq : ℚ := ((8 * jwR inp : ℕ) : ℚ)
  let Jg := jwJGrid inp
  let Mq : ℚ := ((jwA inp + i_in : ℕ) : ℚ)
  let ivAt (i : ℕ) : AffIntervalData := inp.affIntervals.getD i defaultAffInterval
  let uAt (i : ℕ) : ℕ := mDigits.getD i 0
  { s := s
    m_x := 2 * d'
    B₀ := inp.jwBoxBound
    A₀ := Matrix.of fun r c =>
      A_base r c + ∑ i : Fin d', ε * selXCoeffQ (ivAt i.val) (uAt i.val) r.val *
        selXCoeffQ (ivAt i.val) (uAt i.val) c.val
    β₀ := fun r =>
      β_base r + ∑ i : Fin d', 2 * ε * selXConstQ (ivAt i.val) (uAt i.val) *
        selXCoeffQ (ivAt i.val) (uAt i.val) r.val
    γ₀ := γ_base + ∑ i : Fin d', ε * (selXConstQ (ivAt i.val) (uAt i.val)) ^ 2
    g1Diag := fun q => if q.val % 2 = 0 then 1 / (Dq ^ 2) else 0
    g1Lin := fun q => if q.val % 2 = 0 then 1 / (Dq ^ 2) else 0
    g1Const := (d' : ℚ) / (4 * Dq ^ 2)
    C_zx := Matrix.of fun r c =>
      if hr : r.val < s then
        if hc : c.val < s then C_base ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else
          let q := c.val - s
          if q % 2 = 0 then
            endCoeffQ (ivAt (q / 2)) (uAt (q / 2)) (maskBit eMask (q / 2)) r.val / (2 * Dq)
          else 0
      else
        if c.val < s then
          let q := r.val - s
          if q % 2 = 0 then
            endCoeffQ (ivAt (q / 2)) (uAt (q / 2)) (maskBit eMask (q / 2)) c.val / (2 * Dq)
          else 0
        else
          let qr := r.val - s
          let qc := c.val - s
          if (qr % 2 = 0 ∧ qc = qr + 1) ∨ (qc % 2 = 0 ∧ qr = qc + 1) then 1 / (2 * Mq) else 0
    b_zx := fun r =>
      if hr : r.val < s then
        b_base ⟨r.val, hr⟩ + ∑ i : Fin d',
          endCoeffQ (ivAt i.val) (uAt i.val) (maskBit eMask i.val) r.val / (2 * Dq)
      else
        let q := r.val - s
        if q % 2 = 0 then
          endConstQ (ivAt (q / 2)) (uAt (q / 2)) (maskBit eMask (q / 2)) / Dq
        else 1 / (2 * Mq)
    c_zx := c_base + ∑ i : Fin d',
      endConstQ (ivAt i.val) (uAt i.val) (maskBit eMask i.val) / (2 * Dq)
    lo := fun q => if q.val % 2 = 0 then -(Jg : ℤ) else 0
    hi := fun q => if q.val % 2 = 0 then (Jg : ℤ) else ((jwA inp + i_in : ℕ) : ℤ)
    b₀ := inp.massBits
    M_sb := jwMsb inp
    shellTables := (shortBoxSchedule (2 * inp.jwBoxBound)).map
      fun p => computeShellWeights p.1 (2 * d') }

theorem jwBuildSpec_shellTables (inp : NodeInput)
    (A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask) :
    (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask).shellTables =
      (shortBoxSchedule (2 * inp.jwBoxBound)).map
        (fun p => computeShellWeights p.1 (2 * inp.affIntervals.length)) := by
  dsimp only [jwBuildSpec]

theorem jwBuildSpec_totalDim {inp : NodeInput} (haff : 0 < inp.affIntervals.length)
    (A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask) :
    (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask).totalDim =
      inp.maxGaussDim := by
  unfold ShortBoxSpec.totalDim ShortBoxSpec.depth ShortBoxSpec.sched NodeInput.maxGaussDim jwBuildSpec
  rw [if_neg (by omega)]

/-- Exact affine-quadratic expansion for `jwBuildSpec`: adds `∑ i, ε * X_i(z)^2` to base `G`. -/
theorem jwBuildSpec_G0_eq (inp : NodeInput)
    (A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (β_base : Fin inp.dim → ℚ) (γ_base : ℚ)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (mDigits : List ℕ) (j_out i_in eMask : ℕ) (x : Fin inp.dim → ℝ) :
    let spec := jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask
    let ivAt (i : ℕ) := inp.affIntervals.getD i defaultAffInterval
    let uAt (i : ℕ) := mDigits.getD i 0
    affineQuadR spec.A₀ spec.β₀ spec.γ₀ x =
      affineQuadR A_base β_base γ_base x +
      ∑ i : Fin inp.affIntervals.length,
        ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (((selXConstQ (ivAt i.val) (uAt i.val) : ℚ) : ℝ) +
            ∑ r : Fin inp.dim, ((selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℚ) : ℝ) * x r) ^ 2 := by
  intro spec ivAt uAt
  unfold affineQuadR matQuad spec jwBuildSpec
  simp only [Matrix.map_apply, Matrix.of_apply, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_ofNat, offsetQ_cast]
  have h1 : (∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
      x r * ((A_base r c : ℝ) + ∑ i : Fin inp.affIntervals.length,
        ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) *
          (selXCoeffQ (ivAt i.val) (uAt i.val) c.val : ℝ)) * x c) =
      (∑ r : Fin inp.dim, ∑ c : Fin inp.dim, x r * (A_base r c : ℝ) * x c) +
      ∑ i : Fin inp.affIntervals.length,
        ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (∑ r : Fin inp.dim, (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) * x r) ^ 2 := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc (∑ r : Fin inp.dim, ∑ c : Fin inp.dim, ∑ i : Fin inp.affIntervals.length,
          x r * (ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) *
            (selXCoeffQ (ivAt i.val) (uAt i.val) c.val : ℝ)) * x c)
        = ∑ r : Fin inp.dim, ∑ i : Fin inp.affIntervals.length, ∑ c : Fin inp.dim,
          x r * (ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) *
            (selXCoeffQ (ivAt i.val) (uAt i.val) c.val : ℝ)) * x c :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ i : Fin inp.affIntervals.length, ∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
          x r * (ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) *
            (selXCoeffQ (ivAt i.val) (uAt i.val) c.val : ℝ)) * x c :=
          Finset.sum_comm
      _ = ∑ i : Fin inp.affIntervals.length,
          ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (∑ r : Fin inp.dim, (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) * x r) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
  have h2 : (∑ r : Fin inp.dim,
      ((β_base r : ℝ) + ∑ i : Fin inp.affIntervals.length,
        2 * ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (selXConstQ (ivAt i.val) (uAt i.val) : ℝ) *
          (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ)) * x r) =
      (∑ r : Fin inp.dim, (β_base r : ℝ) * x r) +
      ∑ i : Fin inp.affIntervals.length,
        2 * ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (selXConstQ (ivAt i.val) (uAt i.val) : ℝ) *
          (∑ r : Fin inp.dim, (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) * x r) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2]
  have hsq : ∀ i : Fin inp.affIntervals.length,
      ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
        ((selXConstQ (ivAt i.val) (uAt i.val) : ℝ) +
          ∑ r : Fin inp.dim, (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) * x r) ^ 2 =
      ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
        (∑ r : Fin inp.dim, (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) * x r) ^ 2 +
      2 * ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
        (selXConstQ (ivAt i.val) (uAt i.val) : ℝ) *
        (∑ r : Fin inp.dim, (selXCoeffQ (ivAt i.val) (uAt i.val) r.val : ℝ) * x r) +
      ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
        (selXConstQ (ivAt i.val) (uAt i.val) : ℝ) ^ 2 := fun i => by ring
  simp_rw [hsq, Finset.sum_add_distrib]
  ring

/-- `g1R` of `jwBuildSpec` equals `∑ i, (2 * x_{2i} + 1)^2 / (4 * D^2)`. -/
theorem jwBuildSpec_g1R_eq (inp : NodeInput)
    (A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask)
    (x : Fin (2 * inp.affIntervals.length) → ℝ) :
    let spec := jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask
    let D : ℝ := ((8 * jwR inp : ℕ) : ℝ)
    spec.g1R x =
      ∑ i : Fin inp.affIntervals.length,
        (2 * x ⟨2 * i.val, by omega⟩ + 1) ^ 2 / (4 * D ^ 2) := by
  intro spec D
  unfold ShortBoxSpec.g1R spec jwBuildSpec
  dsimp only
  let d' := inp.affIntervals.length
  have hD : D ≠ 0 := by
    have : 0 < 8 * jwR inp := by unfold jwR; omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hsplit : (∑ q : Fin (2 * d'),
      (((if q.val % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0 : ℚ) : ℝ) * (x q) ^ 2 +
       ((if q.val % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0 : ℚ) : ℝ) * x q)) =
      ∑ i : Fin d', (1 / D ^ 2 * (x ⟨2 * i.val, by omega⟩) ^ 2 + 1 / D ^ 2 * x ⟨2 * i.val, by omega⟩) := by
    let F : ℕ → ℝ := fun q =>
      if h : q < 2 * d' then
        (((if q % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0 : ℚ) : ℝ) * (x ⟨q, h⟩) ^ 2 +
         ((if q % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0 : ℚ) : ℝ) * x ⟨q, h⟩)
      else 0
    have hF_eq : (∑ q : Fin (2 * d'),
      (((if q.val % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0 : ℚ) : ℝ) * (x q) ^ 2 +
       ((if q.val % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0 : ℚ) : ℝ) * x q)) =
      ∑ q : Fin (2 * d'), F q.val :=
      Finset.sum_congr rfl fun q _ => by simp only [F, q.isLt, ↓reduceDIte, Fin.eta]
    rw [hF_eq, Fin.sum_univ_eq_sum_range F]
    have hpair : ∀ n (f : ℕ → ℝ),
        (∑ k ∈ Finset.range (2 * n), f k) = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
    rw [hpair, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 2 * i.val < 2 * d' := by omega
    have h2 : 2 * i.val + 1 < 2 * d' := by omega
    have hm1 : (2 * i.val) % 2 = 0 := by omega
    have hm2 : (2 * i.val + 1) % 2 ≠ 0 := by omega
    simp only [F, h1, h2, ↓reduceDIte, hm1, hm2, ↓reduceIte, Rat.cast_zero, zero_mul, add_zero,
      Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, D]
  rw [hsplit]
  have hconst : (((d' : ℚ) / (4 * ((8 * jwR inp : ℕ) : ℚ) ^ 2) : ℚ) : ℝ) =
      ∑ _i : Fin d', (1 : ℝ) / (4 * D ^ 2) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    push_cast [D]; ring
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hD]; ring

/-- Validity of `jwBuildSpec` whenever `0 < inp.affIntervals.length`, `i_in ≤ jwL1 inp`,
and the base Gaussian `(A_base, β_base, γ_base)` is positive definite, nonnegative, summable
with mass `≤ 2 ^ inp.massBits`! -/
theorem jwBuildSpec_valid {inp : NodeInput} (haff : 0 < inp.affIntervals.length)
    {A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ} {β_base : Fin inp.dim → ℚ} {γ_base : ℚ}
    (hA_pd : (A_base.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hG_nn : ∀ x : Fin inp.dim → ℝ, 0 ≤ affineQuadR A_base β_base γ_base x)
    (hG_sum : Summable fun z : Fin inp.dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ))))
    (hG_mass : (∑' z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ)))) ≤
        (2 : ℝ) ^ inp.massBits)
    (C_base b_base c_base mDigits) (j_out : ℕ) {i_in : ℕ} (hi_in : i_in ≤ jwL1 inp) (eMask : ℕ) :
    (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask).Valid := by
  let spec := jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask
  have hB₀_eq := jwBoxBound_eq inp
  have hJ_le : jwJGrid inp ≤ inp.jwBoxBound := by rw [hB₀_eq]; exact le_max_left _ _
  have hAL_le : jwA inp + jwL1 inp ≤ inp.jwBoxBound := by rw [hB₀_eq]; exact le_max_right _ _
  have hB₀_pos : 1 ≤ inp.jwBoxBound := by
    have hr : 1 ≤ jwR inp := by unfold jwR; omega
    have : 1 ≤ jwJGrid inp := by unfold jwJGrid; nlinarith only [hr]
    omega
  have hG0_ge : ∀ x : Fin inp.dim → ℝ,
      affineQuadR A_base β_base γ_base x ≤ affineQuadR spec.A₀ spec.β₀ spec.γ₀ x := by
    intro x
    rw [jwBuildSpec_G0_eq]
    have hnn : 0 ≤ ∑ i : Fin inp.affIntervals.length,
        ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (((selXConstQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) : ℚ) : ℝ) +
            ∑ r : Fin inp.dim, ((selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval)
              (mDigits.getD i.val 0) r.val : ℚ) : ℝ) * x r) ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (by linarith [ECIdentity.HalfGrid.offset_ge (jwL0 inp) j_out]) (sq_nonneg _)
    linarith
  have hG0_exp_le : ∀ z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) ≤
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ))) := fun z =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hG0_ge _) (neg_nonpos.mpr Real.pi_pos.le))
  have hG0_sum : Summable fun z : Fin inp.dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) :=
    hG_sum.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hG0_exp_le
  have hsh_eq : spec.shellTables =
      spec.sched.map (fun p => computeShellWeights p.1 spec.m_x) := by
    have hB0 : spec.B₀ = inp.jwBoxBound := rfl
    have hmx : spec.m_x = 2 * inp.affIntervals.length := rfl
    rw [ShortBoxSpec.sched, hB0, hmx, jwBuildSpec_shellTables]
  refine
    { mx_pos := by change 1 ≤ 2 * inp.affIntervals.length; omega
      B₀_pos := hB₀_pos
      A₀_posDef := ?_
      G₀_nonneg := fun x => (hG_nn x).trans (hG0_ge x)
      G₀_summable := hG0_sum
      G₀_mass := (hG0_sum.tsum_le_tsum hG0_exp_le hG_sum).trans hG_mass
      g1_diag_nonneg := fun q => by
        change 0 ≤ if q.val % 2 = 0 then (1 : ℚ) / (((8 * jwR inp : ℕ) : ℚ) ^ 2) else 0
        split_ifs
        · exact div_nonneg zero_le_one (sq_nonneg _)
        · exact le_rfl
      g1_nonneg := fun x => by
        erw [jwBuildSpec_g1R_eq]
        exact Finset.sum_nonneg fun i _ =>
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      lo_le_hi := fun q => by
        change (if q.val % 2 = 0 then -(jwJGrid inp : ℤ) else 0) ≤
          (if q.val % 2 = 0 then (jwJGrid inp : ℤ) else ((jwA inp + i_in : ℕ) : ℤ))
        split_ifs <;> omega
      lo_bound := fun q => by
        change |if q.val % 2 = 0 then -(jwJGrid inp : ℤ) else 0| ≤ (inp.jwBoxBound : ℤ)
        split_ifs
        · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hJ_le
        · simp
      hi_bound := fun q => by
        change |if q.val % 2 = 0 then (jwJGrid inp : ℤ) else ((jwA inp + i_in : ℕ) : ℤ)| ≤
          (inp.jwBoxBound : ℤ)
        split_ifs
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hJ_le
        · rw [abs_of_nonneg (Nat.cast_nonneg _)]
          have : jwA inp + i_in ≤ inp.jwBoxBound := by omega
          exact_mod_cast this
      shellTables_eq := hsh_eq }
  have hA0_entry : ∀ r c : Fin inp.dim, spec.A₀ r c =
      A_base r c + ∑ i : Fin inp.affIntervals.length, offsetQ (jwL0 inp) j_out *
        selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val *
        selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) c.val :=
    fun _ _ => rfl
  -- Prove `(spec.A₀.map Rat.cast).PosDef` = `A_base.map Rat.cast + ∑ i, ε * v_i v_iᵀ`!
  change ((Matrix.of fun r c : Fin inp.dim => A_base r c + ∑ i : Fin inp.affIntervals.length,
      offsetQ (jwL0 inp) j_out *
        selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val *
        selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) c.val).map
      (Rat.cast : ℚ → ℝ)).PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA_pd ⊢
  constructor
  · -- Hermitian / Symmetric
    rw [Matrix.IsHermitian]
    ext r c
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply, Matrix.of_apply,
      Rat.cast_add, Rat.cast_sum, Rat.cast_mul]
    have hsym := congrFun (congrFun hA_pd.1 r) c
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply] at hsym
    rw [hsym]
    refine congrArg (fun t => (A_base r c : ℝ) + t) ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  · -- Positivity on nonzero `x`
    intro (x : Fin inp.dim → ℝ) hx
    have hbase_pos := hA_pd.2 hx
    simp only [Matrix.mulVec, dotProduct, star_trivial, Matrix.map_apply, Matrix.of_apply,
      Rat.cast_add, Rat.cast_sum, Rat.cast_mul, offsetQ_cast] at hbase_pos ⊢
    have hquad : (∑ r : Fin inp.dim, x r * ∑ c : Fin inp.dim,
        ((A_base r c : ℝ) + ∑ i : Fin inp.affIntervals.length,
          ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val : ℝ) *
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) c.val : ℝ)) * x c) =
        (∑ r : Fin inp.dim, x r * ∑ c : Fin inp.dim, (A_base r c : ℝ) * x c) +
        ∑ i : Fin inp.affIntervals.length,
          ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (∑ r : Fin inp.dim,
              (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val : ℝ) * x r) ^ 2 := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      refine congrArg (fun t => (∑ r : Fin inp.dim, x r * ∑ c : Fin inp.dim, (A_base r c : ℝ) * x c) + t) ?_
      simp_rw [Finset.sum_mul]
      have hre : (∑ r : Fin inp.dim, x r * ∑ c : Fin inp.dim, ∑ i : Fin inp.affIntervals.length,
          ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val : ℝ) *
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) c.val : ℝ) * x c) =
          ∑ i : Fin inp.affIntervals.length, ∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
            ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
              (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val : ℝ) *
              (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) c.val : ℝ) * x r * x c := by
        simp_rw [Finset.mul_sum]
        calc (∑ r : Fin inp.dim, ∑ c : Fin inp.dim, ∑ i : Fin inp.affIntervals.length, _)
            = ∑ r : Fin inp.dim, ∑ i : Fin inp.affIntervals.length, ∑ c : Fin inp.dim, _ :=
              Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ i : Fin inp.affIntervals.length, ∑ r : Fin inp.dim, ∑ c : Fin inp.dim, _ :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun c _ => by ring
      rw [hre]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    change 0 < ∑ r : Fin inp.dim, x r * ∑ c : Fin inp.dim,
        ((A_base r c : ℝ) + ∑ i : Fin inp.affIntervals.length,
          ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val : ℝ) *
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) c.val : ℝ)) * x c
    rw [hquad]
    have hnn : 0 ≤ ∑ i : Fin inp.affIntervals.length,
        ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (∑ r : Fin inp.dim,
            (selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) r.val : ℝ) * x r) ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (by have := ECIdentity.HalfGrid.offset_ge (jwL0 inp) j_out; linarith only [this])
          (sq_nonneg _)
    linarith only [hbase_pos, hnn]

/-- Exact phase expansion for `jwBuildSpec`: equals `Q_base(z) + ∑ i, mixed D X_i Y_i M b_i j_i k_i`. -/
theorem jwBuildSpec_phase_eq (inp : NodeInput)
    (A_base β_base γ_base)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (mDigits : List ℕ) (hm : ∀ i : Fin inp.affIntervals.length, mDigits.getD i.val 0 < 1 + 2 * jwLevels inp i)
    (j_out i_in eMask : ℕ)
    (z : Fin inp.dim → ℤ) (x : Fin (2 * inp.affIntervals.length) → ℤ)
    (hk_nn : ∀ i : Fin inp.affIntervals.length, 0 ≤ x ⟨2 * i.val + 1, by omega⟩) :
    let spec := jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask
    let d' := inp.affIntervals.length
    let coord := fun (z' : Fin inp.dim → ℤ) (i : Fin d') =>
      ECIdentity.HalfGrid.coordinate ((inp.affIntervals[i.val]).evalZ inp.dim z')
        (inp.affIntervals[i.val]).lo (inp.affIntervals[i.val]).len
    let m : ECIdentity.HalfGrid.Choices (jwLevels inp) :=
      fun i => decodeChoice (jwLevels inp i) (mDigits.getD i.val 0) (hm i)
    quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX z x) =
      quadPhase C_base b_base c_base z +
      ∑ i : Fin d',
        ECIdentity.HalfGrid.mixed ((8 * jwR inp : ℕ) : ℝ)
          (ECIdentity.HalfGrid.selectedX coord m z i)
          (ECIdentity.HalfGrid.selectedY coord m z i)
          (jwA inp + i_in) (maskBit eMask i.val)
          (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩).toNat := by
  intro spec d' coord m
  let s := inp.dim
  let D : ℝ := ((8 * jwR inp : ℕ) : ℝ)
  let M : ℝ := ((jwA inp + i_in : ℕ) : ℝ)
  let v : Fin (s + 2 * d') → ℤ := concatZX z x
  let C_zx : Matrix (Fin (s + 2 * d')) (Fin (s + 2 * d')) ℚ := spec.C_zx
  let b_zx : Fin (s + 2 * d') → ℚ := spec.b_zx
  let c_zx : ℚ := spec.c_zx
  have hC_app : ∀ r c : Fin (s + 2 * d'), C_zx r c =
      if hr : r.val < s then
        if hc : c.val < s then C_base ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else
          let q := c.val - s
          if q % 2 = 0 then
            endCoeffQ (inp.affIntervals.getD (q / 2) defaultAffInterval) (mDigits.getD (q / 2) 0)
              (maskBit eMask (q / 2)) r.val / (2 * ((8 * jwR inp : ℕ) : ℚ))
          else 0
      else
        if c.val < s then
          let q := r.val - s
          if q % 2 = 0 then
            endCoeffQ (inp.affIntervals.getD (q / 2) defaultAffInterval) (mDigits.getD (q / 2) 0)
              (maskBit eMask (q / 2)) c.val / (2 * ((8 * jwR inp : ℕ) : ℚ))
          else 0
        else
          let qr := r.val - s
          let qc := c.val - s
          if (qr % 2 = 0 ∧ qc = qr + 1) ∨ (qc % 2 = 0 ∧ qr = qc + 1) then
            1 / (2 * ((jwA inp + i_in : ℕ) : ℚ))
          else 0 := fun _ _ => rfl
  have hb_app : ∀ r : Fin (s + 2 * d'), b_zx r =
      if hr : r.val < s then
        b_base ⟨r.val, hr⟩ + ∑ i : Fin d',
          endCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0)
            (maskBit eMask i.val) r.val / (2 * ((8 * jwR inp : ℕ) : ℚ))
      else
        let q := r.val - s
        if q % 2 = 0 then
          endConstQ (inp.affIntervals.getD (q / 2) defaultAffInterval) (mDigits.getD (q / 2) 0)
            (maskBit eMask (q / 2)) / ((8 * jwR inp : ℕ) : ℚ)
        else 1 / (2 * ((jwA inp + i_in : ℕ) : ℚ)) := fun _ => rfl
  have hc_app : c_zx = c_base + ∑ i : Fin d',
      endConstQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0)
        (maskBit eMask i.val) / (2 * ((8 * jwR inp : ℕ) : ℚ)) := rfl
  change quadPhase C_zx b_zx c_zx v = _
  let ec (i : Fin d') (r : ℕ) : ℝ :=
    (endCoeffQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0)
      (maskBit eMask i.val) r : ℝ)
  let e0 (i : Fin d') : ℝ :=
    (endConstQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0)
      (maskBit eMask i.val) : ℝ)
  have hE : ∀ i : Fin d',
      e0 i + ∑ r : Fin s, ec i r.val * (z r : ℝ) =
        if maskBit eMask i.val then ECIdentity.HalfGrid.selectedY coord m z i
        else ECIdentity.HalfGrid.selectedX coord m z i := by
    intro i
    have hiv : inp.affIntervals.getD i.val defaultAffInterval = inp.affIntervals[i.val] :=
      List.getD_eq_getElem _ _ i.isLt
    have h1 := end_eval_eq inp.dim (inp.affIntervals[i.val]) (jwLevels inp i) (mDigits.getD i.val 0) (hm i)
      (maskBit eMask i.val) z
    simp only [e0, ec, hiv]
    exact h1
  -- Split `Fin (s + 2 * d')` sums into `[0, s)` and `[s, s + 2 * d')`
  have hsum_split : ∀ (f : Fin (s + 2 * d') → ℝ),
      (∑ p : Fin (s + 2 * d'), f p) =
      (∑ r : Fin s, f ⟨r.val, by omega⟩) +
      (∑ i : Fin d', (f ⟨s + 2 * i.val, by omega⟩ + f ⟨s + 2 * i.val + 1, by omega⟩)) := by
    intro f
    rw [Fin.sum_univ_add]
    congr 1
    let g : ℕ → ℝ := fun q => if h : q < 2 * d' then f (Fin.natAdd s ⟨q, h⟩) else 0
    have hg_eq : (∑ q : Fin (2 * d'), f (Fin.natAdd s q)) = ∑ q : Fin (2 * d'), g q.val :=
      Finset.sum_congr rfl fun q _ => by simp only [g, q.isLt, ↓reduceDIte, Fin.eta]
    rw [hg_eq, Fin.sum_univ_eq_sum_range g]
    have hpair : ∀ n (h : ℕ → ℝ),
        (∑ k ∈ Finset.range (2 * n), h k) = ∑ i ∈ Finset.range n, (h (2 * i) + h (2 * i + 1)) := by
      intro n h
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [hpair, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 2 * i.val < 2 * d' := by omega
    have h2 : 2 * i.val + 1 < 2 * d' := by omega
    simp only [g, h1, h2, ↓reduceDIte, Fin.natAdd]
    rfl
  have hv_z : ∀ r : Fin s, v ⟨r.val, by omega⟩ = z r := fun r => by
    simp [v, concatZX, r.isLt]
  have hv_j : ∀ i : Fin d', v ⟨s + 2 * i.val, by omega⟩ = x ⟨2 * i.val, by omega⟩ := fun i => by
    have hge : ¬ s + 2 * i.val < s := by omega
    simp only [v, concatZX, hge, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  have hv_k : ∀ i : Fin d', v ⟨s + 2 * i.val + 1, by omega⟩ = x ⟨2 * i.val + 1, by omega⟩ := fun i => by
    have hge : ¬ s + 2 * i.val + 1 < s := by omega
    simp only [v, concatZX, hge, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  -- Evaluate quadratic, linear, and constant parts of `quadPhase C_zx b_zx c_zx v`:
  unfold quadPhase quadPhaseQ
  push_cast
  -- Quadratic part
  have hQ : (∑ p : Fin (s + 2 * d'), ∑ q : Fin (s + 2 * d'),
      (v p : ℝ) * (C_zx p q : ℝ) * (v q : ℝ)) =
      (∑ r : Fin s, ∑ c : Fin s, (z r : ℝ) * (C_base r c : ℝ) * (z c : ℝ)) +
      (∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) *
        (∑ r : Fin s, ec i r.val * (z r : ℝ)) / D) +
      (∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) * (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / M) := by
    rw [hsum_split]
    simp_rw [hsum_split]
    -- Block 1: `p < s`
    have hB1 : (∑ r : Fin s, ((∑ c : Fin s, (v ⟨r.val, by omega⟩ : ℝ) *
        (C_zx ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ : ℝ) * (v ⟨c.val, by omega⟩ : ℝ)) +
        ∑ i : Fin d', ((v ⟨r.val, by omega⟩ : ℝ) *
          (C_zx ⟨r.val, by omega⟩ ⟨s + 2 * i.val, by omega⟩ : ℝ) * (v ⟨s + 2 * i.val, by omega⟩ : ℝ) +
          (v ⟨r.val, by omega⟩ : ℝ) *
          (C_zx ⟨r.val, by omega⟩ ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) * (v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ)))) =
        (∑ r : Fin s, ∑ c : Fin s, (z r : ℝ) * (C_base r c : ℝ) * (z c : ℝ)) +
        ∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) *
          (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D) := by
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hv_z, hv_z, hC_app]
        simp only [r.isLt, c.isLt, ↓reduceDIte, Fin.eta]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hv_z, hv_j, hv_k, hC_app, hC_app]
        have hlt_r : r.val < s := r.isLt
        have hge1 : ¬ s + 2 * i.val < s := by omega
        have hge2 : ¬ s + 2 * i.val + 1 < s := by omega
        have hm1 : (s + 2 * i.val - s) % 2 = 0 := by omega
        have hd1 : (s + 2 * i.val - s) / 2 = i.val := by omega
        have hm2 : (s + 2 * i.val + 1 - s) % 2 ≠ 0 := by omega
        simp only [hlt_r, hge1, hge2, ↓reduceDIte, hm1, hm2, ↓reduceIte, hd1,
          Rat.cast_zero, mul_zero, zero_mul, add_zero, Rat.cast_div, Rat.cast_mul,
          Rat.cast_ofNat, Rat.cast_natCast, ec, D]
        ring
    -- Block 2: `p = s + 2i` and `p = s + 2i + 1`
    have hB2 : (∑ i : Fin d',
        (((∑ c : Fin s, (v ⟨s + 2 * i.val, by omega⟩ : ℝ) *
            (C_zx ⟨s + 2 * i.val, by omega⟩ ⟨c.val, by omega⟩ : ℝ) * (v ⟨c.val, by omega⟩ : ℝ)) +
          ∑ j : Fin d', ((v ⟨s + 2 * i.val, by omega⟩ : ℝ) *
            (C_zx ⟨s + 2 * i.val, by omega⟩ ⟨s + 2 * j.val, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val, by omega⟩ : ℝ) +
            (v ⟨s + 2 * i.val, by omega⟩ : ℝ) *
            (C_zx ⟨s + 2 * i.val, by omega⟩ ⟨s + 2 * j.val + 1, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val + 1, by omega⟩ : ℝ))) +
        ((∑ c : Fin s, (v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) *
            (C_zx ⟨s + 2 * i.val + 1, by omega⟩ ⟨c.val, by omega⟩ : ℝ) * (v ⟨c.val, by omega⟩ : ℝ)) +
          ∑ j : Fin d', ((v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) *
            (C_zx ⟨s + 2 * i.val + 1, by omega⟩ ⟨s + 2 * j.val, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val, by omega⟩ : ℝ) +
            (v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) *
            (C_zx ⟨s + 2 * i.val + 1, by omega⟩ ⟨s + 2 * j.val + 1, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val + 1, by omega⟩ : ℝ))))) =
        (∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) * (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D)) +
        (∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) * (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / M) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hge1 : ¬ s + 2 * i.val < s := by omega
      have hge2 : ¬ s + 2 * i.val + 1 < s := by omega
      have hm1 : (s + 2 * i.val - s) % 2 = 0 := by omega
      have hd1 : (s + 2 * i.val - s) / 2 = i.val := by omega
      have hm2 : (s + 2 * i.val + 1 - s) % 2 ≠ 0 := by omega
      have h2a : (∑ c : Fin s, (v ⟨s + 2 * i.val, by omega⟩ : ℝ) *
          (C_zx ⟨s + 2 * i.val, by omega⟩ ⟨c.val, by omega⟩ : ℝ) * (v ⟨c.val, by omega⟩ : ℝ)) =
          (x ⟨2 * i.val, by omega⟩ : ℝ) * (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D) := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hv_j, hv_z, hC_app]
        simp only [hge1, c.isLt, ↓reduceDIte, hm1, hd1, ↓reduceIte,
          Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, ec, D]
        ring
      have h2b : (∑ c : Fin s, (v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) *
          (C_zx ⟨s + 2 * i.val + 1, by omega⟩ ⟨c.val, by omega⟩ : ℝ) * (v ⟨c.val, by omega⟩ : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hC_app]
        simp only [hge2, c.isLt, ↓reduceDIte, hm2, ↓reduceIte,
          Rat.cast_zero, mul_zero, zero_mul]
      have h2c : (∑ j : Fin d', ((v ⟨s + 2 * i.val, by omega⟩ : ℝ) *
          (C_zx ⟨s + 2 * i.val, by omega⟩ ⟨s + 2 * j.val, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val, by omega⟩ : ℝ) +
          (v ⟨s + 2 * i.val, by omega⟩ : ℝ) *
          (C_zx ⟨s + 2 * i.val, by omega⟩ ⟨s + 2 * j.val + 1, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val + 1, by omega⟩ : ℝ))) =
          (x ⟨2 * i.val, by omega⟩ : ℝ) * (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / (2 * M) := by
        rw [Finset.sum_eq_single i]
        · rw [hv_j, hv_k, hC_app, hC_app]
          have hfalse : ¬ ((s + 2 * i.val - s) % 2 = 0 ∧ s + 2 * i.val - s = s + 2 * i.val - s + 1 ∨
              (s + 2 * i.val - s) % 2 = 0 ∧ s + 2 * i.val - s = s + 2 * i.val - s + 1) := by omega
          have htrue : (s + 2 * i.val - s) % 2 = 0 ∧ s + 2 * i.val + 1 - s = s + 2 * i.val - s + 1 ∨
              (s + 2 * i.val + 1 - s) % 2 = 0 ∧ s + 2 * i.val - s = s + 2 * i.val + 1 - s + 1 :=
            Or.inl ⟨by omega, by omega⟩
          simp only [hge1, hge2, ↓reduceDIte, hfalse, htrue, ↓reduceIte,
            Rat.cast_zero, mul_zero, zero_mul, zero_add, Rat.cast_div, Rat.cast_one,
            Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, M]
          ring
        · intro j _ hne
          have hgej1 : ¬ s + 2 * j.val < s := by omega
          have hgej2 : ¬ s + 2 * j.val + 1 < s := by omega
          have hji : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          have hf1 : ¬ ((s + 2 * i.val - s) % 2 = 0 ∧ s + 2 * j.val - s = s + 2 * i.val - s + 1 ∨
              (s + 2 * j.val - s) % 2 = 0 ∧ s + 2 * i.val - s = s + 2 * j.val - s + 1) := by omega
          have hf2 : ¬ ((s + 2 * i.val - s) % 2 = 0 ∧ s + 2 * j.val + 1 - s = s + 2 * i.val - s + 1 ∨
              (s + 2 * j.val + 1 - s) % 2 = 0 ∧ s + 2 * i.val - s = s + 2 * j.val + 1 - s + 1) := by omega
          rw [hC_app, hC_app]
          simp only [hge1, hgej1, hgej2, ↓reduceDIte, hf1, hf2, ↓reduceIte,
            Rat.cast_zero, mul_zero, zero_mul, add_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2d : (∑ j : Fin d', ((v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) *
          (C_zx ⟨s + 2 * i.val + 1, by omega⟩ ⟨s + 2 * j.val, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val, by omega⟩ : ℝ) +
          (v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) *
          (C_zx ⟨s + 2 * i.val + 1, by omega⟩ ⟨s + 2 * j.val + 1, by omega⟩ : ℝ) * (v ⟨s + 2 * j.val + 1, by omega⟩ : ℝ))) =
          (x ⟨2 * i.val, by omega⟩ : ℝ) * (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / (2 * M) := by
        rw [Finset.sum_eq_single i]
        · rw [hv_j, hv_k, hC_app, hC_app]
          have htrue : (s + 2 * i.val + 1 - s) % 2 = 0 ∧ s + 2 * i.val - s = s + 2 * i.val + 1 - s + 1 ∨
              (s + 2 * i.val - s) % 2 = 0 ∧ s + 2 * i.val + 1 - s = s + 2 * i.val - s + 1 :=
            Or.inr ⟨by omega, by omega⟩
          have hfalse : ¬ ((s + 2 * i.val + 1 - s) % 2 = 0 ∧ s + 2 * i.val + 1 - s = s + 2 * i.val + 1 - s + 1 ∨
              (s + 2 * i.val + 1 - s) % 2 = 0 ∧ s + 2 * i.val + 1 - s = s + 2 * i.val + 1 - s + 1) := by omega
          simp only [hge1, hge2, ↓reduceDIte, htrue, hfalse, ↓reduceIte,
            Rat.cast_zero, mul_zero, zero_mul, add_zero, Rat.cast_div, Rat.cast_one,
            Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, M]
          ring
        · intro j _ hne
          have hgej1 : ¬ s + 2 * j.val < s := by omega
          have hgej2 : ¬ s + 2 * j.val + 1 < s := by omega
          have hji : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
          have hf1 : ¬ ((s + 2 * i.val + 1 - s) % 2 = 0 ∧ s + 2 * j.val - s = s + 2 * i.val + 1 - s + 1 ∨
              (s + 2 * j.val - s) % 2 = 0 ∧ s + 2 * i.val + 1 - s = s + 2 * j.val - s + 1) := by omega
          have hf2 : ¬ ((s + 2 * i.val + 1 - s) % 2 = 0 ∧ s + 2 * j.val + 1 - s = s + 2 * i.val + 1 - s + 1 ∨
              (s + 2 * j.val + 1 - s) % 2 = 0 ∧ s + 2 * i.val + 1 - s = s + 2 * j.val + 1 - s + 1) := by omega
          rw [hC_app, hC_app]
          simp only [hge2, hgej1, hgej2, ↓reduceDIte, hf1, hf2, ↓reduceIte,
            Rat.cast_zero, mul_zero, zero_mul, add_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2a, h2b, h2c, h2d]
      ring
    rw [hB1, hB2]
    have hcomb : (∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) * (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D)) +
        (∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) * (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D)) =
        ∑ i : Fin d', (x ⟨2 * i.val, by omega⟩ : ℝ) * (∑ r : Fin s, ec i r.val * (z r : ℝ)) / D := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Linear part
  have hL : (∑ p : Fin (s + 2 * d'), (b_zx p : ℝ) * (v p : ℝ)) =
      (∑ r : Fin s, (b_base r : ℝ) * (z r : ℝ)) +
      (∑ i : Fin d', (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D)) +
      (∑ i : Fin d', (e0 i / D * (x ⟨2 * i.val, by omega⟩ : ℝ) +
        (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / (2 * M))) := by
    rw [hsum_split]
    have hL1 : (∑ r : Fin s, (b_zx ⟨r.val, by omega⟩ : ℝ) * (v ⟨r.val, by omega⟩ : ℝ)) =
        (∑ r : Fin s, (b_base r : ℝ) * (z r : ℝ)) +
        ∑ i : Fin d', (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D) := by
      have hterm : ∀ r : Fin s, (b_zx ⟨r.val, by omega⟩ : ℝ) * (v ⟨r.val, by omega⟩ : ℝ) =
          (b_base r : ℝ) * (z r : ℝ) + ∑ i : Fin d', ec i r.val * (z r : ℝ) / (2 * D) := by
        intro r
        rw [hv_z, hb_app]
        simp only [r.isLt, ↓reduceDIte, Fin.eta, Rat.cast_add, Rat.cast_sum,
          Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, ec, D]
        rw [add_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm
    have hL2 : (∑ i : Fin d', ((b_zx ⟨s + 2 * i.val, by omega⟩ : ℝ) * (v ⟨s + 2 * i.val, by omega⟩ : ℝ) +
        (b_zx ⟨s + 2 * i.val + 1, by omega⟩ : ℝ) * (v ⟨s + 2 * i.val + 1, by omega⟩ : ℝ))) =
        ∑ i : Fin d', (e0 i / D * (x ⟨2 * i.val, by omega⟩ : ℝ) +
          (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / (2 * M)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv_j, hv_k, hb_app, hb_app]
      have hge1 : ¬ s + 2 * i.val < s := by omega
      have hge2 : ¬ s + 2 * i.val + 1 < s := by omega
      have hm1 : (s + 2 * i.val - s) % 2 = 0 := by omega
      have hd1 : (s + 2 * i.val - s) / 2 = i.val := by omega
      have hm2 : (s + 2 * i.val + 1 - s) % 2 ≠ 0 := by omega
      simp only [hge1, hge2, ↓reduceDIte, hm1, hd1, hm2, ↓reduceIte,
        Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, e0, D, M]
      ring
    rw [hL1, hL2]
  -- Constant part
  have hC : (c_zx : ℝ) = (c_base : ℝ) + ∑ i : Fin d', e0 i / (2 * D) := by
    rw [hc_app]
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, e0, D]
  rw [hQ, hL, hC]
  have hmixed : ∀ i : Fin d',
      ECIdentity.HalfGrid.mixed D
        (ECIdentity.HalfGrid.selectedX coord m z i)
        (ECIdentity.HalfGrid.selectedY coord m z i)
        (jwA inp + i_in) (maskBit eMask i.val)
        (x ⟨2 * i.val, by omega⟩) (x ⟨2 * i.val + 1, by omega⟩).toNat =
      (x ⟨2 * i.val, by omega⟩ : ℝ) * (∑ r : Fin s, ec i r.val * (z r : ℝ)) / D +
      (x ⟨2 * i.val, by omega⟩ : ℝ) * (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / M +
      (∑ r : Fin s, ec i r.val * (z r : ℝ)) / (2 * D) +
      (e0 i / D * (x ⟨2 * i.val, by omega⟩ : ℝ) + (x ⟨2 * i.val + 1, by omega⟩ : ℝ) / (2 * M)) +
      e0 i / (2 * D) := by
    intro i
    unfold ECIdentity.HalfGrid.mixed
    rw [← hE i]
    have hkn : (((x ⟨2 * i.val + 1, by omega⟩).toNat : ℕ) : ℝ) = (x ⟨2 * i.val + 1, by omega⟩ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hk_nn i)
    rw [hkn]
    have hM_ne : (jwA inp : ℝ) + (i_in : ℝ) ≠ 0 := by
      have hr : 1 ≤ jwR inp := by unfold jwR; omega
      have hjg : 1 ≤ jwJGrid inp := by unfold jwJGrid; nlinarith only [hr]
      have ha : 1 ≤ jwA inp := by unfold jwA; omega
      have h1 : (1 : ℝ) ≤ (jwA inp : ℝ) + (i_in : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ jwA inp + i_in)
      linarith
    dsimp only [M]
    push_cast
    field_simp [hM_ne]
    ring
  have hD_cast : (8 : ℝ) * (jwR inp : ℝ) = D := by dsimp only [D]; push_cast; rfl
  simp_rw [hD_cast, hmixed, Finset.sum_add_distrib]
  ring

/-- **Exact Bridge (`jwBuildSpec_exactSum`):**
`shortBoxExactSum (jwBuildSpec ...)` equals `ECIdentity.HalfGrid.endpointSeries` identically! -/
theorem jwBuildSpec_exactSum (inp : NodeInput)
    (A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (β_base : Fin inp.dim → ℚ) (γ_base : ℚ)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (mDigits : List ℕ) (hm : ∀ i : Fin inp.affIntervals.length, mDigits.getD i.val 0 < 1 + 2 * jwLevels inp i)
    (j_out i_in eMask : ℕ) :
    let spec := jwBuildSpec inp A_base β_base γ_base C_base b_base c_base mDigits j_out i_in eMask
    let d' := inp.affIntervals.length
    let coord := fun (z' : Fin inp.dim → ℤ) (i : Fin d') =>
      ECIdentity.HalfGrid.coordinate ((inp.affIntervals[i.val]).evalZ inp.dim z')
        (inp.affIntervals[i.val]).lo (inp.affIntervals[i.val]).len
    let m : ECIdentity.HalfGrid.Choices (jwLevels inp) :=
      fun i => decodeChoice (jwLevels inp i) (mDigits.getD i.val 0) (hm i)
    let w : (Fin inp.dim → ℤ) → ℂ := fun z =>
      ECIdentity.HalfGrid.packet (affineQuadR A_base β_base γ_base (fun r => (z r : ℝ)))
        (quadPhase C_base b_base c_base z)
    shortBoxExactSum spec =
      ECIdentity.HalfGrid.endpointSeries w
        (ECIdentity.HalfGrid.selectedX coord m) (ECIdentity.HalfGrid.selectedY coord m)
        (ECIdentity.HalfGrid.offset (jwL0 inp) j_out) ((8 * jwR inp : ℕ) : ℝ)
        (jwJGrid inp) (jwA inp + i_in) (fun i => maskBit eMask i.val) := by
  intro spec d' coord m w
  have hmx : spec.m_x = 2 * d' := rfl
  unfold shortBoxExactSum ECIdentity.HalfGrid.endpointSeries
  rw [← Fintype.sum_prod_type']
  -- Bijection between `x ∈ piFinset (Ico lo hi)` and `(j : Fin d' → ↥(modes Jg), k : Fin d' → Fin M)`
  let toPair (x : Fin (2 * d') → ℤ)
      (hx : x ∈ Fintype.piFinset (fun q : Fin (2 * d') => Finset.Ico (spec.lo q) (spec.hi q))) :
      (Fin d' → ↥(ECIdentity.HalfGrid.modes (jwJGrid inp))) × (Fin d' → Fin (jwA inp + i_in)) :=
    (fun i =>
      ⟨x ⟨2 * i.val, by omega⟩, by
        have hmem := Fintype.mem_piFinset.mp hx ⟨2 * i.val, by omega⟩
        have hm0 : (2 * i.val) % 2 = 0 := by omega
        simpa [spec, jwBuildSpec, hm0, ECIdentity.HalfGrid.modes] using hmem⟩,
     fun i =>
      ⟨(x ⟨2 * i.val + 1, by omega⟩).toNat, by
        have hmem := Fintype.mem_piFinset.mp hx ⟨2 * i.val + 1, by omega⟩
        have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
        simp only [spec, jwBuildSpec, hm1, ↓reduceIte, Finset.mem_Ico] at hmem
        omega⟩)
  refine Finset.sum_bij toPair (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · -- Injectivity
    intro x₁ hx₁ x₂ hx₂ hEq
    funext q
    by_cases hpar : q.val % 2 = 0
    · let i : Fin d' := ⟨q.val / 2, by omega⟩
      have hq : q = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hq]
      exact congrArg (fun p => (p.1 i).val) hEq
    · let i : Fin d' := ⟨q.val / 2, by omega⟩
      have hq : q = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hq]
      have h1 := Fintype.mem_piFinset.mp hx₁ ⟨2 * i.val + 1, by omega⟩
      have h2 := Fintype.mem_piFinset.mp hx₂ ⟨2 * i.val + 1, by omega⟩
      have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [spec, jwBuildSpec, hm1, ↓reduceIte, Finset.mem_Ico] at h1 h2
      have h1_nn : 0 ≤ x₁ ⟨2 * i.val + 1, by omega⟩ := h1.1
      have h2_nn : 0 ≤ x₂ ⟨2 * i.val + 1, by omega⟩ := h2.1
      have hnat : (x₁ ⟨2 * i.val + 1, by omega⟩).toNat = (x₂ ⟨2 * i.val + 1, by omega⟩).toNat :=
        congrArg (fun p => (p.2 i).val) hEq
      omega
  · -- Surjectivity
    rintro ⟨j, k⟩ _
    let x : Fin (2 * d') → ℤ := fun q =>
      if q.val % 2 = 0 then (j ⟨q.val / 2, by omega⟩).val
      else ((k ⟨q.val / 2, by omega⟩).val : ℤ)
    have hx : x ∈ Fintype.piFinset (fun q : Fin (2 * d') => Finset.Ico (spec.lo q) (spec.hi q)) := by
      rw [Fintype.mem_piFinset]
      intro q
      by_cases hpar : q.val % 2 = 0
      · simp only [x, spec, jwBuildSpec, hpar, ↓reduceIte]
        exact (j ⟨q.val / 2, by omega⟩).property
      · simp only [x, spec, jwBuildSpec, hpar, ↓reduceIte, Finset.mem_Ico]
        exact ⟨Nat.cast_nonneg _, by exact_mod_cast (k ⟨q.val / 2, by omega⟩).isLt⟩
    refine ⟨x, hx, Prod.ext ?_ ?_⟩
    · funext i
      apply Subtype.ext
      dsimp only [toPair, x]
      have hm0 : (2 * i.val) % 2 = 0 := by omega
      have hd0 : (2 * i.val) / 2 = i.val := by omega
      simp [hm0, hd0]
    · funext i
      apply Fin.ext
      dsimp only [toPair, x]
      have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
      simp [hd1]
  · -- Termwise equality
    intro x hx
    refine tsum_congr fun z => ?_
    have hk_nn : ∀ i : Fin d', 0 ≤ x ⟨2 * i.val + 1, by omega⟩ := fun i => by
      have hmem := Fintype.mem_piFinset.mp hx ⟨2 * i.val + 1, by omega⟩
      have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [spec, jwBuildSpec, hm1, ↓reduceIte, Finset.mem_Ico] at hmem
      exact hmem.1
    erw [ECIdentity.HalfGrid.endpoint_formula]
    unfold ECIdentity.HalfGrid.packet ee
    erw [jwBuildSpec_G0_eq, jwBuildSpec_g1R_eq]
    erw [jwBuildSpec_phase_eq inp A_base β_base γ_base C_base b_base c_base mDigits hm j_out i_in eMask
      z x hk_nn]
    with_reducible congr 1
    with_reducible congr 1
    with_reducible congr 1
    refine congrArg (fun t => -Real.pi * t) ?_
    have hpen : (∑ i : Fin d',
        ECIdentity.HalfGrid.penalty (ECIdentity.HalfGrid.offset (jwL0 inp) j_out)
          ((8 * jwR inp : ℕ) : ℝ) (ECIdentity.HalfGrid.selectedX coord m z i)
          ((toPair x hx).1 i)) =
        (∑ i : Fin d', ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
          (((selXConstQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) : ℚ) : ℝ) +
            ∑ r : Fin inp.dim, ((selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval)
              (mDigits.getD i.val 0) r.val : ℚ) : ℝ) * (z r : ℝ)) ^ 2) +
        (∑ i : Fin d', (2 * (x ⟨2 * i.val, by omega⟩ : ℝ) + 1) ^ 2 /
          (4 * ((8 * jwR inp : ℕ) : ℝ) ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold ECIdentity.HalfGrid.penalty
      have hiv : inp.affIntervals.getD i.val defaultAffInterval = inp.affIntervals[i.val] :=
        List.getD_eq_getElem _ _ i.isLt
      have hsel := selX_eval_eq inp.dim (inp.affIntervals[i.val]) (jwLevels inp i)
        (mDigits.getD i.val 0) (hm i) z
      rw [hiv]
      dsimp only [toPair, ECIdentity.HalfGrid.selectedX, m, coord]
      rw [hsel]
      push_cast
      let y : ℝ := (x ⟨2 * i.val, by omega⟩ : ℝ)
      change ECIdentity.HalfGrid.offset (jwL0 inp) j_out * _ ^ 2 +
          (2 * y + 1) ^ 2 / (4 * (8 * (jwR inp : ℝ)) ^ 2) =
        ECIdentity.HalfGrid.offset (jwL0 inp) j_out * _ ^ 2 +
          (2 * y + 1) ^ 2 / (4 * (8 * (jwR inp : ℝ)) ^ 2)
      rfl
    rw [hpen]
    let S1 := ∑ i : Fin d', ECIdentity.HalfGrid.offset (jwL0 inp) j_out *
        (((selXConstQ (inp.affIntervals.getD i.val defaultAffInterval) (mDigits.getD i.val 0) : ℚ) : ℝ) +
          ∑ r : Fin inp.dim, ((selXCoeffQ (inp.affIntervals.getD i.val defaultAffInterval)
            (mDigits.getD i.val 0) r.val : ℚ) : ℝ) * (z r : ℝ)) ^ 2
    let S2 := ∑ i : Fin d', (2 * (x ⟨2 * i.val, by omega⟩ : ℝ) + 1) ^ 2 /
        (4 * ((8 * jwR inp : ℕ) : ℝ) ^ 2)
    change affineQuadR A_base β_base γ_base (fun i => (z i : ℝ)) + S1 + S2 =
      affineQuadR A_base β_base γ_base (fun r => (z r : ℝ)) + (S1 + S2)
    ring

/-! ### `BinaryPT.P` for `jwParams` and `jwBuildSpec` -/

theorem P.jwParams {I : Type} {X : I → Tree} {inp : I → NodeInput}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid) :
    P X (fun i => jwT (inp i)) ∧
    P X (fun i => jwA0 (inp i)) ∧
    P X (fun i => jwScaleRadices (inp i)) ∧
    P X (fun i => jwLogNG (inp i)) ∧
    P X (fun i => jwLambda (inp i)) ∧
    P X (fun i => jwL0 (inp i)) ∧
    P X (fun i => jwR (inp i)) ∧
    P X (fun i => jwJGrid (inp i)) ∧
    P X (fun i => jwL1 (inp i)) ∧
    P X (fun i => jwA (inp i)) ∧
    P X (fun i => jwMsb (inp i)) ∧
    P X (fun i => (inp i).jwBoxBound) ∧
    Small X (fun i => (inp i).jwBoxBound) ∧
    Small X (fun i => jwMsb (inp i)) ∧
    Small X (fun i => jwL0 (inp i)) ∧
    Small X (fun i => jwL1 (inp i)) ∧
    Small X (fun i => jwLogNG (inp i)) := by
  have hpad : P X (fun i => (inp i).pad) := P.ni_pad hinp
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    hpad.length_small.congr fun i => (hvalid i).pad_len_eq
  have hdim : P X (fun i => (inp i).dim) := P.ni_dim hinp
  have hM0 : P X (fun i => (inp i).M₀) := P.ni_M₀ hinp
  have hm : P X (fun i => (inp i).m) := P.ni_m hinp
  have hqt : P X (fun i => (inp i).quadTables) := P.ni_quadTables hinp
  have haff : P X (fun i => (inp i).affIntervals) := P.ni_affIntervals hinp
  have hbc : P X (fun i => (inp i).boundC) := P.ni_boundC hinp
  have hte : P X (fun i => (inp i).totalExpBound) := P.ni_totalExpBound hinp
  have hmb : P X (fun i => (inp i).massBoundB) := P.ni_massBoundB hinp
  have hdegB : P X (fun i => (inp i).degBound) :=
    (hm.nsub (P.const X 1)).nmul hte
  have hcb : P X (fun i => (inp i).coeffBoundBits) := by
    unfold NodeInput.coeffBoundBits
    have ht1 := hdim.nmul (((P.const X 2).nmul hbc).nadd (P.const X 1)).size
    have ht2 := hqt.length.nmul (P.nmax hM0 (P.const X 1)).size
    have ht3 := hte.nmul (P.nmax (hm.nmul hM0) (P.const X 1)).size
    exact (((P.const X 2).nadd ht1).nadd ht2).nadd ht3
  have hpsl : P X (fun i => (inp i).primeSearchLimit) := by
    unfold NodeInput.primeSearchLimit
    have hH := P.nmax hdegB (P.const X 2)
    have hL := (hH.nadd (P.const X 1)).nadd (hcb.nadd (P.const X 1))
    exact ((P.const X 16).nmul hL).nmul ((P.const X 1).nadd hL.size)
  have hmassBits : P X (fun i => (inp i).massBits) := hmb.size
  have houterP0 : P X (fun i => (inp i).outerP0) :=
    (P.const X 8).nadd ((P.const X 2).nmul (hpsl.nadd (P.const X 1)).size)
  have houterPf : P X (fun i => (inp i).outerPf) :=
    ((houterP0.nadd hmassBits).nadd (hqt.length.nmul (hpsl.nadd (P.const X 1)).size)).nadd (P.const X 12)
  have houterLogNf : P X (fun i => (inp i).outerLogNf) := by
    unfold NodeInput.outerLogNf
    refine P.list_nsum (hqt.map fun {_ _ _} hσ _ _ ht => ?_)
    exact (((P.const _ 8).nmul (hqt.length.pull hσ)).nmul ((P.qt_cutoff ht).nadd (P.const _ 1))).size
  have houterLogWf : P X (fun i => (inp i).outerLogWf) := by
    unfold NodeInput.outerLogWf
    refine P.list_nsum (hqt.map fun {_ _ _} hσ _ _ ht => ?_)
    exact (((P.qt_cutoff ht).nadd (P.const _ 1)).size.nadd
      ((P.const _ 5).nmul (houterPf.pull hσ))).nadd ((hpsl.pull hσ).nadd (P.const _ 1)).size
  have hwinM : P X (fun i => (inp i).windowPrecM) :=
    (((houterP0.nadd houterLogNf).nadd hmassBits).nadd houterLogWf).nadd (P.const X 18)
  have hjwT : P X (fun i => jwT (inp i)) :=
    ((hwinM.nadd hmassBits).nadd haff.length).nadd (P.const X 32)
  have hjwA0 : P X (fun i => jwA0 (inp i)) := by
    unfold jwA0
    have hexp := ((((P.const X 4).nmul hjwT).nsub (P.const X 1)).size.nadd (P.const X 1)).ndiv (P.const X 2)
    have hsexp : Small X (fun i => (((4 * jwT (inp i) - 1).size + 1) / 2)) :=
      (((((P.const X 4).nmul hjwT).nsub (P.const X 1)).bitSize).succ).mono fun _ => Nat.div_le_self _ _
    exact (P.const X 2).npow hexp hsexp
  have hjwRad : P X (fun i => jwScaleRadices (inp i)) := by
    unfold jwScaleRadices jwLevelAt
    refine haff.map fun {_ _ _} hσ _ _ hiv => ?_
    exact (P.const _ 1).nadd ((P.const _ 2).nmul (((P.const _ 2).nmul (hjwA0.pull hσ)).nmul (P.ai_len hiv)).size)
  have hjwLogNG : P X (fun i => jwLogNG (inp i)) := by
    unfold jwLogNG jwLevelAt
    refine P.list_nsum (haff.map fun {_ _ _} hσ _ _ hiv => ?_)
    exact ((P.const _ 1).nadd ((P.const _ 2).nmul
      (((P.const _ 2).nmul (hjwA0.pull hσ)).nmul (P.ai_len hiv)).size)).size
  have hjwLam : P X (fun i => jwLambda (inp i)) :=
    (((hwinM.nadd hmassBits).nadd ((P.const X 5).nmul haff.length)).nadd hjwLogNG).nadd (P.const X 32)
  have hjwL0 : P X (fun i => jwL0 (inp i)) := (P.const X 1024).nmul hjwLam
  have hjwR : P X (fun i => jwR (inp i)) :=
    ((((P.const X 16).nmul hjwL0).nadd hmassBits).nadd ((P.const X 20).nmul haff.length)).nadd (P.const X 32)
  have hjwJg : P X (fun i => jwJGrid (inp i)) := ((P.const X 8).nmul hjwR).nmul hjwR
  have hjwL1 : P X (fun i => jwL1 (inp i)) :=
    (P.const X 8).nmul ((((P.const X 16).nmul hjwL0).nadd hmassBits).nadd
      (haff.length.nmul ((P.const X 8).nmul hjwJg).size) |>.nadd (P.const X 32))
  have hjwA : P X (fun i => jwA (inp i)) := ((P.const X 64).nmul hjwJg).nadd ((P.const X 4).nmul hjwL1)
  have hjwMsb : P X (fun i => jwMsb (inp i)) :=
    (((P.const X 16).nmul hjwL0).nadd (P.const X 12)).nadd
      (hjwL1.nmul ((P.const X 2).nmul (hjwA.nadd hjwL1)).size)
  have hjwB : P X (fun i => (inp i).jwBoxBound) :=
    (P.nmax hjwJg (hjwA.nadd hjwL1)).congr fun i => (jwBoxBound_eq (inp i)).symm
  have hsB : Small X (fun i => (inp i).jwBoxBound) :=
    hpadLen_S.mono fun i => (hvalid i).pad_dom_jw
  have hsL0 : Small X (fun i => jwL0 (inp i)) :=
    hsB.mono fun i => by
      have h1 : jwJGrid (inp i) ≤ (inp i).jwBoxBound := by rw [jwBoxBound_eq]; exact le_max_left _ _
      have h2 : jwL0 (inp i) ≤ jwR (inp i) := by unfold jwR; omega
      have hr : 1 ≤ jwR (inp i) := by unfold jwR; omega
      have h3 : jwR (inp i) ≤ jwJGrid (inp i) := by unfold jwJGrid; nlinarith only [hr]
      omega
  have hsL1 : Small X (fun i => jwL1 (inp i)) :=
    hsB.mono fun i => by
      have h1 : jwA (inp i) + jwL1 (inp i) ≤ (inp i).jwBoxBound := by rw [jwBoxBound_eq]; exact le_max_right _ _
      omega
  have hsLogNG : Small X (fun i => jwLogNG (inp i)) :=
    hsL0.mono fun i => by unfold jwL0 jwLambda; omega
  have hsMsb : Small X (fun i => jwMsb (inp i)) := by
    have hsz : Small X (fun i => (2 * (jwA (inp i) + jwL1 (inp i))).size) :=
      ((Small.const X 2).mul hsB).mono fun i => by
        have h1 : jwA (inp i) + jwL1 (inp i) ≤ (inp i).jwBoxBound := by rw [jwBoxBound_eq]; exact le_max_right _ _
        exact (ShortBoxPT.nat_size_le_self _).trans (by omega)
    exact (((Small.const X 16).mul hsL0).add (Small.const X 12)).add (hsL1.mul hsz)
  exact ⟨hjwT, hjwA0, hjwRad, hjwLogNG, hjwLam, hjwL0, hjwR, hjwJg, hjwL1, hjwA, hjwMsb,
    hjwB, hsB, hsMsb, hsL0, hsL1, hsLogNG⟩

private theorem shortBoxSchedule_mem_fst_le (W : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ shortBoxSchedule W) : p.1 ≤ W + 1 := by
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
  unfold shortBoxSchedule at hidx hget
  have hspec := (shortBoxScheduleAux_spec W (shortBoxMaxDepth W)).1 idx hidx
  rw [hget] at hspec
  have hW_le : p.2 ≤ W := by
    have hgen : ∀ k t' (ht' : t' < (shortBoxScheduleAux W k).2.length),
        ((shortBoxScheduleAux W k).2[t']'ht').2 ≤ W := by
      intro k
      induction k with
      | zero => intro t' ht'; simp [shortBoxScheduleAux] at ht'
      | succ k ih =>
        intro t' ht'
        simp only [shortBoxScheduleAux] at ht' ⊢
        split_ifs at ht' ⊢ with hgt
        · rw [List.length_append, List.length_singleton] at ht'
          by_cases hlast : t' < (shortBoxScheduleAux W k).2.length
          · rw [List.getElem_append_left hlast]; exact ih t' hlast
          · have heq : t' = (shortBoxScheduleAux W k).2.length := by omega
            subst heq
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_singleton]
            rw [shortBoxScheduleAux_fst]
            have hW_le_k : ∀ n, shortBoxW W n ≤ W := fun n => by
              induction n with
              | zero => exact le_rfl
              | succ m ihn =>
                unfold shortBoxW
                dsimp only
                split_ifs with h'
                · exact (shortBoxNextW_lt_of_gt h').le.trans ihn
                · exact ihn
            exact hW_le_k k
        · exact ih t' ht'
    simpa [hget] using hgen _ idx hidx
  have hA_le : p.1 ≤ p.2 + 1 := by
    rw [hspec.2.1]
    have := fifthRootCeil_le p.2
    omega
  omega

/-- Every `jwBuildSpec` family is a valid `ShortBoxFamilyP` in `BinaryPT.P`! -/
theorem jwBuildSpec_familyP {I : Type} {X : I → Tree}
    {inp : I → NodeInput}
    {A_base : ∀ i, Matrix (Fin (inp i).dim) (Fin (inp i).dim) ℚ}
    {β_base : ∀ i, Fin (inp i).dim → ℚ} {γ_base : I → ℚ}
    {C_base : ∀ i, Matrix (Fin (inp i).dim) (Fin (inp i).dim) ℚ}
    {b_base : ∀ i, Fin (inp i).dim → ℚ} {c_base : I → ℚ}
    {mDigits : I → List ℕ} {j_out i_in eMask : I → ℕ}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid)
    (haff : ∀ i, 0 < (inp i).affIntervals.length)
    (hA_P : P X A_base) (hβ_P : P X β_base) (hγ_P : P X γ_base)
    (hC_P : P X C_base) (hb_P : P X b_base) (hc_P : P X c_base)
    (hmD_P : P X mDigits) (hmD_lt : ∀ i (q : Fin (inp i).affIntervals.length),
      (mDigits i).getD q.val 0 < 1 + 2 * jwLevels (inp i) q)
    (hj_P : P X j_out) (hi_P : P X i_in) (hi_le : ∀ i, i_in i ≤ jwL1 (inp i))
    (he_P : P X eMask)
    (hA_pd : ∀ i, ((A_base i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (hG_nn : ∀ i (x : Fin (inp i).dim → ℝ), 0 ≤ affineQuadR (A_base i) (β_base i) (γ_base i) x)
    (hG_sum : ∀ i, Summable fun z : Fin (inp i).dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR (A_base i) (β_base i) (γ_base i) (fun r => (z r : ℝ))))
    (hG_mass : ∀ i, (∑' z : Fin (inp i).dim → ℤ,
      Real.exp (-Real.pi * affineQuadR (A_base i) (β_base i) (γ_base i) (fun r => (z r : ℝ)))) ≤
        (2 : ℝ) ^ (inp i).massBits) :
    ShortBoxFamilyP X (fun i =>
      jwBuildSpec (inp i) (A_base i) (β_base i) (γ_base i) (C_base i) (b_base i) (c_base i)
        (mDigits i) (j_out i) (i_in i) (eMask i)) := by
  obtain ⟨_, hjwA0, _, _, _, hjwL0, hjwR, hjwJg, hjwL1, hjwA, hjwMsb, hjwB, hsB, hsMsb, _, _, _⟩ :=
    P.jwParams hinp hvalid
  have hpad : P X (fun i => (inp i).pad) := P.ni_pad hinp
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    hpad.length_small.congr fun i => (hvalid i).pad_len_eq
  have hs_P : P X (fun i => (inp i).dim) := P.ni_dim hinp
  have hss : Small X (fun i => (inp i).dim) := hpadLen_S.mono fun i => (hvalid i).pad_dom_dim
  have haff_P : P X (fun i => (inp i).affIntervals) := P.ni_affIntervals hinp
  have hd'_P : P X (fun i => (inp i).affIntervals.length) := haff_P.length
  have hsd' : Small X (fun i => (inp i).affIntervals.length) := haff_P.length_small
  have hm_P : P X (fun i => 2 * (inp i).affIntervals.length) := (P.const X 2).nmul hd'_P
  have hsm : Small X (fun i => 2 * (inp i).affIntervals.length) := (Small.const X 2).mul hsd'
  have hs4 : Small X (fun i => 2 ^ (4 * (jwBuildSpec (inp i) (A_base i) (β_base i) (γ_base i)
      (C_base i) (b_base i) (c_base i) (mDigits i) (j_out i) (i_in i) (eMask i)).totalDim)) :=
    hpadLen_S.mono fun i => by
      rw [jwBuildSpec_totalDim (haff i)]
      exact (hvalid i).pad_dom_gauss
  have hDq : P X (fun i => (((8 * jwR (inp i) : ℕ) : ℚ))) := ((P.const X 8).nmul hjwR).qnat
  have hMq : P X (fun i => (((jwA (inp i) + i_in i : ℕ) : ℚ))) := (hjwA.nadd hi_P).qnat
  have hε : P X (fun i => offsetQ (jwL0 (inp i)) (j_out i)) :=
    (P.const X (2 : ℚ)).qadd (hj_P.qnat.qdiv ((P.const X (64 : ℚ)).qmul hjwL0.qnat))
  -- Helper: `P` for `choiceScaleQ ((mDigits i).getD q 0)` given `q < d'`!
  have hScaleAt : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q : J → ℕ}, (∀ t, q t < (inp (σ t)).affIntervals.length) → P Y q →
      P Y (fun t => choiceScaleQ ((mDigits (σ t)).getD (q t) 0)) := by
    intro J Y σ hσ q hq_lt hq_P
    have hu := (hmD_P.pull hσ).listGetD hq_P (P.const Y 0)
    have hexp_P := ((hu.nsub (P.const Y 1)).ndiv (P.const Y 2)).nadd (P.const Y 1)
    have hsexp : Small Y (fun t => ((mDigits (σ t)).getD (q t) 0 - 1) / 2 + 1) := by
      have hiv_len : P Y (fun t => ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval).len) :=
        P.ai_len ((haff_P.pull hσ).listGetD hq_P (P.const Y defaultAffInterval))
      have hsz_bound := ((((P.const Y 2).nmul (hjwA0.pull hσ)).nmul hiv_len).bitSize).succ
      exact hsz_bound.mono fun t => by
        have hlt := hmD_lt (σ t) ⟨q t, hq_lt t⟩
        dsimp only at hlt
        have hget : ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval).len =
            ((inp (σ t)).affIntervals[q t]'(hq_lt t)).len := by
          rw [List.getD_eq_getElem _ _ (hq_lt t)]
        rw [hget]
        unfold jwLevels jwLevelAt at hlt
        dsimp only at hlt
        omega
    exact (hu.eq (P.const Y 0)).ite (P.const Y (1 : ℚ)) ((P.const Y 2).npow hexp_P hsexp).qnat
  have hShiftAt : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q : J → ℕ}, P Y q → P Y (fun t => choiceShiftQ ((mDigits (σ t)).getD (q t) 0)) := by
    intro J Y σ hσ q hq_P
    have hu := (hmD_P.pull hσ).listGetD hq_P (P.const Y 0)
    exact (hu.eq (P.const Y 0)).ite (P.const Y (0 : ℚ))
      ((((hu.nsub (P.const Y 1)).nmod (P.const Y 2)).eq (P.const Y 1)).ite (P.const Y (-1 : ℚ)) (P.const Y (0 : ℚ)))
  have hSelXConst : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q : J → ℕ}, (∀ t, q t < (inp (σ t)).affIntervals.length) → P Y q →
      P Y (fun t => selXConstQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval)
        ((mDigits (σ t)).getD (q t) 0)) := by
    intro J Y σ hσ q hq_lt hq_P
    have hiv := (haff_P.pull hσ).listGetD hq_P (P.const Y defaultAffInterval)
    have hcc : P Y (fun t => coordConstQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval)) :=
      (((P.ai_const hiv).isub (P.ai_lo hiv)).qint.qadd (P.const Y (1 / 2 : ℚ))).qdiv (P.ai_len hiv).qnat
    exact (hScaleAt hσ hq_lt hq_P).qmul (hcc.qadd (hShiftAt hσ hq_P))
  have hSelXCoeff : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q r : J → ℕ}, (∀ t, q t < (inp (σ t)).affIntervals.length) → P Y q → P Y r →
      P Y (fun t => selXCoeffQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval)
        ((mDigits (σ t)).getD (q t) 0) (r t)) := by
    intro J Y σ hσ q r hq_lt hq_P hr_P
    have hiv := (haff_P.pull hσ).listGetD hq_P (P.const Y defaultAffInterval)
    have hcf : P Y (fun t => coordCoeffQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval) (r t)) :=
      ((P.ai_coeffs hiv).listGetD hr_P (P.const Y (0 : ℤ))).qint.qdiv (P.ai_len hiv).qnat
    exact (hScaleAt hσ hq_lt hq_P).qmul hcf
  have hMaskBit : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q : J → ℕ}, (∀ t, q t < (inp (σ t)).affIntervals.length) → P Y q →
      P Y (fun t => maskBit (eMask (σ t)) (q t)) := by
    intro J Y σ hσ q hq_lt hq_P
    have hsq : Small Y q := (hsd'.pull hσ).mono fun t => (hq_lt t).le
    exact (((he_P.pull hσ).ndiv ((P.const Y 2).npow hq_P hsq)).nmod (P.const Y 2)).eq (P.const Y 1)
  have hEndConst : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q : J → ℕ}, (∀ t, q t < (inp (σ t)).affIntervals.length) → P Y q →
      P Y (fun t => endConstQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval)
        ((mDigits (σ t)).getD (q t) 0) (maskBit (eMask (σ t)) (q t))) := by
    intro J Y σ hσ q hq_lt hq_P
    have hiv := (haff_P.pull hσ).listGetD hq_P (P.const Y defaultAffInterval)
    have hu := (hmD_P.pull hσ).listGetD hq_P (P.const Y 0)
    have hcc : P Y (fun t => coordConstQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval)) :=
      (((P.ai_const hiv).isub (P.ai_lo hiv)).qint.qadd (P.const Y (1 / 2 : ℚ))).qdiv (P.ai_len hiv).qnat
    have hx := hSelXConst hσ hq_lt hq_P
    have hy := (hu.eq (P.const Y 0)).ite (hcc.qsub (P.const Y 1)) (hx.qdiv (P.const Y 2))
    exact ((hMaskBit hσ hq_lt hq_P).bite hy hx).congr fun _ => by simp [endConstQ, selYConstQ]
  have hEndCoeff : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {q r : J → ℕ}, (∀ t, q t < (inp (σ t)).affIntervals.length) → P Y q → P Y r →
      P Y (fun t => endCoeffQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval)
        ((mDigits (σ t)).getD (q t) 0) (maskBit (eMask (σ t)) (q t)) (r t)) := by
    intro J Y σ hσ q r hq_lt hq_P hr_P
    have hiv := (haff_P.pull hσ).listGetD hq_P (P.const Y defaultAffInterval)
    have hu := (hmD_P.pull hσ).listGetD hq_P (P.const Y 0)
    have hcf : P Y (fun t => coordCoeffQ ((inp (σ t)).affIntervals.getD (q t) defaultAffInterval) (r t)) :=
      ((P.ai_coeffs hiv).listGetD hr_P (P.const Y (0 : ℤ))).qint.qdiv (P.ai_len hiv).qnat
    have hx := hSelXCoeff hσ hq_lt hq_P hr_P
    have hy := (hu.eq (P.const Y 0)).ite hcf (hx.qdiv (P.const Y 2))
    exact ((hMaskBit hσ hq_lt hq_P).bite hy hx).congr fun _ => by simp [endCoeffQ, selYCoeffQ]
  refine
    { valid := fun i => jwBuildSpec_valid (haff i) (hA_pd i) (hG_nn i) (hG_sum i) (hG_mass i)
        (C_base i) (b_base i) (c_base i) (mDigits i) (j_out i) (hi_le i) (eMask i)
      hs := hs_P
      hm := hm_P
      hB₀ := hjwB
      hsB₀ := hsB
      hs4 := hs4
      hA₀ := ?_
      hβ₀ := ?_
      hγ₀ := ?_
      hg1Diag := ?_
      hg1Lin := ?_
      hg1Const := hd'_P.qnat.qdiv ((P.const X 4).qmul (hDq.qmul hDq |>.congr fun _ => (sq _).symm))
      hC_zx := ?_
      hb_zx := ?_
      hc_zx := ?_
      hlo := ?_
      hhi := ?_
      hb₀ := (P.ni_massBoundB hinp).size
      hsb₀ := (P.ni_massBoundB hinp).bitSize
      hM_sb := hjwMsb
      hsM_sb := hsMsb
      hshellTables := ?_ }
  · -- `hA₀`
    refine Program.fin_matrix hs_P hss hs_P hss fun {_ _ _} hσ _ _ hr hc => ?_
    have hbase := Program.fin_matrix_entry (hA_P.pull hσ) hr hc
    refine hbase.qadd ((hd'_P.pull hσ).qsumFin (hsd'.pull hσ) fun {_ _ _} hτ j hj => ?_)
    exact (((hε.pull (hσ.trans hτ)).qmul
      (hSelXCoeff (hσ.trans hτ) (fun k => (j k).isLt) hj.finVal (hr.pull hτ).finVal)).qmul
      (hSelXCoeff (hσ.trans hτ) (fun k => (j k).isLt) hj.finVal (hc.pull hτ).finVal))
  · -- `hβ₀`
    refine Program.fin_vec hs_P hss fun {_ _ _} hσ _ hr => ?_
    have hbase := Program.fin_entry (hβ_P.pull hσ) hr
    refine hbase.qadd ((hd'_P.pull hσ).qsumFin (hsd'.pull hσ) fun {_ _ _} hτ j hj => ?_)
    exact ((((P.const _ 2).qmul (hε.pull (hσ.trans hτ))).qmul
      (hSelXConst (hσ.trans hτ) (fun k => (j k).isLt) hj.finVal)).qmul
      (hSelXCoeff (hσ.trans hτ) (fun k => (j k).isLt) hj.finVal (hr.pull hτ).finVal))
  · -- `hγ₀`
    change P X (fun i => γ_base i + ∑ j : Fin (inp i).affIntervals.length,
      offsetQ (jwL0 (inp i)) (j_out i) *
        (selXConstQ ((inp i).affIntervals.getD j.val defaultAffInterval) ((mDigits i).getD j.val 0)) ^ 2)
    refine hγ_P.qadd (hd'_P.qsumFin hsd' fun {_ _ _} hσ j hj => ?_)
    exact (hε.pull hσ).qmul ((hSelXConst hσ (fun k => (j k).isLt) hj.finVal).qmul
      (hSelXConst hσ (fun k => (j k).isLt) hj.finVal) |>.congr fun _ => (sq _).symm)
  · -- `hg1Diag`
    refine Program.fin_vec hm_P hsm fun {_ _ _} hσ _ hq =>
      ((hq.finVal.nmod (P.const _ 2)).eq (P.const _ 0)).ite
        ((P.const _ 1).qdiv ((hDq.pull hσ).qmul (hDq.pull hσ) |>.congr fun _ => (sq _).symm))
        (P.const _ 0)
  · -- `hg1Lin`
    refine Program.fin_vec hm_P hsm fun {_ _ _} hσ _ hq =>
      ((hq.finVal.nmod (P.const _ 2)).eq (P.const _ 0)).ite
        ((P.const _ 1).qdiv ((hDq.pull hσ).qmul (hDq.pull hσ) |>.congr fun _ => (sq _).symm))
        (P.const _ 0)
  · -- `hC_zx`
    refine Program.fin_matrix (hs_P.nadd hm_P) (hss.add hsm) (hs_P.nadd hm_P) (hss.add hsm)
      fun {_ _ σ} hσ r c hr hc => ?_
    refine P.dite (hr.finVal.nlt (hs_P.pull hσ)) ?_ ?_
    · intro K Z τ hτ hrlt
      refine P.dite ((hc.pull hτ).finVal.nlt (hs_P.pull (hσ.trans hτ))) ?_ ?_
      · intro L W υ hυ hclt
        exact Program.fin_matrix_entry (hC_P.pull ((hσ.trans hτ).trans hυ))
          ((hr.pull (hτ.trans hυ)).finVal.finMk fun l => hrlt (υ l))
          ((hc.pull (hτ.trans hυ)).finVal.finMk hclt)
      · intro L W υ hυ hcge
        have hq := ((hc.pull (hτ.trans hυ)).finVal).nsub (hs_P.pull ((hσ.trans hτ).trans hυ))
        have hq_div := hq.ndiv (P.const W 2)
        have hq_lt : ∀ l, ((c (τ (υ l))).val - (inp (σ (τ (υ l)))).dim) / 2 <
            (inp (σ (τ (υ l)))).affIntervals.length := fun l => by
          have hclt : (c (τ (υ l))).val < (inp (σ (τ (υ l)))).dim + 2 * (inp (σ (τ (υ l)))).affIntervals.length :=
            (c (τ (υ l))).isLt
          have := hcge l; omega
        exact ((hq.nmod (P.const W 2)).eq (P.const W 0)).ite
          ((hEndCoeff ((hσ.trans hτ).trans hυ) hq_lt hq_div (hr.pull (hτ.trans hυ)).finVal).qdiv
            ((P.const W 2).qmul (hDq.pull ((hσ.trans hτ).trans hυ))))
          (P.const W 0)
    · intro K Z τ hτ hrge
      refine P.dite ((hc.pull hτ).finVal.nlt (hs_P.pull (hσ.trans hτ))) ?_ ?_
      · intro L W υ hυ hclt
        have hq := ((hr.pull (hτ.trans hυ)).finVal).nsub (hs_P.pull ((hσ.trans hτ).trans hυ))
        have hq_div := hq.ndiv (P.const W 2)
        have hq_lt : ∀ l, ((r (τ (υ l))).val - (inp (σ (τ (υ l)))).dim) / 2 <
            (inp (σ (τ (υ l)))).affIntervals.length := fun l => by
          have hrlt : (r (τ (υ l))).val < (inp (σ (τ (υ l)))).dim + 2 * (inp (σ (τ (υ l)))).affIntervals.length :=
            (r (τ (υ l))).isLt
          have := hrge (υ l); omega
        exact ((hq.nmod (P.const W 2)).eq (P.const W 0)).ite
          ((hEndCoeff ((hσ.trans hτ).trans hυ) hq_lt hq_div (hc.pull (hτ.trans hυ)).finVal).qdiv
            ((P.const W 2).qmul (hDq.pull ((hσ.trans hτ).trans hυ))))
          (P.const W 0)
      · intro L W υ hυ hcge
        have hqr := ((hr.pull (hτ.trans hυ)).finVal).nsub (hs_P.pull ((hσ.trans hτ).trans hυ))
        have hqc := ((hc.pull (hτ.trans hυ)).finVal).nsub (hs_P.pull ((hσ.trans hτ).trans hυ))
        have hc1 := ((hqr.nmod (P.const W 2)).eq (P.const W 0)).band (hqc.eq (hqr.nadd (P.const W 1)))
        have hc2 := ((hqc.nmod (P.const W 2)).eq (P.const W 0)).band (hqr.eq (hqc.nadd (P.const W 1)))
        have hcond := (hc1.bor hc2).congr fun _ => by rw [← Bool.decide_and, ← Bool.decide_and, ← Bool.decide_or]
        exact hcond.ite ((P.const W 1).qdiv ((P.const W 2).qmul (hMq.pull ((hσ.trans hτ).trans hυ)))) (P.const W 0)
  · -- `hb_zx`
    refine Program.fin_vec (hs_P.nadd hm_P) (hss.add hsm) fun {_ _ σ} hσ r hr => ?_
    refine P.dite (hr.finVal.nlt (hs_P.pull hσ)) ?_ ?_
    · intro K Z τ hτ hrlt
      have hbase := Program.fin_entry (hb_P.pull (hσ.trans hτ)) ((hr.pull hτ).finVal.finMk hrlt)
      refine hbase.qadd ((hd'_P.pull (hσ.trans hτ)).qsumFin (hsd'.pull (hσ.trans hτ)) fun {_ _ _} hυ j hj => ?_)
      exact (hEndCoeff ((hσ.trans hτ).trans hυ) (fun l => (j l).isLt) hj.finVal
        (hr.pull (hτ.trans hυ)).finVal).qdiv
        ((P.const _ 2).qmul (hDq.pull ((hσ.trans hτ).trans hυ)))
    · intro K Z τ hτ hrge
      have hq := (hr.pull hτ).finVal.nsub (hs_P.pull (hσ.trans hτ))
      have hq_div := hq.ndiv (P.const Z 2)
      have hq_lt : ∀ k, ((r (τ k)).val - (inp (σ (τ k))).dim) / 2 <
          (inp (σ (τ k))).affIntervals.length := fun k => by
        have hrlt : (r (τ k)).val < (inp (σ (τ k))).dim + 2 * (inp (σ (τ k))).affIntervals.length :=
          (r (τ k)).isLt
        have := hrge k; omega
      exact ((hq.nmod (P.const Z 2)).eq (P.const Z 0)).ite
        ((hEndConst (hσ.trans hτ) hq_lt hq_div).qdiv (hDq.pull (hσ.trans hτ)))
        ((P.const Z 1).qdiv ((P.const Z 2).qmul (hMq.pull (hσ.trans hτ))))
  · -- `hc_zx`
    change P X (fun i => c_base i + ∑ j : Fin (inp i).affIntervals.length,
      endConstQ ((inp i).affIntervals.getD j.val defaultAffInterval) ((mDigits i).getD j.val 0)
        (maskBit (eMask i) j.val) / (2 * ((8 * jwR (inp i) : ℕ) : ℚ)))
    refine hc_P.qadd (hd'_P.qsumFin hsd' fun {_ _ _} hσ j hj => ?_)
    exact (hEndConst hσ (fun t => (j t).isLt) hj.finVal).qdiv ((P.const _ 2).qmul (hDq.pull hσ))
  · -- `hlo`
    refine Program.fin_vec hm_P hsm fun {_ _ _} hσ _ hq =>
      ((hq.finVal.nmod (P.const _ 2)).eq (P.const _ 0)).ite
        ((hjwJg.pull hσ).intCast.ineg) (P.const _ (0 : ℤ))
  · -- `hhi`
    refine Program.fin_vec hm_P hsm fun {_ _ _} hσ _ hq =>
      ((hq.finVal.nmod (P.const _ 2)).eq (P.const _ 0)).ite
        (hjwJg.pull hσ).intCast ((hjwA.pull hσ).nadd (hi_P.pull hσ)).intCast
  · -- `hshellTables`
    have hP_sh : P X (fun i => (shortBoxSchedule (2 * (inp i).jwBoxBound)).map
        fun p => computeShellWeights p.1 (2 * (inp i).affIntervals.length)) := by
      have hsched := P.shortBoxSchedule ((P.const X 2).nmul hjwB)
      refine hsched.map fun {_ Y σ} hσ p hp_mem hp_P => ?_
      have hsA : Small Y (fun t => (p t).1) :=
        ((Small.const Y 2).mul (hsB.pull hσ)).succ.mono fun t =>
          shortBoxSchedule_mem_fst_le (2 * (inp (σ t)).jwBoxBound) (hp_mem t)
      exact ShellWeightPT.computeShellWeights_P hp_P.fst hsA (hm_P.pull hσ) (hsm.pull hσ)
    exact hP_sh.congr fun i => (jwBuildSpec_shellTables _ _ _ _ _ _ _ _ _ _ _).symm

end HalfGridShortBox

/-! ## Section 3: Exact Rational Double Extrapolation (`DoubleExtrapolatePT`) -/

section DoubleExtrapolatePT

/-- Rational factorial `n!` computed as `∏ k ∈ range n, (k + 1)`. -/
def factQ (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℚ)

theorem factQ_eq (n : ℕ) : factQ n = (n.factorial : ℚ) := by
  unfold factQ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    ring

def signPowQ (k : ℕ) : ℚ :=
  if k % 2 = 0 then 1 else -1

theorem signPowQ_cast (k : ℕ) : ((signPowQ k : ℚ) : ℂ) = (-1 : ℂ) ^ k := by
  unfold signPowQ
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) % 2 = 0 := by omega
    rw [if_pos hm, ← two_mul, pow_mul]; norm_num
  · have hm : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_neg hm, pow_add, pow_mul]; norm_num

/-- Exact rational inner Lagrange weight matching `HalfGrid.omegaWeight`. -/
def omegaWeightQ (A l j : ℕ) : ℚ :=
  signPowQ (l - j) * (∏ _k ∈ Finset.range l, ((A + j : ℕ) : ℚ)) / (factQ j * factQ (l - j))

theorem omegaWeightQ_cast {A l j : ℕ} (hA : 0 < A) (hj : j ≤ l) :
    ((omegaWeightQ A l j : ℚ) : ℂ) = ECIdentity.HalfGrid.omegaWeight (A : ℝ) l j := by
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  rw [ECIdentity.HalfGrid.omega_formula hA' hj]
  unfold omegaWeightQ
  rw [Finset.prod_const, Finset.card_range, factQ_eq, factQ_eq]
  push_cast
  rw [signPowQ_cast]

/-- Exact rational outer Lagrange weight matching `HalfGrid.outerWeight`. -/
def outerWeightQ (l j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range (l + 1), if i = j then (1 : ℚ) else -((128 * l + i : ℕ) : ℚ)) /
    (signPowQ (l - j) * (factQ j * factQ (l - j)))

theorem outerWeightQ_cast {l j : ℕ} (hl : 0 < l) (hj : j ≤ l) :
    ((outerWeightQ l j : ℚ) : ℂ) = ECIdentity.HalfGrid.outerWeight l j := by
  rw [ECIdentity.HalfGrid.outerWeight_formula hl hj]
  unfold outerWeightQ
  rw [factQ_eq, factQ_eq]
  have hmem : j ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
  have hprod : (∏ i ∈ Finset.range (l + 1), if i = j then (1 : ℚ) else -((128 * l + i : ℕ) : ℚ)) =
      ∏ i ∈ (Finset.range (l + 1)).erase j, -((128 * l + i : ℕ) : ℚ) := by
    rw [← Finset.mul_prod_erase _ _ hmem, if_pos rfl, one_mul]
    refine Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
  rw [hprod]
  push_cast
  rw [signPowQ_cast]

def scalePairQ (c : ℚ) (z : ℚ × ℚ) : ℚ × ℚ := (c * z.1, c * z.2)

theorem toComplex_scalePairQ (c : ℚ) (z : ℚ × ℚ) :
    toComplex (scalePairQ c z) = (c : ℂ) * toComplex z := by
  unfold toComplex scalePairQ
  apply Complex.ext <;> simp

def endpointSignQ (d' eMask : ℕ) : ℚ :=
  ∏ i ∈ Finset.range d', if maskBit eMask i then (-1 : ℚ) else 1

theorem endpointSignQ_cast (d' eMask : ℕ) :
    ((endpointSignQ d' eMask : ℚ) : ℂ) =
      ECIdentity.HalfGrid.endpointSign (fun i : Fin d' => maskBit eMask i.val) := by
  unfold endpointSignQ ECIdentity.HalfGrid.endpointSign
  rw [Fin.prod_univ_eq_prod_range (fun i => if maskBit eMask i then (-1 : ℂ) else 1)]
  push_cast
  refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

def negInvTwoMPowQ (M d' : ℕ) : ℚ :=
  ∏ _i ∈ Finset.range d', (-(1 / (2 * (M : ℚ))))

theorem negInvTwoMPowQ_cast (M d' : ℕ) :
    ((negInvTwoMPowQ M d' : ℚ) : ℂ) = (-(1 / (2 * (M : ℂ)))) ^ d' := by
  unfold negInvTwoMPowQ
  rw [Finset.prod_const, Finset.card_range]
  push_cast; rfl

/-- Executable `BinaryPT.P` evaluator for ONE scale-choice `mDigits` of `HalfGrid.doubleExtrapolate`,
rounded at the very end to `jwRoundPrec inp` bits! -/
def approxDoubleExt (inp : NodeInput)
    (A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (β_base : Fin inp.dim → ℚ) (γ_base : ℚ)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (mDigits : List ℕ) : ℚ × ℚ :=
  let d' := inp.affIntervals.length
  let l₀ := jwL0 inp
  let l₁ := jwL1 inp
  let A := jwA inp
  let raw : ℚ × ℚ :=
    scalePairQ (choiceSignProdQ mDigits)
      (∑ j_out ∈ Finset.range (l₀ + 1),
        scalePairQ (outerWeightQ l₀ j_out)
          (∑ i_in ∈ Finset.range (l₁ + 1),
            scalePairQ (omegaWeightQ A l₁ i_in)
              (scalePairQ (negInvTwoMPowQ (A + i_in) d')
                (∑ eMask ∈ Finset.range (2 ^ d'),
                  scalePairQ (endpointSignQ d' eMask)
                    (evalShortBox (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base
                      mDigits j_out i_in eMask))))))
  dyadicRoundPair raw (jwRoundPrec inp)

theorem approxDoubleExt_den_le (inp : NodeInput)
    (A_base β_base γ_base C_base b_base c_base mDigits) :
    (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base mDigits).1.den ≤
      2 ^ (jwRoundPrec inp + 1) ∧
    (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base mDigits).2.den ≤
      2 ^ (jwRoundPrec inp + 1) :=
  dyadicRoundPair_den_le _ _

/-- Bit-mask bijection between `Finset.range (2 ^ d')` and `Fin d' → Bool`. -/
private theorem sum_range_maskBit_bij (d' : ℕ) (f : (Fin d' → Bool) → ℂ) :
    (∑ eMask ∈ Finset.range (2 ^ d'), f (fun i : Fin d' => maskBit eMask i.val)) =
      ∑ b : Fin d' → Bool, f b := by
  refine Finset.sum_bij (fun eMask _ => fun i : Fin d' => maskBit eMask i.val)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hEq
    have ha' : a < 2 ^ d' := Finset.mem_range.mp ha
    have hb' : b < 2 ^ d' := Finset.mem_range.mp hb
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < d'
    · have hk_eq := congrFun hEq ⟨k, hk⟩
      simp only [maskBit, decide_eq_decide] at hk_eq
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_decide.mpr hk_eq
    · rw [Nat.testBit_lt_two_pow (ha'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (hb'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro b _
    let mask : ℕ := ∑ i : Fin d', if b i then 2 ^ i.val else 0
    have hmask_lt : mask < 2 ^ d' := by
      have hpow : ∀ n, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      calc mask ≤ ∑ i : Fin d', 2 ^ i.val :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
        _ = ∑ k ∈ Finset.range d', 2 ^ k := Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) d'
        _ < 2 ^ d' := hpow d'
    refine ⟨mask, Finset.mem_range.mpr hmask_lt, ?_⟩
    funext i
    have hbit : (mask / 2 ^ i.val) % 2 = if b i then 1 else 0 := by
      have hsplit : mask = (∑ j : Fin d', if j.val < i.val then (if b j then 2 ^ j.val else 0) else 0) +
          (if b i then 2 ^ i.val else 0) +
          (∑ j : Fin d', if i.val < j.val then (if b j then 2 ^ j.val else 0) else 0) := by
        have hpart : ∀ j : Fin d', (if b j then 2 ^ j.val else 0) =
            (if j.val < i.val then (if b j then 2 ^ j.val else 0) else 0) +
            (if j = i then (if b j then 2 ^ j.val else 0) else 0) +
            (if i.val < j.val then (if b j then 2 ^ j.val else 0) else 0) := by
          intro j
          by_cases h1 : j.val < i.val
          · have h2 : j ≠ i := fun h => by subst h; omega
            have h3 : ¬ i.val < j.val := by omega
            simp [h1, h2, h3]
          · by_cases h2 : j = i
            · subst h2; simp
            · have h3 : i.val < j.val := by have := Fin.val_ne_of_ne h2; omega
              simp [h1, h2, h3]
        calc mask = ∑ j : Fin d', _ := Finset.sum_congr rfl fun j _ => hpart j
          _ = _ := by
            simp only [Finset.sum_add_distrib]
            congr 1; congr 1
            rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
      set lo := ∑ j : Fin d', if j.val < i.val then (if b j then 2 ^ j.val else 0) else 0
      set hi := ∑ j : Fin d', if i.val < j.val then (if b j then 2 ^ j.val else 0) else 0
      have hlo_lt : lo < 2 ^ i.val := by
        have h1 : lo ≤ ∑ k ∈ Finset.range i.val, 2 ^ k := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]
          calc lo ≤ ∑ j : Fin d', if j.val < i.val then 2 ^ j.val else 0 :=
                Finset.sum_le_sum fun j _ => by
                  split_ifs <;> [exact le_rfl; exact Nat.zero_le _; exact le_rfl]
            _ = ∑ j ∈ (Finset.univ : Finset (Fin d')).filter (fun j => j.val < i.val), 2 ^ j.val :=
                (Finset.sum_filter _ _).symm
            _ = ∑ k : Fin i.val, 2 ^ k.val := by
                refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun k _ => ⟨⟨k.val, k.isLt.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
                  (fun _ _ => rfl)
        have h2 : ∑ k ∈ Finset.range i.val, 2 ^ k < 2 ^ i.val := by
          generalize i.val = n
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
        omega
      have hhi_dvd : 2 ^ (i.val + 1) ∣ hi := by
        refine Finset.dvd_sum fun j _ => ?_
        split_ifs with h1 h2
        · exact Nat.pow_dvd_pow 2 (by omega)
        · exact dvd_zero _
        · exact dvd_zero _
      obtain ⟨q, hq⟩ := hhi_dvd
      have hmask_eq : mask = lo + 2 ^ i.val * ((if b i then 1 else 0) + 2 * q) := by
        rw [hsplit, hq, pow_succ]; split_ifs <;> ring
      rw [hmask_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, zero_add,
        Nat.add_mul_mod_self_left]
      cases b i <;> simp
    unfold maskBit
    rw [hbit]
    cases b i <;> simp

private theorem bToMask_maskBit (d' : ℕ) (b : Fin d' → Bool) (i : Fin d') :
    maskBit (∑ k : Fin d', if b k then 2 ^ k.val else 0) i.val = b i := by
  let bToMask : ℕ := ∑ k : Fin d', if b k then 2 ^ k.val else 0
  have hsplit : bToMask =
      (∑ j : Fin d', if j.val < i.val then (if b j then 2 ^ j.val else 0) else 0) +
      (if b i then 2 ^ i.val else 0) +
      (∑ j : Fin d', if i.val < j.val then (if b j then 2 ^ j.val else 0) else 0) := by
    have hpart : ∀ j : Fin d', (if b j then 2 ^ j.val else 0) =
        (if j.val < i.val then (if b j then 2 ^ j.val else 0) else 0) +
        (if j = i then (if b j then 2 ^ j.val else 0) else 0) +
        (if i.val < j.val then (if b j then 2 ^ j.val else 0) else 0) := by
      intro j
      by_cases h1 : j.val < i.val
      · have h2 : j ≠ i := fun h => by subst h; omega
        have h3 : ¬ i.val < j.val := by omega
        simp [h1, h2, h3]
      · by_cases h2 : j = i
        · subst h2; simp
        · have h3 : i.val < j.val := by have := Fin.val_ne_of_ne h2; omega
          simp [h1, h2, h3]
    calc bToMask = ∑ j : Fin d', _ := Finset.sum_congr rfl fun j _ => hpart j
      _ = _ := by
        simp only [Finset.sum_add_distrib]; congr 1; congr 1
        rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  set lo := ∑ j : Fin d', if j.val < i.val then (if b j then 2 ^ j.val else 0) else 0
  set hi := ∑ j : Fin d', if i.val < j.val then (if b j then 2 ^ j.val else 0) else 0
  have hlo_lt : lo < 2 ^ i.val := by
    have h1 : lo ≤ ∑ k ∈ Finset.range i.val, 2 ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]
      calc lo ≤ ∑ j : Fin d', if j.val < i.val then 2 ^ j.val else 0 :=
            Finset.sum_le_sum fun j _ => by
              split_ifs <;> [exact le_rfl; exact Nat.zero_le _; exact le_rfl]
        _ = ∑ j ∈ (Finset.univ : Finset (Fin d')).filter (fun j => j.val < i.val), 2 ^ j.val :=
            (Finset.sum_filter _ _).symm
        _ = ∑ k : Fin i.val, 2 ^ k.val :=
            Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun k _ => ⟨⟨k.val, k.isLt.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
              (fun _ _ => rfl)
    have h2 : ∑ k ∈ Finset.range i.val, 2 ^ k < 2 ^ i.val := by
      generalize i.val = n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
    omega
  have hhi_dvd : 2 ^ (i.val + 1) ∣ hi := Finset.dvd_sum fun j _ => by
    split_ifs <;> [exact Nat.pow_dvd_pow 2 (by omega); exact dvd_zero _; exact dvd_zero _]
  obtain ⟨q, hq⟩ := hhi_dvd
  have hmask_eq : bToMask = lo + 2 ^ i.val * ((if b i then 1 else 0) + 2 * q) := by
    rw [hsplit, hq, pow_succ]; split_ifs <;> ring
  unfold maskBit
  change decide (bToMask / 2 ^ i.val % 2 = 1) = b i
  rw [hmask_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left]
  cases b i <;> simp

private noncomputable def jwZ (inp : NodeInput)
    (A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (β_base : Fin inp.dim → ℚ) (γ_base : ℚ)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) (j_out i_in : ℕ)
    (b : Fin inp.affIntervals.length → Bool) : ℂ :=
  (∏ i : Fin inp.affIntervals.length, (ECIdentity.HalfGrid.choiceSign (m i) : ℂ)) *
    toComplex (evalShortBox (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base
      (List.ofFn fun i : Fin inp.affIntervals.length => encodeChoice (m i))
      j_out i_in (∑ i : Fin inp.affIntervals.length, if b i then 2 ^ i.val else 0)))

private theorem approxDoubleExt_accurate {inp : NodeInput}
    (haff : 0 < inp.affIntervals.length)
    {A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ} {β_base : Fin inp.dim → ℚ} {γ_base : ℚ}
    (hA_pd : (A_base.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hG_nn : ∀ x : Fin inp.dim → ℝ, 0 ≤ affineQuadR A_base β_base γ_base x)
    (hG_sum : Summable fun z : Fin inp.dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ))))
    (hG_mass : (∑' z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ)))) ≤
        (2 : ℝ) ^ inp.massBits)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ) :
    let d' := inp.affIntervals.length
    let p : (Fin inp.dim → ℤ) → Fin d' → ℤ := fun z i => (inp.affIntervals[i.val]).evalZ inp.dim z
    let a : Fin d' → ℤ := fun i => (inp.affIntervals[i.val]).lo
    let L : Fin d' → ℕ := fun i => (inp.affIntervals[i.val]).len
    let w : (Fin inp.dim → ℤ) → ℂ := fun z =>
      ECIdentity.HalfGrid.packet (affineQuadR A_base β_base γ_base (fun r => (z r : ℝ)))
        (quadPhase C_base b_base c_base z)
    ECIdentity.HalfGrid.Accurate w p a L (jwLevels inp) (jwR inp) (jwL0 inp) (jwL1 inp) (jwA inp)
      (jwZ inp A_base β_base γ_base C_base b_base c_base) := by
  intro d' p a L w
  let mToList (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) : List ℕ :=
    List.ofFn fun i : Fin d' => encodeChoice (m i)
  let bToMask (b : Fin d' → Bool) : ℕ :=
    ∑ i : Fin d', if b i then 2 ^ i.val else 0
  have hGuard := (jwParams_valid inp).2.2.2.2.2.2.2.2
  have hmList_get : ∀ (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) (i : Fin d'),
      (mToList m).getD i.val 0 = encodeChoice (m i) := fun m i => by
    rw [List.getD_eq_getElem _ _ (by simp [mToList, i.isLt])]
    simp [mToList]
  have hmList_lt : ∀ (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) (i : Fin d'),
      (mToList m).getD i.val 0 < 1 + 2 * jwLevels inp i := fun m i => by
    rw [hmList_get]; exact encodeChoice_lt (m i)
  let coord := fun z i => ECIdentity.HalfGrid.coordinate (p z i) (a i) (L i)
  intro m j_out _ i_in hi_in b
  have hi_le : i_in ≤ jwL1 inp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_in)
  have hval := jwBuildSpec_valid haff hA_pd hG_nn hG_sum hG_mass C_base b_base c_base
    (mToList m) j_out hi_le (bToMask b)
  have herr := evalShortBox_error hval
  have hex := jwBuildSpec_exactSum inp A_base β_base γ_base C_base b_base c_base
    (mToList m) (hmList_lt m) j_out i_in (bToMask b)
  have hm_dec : (fun i : Fin d' => decodeChoice (jwLevels inp i) ((mToList m).getD i.val 0)
      (hmList_lt m i)) = m := by
    funext i
    have hget := hmList_get m i
    have : decodeChoice (jwLevels inp i) ((mToList m).getD i.val 0) (hmList_lt m i) =
        decodeChoice (jwLevels inp i) (encodeChoice (m i)) (encodeChoice_lt (m i)) := by
      congr 1
    rw [this, decodeChoice_encodeChoice]
  have hb_eq : (fun i : Fin d' => maskBit (bToMask b) i.val) = b := funext (bToMask_maskBit d' b)
  dsimp only at hex
  rw [hm_dec, hb_eq] at hex
  have hscale_es : ECIdentity.HalfGrid.endpointSeries (ECIdentity.HalfGrid.signedWeight w m)
      (ECIdentity.HalfGrid.selectedX coord m) (ECIdentity.HalfGrid.selectedY coord m)
      (ECIdentity.HalfGrid.offset (jwL0 inp) j_out) ((8 * jwR inp : ℕ) : ℝ)
      (jwJGrid inp) (jwA inp + i_in) b =
      (∏ i : Fin d', (ECIdentity.HalfGrid.choiceSign (m i) : ℂ)) *
        ECIdentity.HalfGrid.endpointSeries w
          (ECIdentity.HalfGrid.selectedX coord m) (ECIdentity.HalfGrid.selectedY coord m)
          (ECIdentity.HalfGrid.offset (jwL0 inp) j_out) ((8 * jwR inp : ℕ) : ℝ)
          (jwJGrid inp) (jwA inp + i_in) b := by
    unfold ECIdentity.HalfGrid.endpointSeries ECIdentity.HalfGrid.endpointTerm
      ECIdentity.HalfGrid.signedWeight
    simp_rw [Finset.mul_sum, ← tsum_mul_left]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => tsum_congr fun z => by ring
  have hD8 : (8 * (jwR inp : ℝ)) = ((8 * jwR inp : ℕ) : ℝ) := by push_cast; rfl
  have hJ8 : 8 * jwR inp * jwR inp = jwJGrid inp := rfl
  rw [hD8, hJ8, hscale_es]
  unfold jwZ
  rw [← mul_sub, norm_mul, norm_prod]
  have hnorm1 : (∏ i : Fin d', ‖(ECIdentity.HalfGrid.choiceSign (m i) : ℂ)‖) = 1 :=
    Finset.prod_eq_one fun i _ => ECIdentity.HalfGrid.choice_norm (m i)
  rw [hnorm1, one_mul, ← hex]
  refine herr.trans (one_div_le_one_div_of_le ?_ ?_)
  · positivity
  · exact pow_le_pow_right₀ one_le_two hGuard

private theorem doubleExt_raw_eq (d' l₀ l₁ A : ℕ) (hL0 : 0 < l₀) (hA : 0 < A)
    (J : Fin d' → ℕ) (m : ECIdentity.HalfGrid.Choices J)
    (E : ℕ → ℕ → ℕ → ℚ × ℚ)
    (Z : ℕ → ℕ → (Fin d' → Bool) → ℂ)
    (hZ : ∀ j_out i_in b, Z j_out i_in b =
      (∏ i : Fin d', (ECIdentity.HalfGrid.choiceSign (m i) : ℂ)) *
        toComplex (E j_out i_in (∑ i : Fin d', if b i then 2 ^ i.val else 0))) :
    let mList : List ℕ := List.ofFn fun i : Fin d' => encodeChoice (m i)
    toComplex (scalePairQ (choiceSignProdQ mList)
      (∑ j_out ∈ Finset.range (l₀ + 1),
        scalePairQ (outerWeightQ l₀ j_out)
          (∑ i_in ∈ Finset.range (l₁ + 1),
            scalePairQ (omegaWeightQ A l₁ i_in)
              (scalePairQ (negInvTwoMPowQ (A + i_in) d')
                (∑ eMask ∈ Finset.range (2 ^ d'),
                  scalePairQ (endpointSignQ d' eMask) (E j_out i_in eMask)))))) =
      ECIdentity.HalfGrid.doubleExtrapolate l₀ l₁ A Z := by
  intro mList
  let bToMask (b : Fin d' → Bool) : ℕ := ∑ i : Fin d', if b i then 2 ^ i.val else 0
  have hcs : ((choiceSignProdQ mList : ℚ) : ℂ) =
      ∏ i : Fin d', (ECIdentity.HalfGrid.choiceSign (m i) : ℂ) := by
    unfold choiceSignProdQ mList
    rw [List.map_ofFn, List.prod_ofFn]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 := choiceSignQ_cast (J i) (encodeChoice (m i)) (encodeChoice_lt (m i))
    rw [decodeChoice_encodeChoice] at h1
    exact_mod_cast h1
  rw [toComplex_scalePairQ, hcs]
  unfold ECIdentity.HalfGrid.doubleExtrapolate ECIdentity.HalfGrid.outerExtrapolate
    ECIdentity.HalfGrid.extrapolate ECIdentity.HalfGrid.combineEndpoints
  rw [toComplex_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j_out hj_out => ?_
  have hj_le : j_out ≤ l₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_out)
  rw [toComplex_scalePairQ, outerWeightQ_cast hL0 hj_le, mul_left_comm]
  refine congrArg (fun t => ECIdentity.HalfGrid.outerWeight l₀ j_out * t) ?_
  rw [toComplex_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i_in hi_in => ?_
  have hi_le : i_in ≤ l₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_in)
  rw [toComplex_scalePairQ, omegaWeightQ_cast hA hi_le, mul_left_comm]
  refine congrArg (fun t => ECIdentity.HalfGrid.omegaWeight (A : ℝ) l₁ i_in * t) ?_
  rw [toComplex_scalePairQ, negInvTwoMPowQ_cast, mul_left_comm]
  have hcard : Fintype.card (Fin d') = d' := Fintype.card_fin d'
  rw [hcard]
  refine congrArg (fun t => (-(1 / (2 * ((A + i_in : ℕ) : ℂ)))) ^ d' * t) ?_
  rw [toComplex_finsetSum, Finset.mul_sum]
  have hsum_m := sum_range_maskBit_bij d' (fun b =>
    ECIdentity.HalfGrid.endpointSign b * Z j_out i_in b)
  rw [← hsum_m]
  refine Finset.sum_congr rfl fun eMask heMask => ?_
  rw [toComplex_scalePairQ, endpointSignQ_cast]
  have hbm : bToMask (fun i : Fin d' => maskBit eMask i.val) = eMask := by
    have he_lt : eMask < 2 ^ d' := Finset.mem_range.mp heMask
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < d'
    · have hb := bToMask_maskBit d' (fun i : Fin d' => maskBit eMask i.val) ⟨k, hk⟩
      simp only [maskBit, decide_eq_decide] at hb
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      exact hb
    · have hpow : ∀ n, ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have hbm_lt : bToMask (fun i : Fin d' => maskBit eMask i.val) < 2 ^ d' := by
        calc bToMask _ ≤ ∑ i : Fin d', 2 ^ i.val :=
              Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
          _ = ∑ k ∈ Finset.range d', 2 ^ k := Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) d'
          _ < 2 ^ d' := hpow d'
      rw [Nat.testBit_lt_two_pow (hbm_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (he_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [hZ j_out i_in]
  change _ = _ * ((∏ i : Fin d', (ECIdentity.HalfGrid.choiceSign (m i) : ℂ)) *
      toComplex (E j_out i_in (bToMask (fun i : Fin d' => maskBit eMask i.val))))
  rw [hbm]; ring

private theorem approxDoubleExt_eq_round (inp : NodeInput)
    (A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (β_base : Fin inp.dim → ℚ) (γ_base : ℚ)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    (mDigits : List ℕ) :
    let d' := inp.affIntervals.length
    approxDoubleExt inp A_base β_base γ_base C_base b_base c_base mDigits =
      dyadicRoundPair
        (scalePairQ (choiceSignProdQ mDigits)
          (∑ j_out ∈ Finset.range (jwL0 inp + 1),
            scalePairQ (outerWeightQ (jwL0 inp) j_out)
              (∑ i_in ∈ Finset.range (jwL1 inp + 1),
                scalePairQ (omegaWeightQ (jwA inp) (jwL1 inp) i_in)
                  (scalePairQ (negInvTwoMPowQ (jwA inp + i_in) d')
                    (∑ eMask ∈ Finset.range (2 ^ d'),
                      scalePairQ (endpointSignQ d' eMask)
                        (evalShortBox (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base
                          mDigits j_out i_in eMask)))))))
        (jwRoundPrec inp) := by
  dsimp only [approxDoubleExt]

private theorem sum_range_jwScale_bij (inp : NodeInput) (F : List ℕ → ℂ) :
    (∑ mIdx ∈ Finset.range (jwScaleRadices inp).prod, F (odometerDecode (jwScaleRadices inp) mIdx)) =
      ∑ m : ECIdentity.HalfGrid.Choices (jwLevels inp),
        F (List.ofFn fun i : Fin inp.affIntervals.length => encodeChoice (m i)) := by
  let d' := inp.affIntervals.length
  let mToList (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) : List ℕ :=
    List.ofFn fun i : Fin d' => encodeChoice (m i)
  have hmList_get : ∀ (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) (i : Fin d'),
      (mToList m).getD i.val 0 = encodeChoice (m i) := fun m i => by
    rw [List.getD_eq_getElem _ _ (by simp [mToList, i.isLt])]
    simp [mToList]
  have hmList_lt : ∀ (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) (i : Fin d'),
      (mToList m).getD i.val 0 < 1 + 2 * jwLevels inp i := fun m i => by
    rw [hmList_get]; exact encodeChoice_lt (m i)
  have hposR := jwScaleRadices_pos inp
  have hlenR := jwScaleRadices_length inp
  let toM (mIdx : ℕ) : ECIdentity.HalfGrid.Choices (jwLevels inp) := fun i =>
    decodeChoice (jwLevels inp i) ((odometerDecode (jwScaleRadices inp) mIdx).getD i.val 0) (by
      have hlt := odometerDecode_lt hposR mIdx ⟨i.val, by rw [hlenR]; exact i.isLt⟩
      have hget : (jwScaleRadices inp)[i.val]'(by rw [hlenR]; exact i.isLt) = 1 + 2 * jwLevels inp i := by
        rw [← List.getD_eq_getElem _ 1 (by rw [hlenR]; exact i.isLt)]
        exact jwScaleRadices_getD inp i
      rwa [hget] at hlt)
  refine Finset.sum_bij (fun mIdx _ => toM mIdx) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hEq
    have ha' : a < (jwScaleRadices inp).prod := Finset.mem_range.mp ha
    have hb' : b < (jwScaleRadices inp).prod := Finset.mem_range.mp hb
    have hlist : odometerDecode (jwScaleRadices inp) a = odometerDecode (jwScaleRadices inp) b := by
      refine List.ext_getElem (by rw [odometerDecode_length, odometerDecode_length]) fun i h1 h2 => ?_
      have hi : i < d' := by rw [odometerDecode_length, hlenR] at h1; exact h1
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
      have hci := congrArg encodeChoice (congrFun hEq ⟨i, hi⟩)
      dsimp only [toM] at hci
      rwa [encodeChoice_decodeChoice, encodeChoice_decodeChoice] at hci
    rw [← odometerEncode_decode hposR ha', ← odometerEncode_decode hposR hb', hlist]
  · intro m _
    have hmlen : (mToList m).length = (jwScaleRadices inp).length := by
      simp only [mToList, List.length_ofFn, hlenR, d']
    have hmlt : ∀ i : Fin (jwScaleRadices inp).length,
        (mToList m).getD i.val 0 < (jwScaleRadices inp)[i.val]'i.isLt := fun i => by
      have hi : i.val < d' := lt_of_lt_of_eq i.isLt hlenR
      have hget : (jwScaleRadices inp)[i.val]'i.isLt = 1 + 2 * jwLevels inp ⟨i.val, hi⟩ := by
        rw [← List.getD_eq_getElem _ 1 i.isLt]; exact jwScaleRadices_getD inp ⟨i.val, hi⟩
      rw [hget]; exact hmList_lt m ⟨i.val, hi⟩
    obtain ⟨hdec, hlt⟩ := odometerDecode_encode hmlen hmlt
    refine ⟨odometerEncode (jwScaleRadices inp) (mToList m), Finset.mem_range.mpr hlt, ?_⟩
    funext i
    dsimp only [toM]
    simp_rw [hdec]
    have hget := hmList_get m i
    have : decodeChoice (jwLevels inp i) ((mToList m).getD i.val 0) (hmList_lt m i) =
        decodeChoice (jwLevels inp i) (encodeChoice (m i)) (encodeChoice_lt (m i)) := by congr 1
    rw [this, decodeChoice_encodeChoice]
  · intro mIdx _
    refine congrArg F ?_
    refine List.ext_getElem (by simp only [List.length_ofFn, odometerDecode_length, hlenR]) fun i h1 h2 => ?_
    have hi : i < d' := by rw [odometerDecode_length, hlenR] at h1; exact h1
    rw [← List.getD_eq_getElem _ 0 h1]
    simp only [List.getElem_ofFn, toM, encodeChoice_decodeChoice]

open Classical in
/-- **Master Joint-Window Accuracy Theorem (`approxDoubleExt_sum_error`):**
Summing `approxDoubleExt` over all scale choices `mIdx ∈ range (jwScaleRadices inp).prod`
recovers the exact affine-interval-filtered Gaussian sum to strict error `< 1 / 2 ^ inp.windowPrecM`! -/
theorem approxDoubleExt_sum_error {inp : NodeInput} (hV : inp.Valid)
    (haff : 0 < inp.affIntervals.length)
    {A_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ} {β_base : Fin inp.dim → ℚ} {γ_base : ℚ}
    (hA_pd : (A_base.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hG_nn : ∀ x : Fin inp.dim → ℝ, 0 ≤ affineQuadR A_base β_base γ_base x)
    (hG_sum : Summable fun z : Fin inp.dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ))))
    (hG_mass : (∑' z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR A_base β_base γ_base (fun i => (z i : ℝ)))) ≤
        (2 : ℝ) ^ inp.massBits)
    (C_base : Matrix (Fin inp.dim) (Fin inp.dim) ℚ) (b_base : Fin inp.dim → ℚ) (c_base : ℚ)
    {result : ℂ}
    (hres : ‖result - ∑ mIdx ∈ Finset.range (jwScaleRadices inp).prod,
        toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base
          (odometerDecode (jwScaleRadices inp) mIdx))‖ ≤ 1 / (2 : ℝ) ^ (inp.windowPrecM + 3)) :
    ‖result - ∑' z : Fin inp.dim → ℤ,
        if inp.inAffRegion z then
          ECIdentity.HalfGrid.packet (affineQuadR A_base β_base γ_base (fun r => (z r : ℝ)))
            (quadPhase C_base b_base c_base z)
        else 0‖ < 1 / (2 : ℝ) ^ inp.windowPrecM := by
  let d' := inp.affIntervals.length
  let p : (Fin inp.dim → ℤ) → Fin d' → ℤ := fun z i => (inp.affIntervals[i.val]).evalZ inp.dim z
  let a : Fin d' → ℤ := fun i => (inp.affIntervals[i.val]).lo
  let L : Fin d' → ℕ := fun i => (inp.affIntervals[i.val]).len
  let w : (Fin inp.dim → ℤ) → ℂ := fun z =>
    ECIdentity.HalfGrid.packet (affineQuadR A_base β_base γ_base (fun r => (z r : ℝ)))
      (quadPhase C_base b_base c_base z)
  have hLpos : ∀ i : Fin d', 0 < L i := fun i => hV.aff_len_pos _ (List.getElem_mem i.isLt)
  have hw_sum : Summable fun z => ‖w z‖ := by
    simpa only [w, ECIdentity.HalfGrid.packet_norm] using hG_sum
  have hw_mass : ∑' z, ‖w z‖ ≤ (2 : ℝ) ^ inp.massBits := by
    simpa only [w, ECIdentity.HalfGrid.packet_norm] using hG_mass
  let mToList (m : ECIdentity.HalfGrid.Choices (jwLevels inp)) : List ℕ :=
    List.ofFn fun i : Fin d' => encodeChoice (m i)
  let Z := jwZ inp A_base β_base γ_base C_base b_base c_base
  obtain ⟨hT, hA0, hJ, hLam, hL0, hR, hL1, hA, _⟩ := jwParams_valid inp
  have hAcc : ECIdentity.HalfGrid.Accurate w p a L (jwLevels inp) (jwR inp) (jwL0 inp) (jwL1 inp) (jwA inp) Z :=
    approxDoubleExt_accurate haff hA_pd hG_nn hG_sum hG_mass C_base b_base c_base
  -- Compare `∑ mIdx, toComplex (approxDoubleExt ...)` with `assembled (jwL0 inp) (jwL1 inp) (jwA inp) Z`!
  have hAssem_err : ‖(∑ mIdx ∈ Finset.range (jwScaleRadices inp).prod,
        toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base
          (odometerDecode (jwScaleRadices inp) mIdx))) -
        ECIdentity.HalfGrid.assembled (jwL0 inp) (jwL1 inp) (jwA inp) Z‖ ≤
        1 / (2 : ℝ) ^ (inp.windowPrecM + 3) := by
    have hbij : (∑ mIdx ∈ Finset.range (jwScaleRadices inp).prod,
          toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base
            (odometerDecode (jwScaleRadices inp) mIdx))) =
        ∑ m : ECIdentity.HalfGrid.Choices (jwLevels inp),
          toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base (mToList m)) :=
      sum_range_jwScale_bij inp (fun l =>
        toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base l))
    rw [hbij, ECIdentity.HalfGrid.assembled, ← Finset.sum_sub_distrib]
    have hterm_err : ∀ m : ECIdentity.HalfGrid.Choices (jwLevels inp),
        ‖toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base (mToList m)) -
          ECIdentity.HalfGrid.doubleExtrapolate (jwL0 inp) (jwL1 inp) (jwA inp) (Z m)‖ ≤
          1 / (2 : ℝ) ^ (jwRoundPrec inp - 1) := by
      intro m
      have hL0_pos : 0 < jwL0 inp := by unfold jwL0 jwLambda; omega
      have hr_pos : 1 ≤ jwR inp := by unfold jwR; omega
      have hjg_pos : 1 ≤ jwJGrid inp := by unfold jwJGrid; nlinarith only [hr_pos]
      have hA_pos : 0 < jwA inp := by unfold jwA; omega
      let E : ℕ → ℕ → ℕ → ℚ × ℚ := fun j_out i_in eMask =>
        evalShortBox (jwBuildSpec inp A_base β_base γ_base C_base b_base c_base
          (mToList m) j_out i_in eMask)
      have hraw_eq := doubleExt_raw_eq d' (jwL0 inp) (jwL1 inp) (jwA inp) hL0_pos hA_pos
        (jwLevels inp) m E (Z m) (fun _ _ _ => by dsimp only [Z, jwZ, E, mToList, d'])
      dsimp only at hraw_eq
      rw [approxDoubleExt_eq_round, ← hraw_eq]
      exact (dyadicRoundPair_error _ (jwRoundPrec inp)).trans
        (one_div_le_one_div_of_le (pow_pos (by norm_num) _)
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)))
    calc ‖∑ m : ECIdentity.HalfGrid.Choices (jwLevels inp), _‖
        ≤ ∑ _m : ECIdentity.HalfGrid.Choices (jwLevels inp), (1 / (2 : ℝ) ^ (jwRoundPrec inp - 1)) :=
          norm_sum_le_of_le _ fun m _ => hterm_err m
      _ = (Fintype.card (ECIdentity.HalfGrid.Choices (jwLevels inp)) : ℝ) /
            (2 : ℝ) ^ (jwRoundPrec inp - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ (2 : ℝ) ^ jwLogNG inp / (2 : ℝ) ^ (jwRoundPrec inp - 1) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast card_choices_jwLevels_lt_pow inp)
            (pow_nonneg (by norm_num) _)
      _ = 1 / (2 : ℝ) ^ (inp.windowPrecM + 3) := by
          have hexp : jwRoundPrec inp - 1 = jwLogNG inp + (inp.windowPrecM + 3) := by
            unfold jwRoundPrec; omega
          have hne : (2 : ℝ) ^ jwLogNG inp ≠ 0 := pow_ne_zero _ (by norm_num)
          rw [hexp, pow_add, ← div_div, div_self hne]
  -- Combine `hres` and `hAssem_err` into `≤ 1 / 2 ^ (M + 2)` and invoke `HalfGrid.windows_error`!
  have hround_tot : ‖result - ECIdentity.HalfGrid.assembled (jwL0 inp) (jwL1 inp) (jwA inp) Z‖ ≤
      1 / (2 : ℝ) ^ (inp.windowPrecM + 2) := by
    have htri := norm_sub_le_norm_sub_add_norm_sub result
      (∑ mIdx ∈ Finset.range (jwScaleRadices inp).prod,
        toComplex (approxDoubleExt inp A_base β_base γ_base C_base b_base c_base
          (odometerDecode (jwScaleRadices inp) mIdx)))
      (ECIdentity.HalfGrid.assembled (jwL0 inp) (jwL1 inp) (jwA inp) Z)
    have hadd : (1 : ℝ) / 2 ^ (inp.windowPrecM + 3) + 1 / 2 ^ (inp.windowPrecM + 3) =
        1 / 2 ^ (inp.windowPrecM + 2) := by
      rw [show inp.windowPrecM + 3 = (inp.windowPrecM + 2) + 1 by omega, pow_succ]
      have hne : (2 : ℝ) ^ (inp.windowPrecM + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]; ring
    linarith only [htri, hres, hAssem_err, hadd]
  have hL1' : ECIdentity.HalfGrid.depth (16 * jwL0 inp) inp.massBits (8 * jwR inp * jwR inp) (Fintype.card (Fin d')) ≤ jwL1 inp := by
    rw [Fintype.card_fin]; unfold jwJGrid at hL1; exact hL1
  have hA' : ECIdentity.HalfGrid.firstDenominator (8 * jwR inp * jwR inp) (jwL1 inp) ≤ jwA inp := by
    unfold jwJGrid at hA; exact hA
  have hT' : inp.windowPrecM + inp.massBits + Fintype.card (Fin d') + 32 ≤ jwT inp := by
    rw [Fintype.card_fin]; exact hT
  have hLam' : inp.windowPrecM + inp.massBits + 5 * Fintype.card (Fin d') +
      Nat.clog 2 (Fintype.card (ECIdentity.HalfGrid.Choices (jwLevels inp))) + 32 ≤ jwLambda inp := by
    rw [Fintype.card_fin]; exact hLam
  have hR' : 16 * jwL0 inp + inp.massBits + 20 * Fintype.card (Fin d') + 32 ≤ jwR inp := by
    rw [Fintype.card_fin]; exact hR
  have hwin := ECIdentity.HalfGrid.windows_error (r := jwR inp) hw_sum hw_mass hLpos hT' hA0 hJ
    hLam' hL0 hR' hL1' hA' hAcc hround_tot
  rw [ECIdentity.HalfGrid.exact_indicator] at hwin
  have haff_iff : ∀ z : Fin inp.dim → ℤ,
      (∀ i : Fin d', a i ≤ p z i ∧ p z i < a i + L i) ↔ inp.inAffRegion z := by
    intro z
    unfold NodeInput.inAffRegion AffIntervalData.holds
    constructor
    · intro h iv hiv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hiv
      exact h ⟨idx, hidx⟩
    · intro h i
      exact h _ (List.getElem_mem i.isLt)
  have htsum_eq : (∑' z : Fin inp.dim → ℤ, if inp.inAffRegion z then w z else 0) =
      ∑' z : Fin inp.dim → ℤ, if ∀ i : Fin d', a i ≤ p z i ∧ p z i < a i + L i then w z else 0 := by
    refine tsum_congr fun z => ?_
    by_cases h : inp.inAffRegion z
    · rw [if_pos h, if_pos ((haff_iff z).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((haff_iff z).mp h'))]
  change ‖result - ∑' z : Fin inp.dim → ℤ, if inp.inAffRegion z then w z else 0‖ < _
  rw [htsum_eq]
  convert hwin using 4
  funext z; split_ifs <;> rfl

/-- **`BinaryPT.P` Theorem for `approxDoubleExt`:**
Computing one full double-extrapolation scale-choice term is in `BinaryPT.P`! -/
theorem P.approxDoubleExt {I : Type} {X : I → Tree}
    {inp : I → NodeInput}
    {A_base : ∀ i, Matrix (Fin (inp i).dim) (Fin (inp i).dim) ℚ}
    {β_base : ∀ i, Fin (inp i).dim → ℚ} {γ_base : I → ℚ}
    {C_base : ∀ i, Matrix (Fin (inp i).dim) (Fin (inp i).dim) ℚ}
    {b_base : ∀ i, Fin (inp i).dim → ℚ} {c_base : I → ℚ}
    {mDigits : I → List ℕ}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid)
    (haff : ∀ i, 0 < (inp i).affIntervals.length)
    (hA_P : P X A_base) (hβ_P : P X β_base) (hγ_P : P X γ_base)
    (hC_P : P X C_base) (hb_P : P X b_base) (hc_P : P X c_base)
    (hmD_P : P X mDigits) (hmD_lt : ∀ i (q : Fin (inp i).affIntervals.length),
      (mDigits i).getD q.val 0 < 1 + 2 * jwLevels (inp i) q)
    (hA_pd : ∀ i, ((A_base i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (hG_nn : ∀ i (x : Fin (inp i).dim → ℝ), 0 ≤ affineQuadR (A_base i) (β_base i) (γ_base i) x)
    (hG_sum : ∀ i, Summable fun z : Fin (inp i).dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR (A_base i) (β_base i) (γ_base i) (fun r => (z r : ℝ))))
    (hG_mass : ∀ i, (∑' z : Fin (inp i).dim → ℤ,
      Real.exp (-Real.pi * affineQuadR (A_base i) (β_base i) (γ_base i) (fun r => (z r : ℝ)))) ≤
        (2 : ℝ) ^ (inp i).massBits) :
    P X (fun i => approxDoubleExt (inp i) (A_base i) (β_base i) (γ_base i)
      (C_base i) (b_base i) (c_base i) (mDigits i)) := by
  obtain ⟨_, _, _, hjwLogNG, _, hjwL0, _, _, hjwL1, hjwA, _, _, _, _, hsL0, hsL1, hsLogNG⟩ :=
    P.jwParams hinp hvalid
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  have hd'_P : P X (fun i => (inp i).affIntervals.length) := (P.ni_affIntervals hinp).length
  have hsd' : Small X (fun i => (inp i).affIntervals.length) := (P.ni_affIntervals hinp).length_small
  have h2d'_P : P X (fun i => 2 ^ (inp i).affIntervals.length) := (P.const X 2).npow hd'_P hsd'
  have hs2d' : Small X (fun i => 2 ^ (inp i).affIntervals.length) :=
    hpadLen_S.mono fun i => by
      have hle : (inp i).affIntervals.length ≤ 4 * (inp i).maxGaussDim := by
        unfold NodeInput.maxGaussDim
        rw [if_neg (by have := haff i; omega)]
        dsimp only
        generalize (shortBoxSchedule (2 * (inp i).jwBoxBound)).length = ℓ
        have : 2 * (inp i).affIntervals.length ≤ 2 * (inp i).affIntervals.length * (2 * ℓ + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact (Nat.pow_le_pow_right (by decide) hle).trans (hvalid i).pad_dom_gauss
  -- Each local lemma is pinned to its folded statement with `id (α := _)`: a checker that
  -- substitutes `have`s by value would otherwise see the unfolded `(c * z.1, c * z.2)` form at
  -- every use and evaluate the big sums to compare their projections.
  have hfactP : ∀ {J : Type} {Y : J → Tree} {n : J → ℕ}, P Y n → Small Y n → P Y (fun t => factQ (n t)) :=
    fun {_J Y n} hn hsn => id (α := P Y (fun t => factQ (n t)))
      (hn.qprodRange hsn fun {_ _ _} _ _ _ hk => (hk.nadd (P.const _ 1)).qnat)
  have hsignP : ∀ {J : Type} {Y : J → Tree} {k : J → ℕ}, P Y k → P Y (fun t => signPowQ (k t)) :=
    fun {_J Y k} hk => id (α := P Y (fun t => signPowQ (k t)))
      (((hk.nmod (P.const _ 2)).eq (P.const _ 0)).ite (P.const _ (1 : ℚ)) (P.const _ (-1 : ℚ)))
  have hscalePair : ∀ {J : Type} {Y : J → Tree} {c : J → ℚ} {z : J → ℚ × ℚ},
      P Y c → P Y z → P Y (fun t => scalePairQ (c t) (z t)) :=
    fun {_J Y c z} hc hz => id (α := P Y (fun t => scalePairQ (c t) (z t)))
      ((hc.qmul hz.fst).pair (hc.qmul hz.snd))
  have hcsP : P X (fun i => choiceSignProdQ (mDigits i)) := by
    unfold choiceSignProdQ
    refine (hmD_P.map fun {_ _ _} _ _ _ hu => ?_).qprod
    exact (hu.eq (P.const _ 0)).ite (P.const _ (1 : ℚ))
      ((((hu.nsub (P.const _ 1)).nmod (P.const _ 2)).eq (P.const _ 1)).ite
        (P.const _ (-1 : ℚ)) (P.const _ (1 : ℚ)))
  -- Outer sum over `j_out ∈ range (l₀ + 1)`
  have houter : P X (fun i =>
      ∑ j_out ∈ Finset.range (jwL0 (inp i) + 1),
        scalePairQ (outerWeightQ (jwL0 (inp i)) j_out)
          (∑ i_in ∈ Finset.range (jwL1 (inp i) + 1),
            scalePairQ (omegaWeightQ (jwA (inp i)) (jwL1 (inp i)) i_in)
              (scalePairQ (negInvTwoMPowQ (jwA (inp i) + i_in) (inp i).affIntervals.length)
                (∑ eMask ∈ Finset.range (2 ^ (inp i).affIntervals.length),
                  scalePairQ (endpointSignQ (inp i).affIntervals.length eMask)
                    (JointWindowPT.evalShortBox (jwBuildSpec (inp i) (A_base i) (β_base i) (γ_base i)
                      (C_base i) (b_base i) (c_base i) (mDigits i) j_out i_in eMask)))))) := by
    refine (hjwL0.nadd (P.const X 1)).qpairSumRange hsL0.succ ?_
    intro J₁ Y₁ σ₁ hσ₁ j_out hj_lt hj_P
    have hL0₁ := hjwL0.pull hσ₁
    have hsL0₁ := hsL0.pull hσ₁
    have hsj₁ : Small Y₁ j_out := hsL0₁.succ.mono fun t => (hj_lt t).le
    have how_P : P Y₁ (fun t => outerWeightQ (jwL0 (inp (σ₁ t))) (j_out t)) := by
      unfold outerWeightQ
      have hnum : P Y₁ (fun t => ∏ i ∈ Finset.range (jwL0 (inp (σ₁ t)) + 1),
          if i = j_out t then (1 : ℚ) else -((128 * jwL0 (inp (σ₁ t)) + i : ℕ) : ℚ)) := by
        refine (hL0₁.nadd (P.const Y₁ 1)).qprodRange hsL0₁.succ fun {_ _ _} hτ _ _ hi => ?_
        exact (hi.eq (hj_P.pull hτ)).ite (P.const _ (1 : ℚ))
          (((P.const _ 128).nmul (hL0₁.pull hτ)).nadd hi).qnat.qneg
      have hsub := hL0₁.nsub hj_P
      have hssub : Small Y₁ (fun t => jwL0 (inp (σ₁ t)) - j_out t) := hsL0₁.mono fun _ => Nat.sub_le _ _
      exact hnum.qdiv ((hsignP hsub).qmul ((hfactP hj_P hsj₁).qmul (hfactP hsub hssub)))
    refine hscalePair how_P ?_
    -- Middle sum over `i_in ∈ range (l₁ + 1)`
    refine ((hjwL1.pull hσ₁).nadd (P.const Y₁ 1)).qpairSumRange (hsL1.pull hσ₁).succ ?_
    intro J₂ Y₂ σ₂ hσ₂ i_in hi_lt hi_P
    have hσ12 := hσ₁.trans hσ₂
    have hL1₂ := hjwL1.pull hσ12
    have hsL1₂ := hsL1.pull hσ12
    have hA₂ := hjwA.pull hσ12
    have hsi₂ : Small Y₂ i_in := hsL1₂.succ.mono fun t => (hi_lt t).le
    have hom_P : P Y₂ (fun t => omegaWeightQ (jwA (inp (σ₁ (σ₂ t)))) (jwL1 (inp (σ₁ (σ₂ t)))) (i_in t)) := by
      unfold omegaWeightQ
      have hsub := hL1₂.nsub hi_P
      have hssub : Small Y₂ (fun t => jwL1 (inp (σ₁ (σ₂ t))) - i_in t) := hsL1₂.mono fun _ => Nat.sub_le _ _
      have hpow : P Y₂ (fun t => ∏ _k ∈ Finset.range (jwL1 (inp (σ₁ (σ₂ t)))),
          ((jwA (inp (σ₁ (σ₂ t))) + i_in t : ℕ) : ℚ)) := by
        refine hL1₂.qprodRange hsL1₂ fun {_ _ _} hτ _ _ _ => ?_
        exact ((hA₂.pull hτ).nadd (hi_P.pull hτ)).qnat
      exact ((hsignP hsub).qmul hpow).qdiv ((hfactP hi_P hsi₂).qmul (hfactP hsub hssub))
    have hneg_P : P Y₂ (fun t => negInvTwoMPowQ (jwA (inp (σ₁ (σ₂ t))) + i_in t)
        (inp (σ₁ (σ₂ t))).affIntervals.length) := by
      unfold negInvTwoMPowQ
      refine (hd'_P.pull hσ12).qprodRange (hsd'.pull hσ12) fun {_ _ _} hτ _ _ _ => ?_
      exact ((P.const _ 1).qdiv ((P.const _ 2).qmul ((hA₂.pull hτ).nadd (hi_P.pull hτ)).qnat)).qneg
    refine hscalePair hom_P (hscalePair hneg_P ?_)
    -- Inner sum over `eMask ∈ range (2 ^ d')`
    refine (h2d'_P.pull hσ12).qpairSumRange (hs2d'.pull hσ12) ?_
    intro J₃ Y₃ σ₃ hσ₃ eMask _ he_P
    have hσ123 := hσ12.trans hσ₃
    have hes_P : P Y₃ (fun t => endpointSignQ (inp (σ₁ (σ₂ (σ₃ t)))).affIntervals.length (eMask t)) := by
      unfold endpointSignQ
      refine (hd'_P.pull hσ123).qprodRange (hsd'.pull hσ123) fun {_ _ τ} hτ k hk_lt hk_P => ?_
      have hsk : Small _ k := (hsd'.pull (hσ123.trans hτ)).mono fun t => (hk_lt t).le
      have hbit : P _ (fun t => maskBit (eMask (τ t)) (k t)) :=
        (((he_P.pull hτ).ndiv ((P.const _ 2).npow hk_P hsk)).nmod (P.const _ 2)).eq (P.const _ 1)
      exact hbit.bite (P.const _ (-1 : ℚ)) (P.const _ (1 : ℚ))
    have hF := jwBuildSpec_familyP (hinp.pull hσ123) (fun t => hvalid _) (fun t => haff _)
      (hA_P.pull hσ123) (hβ_P.pull hσ123) (hγ_P.pull hσ123)
      (hC_P.pull hσ123) (hb_P.pull hσ123) (hc_P.pull hσ123)
      (hmD_P.pull hσ123) (fun t => hmD_lt _)
      (hj_P.pull (hσ₂.trans hσ₃)) (hi_P.pull hσ₃) (fun t => Nat.lt_succ_iff.mp (hi_lt (σ₃ t)))
      he_P (fun t => hA_pd _) (fun t => hG_nn _) (fun t => hG_sum _) (fun t => hG_mass _)
    exact hscalePair hes_P (P.evalShortBox hF)
  -- Final dyadic rounding to `jwRoundPrec inp` bits!
  have hwinM_P : P X (fun i => (inp i).windowPrecM) := by
    obtain ⟨hT_P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := P.jwParams hinp hvalid
    exact ((hT_P.nsub (P.const X 32)).nsub (P.ni_affIntervals hinp).length).nsub
      (P.ni_massBoundB hinp).size |>.congr fun i => by unfold jwT NodeInput.massBits; omega
  have hrp_P : P X (fun i => jwRoundPrec (inp i)) :=
    id (α := P X (fun i => jwRoundPrec (inp i))) ((hwinM_P.nadd hjwLogNG).nadd (P.const X 4))
  have hsrp : Small X (fun i => jwRoundPrec (inp i)) := by
    have hsM : Small X (fun i => (inp i).windowPrecM) :=
      hsL0.mono fun i => by unfold jwL0 jwLambda; omega
    exact id (α := Small X (fun i => jwRoundPrec (inp i))) ((hsM.add hsLogNG).add (Small.const X 4))
  exact P_dyadicRoundPair (hscalePair hcsP houter) hrp_P hsrp

end DoubleExtrapolatePT

end Sqrt12.JointWindowPT

#print axioms Sqrt12.JointWindowPT.evalShortBox_error
#print axioms Sqrt12.JointWindowPT.P.evalShortBox
#print axioms Sqrt12.JointWindowPT.jwBuildSpec_valid
#print axioms Sqrt12.JointWindowPT.jwBuildSpec_exactSum
#print axioms Sqrt12.JointWindowPT.approxDoubleExt_sum_error
#print axioms Sqrt12.JointWindowPT.P.approxDoubleExt
