import Sqrt12.OuterBranchVMAgrees
import Sqrt12.DenomMemoVM
import Mathlib.Tactic

/-!
# Outer Branch Preparation VM — Pair Loop, Common Denominator Powering, & Full Stage A (`OuterBranchVM`)

Completes Stage A of the space-bounded outer machine over `ctx = (p, fRemOfPres B_pres)`:

1. **Section 1 — Pair Loop (`pairLoopFn`, `pairLoopFn_spaceRuns`, `pairLoopFn_agrees`):**
   - Loops `idx = 0 .. s * s - 1` (`i = idx / s, j = idx % s`): computes
     `rev_Ay[i, j] = (thetaSeries t_S (U_i * U_j)) ∘ S_t` for `i < j`, and `seriesOne` for `j ≤ i`,
     storing into `bwRevAy s i j` and preserving all earlier slots `< bwRevAy s 0 0`.
2. **Section 2 — Common Denominator Powering (`denomPowMemFn`, `denomPowMachine`, `denomPowMachine_spaceRuns`, `denomPowMachine_agrees`):**
   - Allocates `mem_den` (`seriesMemLen (s - 1) (K + 1) (3^(s - 1))`) on top of `mem_work`,
     populates `slotA, slotR, slotS, slotX i, slotY m i` and `nzGrid` from `bsi`, runs
     `DenomMemoVM.denomCommonMemoSeriesFn`, raises `colDen` to `e₀` mod `X^(K + 1)` via
     `DenomMemoVM.seriesBinPowFn`, moves `rs` across `mem_den` via `arrayRevToAux` /
     `discardArrayMachine` / `arrayRevFromAux`, and stores `D0_pow_ε` into `bwD0Pow = 2` of
     `mem_work` without modifying any other slot.
3. **Section 3 — Full Stage A (`branchPrepStageFn`, `branchPrepOnMemMachine`, `branchPrepMemFn`,
   `branchPrepMachine`, `branchPrepMachine_spec`):**
   - Combines `anchorAndColFn`, `pairLoopFn`, and `denomPowMachine` both in-place on any
     preallocated `mem_work` (`branchPrepOnMemMachine`) and standalone from `b : BranchScalarInput`
     (`branchPrepMachine`), exporting concrete polynomial time, strictly linear space, and exact
     algebraic agreement of ALL `11 + 4 * s + s * s` slots with `OuterFieldBridge.bigSphereFamily D hz₂`,
     `ECSolve.Expand.pathBases`, `Project.weight`, and `ExplicitDenom.denomCommon`.
-/

namespace Sqrt12.OuterBranchVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness ECIdentity.TateAddition ECIdentity.NodalDet
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.ChartSeedLinear Sqrt12.ChartLiftVM
open Sqrt12.DenomMemoVM Sqrt12.ExplicitDenom Sqrt12.CurveSetupPT
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2 Sqrt12.OuterBranchVMAgrees

/-! ## Section 0: Shared `BinaryPT.P` & Width Helpers -/

section SharedHelpers

structure BsiP {I : Type} (X : I → Tree) (b : I → BranchScalarInput) : Prop where
  p : P X (fun i => (b i).p)
  s : P X (fun i => (b i).s)
  K_deg : P X (fun i => (b i).K_deg)
  e₀ : P X (fun i => (b i).e₀)
  fRem : P X (fun i => (b i).fRem)
  aDst : P X (fun i => (b i).aDst)
  rDst : P X (fun i => (b i).rDst)
  sDst : P X (fun i => (b i).sDst)
  a0 : P X (fun i => (b i).a0)
  r0 : P X (fun i => (b i).r0)
  s0 : P X (fun i => (b i).s0)
  epsBits : P X (fun i => (b i).epsBits)
  xDst : P X (fun i => (b i).xDst)
  x0 : P X (fun i => (b i).x0)
  ordT : P X (fun i => (b i).ordT)
  ordF : P X (fun i => (b i).ordF)
  ordU0T : P X (fun i => (b i).ordU0T)
  ordU0F : P X (fun i => (b i).ordU0F)
  nzGrid : P X (fun i => (b i).nzGrid)

lemma bsiP {I : Type} {X : I → Tree} {b : I → BranchScalarInput} (hb : P X b) : BsiP X b :=
  let r := hb.raw
  { p := P.of_raw r.left.left.left
    s := P.of_raw r.left.left.right.right.left
    K_deg := P.of_raw r.left.left.right.right.right.left
    e₀ := P.of_raw r.left.left.right.right.right.right
    fRem := P.of_raw r.left.right.left
    aDst := P.of_raw r.left.right.right.left
    rDst := P.of_raw r.left.right.right.right.left
    sDst := P.of_raw r.left.right.right.right.right.left
    a0 := P.of_raw r.left.right.right.right.right.right.left
    r0 := P.of_raw r.left.right.right.right.right.right.right.left
    s0 := P.of_raw r.left.right.right.right.right.right.right.right
    epsBits := P.of_raw r.right.left.right.right.right.right
    xDst := P.of_raw r.right.right.left.left
    x0 := P.of_raw r.right.right.left.right.right.left
    ordT := P.of_raw r.right.right.right.left.left
    ordF := P.of_raw r.right.right.right.left.right.left
    ordU0T := P.of_raw r.right.right.right.left.right.right.left
    ordU0F := P.of_raw r.right.right.right.left.right.right.right.left
    nzGrid := P.of_raw r.right.right.right.right.right }

lemma ms_aos {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (h59 : AoS59 F) (hrel : Realizes F deg) (hdeg : deg ≤ 4 := by decide) :
    MemStep (doAoS (α := α) F) :=
  MemStep.aos h59.vp h59.k59 hrel hdeg

lemma list_length_le_encode_width {α : Type} [Pack α] (xs : List α) :
    xs.length ≤ (encode xs).width := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    change xs.length + 1 ≤ (Tree.pair (encode x) (encode xs)).width
    simp only [Tree.width]
    have hx : 1 ≤ (encode x).width := by cases encode x <;> simp [Tree.width]
    omega

lemma bsi_nzGrid_len_le_width (b : BranchScalarInput) :
    b.nzGrid.length ≤ (encode b).width := by
  have h1 := list_length_le_encode_width b.nzGrid
  change b.nzGrid.length ≤ _
  have h2 : (encode b.nzGrid).width ≤ (encode b).width := by
    change (encode b.nzGrid).width ≤ (Tree.pair _ (Tree.pair _ (Tree.pair _ (Tree.pair _ (Tree.pair _ (encode b.nzGrid)))))).width
    simp only [Tree.width]; omega
  omega

lemma nat_size_le_self (n : ℕ) : n.size ≤ n := by
  cases n with
  | zero => simp
  | succ m => exact Nat.size_le.mpr (by have := Nat.lt_two_pow_self (n := m + 1); omega)

lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma arrayBits_rows_le {ctx : RingCtx} {L : ℕ} {rs : List Row}
    (hlen : rs.length = L) (hval : ∀ r ∈ rs, ValidRow ctx r) :
    (arrayBits (rs.map encode)).length ≤ arrayWidthBound ctx L := by
  have h := OuterVMKit.arrayBits_length_le (rs.map encode) (rowWidthBound ctx) fun t ht => by
    rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hval r hr)
  rw [List.length_map, hlen] at h; exact h

/-- `AoS59` for `seriesBinPowFn` whenever `eReg ∉ {0, 1, 4, 5, 9}`. -/
lemma aos59_seriesBinPow (dst src base tmp mulScr eReg : ℕ)
    (he4 : eReg ≠ 4) (he5 : eReg ≠ 5) (he9 : eReg ≠ 9) :
    AoS59 (seriesBinPowFn dst src base tmp mulScr eReg) := by
  have hstep : AoS59 (seriesBinPowStepFn dst base tmp mulScr eReg) := by
    unfold seriesBinPowStepFn
    have hmul := (aos59_runScan 1 dst tmp 0).rcomp (aos59_seriesMul tmp dst base mulScr)
    have hsq := (aos59_runScan 1 base tmp 0).rcomp (aos59_seriesMul tmp base base mulScr)
    have hdiv : AoS59 (fun st => (div2IRegFn eReg st.1, st.2)) :=
      ⟨validPres_div2IReg eReg he4, fun _ _ _ c _ hv =>
        ⟨getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) he5.symm,
         getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) he9.symm⟩⟩
    have hite : AoS59 (fun st => if decide (getIReg st.1 eReg % 2 = 1) then
        ((runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)) st else st) :=
      ⟨fun ctx L B c rs hv => by dsimp only; split_ifs; exact hmul.vp ctx L B c rs hv; exact hv,
       fun ctx L B c rs hv => by dsimp only; split_ifs; exact hmul.k59 ctx L B c rs hv; exact ⟨rfl, rfl⟩⟩
    exact hdiv.rcomp (hsq.rcomp hite)
  have hinit : AoS59 ((runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)) :=
    (aos59_runScan 18 dst 1 0).rcomp (aos59_runScan 1 base src 0)
  refine ⟨validPres_seriesBinPow dst src base tmp mulScr eReg he4, fun ctx L B c rs hv => ?_⟩
  unfold seriesBinPowFn; dsimp only
  have hv0 := hinit.vp ctx L B c rs hv
  obtain ⟨h50, h90⟩ := hinit.k59 ctx L B c rs hv
  set st0 := ((runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)) (c, rs)
  have hiter : ∀ n, ValidState ctx L B ((seriesBinPowStepFn dst base tmp mulScr eReg)^[n] st0).1
        ((seriesBinPowStepFn dst base tmp mulScr eReg)^[n] st0).2 ∧
      getIReg ((seriesBinPowStepFn dst base tmp mulScr eReg)^[n] st0).1 5 = getIReg st0.1 5 ∧
      getIReg ((seriesBinPowStepFn dst base tmp mulScr eReg)^[n] st0).1 9 = getIReg st0.1 9 := by
    intro n; induction n with
    | zero => exact ⟨hv0, rfl, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨a, b⟩ := hstep.k59 ctx L B _ _ ih.1
      exact ⟨hstep.vp ctx L B _ _ ih.1, a.trans ih.2.1, b.trans ih.2.2⟩
  obtain ⟨_, a, b⟩ := hiter (binSteps (getIReg st0.1 eReg))
  exact ⟨a.trans h50, b.trans h90⟩

end SharedHelpers

/-! ## Section 1: Pair Loop (`pairLoopFn`, `pairLoopFn_spaceRuns`, `pairLoopFn_agrees`) -/

section PairLoop

/-- Small control state `(bsi, idx)` for `idx = 0 .. s * s - 1` (`i = idx / s, j = idx % s`). -/
abbrev PairLoopSmall := BranchScalarInput × ℕ

/-- Upper-triangular (`i < j`) body computing `(thetaSeries t_S (U_i * U_j)) ∘ S_t` into `bwRevAy s i j`. -/
def pairBodyTrueFn : PairLoopSmall × MemState → PairLoopSmall × MemState :=
  runMemSteps
    [ loadMemToColFn 0 (fun _ : PairLoopSmall => bwTS),
      loadMemToColFn 1 (fun q : PairLoopSmall => bwU (q.2 / q.1.s)),
      loadMemToColFn 2 (fun q : PairLoopSmall => bwU (q.2 % q.1.s)),
      loadMemToColFn 3 (fun q : PairLoopSmall => bwUInv q.1.s (q.2 / q.1.s)),
      loadMemToColFn 4 (fun q : PairLoopSmall => bwUInv q.1.s (q.2 % q.1.s)),
      doAoS (seriesMulFn 5 1 2 15),
      doAoS (seriesMulFn 6 3 4 15),
      doAoS (thetaTruncFn 7 0 5 6),
      loadMemToColFn 1 (fun _ : PairLoopSmall => bwSt),
      doAoS (seriesCompFn 2 7 1 11 12),
      storeColToMemFn 2 (fun q : PairLoopSmall => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) ]

/-- Lower-triangular + diagonal (`j ≤ i`) body writing `seriesOne` into `bwRevAy s i j`. -/
def pairBodyFalseFn : PairLoopSmall × MemState → PairLoopSmall × MemState :=
  runMemSteps
    [ doAoS (runScanFn 18 2 1 0),
      storeColToMemFn 2 (fun q : PairLoopSmall => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) ]

/-- Conditional pair body for `(i, j) = (idx / s, idx % s)`. -/
def pairBodyFn (p : PairLoopSmall × MemState) : PairLoopSmall × MemState :=
  if decide (p.1.2 / p.1.1.s < p.1.2 % p.1.1.s) then pairBodyTrueFn p else pairBodyFalseFn p

/-- One iteration of the pair loop (clamped `idx := min (idx + 1) (s * s)`). -/
def pairStepFn : PairLoopSmall × MemState → PairLoopSmall × MemState :=
  runMemSteps
    [ pairBodyFn,
      fun p => ((p.1.1, min (p.1.2 + 1) (p.1.1.s * p.1.1.s)), p.2) ]

/-- Full pair loop running `b.s * b.s` iterations starting from `idx = 0`. -/
def pairLoopFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  let res := pairStepFn^[p.1.s * p.1.s] ((p.1, 0), p.2)
  (res.1.1, res.2)

lemma memStep_pairBodyTrue : MemStep pairBodyTrueFn := by
  unfold pairBodyTrueFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hq := P.input (fun q : PairLoopSmall => encode q)
  have hs := (bsiP hq.fst).s
  have hidx := hq.snd
  have hi := hidx.ndiv hs
  have hj := hidx.nmod hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.load 0 (P.const _ bwTS)
  · exact MemStep.load 1 ((P.const _ 11).nadd hi)
  · exact MemStep.load 2 ((P.const _ 11).nadd hj)
  · exact MemStep.load 3 (((P.const _ 11).nadd hs).nadd hi)
  · exact MemStep.load 4 (((P.const _ 11).nadd hs).nadd hj)
  · exact ms_aos (aos59_seriesMul 5 1 2 15) (realizes_seriesMul 5 1 2 15)
  · exact ms_aos (aos59_seriesMul 6 3 4 15) (realizes_seriesMul 6 3 4 15)
  · exact ms_aos (aos59_thetaTrunc 7 0 5 6) (realizes_thetaTrunc 7 0 5 6)
  · exact MemStep.load 1 (P.const _ bwSt)
  · exact ms_aos (aos59_seriesComp 2 7 1 11 12) (realizes_seriesComp 2 7 1 11 12)
  · exact MemStep.store 2 ((((P.const _ 11).nadd ((P.const _ 4).nmul hs)).nadd (hi.nmul hs)).nadd hj)

lemma memStep_pairBodyFalse : MemStep pairBodyFalseFn := by
  unfold pairBodyFalseFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hq := P.input (fun q : PairLoopSmall => encode q)
  have hs := (bsiP hq.fst).s
  have hi := hq.snd.ndiv hs
  have hj := hq.snd.nmod hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ms_aos (aos59_runScan 18 2 1 0) (Realizes.runScan 18 2 1 0)
  · exact MemStep.store 2 ((((P.const _ 11).nadd ((P.const _ 4).nmul hs)).nadd (hi.nmul hs)).nadd hj)

lemma memStep_pairBody : MemStep pairBodyFn := by
  have hp := P.input (fun p : PairLoopSmall × Ctrl => encode p)
  have hs := (bsiP hp.fst.fst).s
  have hcond : P (fun p : PairLoopSmall × Ctrl => encode p) (fun p => decide (p.1.2 / p.1.1.s < p.1.2 % p.1.1.s)) :=
    (hp.fst.snd.ndiv hs).nlt (hp.fst.snd.nmod hs)
  exact MemStep.ite hcond memStep_pairBodyTrue memStep_pairBodyFalse

lemma pairBodyFn_fst (p : PairLoopSmall × MemState) : (pairBodyFn p).1 = p.1 := by
  have hT : ∀ q, (pairBodyTrueFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hF : ∀ q, (pairBodyFalseFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl
  unfold pairBodyFn; split_ifs
  · exact hT p
  · exact hF p

/-- Full `SpaceRuns` for `pairLoopFn` (valid whenever `(encode b).width ≤ Wx` and `b.s ≤ Wx`)! -/
theorem pairLoopFn_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        let res := pairLoopFn (b, st)
        SpaceRuns M
          (smallMemStore b st s u)
          (smallMemStore res.1 res.2 s u)
          (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
            C * (D_unit ctx B + Wx + 2) ^ k) := by
  have hp := P.input (fun p : PairLoopSmall × Ctrl => encode p)
  have hs_P := (bsiP hp.fst.fst).s
  have hss_P := hs_P.nmul hs_P
  have hinc_rel : SmallMemRealizes (fun p : PairLoopSmall × MemState =>
      ((p.1.1, min (p.1.2 + 1) (p.1.1.s * p.1.1.s)), p.2)) :=
    SmallMemRealizes.ofPT (f := fun p : PairLoopSmall × Ctrl => ((p.1.1, min (p.1.2 + 1) (p.1.1.s * p.1.1.s)), p.2))
      ((hp.fst.fst.pair (P_nmin (hp.fst.snd.nadd (P.const _ 1)) hss_P)).pair hp.snd)
  have hstep_rel : SmallMemRealizes pairStepFn := by
    have hseq := memStep_pairBody.rel.seq memStep_pairBody.vp hinc_rel
    exact hseq
  have hcond_lt : P (fun p : PairLoopSmall × Ctrl => encode p) (fun p => decide (p.1.2 < p.1.1.s * p.1.1.s)) :=
    hp.fst.snd.nlt hss_P
  obtain ⟨M_c, k_c, hMc⟩ := P_spaceRuns_tight (X := fun p : PairLoopSmall × Ctrl => encode p)
    (f := fun p => (decide (p.1.2 < p.1.1.s * p.1.1.s), p)) (hcond_lt.pair hp)
  obtain ⟨M_b, C_b, k_b, hMb⟩ := hstep_rel
  have hwrap_P : P (fun p : BranchScalarInput × Ctrl => encode p)
      (fun p => ((p.1, (0 : ℕ)), p.2)) := ((P.input _).fst.pair (P.const _ 0)).pair (P.input _).snd
  have hunwrap_P : P (fun p : PairLoopSmall × Ctrl => encode p)
      (fun p => (p.1.1, p.2)) := hp.fst.fst.pair hp.snd
  obtain ⟨M_w, k_w, hMw⟩ := P_spaceRuns_tight (X := fun p : BranchScalarInput × Ctrl => encode p) hwrap_P
  obtain ⟨M_u, k_u, hMu⟩ := P_spaceRuns_tight (X := fun p : PairLoopSmall × Ctrl => encode p) hunwrap_P
  let kMax := max (max k_c k_b) (max k_w k_u) + 2
  refine ⟨M_w.seq ((ctrlWhile M_c M_b).seq M_u),
    100 * 4 ^ kMax + 4 ^ kMax * C_b + 100, kMax + 2,
    fun ctx L B Mlen Wx b st s u hv hwb hbs => ?_⟩
  let Wx' : ℕ := 3 * Wx + 6
  have hD_pos : 1 ≤ D_unit ctx B := by unfold D_unit; omega
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hbase'_le : D_unit ctx B + Wx' + 3 ≤ 4 * (D_unit ctx B + Wx + 2) := by dsimp only [Wx']; omega
  have hpow4 : ∀ e ≤ kMax, (D_unit ctx B + Wx' + 3) ^ e ≤ 4 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax := by
    intro e he
    calc (D_unit ctx B + Wx' + 3) ^ e
        ≤ (4 * (D_unit ctx B + Wx + 2)) ^ e := Nat.pow_le_pow_left hbase'_le e
      _ = 4 ^ e * (D_unit ctx B + Wx + 2) ^ e := mul_pow 4 _ e
      _ ≤ 4 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (Nat.pow_le_pow_right hbase_pos he)
  have hpow3 : ∀ e ≤ kMax, (D_unit ctx B + Wx' + 2) ^ e ≤ 4 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans (hpow4 e he)
  have hw_idx_le : ∀ j ≤ b.s * b.s, (encode (b, j)).width ≤ Wx' := fun j hj => by
    change (encode b).width + (encode j).width + 1 ≤ 3 * Wx + 6
    rw [width_encode_nat]
    have hsz : j.size ≤ 2 * b.s := by
      have h1 := Nat.size_le_size hj
      have h2 := nat_size_mul_le b.s b.s
      have h3 := nat_size_le_self b.s
      omega
    omega
  have hiter : ∀ j ≤ b.s * b.s,
      (pairStepFn^[j] ((b, 0), st)).1 = (b, j) ∧
      ValidMemState ctx L B Mlen (pairStepFn^[j] ((b, 0), st)).2 ∧
      (encode (pairStepFn^[j] ((b, 0), st)).1).width ≤ Wx' := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, hv, hw_idx_le 0 (Nat.zero_le _)⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      rcases heq : pairStepFn^[j] ((b, 0), st) with ⟨q, stj⟩
      rw [heq] at h1 h2 h3; dsimp only at h1 h2 h3; subst h1
      have hpb := memStep_pairBody.vp ctx L B Mlen Wx' (b, j) stj h2 h3
      have hfst_pb := pairBodyFn_fst ((b, j), stj)
      have hstep_eq : pairStepFn ((b, j), stj) = ((b, j + 1), (pairBodyFn ((b, j), stj)).2) := by
        unfold pairStepFn; simp only [runMemSteps_cons, runMemSteps_nil, hfst_pb, Nat.min_eq_left hj]
      rw [hstep_eq]
      exact ⟨rfl, hpb.1, hw_idx_le (j + 1) hj⟩
  let tail0 := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
  let B0 := (D_unit ctx B + Wx + 2) ^ kMax
  have hB0_ge : D_unit ctx B + Wx + 2 ≤ B0 := Nat.le_self_pow (by dsimp only [kMax]; omega) _
  let W_big := arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
    (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_rs0 := arrayBits_rows_le hv.1.2.1 hv.1.2.2
  have hw_mem0 := arrayBits_mem_length_le hv.2.1 hv.2.2.1
  have hWrap : SpaceRuns M_w (smallMemStore b st s u) (smallMemStore (b, (0 : ℕ)) st s u)
      (4 ^ kMax * B0) W_big := by
    have hw_c := width_encode_ctrl_le hv.1.1
    have hwp : (encode (b, st.1)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode b).width + (encode st.1).width + 1 + 2 ≤ _; dsimp only [Wx']; omega
    have hpow := (Nat.pow_le_pow_left hwp k_w).trans (hpow4 k_w (by dsimp only [kMax]; omega))
    refine (hMw (b, st.1) tail0 u).mono hpow ?_
    dsimp only [tail0, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (b, st.1)).width ≤ 8 * B0 := by omega
    have h2 : 2 * ((encode (b, st.1)).width + 2) ^ k_w ≤ 2 * 4 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (4 ^ kMax * B0) at this; linarith
    have h3 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
        50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 4 ^ kMax * B0 ≤ 50 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  let cs : ℕ → PairLoopSmall × Ctrl := fun j =>
    ((pairStepFn^[j] ((b, 0), st)).1, (pairStepFn^[j] ((b, 0), st)).2.1)
  let rests : ℕ → Word := fun j =>
    arrayBits ((pairStepFn^[j] ((b, 0), st)).2.2.1.map encode) ++
      (arrayBits ((pairStepFn^[j] ((b, 0), st)).2.2.2.map encode) ++ s)
  have hCond_runs : ∀ j ≤ b.s * b.s, SpaceRuns M_c (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (decide ((cs j).1.2 < (cs j).1.1.s * (cs j).1.1.s), cs j)).bits ++ rests j) u)
      (4 ^ kMax * B0) W_big := fun j hj => by
    obtain ⟨_, hvj, hwj⟩ := hiter j hj
    have hw_c := width_encode_ctrl_le hvj.1.1
    have hwp : (encode (cs j)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode (pairStepFn^[j] ((b, 0), st)).1).width + (encode (pairStepFn^[j] ((b, 0), st)).2.1).width + 1 + 2 ≤ _; omega
    have hpow := (Nat.pow_le_pow_left hwp k_c).trans (hpow4 k_c (by dsimp only [kMax]; omega))
    have hw_rs := arrayBits_rows_le hvj.1.2.1 hvj.1.2.2
    have hw_mem := arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
    refine (hMc (cs j) (rests j) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs j)).width ≤ 8 * B0 := by omega
    have h2 : 2 * ((encode (cs j)).width + 2) ^ k_c ≤ 2 * 4 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (4 ^ kMax * B0) at this; linarith
    have h3 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
        50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 4 ^ kMax * B0 ≤ 50 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBody_runs : ∀ j < b.s * b.s, SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
      (4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) W_big := fun j hj => by
    obtain ⟨_, hvj, hwj⟩ := hiter j hj.le
    have hpow := hpow3 k_b (by dsimp only [kMax]; omega)
    have hr := hMb ctx L B Mlen Wx' (pairStepFn^[j] ((b, 0), st)).1 (pairStepFn^[j] ((b, 0), st)).2 s u hvj hwj
    have hnext : pairStepFn ((pairStepFn^[j] ((b, 0), st)).1, (pairStepFn^[j] ((b, 0), st)).2) =
        pairStepFn^[j + 1] ((b, 0), st) := by rw [Function.iterate_succ_apply']
    rw [hnext] at hr
    refine hr.mono ?_ ?_
    · calc C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx' + 2) ^ k_b
          ≤ C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (4 ^ kMax * B0) := Nat.mul_le_mul_left _ hpow
        _ = 4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
    · dsimp only [W_big]
      have h1 : C_b * (D_unit ctx B + Wx' + 2) ^ k_b ≤ 4 ^ kMax * C_b * B0 := by
        calc C_b * (D_unit ctx B + Wx' + 2) ^ k_b ≤ C_b * (4 ^ kMax * B0) := Nat.mul_le_mul_left _ hpow
          _ = 4 ^ kMax * C_b * B0 := by ring
      have h2 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
          50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
      omega
  have hWhile := ctrlWhile_space M_c M_b (fun p : PairLoopSmall × Ctrl => decide (p.1.2 < p.1.1.s * p.1.1.s))
    cs rests u (b.s * b.s) _ _ W_big
    (fun j hj => by simp [cs, (hiter j hj.le).1, hj])
    (by simp [cs, (hiter (b.s * b.s) le_rfl).1])
    hCond_runs hBody_runs
  have hUnwrap : SpaceRuns M_u (io ((encode (cs (b.s * b.s))).bits ++ rests (b.s * b.s)) u)
      (smallMemStore (pairLoopFn (b, st)).1 (pairLoopFn (b, st)).2 s u)
      (4 ^ kMax * B0) W_big := by
    obtain ⟨_, hvf, hwf⟩ := hiter (b.s * b.s) le_rfl
    have hw_c := width_encode_ctrl_le hvf.1.1
    have hwp : (encode (cs (b.s * b.s))).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode (pairStepFn^[b.s * b.s] ((b, 0), st)).1).width + (encode (pairStepFn^[b.s * b.s] ((b, 0), st)).2.1).width + 1 + 2 ≤ _
      omega
    have hpow := (Nat.pow_le_pow_left hwp k_u).trans (hpow4 k_u (by dsimp only [kMax]; omega))
    have hw_rs := arrayBits_rows_le hvf.1.2.1 hvf.1.2.2
    have hw_mem := arrayBits_mem_length_le hvf.2.1 hvf.2.2.1
    refine (hMu (cs (b.s * b.s)) (rests (b.s * b.s)) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs (b.s * b.s))).width ≤ 8 * B0 := by omega
    have h2 : 2 * ((encode (cs (b.s * b.s))).width + 2) ^ k_u ≤ 2 * 4 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (4 ^ kMax * B0) at this; linarith
    have h3 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
        50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 4 ^ kMax * B0 ≤ 50 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hAll := seq_space hWrap (seq_space hWhile hUnwrap)
  have hfac : 1 ≤ (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L); omega
  refine hAll.mono ?_ ?_
  · have hB0_pos : 1 ≤ B0 := Nat.one_le_pow _ _ hbase_pos
    have hstep_le :
        4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 + 4 ^ kMax * B0 + 6 ≤
        (10 * 4 ^ kMax + 4 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
      have h1 : 4 ^ kMax * B0 + 6 ≤ (10 * 4 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
        have ha : 4 ^ kMax * B0 + 6 ≤ (10 * 4 ^ kMax + 10) * B0 := by
          have : (10 * 4 ^ kMax + 10) * B0 = 10 * 4 ^ kMax * B0 + 10 * B0 := by ring
          have : 4 ^ kMax * B0 ≤ 10 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
          omega
        calc 4 ^ kMax * B0 + 6 ≤ ((10 * 4 ^ kMax + 10) * 1) * B0 := by rwa [mul_one]
          _ ≤ ((10 * 4 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * B0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have h2 : (10 * 4 ^ kMax + 4 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 =
          (10 * 4 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 +
          4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
      omega
    have htot_le :
        4 ^ kMax * B0 + (b.s * b.s * (4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 +
          4 ^ kMax * B0 + 6) + 4 ^ kMax * B0 + 4 + 4 ^ kMax * B0) ≤
        (b.s * b.s + 1) * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) := by
      have hm := Nat.mul_le_mul_left (b.s * b.s) hstep_le
      have hm2 : b.s * b.s * ((10 * 4 ^ kMax + 4 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) ≤
          b.s * b.s * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have hrem : 3 * (4 ^ kMax * B0) + 4 ≤
          (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
        have ha : 3 * (4 ^ kMax * B0) + 4 ≤ (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * B0 := by
          have : (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * B0 =
              100 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 100 * B0 := by ring
          have : 3 * (4 ^ kMax * B0) ≤ 100 * 4 ^ kMax * B0 := by
            calc 3 * (4 ^ kMax * B0) = (3 * 4 ^ kMax) * B0 := by ring
              _ ≤ (100 * 4 ^ kMax) * B0 := Nat.mul_le_mul_right _ (by omega)
              _ = 100 * 4 ^ kMax * B0 := by ring
          omega
        calc 3 * (4 ^ kMax * B0) + 4 ≤ ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * 1) * B0 := by rwa [mul_one]
          _ ≤ ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * B0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have hmul_s : (b.s * b.s + 1) * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) =
          b.s * b.s * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) +
          (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
      omega
    have hbs1 : b.s * b.s + 1 ≤ (D_unit ctx B + Wx + 2) ^ 2 := by nlinarith
    calc _ ≤ (D_unit ctx B + Wx + 2) ^ 2 *
            ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) :=
            htot_le.trans (Nat.mul_le_mul_right _ hbs1)
      _ = (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by
            dsimp only [B0]; rw [pow_add]; ring
  · dsimp only [W_big, B0]
    have hpow_inc : (D_unit ctx B + Wx + 2) ^ kMax ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 2) :=
      Nat.pow_le_pow_right hbase_pos (by omega)
    have h1 := Nat.mul_le_mul_left (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) hpow_inc
    have h2 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) + 4 ≤
        (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by
      have hge1 : 1 ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 2) := Nat.one_le_pow _ _ hbase_pos
      have heq : (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) =
          (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) +
          (50 * 4 ^ kMax + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by ring
      have : 4 ≤ (50 * 4 ^ kMax + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) :=
        le_trans (by omega) (Nat.mul_le_mul_left _ hge1)
      omega
    omega

set_option maxHeartbeats 1200000 in
/-- **Exact algebraic agreement of `pairLoopFn`**:
populates every `bwRevAy b.s i.val j.val` with `seriesComp (truncSeries K (pb.y i j).val) S_tr`
(i.e. `if i < j then seriesComp (truncSeries K (thetaSeries M.t (P.arg hs i * P.arg hs j))) S_tr else seriesOne`),
and preserves every slot `< 11 + 4 * b.s` (all anchor & column slots)! -/
theorem pairLoopFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hmTS : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwTS st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
    (hmSt : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwSt st.2.2 =
      seriesRev (truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
        (PowerSeries.coeff 1 ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)⁻¹)
    (hmU : ∀ i : Fin (mkBranchScalarInput D εIdx).s,
      memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K (bwU i.val) st.2.2 =
        truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).arg
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)) i).val)
    (hmUInv : ∀ i : Fin (mkBranchScalarInput D εIdx).s,
      memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K
        (bwUInv (mkBranchScalarInput D εIdx).s i.val) st.2.2 =
        truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).arg
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)) i)⁻¹.val) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let res := pairLoopFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    (∀ i j : Fin b.s,
      memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) res.2.2.2 =
        seriesComp (truncSeries K (pb.y i j).val) S_tr) ∧
    (∀ sl < 11 + 4 * b.s, memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε P hs M pb S_tr res
  let fLift := ctxPoly ctx.1 ctx.2
  obtain ⟨_, hm, _, hs_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  have hS0 : S_tr ⟨0, Nat.succ_pos K⟩ = 0 := seriesRevAux_zero _ _ K
  have hcomp_one : seriesComp (truncSeries K (1 : PowerSeries _)) S_tr = seriesOne := by
    have h1 : (1 : PowerSeries (AdjoinRoot (ctxPoly (Primary.projected D.val.val).1.presentation.p
        (fRemOfPres (Primary.projected D.val.val).1.presentation)))) = PowerSeries.C 1 :=
      (map_one PowerSeries.C).symm
    rw [h1, seriesComp_trunc_eq_subst (PowerSeries.C 1) S_tr hS0, PowerSeries.subst_C,
      map_one MvPowerSeries.C, ← seriesOne_eq_truncSeries_one]
  -- Single-step exactness for `idx < b.s * b.s`:
  have hbody : ∀ (idx : ℕ) (hidx : idx < b.s * b.s) (st0 : MemState),
      ValidMemState ctx (K + 1) B Mlen st0 →
      ctrlMemCap st0.1 = ctrlMemCap st.1 →
      (∀ sl < 11 + 4 * b.s, memSeriesTrunc ctx K sl st0.2.2 = memSeriesTrunc ctx K sl st.2.2) →
      let i : Fin b.s := ⟨idx / b.s, Nat.div_lt_of_lt_mul hidx⟩
      let j : Fin b.s := ⟨idx % b.s, Nat.mod_lt idx hs_pos⟩
      let r := pairBodyFn ((b, idx), st0)
      r.1 = (b, idx) ∧
      ValidMemState ctx (K + 1) B Mlen r.2 ∧
      ctrlMemCap r.2.1 = ctrlMemCap st.1 ∧
      memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) r.2.2.2 =
        seriesComp (truncSeries K (pb.y i j).val) S_tr ∧
      (∀ sl < branchWorkSlots b.s, sl ≠ bwRevAy b.s i.val j.val →
        memSeriesTrunc ctx K sl r.2.2.2 = memSeriesTrunc ctx K sl st0.2.2) := by
    intro idx hidx st0 hv0 hcap0 hpre0 i j
    have hay_b := (slot_mul_le_work (bwRevAy_lt_work i.isLt j.isLt)).trans hMlen
    have hay_c : (bwRevAy b.s i.val j.val + 1) * (K + 1) ≤ ctrlMemCap st0.1 :=
      (slot_mul_le_work (bwRevAy_lt_work i.isLt j.isLt)).trans (by rw [hcap0]; exact hCap)
    unfold pairBodyFn
    by_cases hij : i.val < j.val
    · have hcond : decide (idx / b.s < idx % b.s) = true := decide_eq_true hij
      simp only [hcond, ↓reduceIte]
      have hts_b := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hMlen
      have hst_b := (slot_mul_le_work (bw_lt_work bwSt (by decide))).trans hMlen
      have hui_b := (slot_mul_le_work (bwU_lt_work i.isLt)).trans hMlen
      have huj_b := (slot_mul_le_work (bwU_lt_work j.isLt)).trans hMlen
      have huvi_b := (slot_mul_le_work (bwUInv_lt_work i.isLt)).trans hMlen
      have huvj_b := (slot_mul_le_work (bwUInv_lt_work j.isLt)).trans hMlen
      have hts_c : (bwTS + 1) * (K + 1) ≤ ctrlMemCap st0.1 := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans (by rw [hcap0]; exact hCap)
      have hst_c : (bwSt + 1) * (K + 1) ≤ ctrlMemCap st0.1 := (slot_mul_le_work (bw_lt_work bwSt (by decide))).trans (by rw [hcap0]; exact hCap)
      have hui_c : (bwU i.val + 1) * (K + 1) ≤ ctrlMemCap st0.1 := (slot_mul_le_work (bwU_lt_work i.isLt)).trans (by rw [hcap0]; exact hCap)
      have huj_c : (bwU j.val + 1) * (K + 1) ≤ ctrlMemCap st0.1 := (slot_mul_le_work (bwU_lt_work j.isLt)).trans (by rw [hcap0]; exact hCap)
      have huvi_c : (bwUInv b.s i.val + 1) * (K + 1) ≤ ctrlMemCap st0.1 := (slot_mul_le_work (bwUInv_lt_work i.isLt)).trans (by rw [hcap0]; exact hCap)
      have huvj_c : (bwUInv b.s j.val + 1) * (K + 1) ≤ ctrlMemCap st0.1 := (slot_mul_le_work (bwUInv_lt_work j.isLt)).trans (by rw [hcap0]; exact hCap)
      rcases e1 : loadMemToColFn 0 (fun _ : PairLoopSmall => bwTS) ((b, idx), st0) with ⟨x1, s1⟩
      have hst1 := step_loadCol (x := (b, idx)) (col := 0) (slotFn := fun _ : PairLoopSmall => bwTS) hv0 (by unfold numSlots; omega) hts_b hts_c
      dsimp only at hst1; rw [e1] at hst1
      obtain ⟨rfl, hv1, hm1, hc1, hrd1, _⟩ := hst1
      rcases e2 : loadMemToColFn 1 (fun q : PairLoopSmall => bwU (q.2 / q.1.s)) ((b, idx), s1) with ⟨x2, s2⟩
      have hst2 := step_loadCol (x := (b, idx)) (col := 1) (slotFn := fun q : PairLoopSmall => bwU (q.2 / q.1.s)) hv1 (by unfold numSlots; omega) hui_b
        (by rw [hc1]; exact hui_c)
      dsimp only at hst2; rw [e2] at hst2
      obtain ⟨rfl, hv2, hm2, hc2, hrd2, hoth2⟩ := hst2
      rcases e3 : loadMemToColFn 2 (fun q : PairLoopSmall => bwU (q.2 % q.1.s)) ((b, idx), s2) with ⟨x3, s3⟩
      have hst3 := step_loadCol (x := (b, idx)) (col := 2) (slotFn := fun q : PairLoopSmall => bwU (q.2 % q.1.s)) hv2 (by unfold numSlots; omega) huj_b
        (by rw [hc2, hc1]; exact huj_c)
      dsimp only at hst3; rw [e3] at hst3
      obtain ⟨rfl, hv3, hm3, hc3, hrd3, hoth3⟩ := hst3
      rcases e4 : loadMemToColFn 3 (fun q : PairLoopSmall => bwUInv q.1.s (q.2 / q.1.s)) ((b, idx), s3) with ⟨x4, s4⟩
      have hst4 := step_loadCol (x := (b, idx)) (col := 3) (slotFn := fun q : PairLoopSmall => bwUInv q.1.s (q.2 / q.1.s)) hv3 (by unfold numSlots; omega) huvi_b
        (by rw [hc3, hc2, hc1]; exact huvi_c)
      dsimp only at hst4; rw [e4] at hst4
      obtain ⟨rfl, hv4, hm4, hc4, hrd4, hoth4⟩ := hst4
      rcases e5 : loadMemToColFn 4 (fun q : PairLoopSmall => bwUInv q.1.s (q.2 % q.1.s)) ((b, idx), s4) with ⟨x5, s5⟩
      have hst5 := step_loadCol (x := (b, idx)) (col := 4) (slotFn := fun q : PairLoopSmall => bwUInv q.1.s (q.2 % q.1.s)) hv4 (by unfold numSlots; omega) huvj_b
        (by rw [hc4, hc3, hc2, hc1]; exact huvj_c)
      dsimp only at hst5; rw [e5] at hst5
      obtain ⟨rfl, hv5, hm5, hc5, hrd5, hoth5⟩ := hst5
      have h0_5 : evalColSeries fLift ctx 0 K s5.2.1 = truncSeries K M.t := by
        rw [hoth5 0 (by unfold numSlots; omega) (by decide), hoth4 0 (by unfold numSlots; omega) (by decide),
          hoth3 0 (by unfold numSlots; omega) (by decide), hoth2 0 (by unfold numSlots; omega) (by decide),
          hrd1, hpre0 bwTS (by unfold bwTS; omega), hmTS]
      have h1_5 : evalColSeries fLift ctx 1 K s5.2.1 = truncSeries K (P.arg hs i).val := by
        rw [hoth5 1 (by unfold numSlots; omega) (by decide), hoth4 1 (by unfold numSlots; omega) (by decide),
          hoth3 1 (by unfold numSlots; omega) (by decide), hrd2, hm1,
          hpre0 (bwU i.val) (by unfold bwU; have := i.isLt; omega), hmU i]
      have h2_5 : evalColSeries fLift ctx 2 K s5.2.1 = truncSeries K (P.arg hs j).val := by
        rw [hoth5 2 (by unfold numSlots; omega) (by decide), hoth4 2 (by unfold numSlots; omega) (by decide),
          hrd3, hm2, hm1, hpre0 (bwU j.val) (by unfold bwU; have := j.isLt; omega), hmU j]
      have h3_5 : evalColSeries fLift ctx 3 K s5.2.1 = truncSeries K (P.arg hs i)⁻¹.val := by
        rw [hoth5 3 (by unfold numSlots; omega) (by decide), hrd4, hm3, hm2, hm1,
          hpre0 (bwUInv b.s i.val) (by unfold bwUInv; have := i.isLt; omega), hmUInv i]
      have h4_5 : evalColSeries fLift ctx 4 K s5.2.1 = truncSeries K (P.arg hs j)⁻¹.val := by
        rw [hrd5, hm4, hm3, hm2, hm1,
          hpre0 (bwUInv b.s j.val) (by unfold bwUInv; have := j.isLt; omega), hmUInv j]
      rcases e6 : doAoS (seriesMulFn 5 1 2 15) ((b, idx), s5) with ⟨x6, s6⟩
      have hst6 := step_doAoS_59 (x := (b, idx)) (aos59_seriesMul 5 1 2 15) hv5
      dsimp only at hst6; rw [e6] at hst6; obtain ⟨rfl, hv6, hm6, hc6, haos6⟩ := hst6
      obtain ⟨_, _, _, hval6, hne6⟩ := step_seriesMul hv5.1 haos6.symm
      have h5_6 : evalColSeries fLift ctx 5 K s6.2.1 = truncSeries K (P.arg hs i * P.arg hs j).val := by
        rw [hval6, h1_5, h2_5]
        exact seriesMul_agrees (P.arg hs i).val (P.arg hs j).val
      rcases e7 : doAoS (seriesMulFn 6 3 4 15) ((b, idx), s6) with ⟨x7, s7⟩
      have hst7 := step_doAoS_59 (x := (b, idx)) (aos59_seriesMul 6 3 4 15) hv6
      dsimp only at hst7; rw [e7] at hst7; obtain ⟨rfl, hv7, hm7, hc7, haos7⟩ := hst7
      obtain ⟨_, _, _, hval7, hne7⟩ := step_seriesMul hv6.1 haos7.symm
      have h6_7 : evalColSeries fLift ctx 6 K s7.2.1 = truncSeries K (P.arg hs i * P.arg hs j)⁻¹.val := by
        rw [hval7, hne6 3 (by unfold numSlots; omega) (by decide) (by decide), h3_5,
          hne6 4 (by unfold numSlots; omega) (by decide) (by decide), h4_5]
        have hmul_inv : (P.arg hs i)⁻¹.val * (P.arg hs j)⁻¹.val = (P.arg hs i * P.arg hs j)⁻¹.val := by
          rw [mul_inv, Units.val_mul, mul_comm]
        exact (seriesMul_agrees (P.arg hs i)⁻¹.val (P.arg hs j)⁻¹.val).trans (congrArg (truncSeries K) hmul_inv)
      rcases e8 : doAoS (thetaTruncFn 7 0 5 6) ((b, idx), s7) with ⟨x8, s8⟩
      have hst8 := step_doAoS_59 (x := (b, idx)) (aos59_thetaTrunc 7 0 5 6) hv7
      dsimp only at hst8; rw [e8] at hst8; obtain ⟨rfl, hv8, hm8, hc8, haos8⟩ := hst8
      have hth8 := thetaTruncFn_agrees (dst := 7) (tSlot := 0) (uSlot := 5) (uInvSlot := 6) hv7.1 hm
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [← haos8] at hth8
      have h7_8 : evalColSeries fLift ctx 7 K s8.2.1 = truncSeries K (pb.y i j).val := by
        rw [hth8.2.2.2.2,
          hne7 0 (by unfold numSlots; omega) (by decide) (by decide),
          hne6 0 (by unfold numSlots; omega) (by decide) (by decide), h0_5,
          hne7 5 (by unfold numSlots; omega) (by decide) (by decide), h5_6,
          h6_7]
        exact (thetaTruncFast_eq M.ht (P.arg hs i * P.arg hs j)).trans
          (congrArg (truncSeries K) (P.pair_eq hs hij).symm)
      rcases e9 : loadMemToColFn 1 (fun _ : PairLoopSmall => bwSt) ((b, idx), s8) with ⟨x9, s9⟩
      have hst9 := step_loadCol (x := (b, idx)) (col := 1) (slotFn := fun _ : PairLoopSmall => bwSt) hv8 (by unfold numSlots; omega) hst_b
        (by rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hst_c)
      dsimp only at hst9; rw [e9] at hst9; obtain ⟨rfl, hv9, hm9, hc9, hrd9, hoth9⟩ := hst9
      rcases e10 : doAoS (seriesCompFn 2 7 1 11 12) ((b, idx), s9) with ⟨x10, s10⟩
      have hst10 := step_doAoS_59 (x := (b, idx)) (aos59_seriesComp 2 7 1 11 12) hv9
      dsimp only at hst10; rw [e10] at hst10; obtain ⟨rfl, hv10, hm10, hc10, haos10⟩ := hst10
      obtain ⟨_, _, _, hval10, _⟩ := step_seriesComp hv9.1 haos10.symm
      have h2_10 : evalColSeries fLift ctx 2 K s10.2.1 = seriesComp (truncSeries K (pb.y i j).val) S_tr := by
        rw [hval10, hoth9 7 (by unfold numSlots; omega) (by decide), h7_8,
          hrd9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hpre0 bwSt (by unfold bwSt; omega), hmSt]; rfl
      rcases e11 : storeColToMemFn 2 (fun q : PairLoopSmall => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) ((b, idx), s10) with ⟨x11, s11⟩
      have hst11 := step_storeCol (x := (b, idx)) (col := 2) (slotFn := fun q : PairLoopSmall => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) hv10 hay_b
        (by rw [hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hay_c)
      dsimp only at hst11; rw [e11] at hst11; obtain ⟨rfl, hv11, _, hc11, hmem11, hpres11⟩ := hst11
      have hfin : pairBodyTrueFn ((b, idx), st0) = ((b, idx), s11) := by
        unfold pairBodyTrueFn
        simp only [runMemSteps_cons, runMemSteps_nil]
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
      rw [hfin]
      refine ⟨rfl, hv11, by rw [hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, hcap0],
        by rw [hmem11, h2_10],
        fun sl hsl hne => by
          rw [hpres11 sl hne ((slot_mul_le_work hsl).trans hMlen),
            hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]⟩
    · have hcond : decide (idx / b.s < idx % b.s) = false := decide_eq_false hij
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rcases e1 : doAoS (runScanFn 18 2 1 0) ((b, idx), st0) with ⟨x1, s1⟩
      have hst1 := step_doAoS_59 (x := (b, idx)) (aos59_runScan 18 2 1 0) hv0
      dsimp only at hst1; rw [e1] at hst1; obtain ⟨rfl, hv1, hm1, hc1, haos1⟩ := hst1
      have hc2_1 : evalColSeries fLift ctx 2 K s1.2.1 = seriesOne := by
        have h := evalColSeries_runScan_constNat hv0.1 (a := 2) (b := 1) (c := 0) (by unfold numSlots; omega) hm
        rw [haos1.symm] at h; rw [h, Nat.cast_one]
        exact (seriesOne_eq_truncSeries_one K).trans (seriesOne_eq_truncSeries_one K).symm
      rcases e2 : storeColToMemFn 2 (fun q : PairLoopSmall => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) ((b, idx), s1) with ⟨x2, s2⟩
      have hst2 := step_storeCol (x := (b, idx)) (col := 2) (slotFn := fun q : PairLoopSmall => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) hv1 hay_b
        (by rw [hc1]; exact hay_c)
      dsimp only at hst2; rw [e2] at hst2; obtain ⟨rfl, hv2, _, hc2, hmem2, hpres2⟩ := hst2
      have hfin : pairBodyFalseFn ((b, idx), st0) = ((b, idx), s2) := by
        unfold pairBodyFalseFn; simp only [runMemSteps_cons, runMemSteps_nil]; rw [e1, e2]
      rw [hfin]
      have hpby : (pb.y i j).val = 1 := by
        change (P.pair hs i j).val = 1
        unfold Chart.Path.pair; split_ifs with hlt
        · exact absurd hlt hij
        · rfl
      refine ⟨rfl, hv2, by rw [hc2, hc1, hcap0],
        by rw [hmem2, hc2_1, hpby, hcomp_one]; rfl,
        fun sl hsl hne => by rw [hpres2 sl hne ((slot_mul_le_work hsl).trans hMlen), hm1]⟩
  -- Loop induction for `k = 0 .. b.s * b.s`:
  have hinv : ∀ k ≤ b.s * b.s,
      let stk := pairStepFn^[k] ((b, 0), st)
      stk.1 = (b, k) ∧
      ValidMemState ctx (K + 1) B Mlen stk.2 ∧
      ctrlMemCap stk.2.1 = ctrlMemCap st.1 ∧
      (∀ i j : Fin b.s, i.val * b.s + j.val < k →
        memSeriesTrunc ctx K (bwRevAy b.s i.val j.val) stk.2.2.2 =
          seriesComp (truncSeries K (pb.y i j).val) S_tr) ∧
      (∀ sl < 11 + 4 * b.s, memSeriesTrunc ctx K sl stk.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, hv, rfl, fun _ _ h => by omega, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hfst_k, hv_k, hcap_k, hpairs_k, hpre_k⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      rcases heqk : pairStepFn^[k] ((b, 0), st) with ⟨qk, stk⟩
      rw [heqk] at hfst_k hv_k hcap_k hpairs_k hpre_k; dsimp only at hfst_k hv_k hcap_k hpairs_k hpre_k
      subst hfst_k
      rcases eb : pairBodyFn ((b, k), stk) with ⟨xb, sb⟩
      have hb := hbody k hk stk hv_k hcap_k hpre_k
      rw [eb] at hb
      obtain ⟨rfl, hv_b, hcap_b, hval_b, hpres_b⟩ := hb
      have hstep_eq : pairStepFn ((b, k), stk) = ((b, k + 1), sb) := by
        unfold pairStepFn; simp only [runMemSteps_cons, runMemSteps_nil]; rw [eb, Nat.min_eq_left hk]
      rw [hstep_eq]
      refine ⟨rfl, hv_b, hcap_b, ?_, ?_⟩
      · intro i j hij
        by_cases heq : i.val * b.s + j.val = k
        · have hi_eq : k / b.s = i.val := by
            rw [← heq, mul_comm, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt j.isLt, add_zero]
          have hj_eq : k % b.s = j.val := by
            rw [← heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have hfin_i : (⟨k / b.s, Nat.div_lt_of_lt_mul hk⟩ : Fin b.s) = i := Fin.ext hi_eq
          have hfin_j : (⟨k % b.s, Nat.mod_lt k hs_pos⟩ : Fin b.s) = j := Fin.ext hj_eq
          rw [← hfin_i, ← hfin_j]; exact hval_b
        · have hne : bwRevAy b.s i.val j.val ≠ bwRevAy b.s (k / b.s) (k % b.s) := by
            unfold bwRevAy
            intro h
            have hdiv : (k / b.s) * b.s + k % b.s = k := by
              rw [mul_comm]; exact Nat.div_add_mod k b.s
            omega
          exact (hpres_b _ (bwRevAy_lt_work i.isLt j.isLt) hne).trans (hpairs_k i j (by omega))
      · intro sl hsl
        have hlt_w : sl < branchWorkSlots b.s := by unfold branchWorkSlots; omega
        have hne : sl ≠ bwRevAy b.s (k / b.s) (k % b.s) := by unfold bwRevAy; omega
        exact (hpres_b sl hlt_w hne).trans (hpre_k sl hsl)
  obtain ⟨hfst, hvF, hcapF, hpairsF, hpreF⟩ := hinv (b.s * b.s) le_rfl
  have hres_eq : res = (b, (pairStepFn^[b.s * b.s] ((b, 0), st)).2) := by
    dsimp only [res, pairLoopFn]; rw [hfst]
  rw [hres_eq]
  refine ⟨rfl, hvF, hcapF, fun i j => hpairsF i j ?_, hpreF⟩
  have h1 : (i.val + 1) * b.s ≤ b.s * b.s := Nat.mul_le_mul_right b.s i.isLt
  have h2 : (i.val + 1) * b.s = i.val * b.s + b.s := by ring
  omega

end PairLoop

/-! ## Section 2: Common Denominator Powering (`denomPowMemFn` & `denomPowMachine`) -/

section DenomPow

/-- Populate `slotA = 0, slotR = 1, slotS = 2` in `mem_den` from `b : BranchScalarInput`. -/
def denomFillLinesFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ setSR 2 (·.a0),
      setSR 3 (·.aDst),
      doAoS (makeLinearFn 3 2 3),
      storeColToMemFn 3 (fun _ => slotA),
      setSR 2 (·.r0),
      setSR 3 (·.rDst),
      doAoS (makeLinearFn 4 2 3),
      storeColToMemFn 4 (fun _ => slotR),
      setSR 2 (·.s0),
      setSR 3 (·.sDst),
      doAoS (makeLinearFn 5 2 3),
      storeColToMemFn 5 (fun _ => slotS) ]

/-- Populate `slotY (s - 1) i` for off-anchor `i > 0` using `quadHenselFn` on branch `ε i`. -/
def denomFillOffYFn : ColLoopSmall × MemState → ColLoopSmall × MemState :=
  runMemSteps
    [ loadMemToColFn 3 (fun _ : ColLoopSmall => slotA),
      loadMemToColFn 4 (fun _ : ColLoopSmall => slotR),
      loadMemToColFn 5 (fun _ : ColLoopSmall => slotS),
      doAoS (seriesMulFn 7 4 6 15),
      doAoS (runScanFn 3 0 7 3),
      doAoS (seriesMulFn 7 6 6 15),
      doAoS (seriesMulFn 8 7 6 15),
      doAoS (seriesMulFn 9 5 7 15),
      doAoS (runScanFn 3 1 8 9),
      fun p => if p.1.1.epsBits.getD p.1.2 false then
        runMemSteps
          [ setSR 4 (fun q : ColLoopSmall => q.1.ordT.getD q.2 []),
            setSR 5 (fun q : ColLoopSmall => q.1.ordU0T.getD q.2 []) ] p
      else
        runMemSteps
          [ setSR 4 (fun q : ColLoopSmall => q.1.ordF.getD q.2 []),
            setSR 5 (fun q : ColLoopSmall => q.1.ordU0F.getD q.2 []) ] p,
      doAoS quadHenselFn ]

/-- Populate `slotX i` and `slotY (b.s - 1) i` in `mem_den` for column `i = p.1.2`. -/
def denomFillColBodyFn : ColLoopSmall × MemState → ColLoopSmall × MemState :=
  runMemSteps
    [ setSR 2 (fun q : ColLoopSmall => q.1.x0.getD q.2 []),
      setSR 3 (fun q : ColLoopSmall => q.1.xDst.getD q.2 []),
      doAoS (makeLinearFn 6 2 3),
      storeColToMemFn 6 (fun q : ColLoopSmall => slotX q.2),
      fun p => if decide (0 < p.1.2) then denomFillOffYFn p
        else if p.1.1.epsBits.getD 0 false then doAoS (runScanFn 18 2 1 0) p
        else doAoS (runScanFn 0 2 0 0) p,
      storeColToMemFn 2 (fun q : ColLoopSmall => slotY (q.1.s - 1) q.2) ]

/-- One step of the `mem_den` column fill loop (`i := min (i + 1) b.s`). -/
def denomFillColStepFn : ColLoopSmall × MemState → ColLoopSmall × MemState :=
  runMemSteps
    [ denomFillColBodyFn,
      fun p => ((p.1.1, min (p.1.2 + 1) p.1.1.s), p.2) ]

/-- Full column fill loop populating `slotX i` and `slotY (b.s - 1) i` for `i = 0 .. b.s - 1`. -/
def denomFillColLoopFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  let res := denomFillColStepFn^[p.1.s] ((p.1, 0), p.2)
  (res.1.1, res.2)

/-- Number of `(code, kIdx)` pairs in `b.nzGrid`: `b.nzGrid.length * (2 * (b.s - 1) + 13)`. -/
def nzGridTotal (b : BranchScalarInput) : ℕ :=
  b.nzGrid.length * (2 * (b.s - 1) + 13)

/-- Write both `(bitT, bitP)` flags for flat index `idx = code * (2*m+13) + kIdx` into `mem_den`. -/
def denomFillNzBodyFn : PairLoopSmall × MemState → PairLoopSmall × MemState :=
  runMemSteps
    [ fun p =>
        let b := p.1.1; let idx := p.1.2; let c := p.2.1
        let w := 2 * (b.s - 1) + 13
        let code := idx / w; let kIdx := idx % w
        let bitT := ((b.nzGrid.getD code []).getD kIdx (false, false)).1
        let val := if bitT then rOne (modSafe c.1.1) c.1.2.length else rZero c.1.2.length
        let tgt := min (idxNzT (getIReg c 5) (getIReg c 4) (getIReg c 9) code kIdx) (ctrlMemCap c)
        (p.1, (setIReg (setSReg c 0 val) 3 tgt, p.2.2.1, p.2.2.2)),
      fun p => (p.1, memWriteFromSRegFn p.2),
      fun p =>
        let b := p.1.1; let idx := p.1.2; let c := p.2.1
        let w := 2 * (b.s - 1) + 13
        let code := idx / w; let kIdx := idx % w
        let bitP := ((b.nzGrid.getD code []).getD kIdx (false, false)).2
        let val := if bitP then rOne (modSafe c.1.1) c.1.2.length else rZero c.1.2.length
        let tgt := min (idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) code kIdx) (ctrlMemCap c)
        (p.1, (setIReg (setSReg c 0 val) 3 tgt, p.2.2.1, p.2.2.2)),
      fun p => (p.1, memWriteFromSRegFn p.2) ]

/-- One step of the `nzGrid` fill loop (`idx := min (idx + 1) (nzGridTotal b)`). -/
def denomFillNzStepFn : PairLoopSmall × MemState → PairLoopSmall × MemState :=
  runMemSteps
    [ denomFillNzBodyFn,
      fun p => ((p.1.1, min (p.1.2 + 1) (nzGridTotal p.1.1)), p.2) ]

/-- Full `nzGrid` fill loop populating `idxNzT` and `idxNzP` in `mem_den`. -/
def denomFillNzLoopFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  let res := denomFillNzStepFn^[nzGridTotal p.1] ((p.1, 0), p.2)
  (res.1.1, res.2)

/-- Raise `colDen = 10` to `b.e₀` into `col 3` via `DenomMemoVM.seriesBinPowFn 3 colDen 4 5 15 2`. -/
def denomBinPowFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ fun p => (p.1, (setIRegCap 2 (fun _ => p.1.e₀) p.2.1, p.2.2.1, p.2.2.2)),
      doAoS (seriesBinPowFn 3 colDen 4 5 15 2) ]

/-- Pure functional semantics of the denominator computation on fresh `mem_den`:
fills `mem_den`, runs `denomCommonMemoSeriesFn`, and raises `colDen` to `b.e₀` into `col 3`. -/
def denomComputeOnDenFn (b : BranchScalarInput) (L : ℕ) : MemState :=
  let ctx : RingCtx := (b.p, b.fRem)
  let m := b.s - 1
  let p3 := b.nzGrid.length
  let Mlen_den := seriesMemLen m L p3
  let st0 : MemState :=
    (mkInitCtrl ctx L m p3, List.replicate L (mkZeroRow ctx), List.replicate Mlen_den (rZero ctx.2.length))
  let st1 := (denomFillLinesFn (b, st0)).2
  let st2 := (denomFillColLoopFn (b, st1)).2
  let st3 := (denomFillNzLoopFn (b, st2)).2
  let st4 := denomCommonMemoSeriesFn st3
  (denomBinPowFn (b, st4)).2

/-- Pure functional semantics of `denomPowMachine` on `(b, st_work)`:
computes `D0_pow_ε` in `col 3` of `rs_den` (using `denomComputeOnDenFn b (getIReg st_work.1 4)`),
replaces `rs_work` with `rs_den`, and stores `col 3` into `bwD0Pow = 2` of `mem_work`! -/
def denomPowMemFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  let stDen := denomComputeOnDenFn p.1 (getIReg p.2.1 4)
  storeColToMemFn 3 (fun _ => bwD0Pow) (p.1, (p.2.1, stDen.2.1, p.2.2.2))

lemma memStep_denomFillLines : MemStep denomFillLinesFn := by
  unfold denomFillLinesFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have bp := bsiP (P.input (fun b : BranchScalarInput => encode b))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.sr 2 bp.a0
  · exact MemStep.sr 3 bp.aDst
  · exact ms_aos (aos59_makeLinear 3 2 3) (realizes_makeLinear 3 2 3)
  · exact MemStep.store 3 (P.const _ slotA)
  · exact MemStep.sr 2 bp.r0
  · exact MemStep.sr 3 bp.rDst
  · exact ms_aos (aos59_makeLinear 4 2 3) (realizes_makeLinear 4 2 3)
  · exact MemStep.store 4 (P.const _ slotR)
  · exact MemStep.sr 2 bp.s0
  · exact MemStep.sr 3 bp.sDst
  · exact ms_aos (aos59_makeLinear 5 2 3) (realizes_makeLinear 5 2 3)
  · exact MemStep.store 5 (P.const _ slotS)

lemma memStep_denomFillOffY : MemStep denomFillOffYFn := by
  unfold denomFillOffYFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hq := P.input (fun q : ColLoopSmall => encode q)
  have bp := bsiP hq.fst
  have hi := hq.snd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.load 3 (P.const _ slotA)
  · exact MemStep.load 4 (P.const _ slotR)
  · exact MemStep.load 5 (P.const _ slotS)
  · exact ms_aos (aos59_seriesMul 7 4 6 15) (realizes_seriesMul 7 4 6 15)
  · exact ms_aos (aos59_runScan 3 0 7 3) (Realizes.runScan 3 0 7 3)
  · exact ms_aos (aos59_seriesMul 7 6 6 15) (realizes_seriesMul 7 6 6 15)
  · exact ms_aos (aos59_seriesMul 8 7 6 15) (realizes_seriesMul 8 7 6 15)
  · exact ms_aos (aos59_seriesMul 9 5 7 15) (realizes_seriesMul 9 5 7 15)
  · exact ms_aos (aos59_runScan 3 1 8 9) (Realizes.runScan 3 1 8 9)
  · have hp := P.input (fun p : ColLoopSmall × Ctrl => encode p)
    have bp' := bsiP hp.fst.fst
    have hT : MemStep (runMemSteps
        [ setSR 4 (fun q : ColLoopSmall => q.1.ordT.getD q.2 []),
          setSR 5 (fun q : ColLoopSmall => q.1.ordU0T.getD q.2 []) ]) :=
      memStep_runMemSteps _ fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact MemStep.sr 4 (bp.ordT.listGetD hi (P.const _ []))
        · exact MemStep.sr 5 (bp.ordU0T.listGetD hi (P.const _ []))
    have hF : MemStep (runMemSteps
        [ setSR 4 (fun q : ColLoopSmall => q.1.ordF.getD q.2 []),
          setSR 5 (fun q : ColLoopSmall => q.1.ordU0F.getD q.2 []) ]) :=
      memStep_runMemSteps _ fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact MemStep.sr 4 (bp.ordF.listGetD hi (P.const _ []))
        · exact MemStep.sr 5 (bp.ordU0F.listGetD hi (P.const _ []))
    exact MemStep.ite (bp'.epsBits.listGetD hp.fst.snd (P.const _ false)) hT hF
  · exact ms_aos aos59_quadHensel realizes_quadHensel

lemma memStep_denomFillColBody : MemStep denomFillColBodyFn := by
  unfold denomFillColBodyFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hq := P.input (fun q : ColLoopSmall => encode q)
  have bp := bsiP hq.fst
  have hi := hq.snd
  have hs := bp.s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.sr 2 (bp.x0.listGetD hi (P.const _ []))
  · exact MemStep.sr 3 (bp.xDst.listGetD hi (P.const _ []))
  · exact ms_aos (aos59_makeLinear 6 2 3) (realizes_makeLinear 6 2 3)
  · exact MemStep.store 6 ((P.const _ 3).nadd hi)
  · have hp := P.input (fun p : ColLoopSmall × Ctrl => encode p)
    have bp' := bsiP hp.fst.fst
    have h0 := MemStep.ite (bp'.epsBits.listGetD (P.const _ 0) (P.const _ false))
      (ms_aos (aos59_runScan 18 2 1 0) (Realizes.runScan 18 2 1 0))
      (ms_aos (aos59_runScan 0 2 0 0) (Realizes.runScan 0 2 0 0))
    exact MemStep.ite ((P.const _ 0).nlt hp.fst.snd) memStep_denomFillOffY h0
  · exact MemStep.store 2 (((P.const _ 3).nadd ((hs.nsub (P.const _ 1)).nadd (P.const _ 1))).nadd hi)

lemma denomFillColBodyFn_fst (p : ColLoopSmall × MemState) : (denomFillColBodyFn p).1 = p.1 := by
  have hoff : ∀ q, (denomFillOffYFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only; split_ifs <;> rfl)
  exact runMemSteps_fst _ (fun f hf q => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (dsimp only; split_ifs; exact hoff q; rfl; rfl)) p

lemma memStep_denomFillNzBody : MemStep denomFillNzBodyFn := by
  unfold denomFillNzBodyFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hp := P.input (fun p : PairLoopSmall × Ctrl => encode p)
  have bp := bsiP hp.fst.fst
  have hc := hp.snd
  have hs := bp.s
  have hnz := bp.nzGrid
  have hw := ((P.const _ 2).nmul (hs.nsub (P.const _ 1))).nadd (P.const _ 13)
  have hcode := hp.fst.snd.ndiv hw
  have hkIdx := hp.fst.snd.nmod hw
  have hpair := (hnz.listGetD hcode (P.const _ [])).listGetD hkIdx (P.const _ (false, false))
  have hM := P_modSafe hc.fst.fst
  have hml := hc.fst.snd.length
  have hms := hc.fst.snd.length_small
  have h5 := P_getIReg hc 5
  have h4 := P_getIReg hc 4
  have h9 := P_getIReg hc 9
  have hcap := P_ctrlMemCap hc
  have hAx := ((P.const _ 2).nmul h5).nadd (P.const _ 5)
  have hRow := hAx.nadd ((P.const _ 2).nmul (((P.const _ 2).nmul h5).nadd (P.const _ 8)))
  have hDP := hRow.nadd ((((P.const _ 2).nmul (h5.nadd (P.const _ 1))).nmul (P.const _ 2)).nmul
    (((P.const _ 4).nmul h5).nadd (P.const _ 15)))
  have hTail := ((P.const _ 2).nmul h9).nmul (((P.const _ 2).nmul h5).nadd (P.const _ 13))
  have hBase := (hDP.nadd hTail).nmul h4
  have hoff := (P.const _ 2).nmul ((hcode.nmul (((P.const _ 2).nmul h5).nadd (P.const _ 13))).nadd hkIdx)
  have hIdxT : P (fun p : PairLoopSmall × Ctrl => encode p)
      (fun p => idxNzT (getIReg p.2 5) (getIReg p.2 4) (getIReg p.2 9)
        (p.1.2 / (2 * (p.1.1.s - 1) + 13)) (p.1.2 % (2 * (p.1.1.s - 1) + 13))) :=
    (hBase.nadd hoff).congr fun _ => by
      unfold idxNzT seriesNzBase seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; rfl
  have hIdxP : P (fun p : PairLoopSmall × Ctrl => encode p)
      (fun p => idxNzP (getIReg p.2 5) (getIReg p.2 4) (getIReg p.2 9)
        (p.1.2 / (2 * (p.1.1.s - 1) + 13)) (p.1.2 % (2 * (p.1.1.s - 1) + 13))) :=
    ((hBase.nadd hoff).nadd (P.const _ 1)).congr fun _ => by
      unfold idxNzP seriesNzBase seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · refine MemStep.ofCtrl (fun ctx L B _ q st hv => ?_)
      (P_setIReg (P_setSReg hc 0 ((hpair.fst.congr (fun _ => Bool.decide_eq_true.symm)).ite (P_rOne hM hml hms) (ArrayScanVM.P_rZero hml hms)))
        3 (P_nmin hIdxT hcap))
    have hM' := hv.1.1.2.1.1
    have hve : ValidElem ctx (if ((q.1.nzGrid.getD (q.2 / (2 * (q.1.s - 1) + 13)) []).getD
        (q.2 % (2 * (q.1.s - 1) + 13)) (false, false)).1 = true
        then rOne (modSafe st.1.1.1) st.1.1.2.length else rZero st.1.1.2.length) := by
      rw [hv.1.1.1, modSafe_eq hM']; split_ifs
      · exact rOne_valid hM'
      · exact validElem_rZero hv.1.1.2.1
    have hcapB : ctrlMemCap st.1 ≤ B := by
      unfold ctrlMemCap; rw [show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]; exact hv.2.2.2
    refine ⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hv.1.1 hve) (by decide) ((Nat.min_le_right _ _).trans hcapB),
      getIReg_set_ne (by simp [setSReg, hv.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne (by simp [setSReg, hv.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)⟩
  · exact ⟨fun ctx L B Mlen _ _ st hv hwx => ⟨memValidPres_memWriteFromSReg ctx L B Mlen st hv, hwx⟩,
      SmallMemRealizes.ofMem memRealizes_memWriteFromSReg⟩
  · refine MemStep.ofCtrl (fun ctx L B _ q st hv => ?_)
      (P_setIReg (P_setSReg hc 0 ((hpair.snd.congr (fun _ => Bool.decide_eq_true.symm)).ite (P_rOne hM hml hms) (ArrayScanVM.P_rZero hml hms)))
        3 (P_nmin hIdxP hcap))
    have hM' := hv.1.1.2.1.1
    have hve : ValidElem ctx (if ((q.1.nzGrid.getD (q.2 / (2 * (q.1.s - 1) + 13)) []).getD
        (q.2 % (2 * (q.1.s - 1) + 13)) (false, false)).2 = true
        then rOne (modSafe st.1.1.1) st.1.1.2.length else rZero st.1.1.2.length) := by
      rw [hv.1.1.1, modSafe_eq hM']; split_ifs
      · exact rOne_valid hM'
      · exact validElem_rZero hv.1.1.2.1
    have hcapB : ctrlMemCap st.1 ≤ B := by
      unfold ctrlMemCap; rw [show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]; exact hv.2.2.2
    refine ⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hv.1.1 hve) (by decide) ((Nat.min_le_right _ _).trans hcapB),
      getIReg_set_ne (by simp [setSReg, hv.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne (by simp [setSReg, hv.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)⟩
  · exact ⟨fun ctx L B Mlen _ _ st hv hwx => ⟨memValidPres_memWriteFromSReg ctx L B Mlen st hv, hwx⟩,
      SmallMemRealizes.ofMem memRealizes_memWriteFromSReg⟩

lemma denomFillNzBodyFn_fst (p : PairLoopSmall × MemState) : (denomFillNzBodyFn p).1 = p.1 :=
  runMemSteps_fst _ (fun f hf q => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> rfl) p

lemma memStep_denomBinPow : MemStep denomBinPowFn := by
  unfold denomBinPowFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hp := P.input (fun p : BranchScalarInput × Ctrl => encode p)
  have he0 := (bsiP hp.fst).e₀
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine MemStep.ofCtrl (fun ctx L B _ q st hv => ?_)
      (P_setIReg hp.snd 2 (P_nmin he0 (P_ctrlMemCap hp.snd)))
    have hcapB : ctrlMemCap st.1 ≤ B := by
      unfold ctrlMemCap; rw [show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]; exact hv.2.2.2
    exact ⟨validCtrl_setIReg hv.1.1 (by decide) ((Nat.min_le_right _ _).trans hcapB),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)⟩
  · exact ms_aos (aos59_seriesBinPow 3 colDen 4 5 15 2 (by decide) (by decide) (by decide))
      (realizes_seriesBinPow 3 colDen 4 5 15 2 (by unfold numIRegs; omega) (by decide) (by decide) (by decide))

/-- Generic bounded loop realization for `(b, 0) → step^[N b] ((b, 0), st)` whenever `N b ≤ (D_unit + Wx + 2)^2`! -/
theorem bsiLoop_spaceRuns
    (N : BranchScalarInput → ℕ)
    (hN_P : P (fun b : BranchScalarInput => encode b) N)
    (body : PairLoopSmall × MemState → PairLoopSmall × MemState)
    (hbody : MemStep body)
    (hbody_fst : ∀ p, (body p).1 = p.1)
    (hN_sq : ∀ b Wx, (encode b).width ≤ Wx → b.s ≤ Wx → N b + 1 ≤ (2 * Wx + 15) ^ 2)
    (hN_sz : ∀ b Wx, (encode b).width ≤ Wx → b.s ≤ Wx → (N b).size ≤ 2 * Wx + 10) :
    let step : PairLoopSmall × MemState → PairLoopSmall × MemState :=
      runMemSteps [body, fun p => ((p.1.1, min (p.1.2 + 1) (N p.1.1)), p.2)]
    let loop : BranchScalarInput × MemState → BranchScalarInput × MemState :=
      fun p => let r := step^[N p.1] ((p.1, 0), p.2); (r.1.1, r.2)
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        let res := loop (b, st)
        SpaceRuns M
          (smallMemStore b st s u)
          (smallMemStore res.1 res.2 s u)
          (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
            C * (D_unit ctx B + Wx + 2) ^ k) := by
  intro step loop
  have hp := P.input (fun p : PairLoopSmall × Ctrl => encode p)
  have hNP := hN_P.pull hp.fst.fst
  have hinc_rel : SmallMemRealizes (fun p : PairLoopSmall × MemState =>
      ((p.1.1, min (p.1.2 + 1) (N p.1.1)), p.2)) :=
    SmallMemRealizes.ofPT (f := fun p : PairLoopSmall × Ctrl => ((p.1.1, min (p.1.2 + 1) (N p.1.1)), p.2))
      ((hp.fst.fst.pair (P_nmin (hp.fst.snd.nadd (P.const _ 1)) hNP)).pair hp.snd)
  have hstep_rel : SmallMemRealizes step := by
    have hseq := hbody.rel.seq hbody.vp hinc_rel
    exact hseq
  have hcond_lt : P (fun p : PairLoopSmall × Ctrl => encode p) (fun p => decide (p.1.2 < N p.1.1)) :=
    hp.fst.snd.nlt hNP
  obtain ⟨M_c, k_c, hMc⟩ := P_spaceRuns_tight (X := fun p : PairLoopSmall × Ctrl => encode p)
    (f := fun p => (decide (p.1.2 < N p.1.1), p)) (hcond_lt.pair hp)
  obtain ⟨M_b, C_b, k_b, hMb⟩ := hstep_rel
  have hwrap_P : P (fun p : BranchScalarInput × Ctrl => encode p)
      (fun p => ((p.1, (0 : ℕ)), p.2)) := ((P.input _).fst.pair (P.const _ 0)).pair (P.input _).snd
  have hunwrap_P : P (fun p : PairLoopSmall × Ctrl => encode p)
      (fun p => (p.1.1, p.2)) := hp.fst.fst.pair hp.snd
  obtain ⟨M_w, k_w, hMw⟩ := P_spaceRuns_tight (X := fun p : BranchScalarInput × Ctrl => encode p) hwrap_P
  obtain ⟨M_u, k_u, hMu⟩ := P_spaceRuns_tight (X := fun p : PairLoopSmall × Ctrl => encode p) hunwrap_P
  let kMax := max (max k_c k_b) (max k_w k_u) + 2
  refine ⟨M_w.seq ((ctrlWhile M_c M_b).seq M_u),
    64 * (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100), kMax + 2,
    fun ctx L B Mlen Wx b st s u hv hwb hbs => ?_⟩
  let Wx' : ℕ := 3 * Wx + 15
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hbase'_le : D_unit ctx B + Wx' + 3 ≤ 16 * (D_unit ctx B + Wx + 2) := by dsimp only [Wx']; omega
  have hpow16 : ∀ e ≤ kMax, (D_unit ctx B + Wx' + 3) ^ e ≤ 16 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax := by
    intro e he
    calc (D_unit ctx B + Wx' + 3) ^ e
        ≤ (16 * (D_unit ctx B + Wx + 2)) ^ e := Nat.pow_le_pow_left hbase'_le e
      _ = 16 ^ e * (D_unit ctx B + Wx + 2) ^ e := mul_pow 16 _ e
      _ ≤ 16 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (Nat.pow_le_pow_right hbase_pos he)
  have hpow3 : ∀ e ≤ kMax, (D_unit ctx B + Wx' + 2) ^ e ≤ 16 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans (hpow16 e he)
  have hw_idx_le : ∀ j ≤ N b, (encode (b, j)).width ≤ Wx' := fun j hj => by
    change (encode b).width + (encode j).width + 1 ≤ 3 * Wx + 15
    rw [width_encode_nat]
    have hsz : j.size ≤ 2 * Wx + 10 := (Nat.size_le_size hj).trans (hN_sz b Wx hwb hbs)
    omega
  have hiter : ∀ j ≤ N b,
      (step^[j] ((b, 0), st)).1 = (b, j) ∧
      ValidMemState ctx L B Mlen (step^[j] ((b, 0), st)).2 ∧
      (encode (step^[j] ((b, 0), st)).1).width ≤ Wx' := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, hv, hw_idx_le 0 (Nat.zero_le _)⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      rcases heq : step^[j] ((b, 0), st) with ⟨q, stj⟩
      rw [heq] at h1 h2 h3; dsimp only at h1 h2 h3; subst h1
      have hpb := hbody.vp ctx L B Mlen Wx' (b, j) stj h2 h3
      have hfst_pb := hbody_fst ((b, j), stj)
      have hstep_eq : step ((b, j), stj) = ((b, j + 1), (body ((b, j), stj)).2) := by
        dsimp only [step]; simp only [runMemSteps_cons, runMemSteps_nil, hfst_pb, Nat.min_eq_left hj]
      rw [hstep_eq]
      exact ⟨rfl, hpb.1, hw_idx_le (j + 1) hj⟩
  let tail0 := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
  let B0 := (D_unit ctx B + Wx + 2) ^ kMax
  have hB0_ge : D_unit ctx B + Wx + 2 ≤ B0 := Nat.le_self_pow (by dsimp only [kMax]; omega) _
  let W_big := arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
    (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * B0
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_rs0 := arrayBits_rows_le hv.1.2.1 hv.1.2.2
  have hw_mem0 := arrayBits_mem_length_le hv.2.1 hv.2.2.1
  have hWrap : SpaceRuns M_w (smallMemStore b st s u) (smallMemStore (b, (0 : ℕ)) st s u)
      (16 ^ kMax * B0) W_big := by
    have hw_c := width_encode_ctrl_le hv.1.1
    have hwp : (encode (b, st.1)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode b).width + (encode st.1).width + 1 + 2 ≤ _; dsimp only [Wx']; omega
    have hpow := (Nat.pow_le_pow_left hwp k_w).trans (hpow16 k_w (by dsimp only [kMax]; omega))
    refine (hMw (b, st.1) tail0 u).mono hpow ?_
    dsimp only [tail0, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (b, st.1)).width ≤ 32 * B0 := by omega
    have h2 : 2 * ((encode (b, st.1)).width + 2) ^ k_w ≤ 2 * 16 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (16 ^ kMax * B0) at this; linarith
    have h3 : (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * B0 =
        50 * 16 ^ kMax * B0 + 16 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 16 ^ kMax * B0 ≤ 50 * 16 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  let cs : ℕ → PairLoopSmall × Ctrl := fun j =>
    ((step^[j] ((b, 0), st)).1, (step^[j] ((b, 0), st)).2.1)
  let rests : ℕ → Word := fun j =>
    arrayBits ((step^[j] ((b, 0), st)).2.2.1.map encode) ++
      (arrayBits ((step^[j] ((b, 0), st)).2.2.2.map encode) ++ s)
  have hCond_runs : ∀ j ≤ N b, SpaceRuns M_c (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (decide ((cs j).1.2 < N (cs j).1.1), cs j)).bits ++ rests j) u)
      (16 ^ kMax * B0) W_big := fun j hj => by
    obtain ⟨_, hvj, hwj⟩ := hiter j hj
    have hw_c := width_encode_ctrl_le hvj.1.1
    have hwp : (encode (cs j)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode (step^[j] ((b, 0), st)).1).width + (encode (step^[j] ((b, 0), st)).2.1).width + 1 + 2 ≤ _; omega
    have hpow := (Nat.pow_le_pow_left hwp k_c).trans (hpow16 k_c (by dsimp only [kMax]; omega))
    have hw_rs := arrayBits_rows_le hvj.1.2.1 hvj.1.2.2
    have hw_mem := arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
    refine (hMc (cs j) (rests j) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs j)).width ≤ 32 * B0 := by dsimp only [Wx'] at hwj; omega
    have h2 : 2 * ((encode (cs j)).width + 2) ^ k_c ≤ 2 * 16 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (16 ^ kMax * B0) at this; linarith
    have h3 : (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * B0 =
        50 * 16 ^ kMax * B0 + 16 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 16 ^ kMax * B0 ≤ 50 * 16 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBody_runs : ∀ j < N b, SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
      (16 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) W_big := fun j hj => by
    obtain ⟨_, hvj, hwj⟩ := hiter j hj.le
    have hpow := hpow3 k_b (by dsimp only [kMax]; omega)
    have hr := hMb ctx L B Mlen Wx' (step^[j] ((b, 0), st)).1 (step^[j] ((b, 0), st)).2 s u hvj hwj
    have hnext : step ((step^[j] ((b, 0), st)).1, (step^[j] ((b, 0), st)).2) = step^[j + 1] ((b, 0), st) := by
      rw [Function.iterate_succ_apply']
    rw [hnext] at hr
    refine hr.mono ?_ ?_
    · calc C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx' + 2) ^ k_b
          ≤ C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (16 ^ kMax * B0) := Nat.mul_le_mul_left _ hpow
        _ = 16 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
    · dsimp only [W_big]
      have h1 : C_b * (D_unit ctx B + Wx' + 2) ^ k_b ≤ 16 ^ kMax * C_b * B0 := by
        calc C_b * (D_unit ctx B + Wx' + 2) ^ k_b ≤ C_b * (16 ^ kMax * B0) := Nat.mul_le_mul_left _ hpow
          _ = 16 ^ kMax * C_b * B0 := by ring
      have h2 : (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * B0 =
          50 * 16 ^ kMax * B0 + 16 ^ kMax * C_b * B0 + 50 * B0 := by ring
      omega
  have hWhile := ctrlWhile_space M_c M_b (fun p : PairLoopSmall × Ctrl => decide (p.1.2 < N p.1.1))
    cs rests u (N b) _ _ W_big
    (fun j hj => by simp [cs, (hiter j hj.le).1, hj])
    (by simp [cs, (hiter (N b) le_rfl).1])
    hCond_runs hBody_runs
  have hUnwrap : SpaceRuns M_u (io ((encode (cs (N b))).bits ++ rests (N b)) u)
      (smallMemStore (loop (b, st)).1 (loop (b, st)).2 s u)
      (16 ^ kMax * B0) W_big := by
    obtain ⟨_, hvf, hwf⟩ := hiter (N b) le_rfl
    have hw_c := width_encode_ctrl_le hvf.1.1
    have hwp : (encode (cs (N b))).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode (step^[N b] ((b, 0), st)).1).width + (encode (step^[N b] ((b, 0), st)).2.1).width + 1 + 2 ≤ _; omega
    have hpow := (Nat.pow_le_pow_left hwp k_u).trans (hpow16 k_u (by dsimp only [kMax]; omega))
    have hw_rs := arrayBits_rows_le hvf.1.2.1 hvf.1.2.2
    have hw_mem := arrayBits_mem_length_le hvf.2.1 hvf.2.2.1
    refine (hMu (cs (N b)) (rests (N b)) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs (N b))).width ≤ 32 * B0 := by dsimp only [Wx'] at hwf; omega
    have h2 : 2 * ((encode (cs (N b))).width + 2) ^ k_u ≤ 2 * 16 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (16 ^ kMax * B0) at this; linarith
    have h3 : (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * B0 =
        50 * 16 ^ kMax * B0 + 16 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 16 ^ kMax * B0 ≤ 50 * 16 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hAll := seq_space hWrap (seq_space hWhile hUnwrap)
  have hfac : 1 ≤ (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L); omega
  refine hAll.mono ?_ ?_
  · have hB0_pos : 1 ≤ B0 := Nat.one_le_pow _ _ hbase_pos
    have hstep_le :
        16 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 + 16 ^ kMax * B0 + 6 ≤
        (10 * 16 ^ kMax + 16 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
      have h1 : 16 ^ kMax * B0 + 6 ≤ (10 * 16 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
        have ha : 16 ^ kMax * B0 + 6 ≤ (10 * 16 ^ kMax + 10) * B0 := by
          have : (10 * 16 ^ kMax + 10) * B0 = 10 * 16 ^ kMax * B0 + 10 * B0 := by ring
          have : 16 ^ kMax * B0 ≤ 10 * 16 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
          omega
        calc 16 ^ kMax * B0 + 6 ≤ ((10 * 16 ^ kMax + 10) * 1) * B0 := by rwa [mul_one]
          _ ≤ ((10 * 16 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * B0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have h2 : (10 * 16 ^ kMax + 16 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 =
          (10 * 16 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 +
          16 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
      omega
    have htot_le :
        16 ^ kMax * B0 + (N b * (16 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 +
          16 ^ kMax * B0 + 6) + 16 ^ kMax * B0 + 4 + 16 ^ kMax * B0) ≤
        (N b + 1) * ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) := by
      have hm := Nat.mul_le_mul_left (N b) hstep_le
      have hm2 : N b * ((10 * 16 ^ kMax + 16 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) ≤
          N b * ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have hrem : 3 * (16 ^ kMax * B0) + 4 ≤
          (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
        have ha : 3 * (16 ^ kMax * B0) + 4 ≤ (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * B0 := by
          have : (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * B0 =
              100 * 16 ^ kMax * B0 + 16 ^ kMax * C_b * B0 + 100 * B0 := by ring
          have : 3 * (16 ^ kMax * B0) ≤ 100 * 16 ^ kMax * B0 := by
            calc 3 * (16 ^ kMax * B0) = (3 * 16 ^ kMax) * B0 := by ring
              _ ≤ (100 * 16 ^ kMax) * B0 := Nat.mul_le_mul_right _ (by omega)
              _ = 100 * 16 ^ kMax * B0 := by ring
          omega
        calc 3 * (16 ^ kMax * B0) + 4 ≤ ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * 1) * B0 := by rwa [mul_one]
          _ ≤ ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * B0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have hmul_s : (N b + 1) * ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) =
          N b * ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) +
          (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
      omega
    have hNb : N b + 1 ≤ 64 * (D_unit ctx B + Wx + 2) ^ 2 := by
      have h1 := hN_sq b Wx hwb hbs
      have h2 : 2 * Wx + 15 ≤ 8 * (D_unit ctx B + Wx + 2) := by omega
      calc N b + 1 ≤ (2 * Wx + 15) ^ 2 := h1
        _ ≤ (8 * (D_unit ctx B + Wx + 2)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 64 * (D_unit ctx B + Wx + 2) ^ 2 := by ring
    calc _ ≤ (64 * (D_unit ctx B + Wx + 2) ^ 2) *
            ((100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) :=
            htot_le.trans (Nat.mul_le_mul_right _ hNb)
      _ = 64 * (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by
            dsimp only [B0]; rw [pow_add]; ring
  · dsimp only [W_big, B0]
    have hpow_inc : (D_unit ctx B + Wx + 2) ^ kMax ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 2) :=
      Nat.pow_le_pow_right hbase_pos (by omega)
    have h1 := Nat.mul_le_mul_left (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) hpow_inc
    have hge1 : 1 ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 2) := Nat.one_le_pow _ _ hbase_pos
    have h2 : (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) + 4 ≤
        64 * (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by
      have h2a : (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) + 4 ≤
          64 * (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) := by omega
      calc (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) + 4
          ≤ (50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) +
              4 * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by omega
        _ = ((50 * 16 ^ kMax + 16 ^ kMax * C_b + 50) + 4) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by ring
        _ ≤ 64 * (100 * 16 ^ kMax + 16 ^ kMax * C_b + 100) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) :=
            Nat.mul_le_mul_right _ h2a
    omega

lemma denomFillColLoopFn_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st → (encode b).width ≤ Wx → b.s ≤ Wx →
        let res := denomFillColLoopFn (b, st)
        SpaceRuns M (smallMemStore b st s u) (smallMemStore res.1 res.2 s u)
          (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
            C * (D_unit ctx B + Wx + 2) ^ k) :=
  bsiLoop_spaceRuns (·.s) (bsiP (P.input _)).s denomFillColBodyFn memStep_denomFillColBody
    denomFillColBodyFn_fst (fun _ _ _ hbs => by nlinarith)
    (fun b Wx _ hbs => by have := nat_size_le_self b.s; omega)

lemma denomFillNzLoopFn_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st → (encode b).width ≤ Wx → b.s ≤ Wx →
        let res := denomFillNzLoopFn (b, st)
        SpaceRuns M (smallMemStore b st s u) (smallMemStore res.1 res.2 s u)
          (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
            C * (D_unit ctx B + Wx + 2) ^ k) := by
  have hb := P.input (fun b : BranchScalarInput => encode b)
  have bp := bsiP hb
  have hNP : P (fun b : BranchScalarInput => encode b) nzGridTotal :=
    bp.nzGrid.length.nmul (((P.const _ 2).nmul (bp.s.nsub (P.const _ 1))).nadd (P.const _ 13))
  exact bsiLoop_spaceRuns nzGridTotal hNP denomFillNzBodyFn memStep_denomFillNzBody denomFillNzBodyFn_fst
    (fun b Wx hwb hbs => by
      have hnz := (bsi_nzGrid_len_le_width b).trans hwb
      unfold nzGridTotal
      have : b.nzGrid.length * (2 * (b.s - 1) + 13) ≤ Wx * (2 * Wx + 13) :=
        Nat.mul_le_mul hnz (by omega)
      nlinarith)
    (fun b Wx hwb hbs => by
      have hnz := (bsi_nzGrid_len_le_width b).trans hwb
      unfold nzGridTotal
      have h1 := nat_size_mul_le b.nzGrid.length (2 * (b.s - 1) + 13)
      have h2 := nat_size_le_self b.nzGrid.length
      have h3 : (2 * (b.s - 1) + 13).size ≤ Wx + 10 := by
        have ha : (2 * (b.s - 1) + 13).size ≤ (2 * (Wx + 7)).size := Nat.size_le_size (by omega)
        have hb' := nat_size_mul_le 2 (Wx + 7)
        have hc := nat_size_le_self (Wx + 7)
        have h2s : (2 : ℕ).size = 2 := by decide
        omega
      omega)

lemma denomFill_59_keep_store {α : Type} {ctx : RingCtx} {L B Mlen : ℕ}
    (col : ℕ) (sf : α → ℕ) (q : α) (s0 : MemState) (hs0 : ValidMemState ctx L B Mlen s0) :
    getIReg (storeColToMemFn col sf (q, s0)).2.1 5 = getIReg s0.1 5 ∧
    getIReg (storeColToMemFn col sf (q, s0)).2.1 9 = getIReg s0.1 9 := by
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => sf q) ctx L B Mlen s0 hs0
  have h51 := getIReg_set_ne (v := min (sf q) (ctrlMemCap s0.1)) hs0.1.1.2.2.2.1 (k := 6) (k' := 5) (by unfold numIRegs; omega) (by decide)
  have h91 := getIReg_set_ne (v := min (sf q) (ctrlMemCap s0.1)) hs0.1.1.2.2.2.1 (k := 6) (k' := 9) (by unfold numIRegs; omega) (by decide)
  have hk := memKeepIReg_storeSeriesAt col 0 ctx L B Mlen _ h1
  exact ⟨(hk 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h51,
    (hk 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h91⟩

lemma denomFill_59_keep_load {α : Type} {ctx : RingCtx} {L B Mlen : ℕ}
    (col : ℕ) (sf : α → ℕ) (q : α) (s0 : MemState) (hs0 : ValidMemState ctx L B Mlen s0) :
    getIReg (loadMemToColFn col sf (q, s0)).2.1 5 = getIReg s0.1 5 ∧
    getIReg (loadMemToColFn col sf (q, s0)).2.1 9 = getIReg s0.1 9 := by
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => sf q) ctx L B Mlen s0 hs0
  have h51 := getIReg_set_ne (v := min (sf q) (ctrlMemCap s0.1)) hs0.1.1.2.2.2.1 (k := 6) (k' := 5) (by unfold numIRegs; omega) (by decide)
  have h91 := getIReg_set_ne (v := min (sf q) (ctrlMemCap s0.1)) hs0.1.1.2.2.2.1 (k := 6) (k' := 9) (by unfold numIRegs; omega) (by decide)
  have hk := memKeepIReg_loadSeriesAt col 0 ctx L B Mlen _ h1
  exact ⟨(hk 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h51,
    (hk 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h91⟩

lemma denomFill_59_list {α : Type} [Pack α] {ctx : RingCtx} {L B Mlen : ℕ}
    (fs : List (α × MemState → α × MemState))
    (hfs : ∀ f ∈ fs, MemStep f ∧ ∀ q s0, ValidMemState ctx L B Mlen s0 →
      getIReg (f (q, s0)).2.1 5 = getIReg s0.1 5 ∧ getIReg (f (q, s0)).2.1 9 = getIReg s0.1 9) :
    ∀ q s0, ValidMemState ctx L B Mlen s0 →
      ValidMemState ctx L B Mlen (runMemSteps fs (q, s0)).2 ∧
      getIReg (runMemSteps fs (q, s0)).2.1 5 = getIReg s0.1 5 ∧
      getIReg (runMemSteps fs (q, s0)).2.1 9 = getIReg s0.1 9 := by
  induction fs with
  | nil => intro _ _ hs0; exact ⟨hs0, rfl, rfl⟩
  | cons f fs ih =>
    intro q s0 hs0
    obtain ⟨hstep, hk⟩ := hfs f List.mem_cons_self
    have hv1 := (hstep.vp ctx L B Mlen (encode q).width q s0 hs0 le_rfl).1
    obtain ⟨a1, b1⟩ := hk q s0 hs0
    obtain ⟨hvf, a2, b2⟩ := ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) (f (q, s0)).1 (f (q, s0)).2 hv1
    exact ⟨hvf, a2.trans a1, b2.trans b1⟩

lemma denomFill_59_lines {ctx : RingCtx} {L B Mlen : ℕ} (b : BranchScalarInput) (st0 : MemState)
    (hv0 : ValidMemState ctx L B Mlen st0) :
    ValidMemState ctx L B Mlen (denomFillLinesFn (b, st0)).2 ∧
    getIReg (denomFillLinesFn (b, st0)).2.1 5 = getIReg st0.1 5 ∧
    getIReg (denomFillLinesFn (b, st0)).2.1 9 = getIReg st0.1 9 :=
  denomFill_59_list _ (fun f hf => by
    have bp0 := bsiP (P.input (fun x : BranchScalarInput => encode x))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨MemStep.sr 2 bp0.a0, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨MemStep.sr 3 bp0.aDst, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨ms_aos (aos59_makeLinear 3 2 3) (realizes_makeLinear 3 2 3),
        fun _ _ h0 => (aos59_makeLinear 3 2 3).k59 _ _ _ _ _ h0.1⟩
    · exact ⟨MemStep.store 3 (P.const _ slotA), denomFill_59_keep_store 3 _⟩
    · exact ⟨MemStep.sr 2 bp0.r0, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨MemStep.sr 3 bp0.rDst, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨ms_aos (aos59_makeLinear 4 2 3) (realizes_makeLinear 4 2 3),
        fun _ _ h0 => (aos59_makeLinear 4 2 3).k59 _ _ _ _ _ h0.1⟩
    · exact ⟨MemStep.store 4 (P.const _ slotR), denomFill_59_keep_store 4 _⟩
    · exact ⟨MemStep.sr 2 bp0.s0, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨MemStep.sr 3 bp0.sDst, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · exact ⟨ms_aos (aos59_makeLinear 5 2 3) (realizes_makeLinear 5 2 3),
        fun _ _ h0 => (aos59_makeLinear 5 2 3).k59 _ _ _ _ _ h0.1⟩
    · exact ⟨MemStep.store 5 (P.const _ slotS), denomFill_59_keep_store 5 _⟩) b st0 hv0

lemma denomFill_59_col {ctx : RingCtx} {L B Mlen : ℕ} (b : BranchScalarInput) (st1 : MemState)
    (hv1 : ValidMemState ctx L B Mlen st1) :
    ValidMemState ctx L B Mlen (denomFillColLoopFn (b, st1)).2 ∧
    getIReg (denomFillColLoopFn (b, st1)).2.1 5 = getIReg st1.1 5 ∧
    getIReg (denomFillColLoopFn (b, st1)).2.1 9 = getIReg st1.1 9 := by
  have hOff : ∀ q s0, ValidMemState ctx L B Mlen s0 →
      ValidMemState ctx L B Mlen (denomFillOffYFn (q, s0)).2 ∧
      getIReg (denomFillOffYFn (q, s0)).2.1 5 = getIReg s0.1 5 ∧
      getIReg (denomFillOffYFn (q, s0)).2.1 9 = getIReg s0.1 9 :=
    denomFill_59_list _ fun f hf => by
      have hq0 := P.input (fun q : ColLoopSmall => encode q)
      have bp0 := bsiP hq0.fst; have hi0 := hq0.snd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨MemStep.load 3 (P.const _ slotA), denomFill_59_keep_load 3 _⟩
      · exact ⟨MemStep.load 4 (P.const _ slotR), denomFill_59_keep_load 4 _⟩
      · exact ⟨MemStep.load 5 (P.const _ slotS), denomFill_59_keep_load 5 _⟩
      · exact ⟨ms_aos (aos59_seriesMul 7 4 6 15) (realizes_seriesMul 7 4 6 15),
          fun _ _ h0 => (aos59_seriesMul 7 4 6 15).k59 _ _ _ _ _ h0.1⟩
      · exact ⟨ms_aos (aos59_runScan 3 0 7 3) (Realizes.runScan 3 0 7 3),
          fun _ _ h0 => (aos59_runScan 3 0 7 3).k59 _ _ _ _ _ h0.1⟩
      · exact ⟨ms_aos (aos59_seriesMul 7 6 6 15) (realizes_seriesMul 7 6 6 15),
          fun _ _ h0 => (aos59_seriesMul 7 6 6 15).k59 _ _ _ _ _ h0.1⟩
      · exact ⟨ms_aos (aos59_seriesMul 8 7 6 15) (realizes_seriesMul 8 7 6 15),
          fun _ _ h0 => (aos59_seriesMul 8 7 6 15).k59 _ _ _ _ _ h0.1⟩
      · exact ⟨ms_aos (aos59_seriesMul 9 5 7 15) (realizes_seriesMul 9 5 7 15),
          fun _ _ h0 => (aos59_seriesMul 9 5 7 15).k59 _ _ _ _ _ h0.1⟩
      · exact ⟨ms_aos (aos59_runScan 3 1 8 9) (Realizes.runScan 3 1 8 9),
          fun _ _ h0 => (aos59_runScan 3 1 8 9).k59 _ _ _ _ _ h0.1⟩
      · refine ⟨?_, fun q s0 _ => by dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩⟩
        have hp0 := P.input (fun p : ColLoopSmall × Ctrl => encode p)
        have bp' := bsiP hp0.fst.fst
        exact MemStep.ite (bp'.epsBits.listGetD hp0.fst.snd (P.const _ false))
          (memStep_runMemSteps _ fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact MemStep.sr 4 (bp0.ordT.listGetD hi0 (P.const _ []))
            · exact MemStep.sr 5 (bp0.ordU0T.listGetD hi0 (P.const _ [])))
          (memStep_runMemSteps _ fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact MemStep.sr 4 (bp0.ordF.listGetD hi0 (P.const _ []))
            · exact MemStep.sr 5 (bp0.ordU0F.listGetD hi0 (P.const _ [])))
      · exact ⟨ms_aos aos59_quadHensel realizes_quadHensel, fun _ _ h0 => aos59_quadHensel.k59 _ _ _ _ _ h0.1⟩
  have hColB : ∀ q s0, ValidMemState ctx L B Mlen s0 →
      ValidMemState ctx L B Mlen (denomFillColBodyFn (q, s0)).2 ∧
      getIReg (denomFillColBodyFn (q, s0)).2.1 5 = getIReg s0.1 5 ∧
      getIReg (denomFillColBodyFn (q, s0)).2.1 9 = getIReg s0.1 9 :=
    denomFill_59_list _ fun f hf => by
      have hq0 := P.input (fun q : ColLoopSmall => encode q)
      have bp0 := bsiP hq0.fst; have hi0 := hq0.snd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨MemStep.sr 2 (bp0.x0.listGetD hi0 (P.const _ [])), fun _ _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨MemStep.sr 3 (bp0.xDst.listGetD hi0 (P.const _ [])), fun _ _ _ => ⟨rfl, rfl⟩⟩
      · exact ⟨ms_aos (aos59_makeLinear 6 2 3) (realizes_makeLinear 6 2 3),
          fun _ _ h0 => (aos59_makeLinear 6 2 3).k59 _ _ _ _ _ h0.1⟩
      · exact ⟨MemStep.store 6 ((P.const _ 3).nadd hi0), denomFill_59_keep_store 6 _⟩
      · refine ⟨?_, fun q s0 h0 => by
          dsimp only; split_ifs
          · exact (hOff q s0 h0).2
          · exact (aos59_runScan 18 2 1 0).k59 _ _ _ _ _ h0.1
          · exact (aos59_runScan 0 2 0 0).k59 _ _ _ _ _ h0.1⟩
        have hp0 := P.input (fun p : ColLoopSmall × Ctrl => encode p)
        have bp' := bsiP hp0.fst.fst
        exact MemStep.ite ((P.const _ 0).nlt hp0.fst.snd) memStep_denomFillOffY
          (MemStep.ite (bp'.epsBits.listGetD (P.const _ 0) (P.const _ false))
            (ms_aos (aos59_runScan 18 2 1 0) (Realizes.runScan 18 2 1 0))
            (ms_aos (aos59_runScan 0 2 0 0) (Realizes.runScan 0 2 0 0)))
      · exact ⟨MemStep.store 2 (((P.const _ 3).nadd ((bp0.s.nsub (P.const _ 1)).nadd (P.const _ 1))).nadd hi0),
          denomFill_59_keep_store 2 _⟩
  have hiter : ∀ j, ValidMemState ctx L B Mlen (denomFillColStepFn^[j] ((b, 0), st1)).2 ∧
      getIReg (denomFillColStepFn^[j] ((b, 0), st1)).2.1 5 = getIReg st1.1 5 ∧
      getIReg (denomFillColStepFn^[j] ((b, 0), st1)).2.1 9 = getIReg st1.1 9 := by
    intro j; induction j with
    | zero => exact ⟨hv1, rfl, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hvj, a, b'⟩ := hColB _ _ ih.1
      exact ⟨hvj, a.trans ih.2.1, b'.trans ih.2.2⟩
  exact hiter b.s

lemma denomFill_59_nz {ctx : RingCtx} {L B Mlen : ℕ} (b : BranchScalarInput) (st2 : MemState)
    (hv2 : ValidMemState ctx L B Mlen st2) :
    ValidMemState ctx L B Mlen (denomFillNzLoopFn (b, st2)).2 ∧
    getIReg (denomFillNzLoopFn (b, st2)).2.1 5 = getIReg st2.1 5 ∧
    getIReg (denomFillNzLoopFn (b, st2)).2.1 9 = getIReg st2.1 9 := by
  have hwr : ∀ s1, ValidMemState ctx L B Mlen s1 →
      getIReg (memWriteFromSRegFn s1).1 5 = getIReg s1.1 5 ∧
      getIReg (memWriteFromSRegFn s1).1 9 = getIReg s1.1 9 := fun s1 hs1 =>
    ⟨memKeepIReg_memWriteFromSReg ctx L B Mlen s1 hs1 5 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide),
     memKeepIReg_memWriteFromSReg ctx L B Mlen s1 hs1 9 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hNzB : ∀ q s0, ValidMemState ctx L B Mlen s0 →
      ValidMemState ctx L B Mlen (denomFillNzBodyFn (q, s0)).2 ∧
      getIReg (denomFillNzBodyFn (q, s0)).2.1 5 = getIReg s0.1 5 ∧
      getIReg (denomFillNzBodyFn (q, s0)).2.1 9 = getIReg s0.1 9 := fun q s0 hs0 => by
    unfold denomFillNzBodyFn; simp only [runMemSteps_cons, runMemSteps_nil]
    set w := 2 * (q.1.s - 1) + 13
    set valT := if ((q.1.nzGrid.getD (q.2 / w) []).getD (q.2 % w) (false, false)).1 = true
      then rOne (modSafe s0.1.1.1) s0.1.1.2.length else rZero s0.1.1.2.length
    set tgtT := min (idxNzT (getIReg s0.1 5) (getIReg s0.1 4) (getIReg s0.1 9) (q.2 / w) (q.2 % w)) (ctrlMemCap s0.1)
    set c1 := setIReg (setSReg s0.1 0 valT) 3 tgtT
    have hM' := hs0.1.1.2.1.1
    have hveT : ValidElem ctx valT := by
      dsimp only [valT]; rw [hs0.1.1.1, modSafe_eq hM']; split_ifs
      · exact rOne_valid hM'
      · exact validElem_rZero hs0.1.1.2.1
    have h5_1 : getIReg c1 5 = getIReg s0.1 5 :=
      getIReg_set_ne (by simp [setSReg, hs0.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)
    have h9_1 : getIReg c1 9 = getIReg s0.1 9 :=
      getIReg_set_ne (by simp [setSReg, hs0.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)
    have hv1 : ValidMemState ctx L B Mlen (c1, s0.2.1, s0.2.2) := by
      have hcapB : ctrlMemCap s0.1 ≤ B := by
        unfold ctrlMemCap; rw [show getIReg s0.1 4 = L from hs0.1.1.2.2.2.2.2.1]; exact hs0.2.2.2
      exact ⟨⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hs0.1.1 hveT) (by decide)
        ((Nat.min_le_right _ _).trans hcapB), hs0.1.2⟩, hs0.2.1, hs0.2.2.1, by simp [h5_1, h9_1, hs0.2.2.2]⟩
    set s2 := memWriteFromSRegFn (c1, s0.2.1, s0.2.2)
    have hv2' : ValidMemState ctx L B Mlen s2 := memValidPres_memWriteFromSReg ctx L B Mlen _ hv1
    obtain ⟨h5_2, h9_2⟩ := hwr _ hv1
    set valP := if ((q.1.nzGrid.getD (q.2 / w) []).getD (q.2 % w) (false, false)).2 = true
      then rOne (modSafe s2.1.1.1) s2.1.1.2.length else rZero s2.1.1.2.length
    set tgtP := min (idxNzP (getIReg s2.1 5) (getIReg s2.1 4) (getIReg s2.1 9) (q.2 / w) (q.2 % w)) (ctrlMemCap s2.1)
    set c3 := setIReg (setSReg s2.1 0 valP) 3 tgtP
    have hveP : ValidElem ctx valP := by
      dsimp only [valP]; rw [hv2'.1.1.1, modSafe_eq hM']; split_ifs
      · exact rOne_valid hM'
      · exact validElem_rZero hv2'.1.1.2.1
    have h5_3 : getIReg c3 5 = getIReg s2.1 5 :=
      getIReg_set_ne (by simp [setSReg, hv2'.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)
    have h9_3 : getIReg c3 9 = getIReg s2.1 9 :=
      getIReg_set_ne (by simp [setSReg, hv2'.1.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)
    have hv3 : ValidMemState ctx L B Mlen (c3, s2.2.1, s2.2.2) := by
      have hcapB : ctrlMemCap s2.1 ≤ B := by
        unfold ctrlMemCap; rw [show getIReg s2.1 4 = L from hv2'.1.1.2.2.2.2.2.1]; exact hv2'.2.2.2
      exact ⟨⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hv2'.1.1 hveP) (by decide)
        ((Nat.min_le_right _ _).trans hcapB), hv2'.1.2⟩, hv2'.2.1, hv2'.2.2.1, by simp [h5_3, h9_3, hv2'.2.2.2]⟩
    have hv4 := memValidPres_memWriteFromSReg ctx L B Mlen _ hv3
    obtain ⟨h5_4, h9_4⟩ := hwr _ hv3
    exact ⟨hv4, h5_4.trans (h5_3.trans (h5_2.trans h5_1)), h9_4.trans (h9_3.trans (h9_2.trans h9_1))⟩
  have hiter : ∀ j, ValidMemState ctx L B Mlen (denomFillNzStepFn^[j] ((b, 0), st2)).2 ∧
      getIReg (denomFillNzStepFn^[j] ((b, 0), st2)).2.1 5 = getIReg st2.1 5 ∧
      getIReg (denomFillNzStepFn^[j] ((b, 0), st2)).2.1 9 = getIReg st2.1 9 := by
    intro j; induction j with
    | zero => exact ⟨hv2, rfl, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hvj, a, b'⟩ := hNzB _ _ ih.1
      exact ⟨hvj, a.trans ih.2.1, b'.trans ih.2.2⟩
  exact hiter (nzGridTotal b)

lemma forRegCap7_keep59 {limFn : Ctrl → ℕ} {body : MemState → MemState}
    (hp : MemValidPres body)
    (h5 : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg (body st).1 5 = getIReg st.1 5)
    (h9 : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg (body st).1 9 = getIReg st.1 9) :
    ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      getIReg (forRegCapFn 7 limFn body st).1 5 = getIReg st.1 5 ∧
      getIReg (forRegCapFn 7 limFn body st).1 9 = getIReg st.1 9 := by
  intro ctx L B Mlen st hv
  have hv0 := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have hlen := hv.1.1.2.2.2.1
  have hiter : ∀ n,
      let sn := (forRegCapStep 7 body)^[n] (zeroIRegFn 7 st.1, st.2.1, st.2.2)
      ValidMemState ctx L B Mlen sn ∧
      getIReg sn.1 5 = getIReg st.1 5 ∧ getIReg sn.1 9 = getIReg st.1 9 := by
    intro n; induction n with
    | zero =>
      exact ⟨hv0, getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set sn := (forRegCapStep 7 body)^[n] (zeroIRegFn 7 st.1, st.2.1, st.2.2)
      have hvb := hp ctx L B Mlen sn ih.1
      refine ⟨memValidPres_forRegCapStep (by decide) (by decide) (by decide) hp ctx L B Mlen sn ih.1, ?_, ?_⟩
      · exact (getIReg_set_ne hvb.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans
          ((h5 ctx L B Mlen sn ih.1).trans ih.2.1)
      · exact (getIReg_set_ne hvb.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans
          ((h9 ctx L B Mlen sn ih.1).trans ih.2.2)
  obtain ⟨hv1, h5_1, h9_1⟩ := hiter (min (limFn st.1) (ctrlMemCap st.1))
  exact ⟨(getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans h5_1,
    (getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans h9_1⟩

lemma denomCommonMemoSeries_keep59 {ctx : RingCtx} {K m : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) (seriesMemLen m (K + 1) (3 ^ m)) (seriesMemLen m (K + 1) (3 ^ m)) st)
    (h5 : getIReg st.1 5 = m) (h9 : getIReg st.1 9 = 3 ^ m) :
    getIReg (denomCommonMemoSeriesFn st).1 5 = m ∧
    getIReg (denomCommonMemoSeriesFn st).1 9 = 3 ^ m := by
  set Mlen := seriesMemLen m (K + 1) (3 ^ m)
  obtain ⟨stA, hstA⟩ := eq_step fillAxisMemFn st
  have hkeepA := forRegCap7_keep59 (limFn := fun c => 2 * getIReg c 5 + 8)
    memValidPres_fillAxisStep
    (fun ctx' L B Ml s' hv' => memKeepIReg_fillAxisStep ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => memKeepIReg_fillAxisStep ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen st hv
  change getIReg (fillAxisMemFn st).1 5 = _ ∧ getIReg (fillAxisMemFn st).1 9 = _ at hkeepA
  rw [hstA] at hkeepA
  have hvA := memValidPres_fillAxisMem ctx (K + 1) Mlen Mlen st hv; rw [hstA] at hvA
  obtain ⟨stB, hstB⟩ := eq_step fillRowMemFn stA
  have hkeepB := forRegCap7_keep59 (limFn := fun c => 2 * (getIReg c 5 + 1)) memValidPres_fillRowOuterStep
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 8) memValidPres_fillRowInnerStep memKeepIReg_fillRowInnerStep
      ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 8) memValidPres_fillRowInnerStep memKeepIReg_fillRowInnerStep
      ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen stA hvA
  change getIReg (fillRowMemFn stA).1 5 = _ ∧ getIReg (fillRowMemFn stA).1 9 = _ at hkeepB
  rw [hstB] at hkeepB
  have hvB := memValidPres_fillRowMem ctx (K + 1) Mlen Mlen stA hvA; rw [hstB] at hvB
  obtain ⟨stC, hstC⟩ := eq_step fillDPMemFn stB
  have hkeepC := forRegCap7_keep59 (limFn := fun c => getIReg c 9) memValidPres_fillDPOuterStep
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 13) memValidPres_fillDPInnerStep memKeepIReg_fillDPInnerStep
      ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 13) memValidPres_fillDPInnerStep memKeepIReg_fillDPInnerStep
      ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen stB hvB
  change getIReg (fillDPMemFn stB).1 5 = _ ∧ getIReg (fillDPMemFn stB).1 9 = _ at hkeepC
  rw [hstC] at hkeepC
  have hvC := memValidPres_fillDPMem ctx (K + 1) Mlen Mlen stB hvB; rw [hstC] at hvC
  set stC0 := liftAoS (runScanFn 18 colDen 1 0) stC
  have hvC0 := memValidPres_runScan 18 colDen 1 0 ctx (K + 1) Mlen Mlen stC hvC
  have h5C0 : getIReg stC0.1 5 = getIReg stC.1 5 :=
    runScanFn_getIReg_ne 18 colDen 1 0 hvC.1 (by unfold numIRegs; omega) (by decide)
  have h9C0 : getIReg stC0.1 9 = getIReg stC.1 9 :=
    runScanFn_getIReg_ne 18 colDen 1 0 hvC.1 (by unfold numIRegs; omega) (by decide)
  have hkeepD := forRegCap7_keep59 (limFn := fun c => getIReg c 9) memValidPres_prodDenomOuterStep
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun _ => 13) memValidPres_prodDenomInnerBody memKeepIReg_prodDenomInnerBody
      ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun _ => 13) memValidPres_prodDenomInnerBody memKeepIReg_prodDenomInnerBody
      ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen stC0 hvC0
  have hfin : denomCommonMemoSeriesFn st = prodDenomLoopFn stC0 := by
    unfold denomCommonMemoSeriesFn prodDenomMemFn; dsimp only [Function.comp_apply]; rw [hstA, hstB, hstC]
  rw [hfin]
  exact ⟨hkeepD.1.trans (h5C0.trans (hkeepC.1.trans (hkeepB.1.trans (hkeepA.1.trans h5)))),
    hkeepD.2.trans (h9C0.trans (hkeepC.2.trans (hkeepB.2.trans (hkeepA.2.trans h9))))⟩

lemma seq_S {M₁ M₂ : StackVM.Machine} {a b c : StackVM.Store} {t₁ t₂ S : ℕ}
    (h₁ : SpaceRuns M₁ a b t₁ S) (h₂ : SpaceRuns M₂ b c t₂ S) :
    SpaceRuns (M₁.seq M₂) a c (t₁ + t₂) S :=
  (seq_space h₁ h₂).mono le_rfl (max_le le_rfl le_rfl)

lemma to_S (S' : ℕ) {M : StackVM.Machine} {a b : StackVM.Store} {t S : ℕ}
    (h : SpaceRuns M a b t S) (hS : S ≤ S') : SpaceRuns M a b t S' :=
  h.mono le_rfl hS

lemma max_add_eq (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
lemma add_max_eq (a b c : ℕ) : a + max b c = max (a + b) (a + c) := by omega

set_option maxRecDepth 1024 in
set_option maxHeartbeats 2400000 in
/-- Full `SpaceRuns` realization of `denomPowMemFn` (`denomPowMachine`):
allocates `mem_den`, populates it from `b`, runs `DenomMemoVM.denomCommonMemoSeriesFn`, raises
`colDen` to `b.e₀` in `col 3`, discards `mem_den` while preserving `rs_den` via `arrayRevToAux` /
`arrayRevFromAux`, and stores `col 3 → bwD0Pow` of `mem_work`! -/
theorem denomPowMachine_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (K B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ctx = (b.p, b.fRem) →
        b.nzGrid.length = 3 ^ (b.s - 1) →
        0 < b.s →
        ValidMemState ctx (K + 1) B Mlen st →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        let L := K + 1
        let m := b.s - 1
        let Mlen_den := seriesMemLen m L (3 ^ m)
        let N_den := 3 ^ (m + 1) * (2 * (m + 1) + 13)
        let B_max := max B Mlen_den
        let res := denomPowMemFn (b, st)
        SpaceRuns M
          (smallMemStore b st s u)
          (smallMemStore res.1 res.2 s u)
          (C * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B_max + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen_den + memWidthBound ctx Mlen +
            s.length + u.length +
            C * (N_den * L * D_ring ctx ^ k + (D_unit ctx B_max + Wx + 2) ^ k)) := by
  -- 1. Compile all sub-machines:
  obtain ⟨C_al, k_al, hAlloc⟩ := allocArray_space
  obtain ⟨M_fl, C_fl, k_fl, hM_fl⟩ := memStep_denomFillLines.rel
  obtain ⟨M_fc, C_fc, k_fc, hM_fc⟩ := denomFillColLoopFn_spaceRuns
  obtain ⟨M_fn, C_fn, k_fn, hM_fn⟩ := denomFillNzLoopFn_spaceRuns
  obtain ⟨M_den, C_dt, k_dt, C_ds, k_ds, hM_den⟩ := denomCommonMemoSeries_spaceRuns
  obtain ⟨M_pw, C_pw, k_pw, hM_pw⟩ := memStep_denomBinPow.rel
  obtain ⟨M_st, C_st, k_st, hM_st⟩ := (MemStep.store 3 (P.const (fun _ : BranchScalarInput => encode _) bwD0Pow)).rel
  -- 2. Compile the 4 small `BinaryPT.P` wiring transitions:
  have hp := P.input (fun p : BranchScalarInput × Ctrl => encode p)
  have bp := bsiP hp.fst
  have hc := hp.snd
  have hctx_P : P (fun p : BranchScalarInput × Ctrl => encode p) (fun p => (p.1.p, p.1.fRem)) :=
    bp.p.pair bp.fRem
  have hrem_sm : Small (fun p : BranchScalarInput × Ctrl => encode p) (fun p => p.1.fRem.length) :=
    bp.fRem.length_small
  have hL_P := P_getIReg hc 4
  have hm_P := bp.s.nsub (P.const _ 1)
  have hp3_P := bp.nzGrid.length
  have hMlenDen_P : P (fun p : BranchScalarInput × Ctrl => encode p)
      (fun p => seriesMemLen (p.1.s - 1) (getIReg p.2 4) p.1.nzGrid.length) := by
    have hAx := ((P.const _ 2).nmul hm_P).nadd (P.const _ 5)
    have hRow := hAx.nadd ((P.const _ 2).nmul (((P.const _ 2).nmul hm_P).nadd (P.const _ 8)))
    have hDP := hRow.nadd ((((P.const _ 2).nmul (hm_P.nadd (P.const _ 1))).nmul (P.const _ 2)).nmul
      (((P.const _ 4).nmul hm_P).nadd (P.const _ 15)))
    have hTail := ((P.const _ 2).nmul hp3_P).nmul (((P.const _ 2).nmul hm_P).nadd (P.const _ 13))
    exact (((hDP.nadd hTail).nmul hL_P).nadd hTail).congr fun _ => by
      unfold seriesMemLen seriesNzBase seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; rfl
  have hrZero_P : P (fun p : BranchScalarInput × Ctrl => encode p) (fun p => encode (rZero p.1.fRem.length)) :=
    P.of_raw (OuterVMKit.P_rZero bp.fRem.length hrem_sm).raw
  have hRow0_P : P (fun p : BranchScalarInput × Ctrl => encode p) (fun p => encode (mkZeroRow (p.1.p, p.1.fRem))) :=
    P.of_raw (P_mkZeroRow hctx_P hrem_sm).raw
  have hcDen_P : P (fun p : BranchScalarInput × Ctrl => encode p)
      (fun p => mkInitCtrl (p.1.p, p.1.fRem) (getIReg p.2 4) (p.1.s - 1) p.1.nzGrid.length) :=
    P_mkInitCtrl hctx_P hrem_sm hL_P hm_P hp3_P
  obtain ⟨M_prepMem, k_pm, hM_pm⟩ := P_spaceRuns_tight (X := fun p : BranchScalarInput × Ctrl => encode p)
    (f := fun p => (p, (seriesMemLen (p.1.s - 1) (getIReg p.2 4) p.1.nzGrid.length, encode (rZero p.1.fRem.length))))
    (hp.pair (hMlenDen_P.pair hrZero_P))
  obtain ⟨M_prepRs, k_pr, hM_pr⟩ := P_spaceRuns_tight (X := fun p : BranchScalarInput × Ctrl => encode p)
    (f := fun p => (p, (getIReg p.2 4, encode (mkZeroRow (p.1.p, p.1.fRem)))))
    (hp.pair (hL_P.pair hRow0_P))
  obtain ⟨M_mkDen, k_md, hM_md⟩ := P_spaceRuns_tight (X := fun p : BranchScalarInput × Ctrl => encode p)
    (f := fun p => (p.2, (p.1, mkInitCtrl (p.1.p, p.1.fRem) (getIReg p.2 4) (p.1.s - 1) p.1.nzGrid.length)))
    (hc.pair (hp.fst.pair hcDen_P))
  have hpp := P.input (fun p : Ctrl × (BranchScalarInput × Ctrl) => encode p)
  obtain ⟨M_unmk, k_um, hM_um⟩ := P_spaceRuns_tight (X := fun p : Ctrl × (BranchScalarInput × Ctrl) => encode p)
    (f := fun p => (p.2.1, p.1)) (hpp.snd.fst.pair hpp.fst)
  -- Assemble the machine:
  -- The machines, exponents and budgets are opaque variables with defining equations rather than
  -- `let`s: a checker that substitutes a `let` value into its body copies the whole remaining
  -- proof once per binder, and this proof is long.
  obtain ⟨M_discardRs, hM_discardRs⟩ : ∃ M : StackVM.Machine,
      M = stash.seq (discardArrayMachine.seq restore) := ⟨_, rfl⟩
  obtain ⟨M_allocMem, hM_allocMem⟩ : ∃ M : StackVM.Machine,
      M = M_prepMem.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore))) := ⟨_, rfl⟩
  obtain ⟨M_allocRs, hM_allocRs⟩ : ∃ M : StackVM.Machine,
      M = M_prepRs.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore))) := ⟨_, rfl⟩
  obtain ⟨M_enterDen, hM_enterDen⟩ : ∃ M : StackVM.Machine,
      M = M_mkDen.seq (unpairTag.seq stash) := ⟨_, rfl⟩
  obtain ⟨M_runDen, hM_runDen⟩ : ∃ M : StackVM.Machine,
      M = M_fl.seq (M_fc.seq (M_fn.seq ((underSmall M_den).seq M_pw))) := ⟨_, rfl⟩
  obtain ⟨M_exitDen, hM_exitDen⟩ : ∃ M : StackVM.Machine,
      M = stash.seq (arrayRevToAux.seq (discardArrayMachine.seq (arrayRevFromAux.seq
        (restore.seq (restore.seq (pairTag.seq M_unmk)))))) := ⟨_, rfl⟩
  obtain ⟨M_all, hM_all⟩ : ∃ M : StackVM.Machine,
      M = M_discardRs.seq (M_allocMem.seq (M_allocRs.seq (M_enterDen.seq (M_runDen.seq (M_exitDen.seq M_st))))) :=
    ⟨_, rfl⟩
  obtain ⟨kMax, hkMax⟩ : ∃ k : ℕ,
      k = k_al + k_fl + k_fc + k_fn + k_dt + k_ds + k_pw + k_st + k_pm + k_pr + k_md + k_um + 2 := ⟨_, rfl⟩
  obtain ⟨C_sum, hCsum⟩ : ∃ c : ℕ, c = C_al + C_fl + C_fc + C_fn + C_dt + C_ds + C_pw + C_st + 200 := ⟨_, rfl⟩
  refine ⟨M_all, 100 * 4 ^ kMax * C_sum, kMax + 2,
    fun ctx K B Mlen Wx b st s u hctx hnzlen hs_pos hv hwb hbs => ?_⟩
  subst hctx
  set L := K + 1
  set m := b.s - 1
  set Mlen_den := seriesMemLen m L (3 ^ m)
  set N_den := 3 ^ (m + 1) * (2 * (m + 1) + 13)
  set B_max := max B Mlen_den
  have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
  have hDB_le : D_unit (b.p, b.fRem) B ≤ D_unit (b.p, b.fRem) B_max := by
    have : B.size ≤ B_max.size := Nat.size_le_size (le_max_left B Mlen_den)
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hDD_le : D_unit (b.p, b.fRem) Mlen_den ≤ D_unit (b.p, b.fRem) B_max := by
    have : Mlen_den.size ≤ B_max.size := Nat.size_le_size (le_max_right B Mlen_den)
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hDr_le : D_ring (b.p, b.fRem) ≤ D_unit (b.p, b.fRem) B_max := by
    have : elemWidthBound (b.p, b.fRem) ≤ rowWidthBound (b.p, b.fRem) := by unfold rowWidthBound numSlots; omega
    unfold D_ring D_unit ctrlWidthBound; omega
  set D0 := D_unit (b.p, b.fRem) B_max + Wx + 2 with hD0
  clear_value D0
  have hD0_ge2 : 2 ≤ D0 := by omega
  have hD0_pos : 1 ≤ D0 := by omega
  have hD0_le_pow : ∀ e, 1 ≤ e → D0 ≤ D0 ^ e := fun e he => Nat.le_self_pow (by omega) D0
  have hD0_pow_mono : ∀ e ≤ kMax, D0 ^ e ≤ D0 ^ kMax := fun e he => Nat.pow_le_pow_right hD0_pos he
  have hcw_w : (encode st.1).width ≤ ctrlWidthBound (b.p, b.fRem) B := width_encode_ctrl_le hv.1.1
  have hcw_le_D0 : ctrlWidthBound (b.p, b.fRem) B ≤ D0 := by
    have : ctrlWidthBound (b.p, b.fRem) B ≤ D_unit (b.p, b.fRem) B := by unfold D_unit; omega
    omega
  have hcwD_le_D0 : ctrlWidthBound (b.p, b.fRem) Mlen_den ≤ D0 := by
    have : ctrlWidthBound (b.p, b.fRem) Mlen_den ≤ D_unit (b.p, b.fRem) Mlen_den := by unfold D_unit; omega
    omega
  have hrw_le_D0 : rowWidthBound (b.p, b.fRem) ≤ D0 := by
    have : rowWidthBound (b.p, b.fRem) ≤ D_unit (b.p, b.fRem) B_max := by unfold D_unit; omega
    omega
  have hew_le_D0 : elemWidthBound (b.p, b.fRem) ≤ D0 := by
    have : elemWidthBound (b.p, b.fRem) ≤ rowWidthBound (b.p, b.fRem) := by unfold rowWidthBound numSlots; omega
    omega
  have hL_le_Mden : L ≤ Mlen_den := by
    have h1 : 1 ≤ seriesNumSlots m (3 ^ m) := by
      unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : L ≤ seriesNumSlots m (3 ^ m) * L := Nat.le_mul_of_pos_left L h1
    unfold Mlen_den seriesMemLen seriesNzBase; omega
  have hm_le_Mden : m ≤ Mlen_den := by
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have h2 : m ≤ 2 * 3 ^ m * (2 * m + 13) :=
      calc m ≤ 1 * (2 * m + 13) := by omega
        _ ≤ 2 * 3 ^ m * (2 * m + 13) := Nat.mul_le_mul_right _ (by omega)
    unfold Mlen_den seriesMemLen; omega
  have h3m_le_Mden : 3 ^ m ≤ Mlen_den := by
    have h2 : 3 ^ m ≤ 2 * 3 ^ m * (2 * m + 13) :=
      calc 3 ^ m = 3 ^ m * 1 := (Nat.mul_one _).symm
        _ ≤ 3 ^ m * (2 * (2 * m + 13)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 3 ^ m * (2 * m + 13) := by ring
    unfold Mlen_den seriesMemLen; omega
  -- Initial `stDen0` validity and intermediate states:
  set cDen0 := mkInitCtrl (b.p, b.fRem) L m (3 ^ m)
  set rsDen0 := List.replicate L (mkZeroRow (b.p, b.fRem))
  set memDen0 := List.replicate Mlen_den (rZero b.fRem.length)
  set stDen0 : MemState := (cDen0, rsDen0, memDen0)
  have hvDen0 : ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den stDen0 :=
    validMemState_mkInit hv.1.1.2.1 hL_le_Mden hm_le_Mden h3m_le_Mden le_rfl
  set stDen1 := (denomFillLinesFn (b, stDen0)).2 with hstDen1
  have hfst1 : (denomFillLinesFn (b, stDen0)).1 = b :=
    runMemSteps_fst _ (fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) _
  have hvDen1 : ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den stDen1 :=
    (memStep_denomFillLines.vp _ L Mlen_den Mlen_den Wx b stDen0 hvDen0 hwb).1
  set stDen2 := (denomFillColLoopFn (b, stDen1)).2 with hstDen2
  have hcol_inv : ∀ j ≤ b.s,
      (denomFillColStepFn^[j] ((b, 0), stDen1)).1 = (b, j) ∧
      ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den (denomFillColStepFn^[j] ((b, 0), stDen1)).2 := by
    intro j hj; induction j with
    | zero => exact ⟨rfl, hvDen1⟩
    | succ j ih =>
      obtain ⟨ha, hb⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      rcases heq : denomFillColStepFn^[j] ((b, 0), stDen1) with ⟨q, sj⟩
      rw [heq] at ha hb; dsimp only at ha hb; subst ha
      have hvp := memStep_denomFillColBody.vp _ L Mlen_den Mlen_den (encode (b, j)).width (b, j) sj hb le_rfl
      have hff := denomFillColBodyFn_fst ((b, j), sj)
      have hs_eq : denomFillColStepFn ((b, j), sj) = ((b, j + 1), (denomFillColBodyFn ((b, j), sj)).2) := by
        unfold denomFillColStepFn; simp only [runMemSteps_cons, runMemSteps_nil, hff, Nat.min_eq_left hj]
      rw [hs_eq]; exact ⟨rfl, hvp.1⟩
  have hfst2 : (denomFillColLoopFn (b, stDen1)).1 = b := by
    dsimp only [denomFillColLoopFn]; rw [(hcol_inv b.s le_rfl).1]
  have hvDen2 : ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den stDen2 := (hcol_inv b.s le_rfl).2
  set stDen3 := (denomFillNzLoopFn (b, stDen2)).2 with hstDen3
  have hnz_inv : ∀ j ≤ nzGridTotal b,
      (denomFillNzStepFn^[j] ((b, 0), stDen2)).1 = (b, j) ∧
      ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den (denomFillNzStepFn^[j] ((b, 0), stDen2)).2 := by
    intro j hj; induction j with
    | zero => exact ⟨rfl, hvDen2⟩
    | succ j ih =>
      obtain ⟨ha, hb⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      rcases heq : denomFillNzStepFn^[j] ((b, 0), stDen2) with ⟨q, sj⟩
      rw [heq] at ha hb; dsimp only at ha hb; subst ha
      have hvp := memStep_denomFillNzBody.vp _ L Mlen_den Mlen_den (encode (b, j)).width (b, j) sj hb le_rfl
      have hff := denomFillNzBodyFn_fst ((b, j), sj)
      have hs_eq : denomFillNzStepFn ((b, j), sj) = ((b, j + 1), (denomFillNzBodyFn ((b, j), sj)).2) := by
        unfold denomFillNzStepFn; simp only [runMemSteps_cons, runMemSteps_nil, hff, Nat.min_eq_left hj]
      rw [hs_eq]; exact ⟨rfl, hvp.1⟩
  have hfst3 : (denomFillNzLoopFn (b, stDen2)).1 = b := by
    dsimp only [denomFillNzLoopFn]; rw [(hnz_inv (nzGridTotal b) le_rfl).1]
  have hvDen3 : ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den stDen3 := (hnz_inv (nzGridTotal b) le_rfl).2
  -- Preservation of `ireg 5 = m` and `ireg 9 = 3 ^ m` through `denomFillLinesFn`, `denomFillColLoopFn`, `denomFillNzLoopFn`:
  have h59_den3 : getIReg stDen3.1 5 = m ∧ getIReg stDen3.1 9 = 3 ^ m := by
    obtain ⟨_, h5_1, h9_1⟩ := denomFill_59_lines b stDen0 hvDen0
    obtain ⟨_, h5_2, h9_2⟩ := denomFill_59_col b stDen1 hvDen1
    obtain ⟨_, h5_3, h9_3⟩ := denomFill_59_nz b stDen2 hvDen2
    exact ⟨h5_3.trans (h5_2.trans (h5_1.trans (by simp [stDen0, cDen0, mkInitCtrl, getIReg]))),
      h9_3.trans (h9_2.trans (h9_1.trans (by simp [stDen0, cDen0, mkInitCtrl, getIReg])))⟩
  set stDen4 := denomCommonMemoSeriesFn stDen3 with hstDen4
  have hvDen4 : ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den stDen4 :=
    memValidPres_denomCommonMemoSeries _ L Mlen_den Mlen_den stDen3 hvDen3
  set stDen5 := (denomBinPowFn (b, stDen4)).2 with hstDen5
  have hfst5 : (denomBinPowFn (b, stDen4)).1 = b :=
    runMemSteps_fst _ (fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> rfl) _
  have hvDen5 : ValidMemState (b.p, b.fRem) L Mlen_den Mlen_den stDen5 :=
    (memStep_denomBinPow.vp _ L Mlen_den Mlen_den Wx b stDen4 hvDen4 hwb).1
  have hstDen5_eq : stDen5 = denomComputeOnDenFn b (getIReg st.1 4) := by
    dsimp only [stDen5, stDen4, stDen3, stDen2, stDen1, stDen0, cDen0, rsDen0, memDen0, Mlen_den, m,
      denomComputeOnDenFn]
    rw [h4, hnzlen]
  clear_value stDen5 stDen4 stDen3 stDen2 stDen1
  -- Now compose the 7 `SpaceRuns` phases cleanly!
  set memTail := arrayBits (st.2.2.map encode) ++ s
  set uCW := (encode st.1).bits ++ u
  have hmemTail_len : memTail.length ≤ memWidthBound (b.p, b.fRem) Mlen + s.length := by
    dsimp only [memTail]; rw [List.length_append]
    have := arrayBits_mem_length_le hv.2.1 hv.2.2.1; omega
  have hw_rs_w := arrayBits_rows_le hv.1.2.1 hv.1.2.2
  have hw_rs_d5 := arrayBits_rows_le hvDen5.1.2.1 hvDen5.1.2.2
  have hw_mem_d5 := arrayBits_mem_length_le hvDen5.2.1 hvDen5.2.2.1
  have hw_mem_d0 := arrayBits_mem_length_le hvDen0.2.1 hvDen0.2.2.1
  set W_tot := arrayWidthBound (b.p, b.fRem) L + memWidthBound (b.p, b.fRem) Mlen_den +
    memWidthBound (b.p, b.fRem) Mlen + s.length + u.length +
    100 * 4 ^ kMax * C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2) + D0 ^ (kMax + 2))
  have hW_tot_eq : W_tot = arrayWidthBound (b.p, b.fRem) L + memWidthBound (b.p, b.fRem) Mlen_den +
      memWidthBound (b.p, b.fRem) Mlen + s.length + u.length +
      100 * (4 ^ kMax * C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2))) +
      100 * (4 ^ kMax * C_sum * D0 ^ (kMax + 2)) := by dsimp only [W_tot]; ring
  have hD0_k : D0 ^ kMax ≤ D0 ^ (kMax + 2) := Nat.pow_le_pow_right hD0_pos (by omega)
  have hD0_1 : D0 ≤ D0 ^ (kMax + 2) := Nat.le_self_pow (by omega) D0
  have hDr_k : D_ring (b.p, b.fRem) ^ k_ds ≤ D_ring (b.p, b.fRem) ^ (kMax + 2) :=
    Nat.pow_le_pow_right (by have := D_ring_ge_three (b.p, b.fRem); omega) (by omega)
  have h4k_pos : 1 ≤ 4 ^ kMax := Nat.one_le_pow _ _ (by decide)
  have hcsum_pos : 1 ≤ C_sum := by omega
  have h4kD_le : 4 ^ kMax * D0 ^ kMax ≤ 4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hcsum_pos) hD0_k
  have hCsumD_le : C_sum * D0 ^ (kMax + 2) ≤ 4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h4k_pos)
  have hD0_big : D0 ≤ 4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
    hD0_1.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos h4k_pos hcsum_pos))
  have hZ_nn : 0 ≤ 4 ^ kMax * C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2)) := Nat.zero_le _
  obtain ⟨A_base, hA_base⟩ : ∃ a : ℕ, a = arrayWidthBound (b.p, b.fRem) L + memWidthBound (b.p, b.fRem) Mlen_den +
    memWidthBound (b.p, b.fRem) Mlen + s.length + u.length := ⟨_, rfl⟩
  obtain ⟨B_big, hB_big⟩ : ∃ x : ℕ, x = 4 ^ kMax * C_sum * D0 ^ (kMax + 2) := ⟨_, rfl⟩
  have hW_max : ∀ {a b' c : ℕ}, a ≤ A_base + 50 * B_big → b' ≤ A_base + 50 * B_big → c ≤ 50 * B_big →
      max a b' + c ≤ W_tot := by
    intro a b' c ha hb hc; rw [hW_tot_eq]; omega
  have hW_max2 : ∀ {a b' c d : ℕ}, a ≤ A_base + 50 * B_big → b' ≤ A_base + 50 * B_big → c + d ≤ 50 * B_big →
      max a b' + c + d ≤ W_tot := by
    intro a b' c d ha hb hc; rw [hW_tot_eq]; omega
  have hW_max0 : ∀ {a b' : ℕ}, a ≤ A_base + 50 * B_big → b' ≤ A_base + 50 * B_big →
      max a b' ≤ W_tot := by
    intro a b' ha hb; rw [hW_tot_eq]; omega
  have hW_addmax : ∀ {a b' c d : ℕ}, a + b' + d ≤ A_base + 100 * B_big → a + c + d ≤ A_base + 100 * B_big →
      a + max b' c + d ≤ W_tot := by
    intro a b' c d h1 h2; rw [hW_tot_eq]; omega
  have hpair_w : (encode (b, st.1)).width + 2 ≤ 2 * D0 := by
    have : ctrlWidthBound (b.p, b.fRem) B ≤ D_unit (b.p, b.fRem) B := by unfold D_unit; omega
    change (encode b).width + (encode st.1).width + 1 + 2 ≤ _; omega
  have hwb_le_D0 : (encode b).width ≤ D0 := by omega
  have hrw_le_D0 : rowWidthBound (b.p, b.fRem) ≤ D0 := by
    have : rowWidthBound (b.p, b.fRem) ≤ D_unit (b.p, b.fRem) B_max := by unfold D_unit; omega
    omega
  have hew_le_D0 : elemWidthBound (b.p, b.fRem) ≤ D0 := by
    have : elemWidthBound (b.p, b.fRem) ≤ rowWidthBound (b.p, b.fRem) := by unfold rowWidthBound numSlots; omega
    omega
  have hpow_2 : ∀ e ≤ kMax, ((encode (b, st.1)).width + 2) ^ e ≤ 4 ^ kMax * D0 ^ kMax := fun e he => by
    calc ((encode (b, st.1)).width + 2) ^ e ≤ (2 * D0) ^ e := Nat.pow_le_pow_left hpair_w e
      _ = 2 ^ e * D0 ^ e := mul_pow 2 D0 e
      _ ≤ 4 ^ kMax * D0 ^ kMax :=
          Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide) e).trans (Nat.pow_le_pow_right (by decide) he))
            (hD0_pow_mono e he)
  -- Phase 1: `M_discardRs`
  have hP1 : SpaceRuns M_discardRs
      (smallMemStore b st s u)
      (io ((encode (b, st.1)).bits ++ memTail) u)
      (L * (6 * rowWidthBound (b.p, b.fRem) + 5) + 12 * (encode (b, st.1)).width + 8) W_tot := by
    rw [hM_discardRs]
    have ha := stash_space (encode (b, st.1)) (arrayBits (st.2.1.map encode) ++ memTail) u
    have hb := discardArray_space (st.2.1.map encode) memTail ((encode (b, st.1)).bits ++ u) (rowWidthBound (b.p, b.fRem))
      (fun t ht => by rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.1.2.2 r hr))
    rw [List.length_map, hv.1.2.1] at hb
    have hc' := restore_space (encode (b, st.1)) memTail u
    have h2 : L * (2 * rowWidthBound (b.p, b.fRem) + 1) + 1 = arrayWidthBound (b.p, b.fRem) L := rfl
    have ha' := ha.mono le_rfl (by
      simp only [List.length_append]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_w, hmemTail_len, hpair_w, hD0_big, hD0_pos])
    have hb' := to_S W_tot hb (by
      simp only [List.length_append, Tree.bits_length]; rw [h2]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hpair_w, hrw_le_D0, hD0_big, hD0_pos])
    have hc'' := hc'.mono le_rfl (by
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hpair_w, hD0_big, hD0_pos])
    exact (seq_S ha' (seq_S hb' hc'')).mono (by omega) le_rfl
  -- Phase 2: `M_allocMem`
  have hP2 : SpaceRuns M_allocMem
      (io ((encode (b, st.1)).bits ++ memTail) u)
      (io ((encode (b, st.1)).bits ++ (arrayBits (memDen0.map encode) ++ memTail)) u)
      (C_al * (Mlen_den + 1) * (Mlen_den.size + elemWidthBound (b.p, b.fRem) + 2) ^ k_al +
        4 ^ kMax * D0 ^ kMax + 12 * (encode (b, st.1)).width + 7) W_tot := by
    rw [hM_allocMem]
    have h1 := hM_pm (b, st.1) memTail u
    rw [h4, hnzlen] at h1
    have h2 := unpairTag_space (encode (b, st.1)) (encode (Mlen_den, encode (rZero b.fRem.length))) memTail u
    have h3 := stash_space (encode (b, st.1)) ((encode (Mlen_den, encode (rZero b.fRem.length))).bits ++ memTail) u
    have h4a := hAlloc Mlen_den (encode (rZero b.fRem.length)) memTail ((encode (b, st.1)).bits ++ u)
    have hmap_den0 : List.replicate Mlen_den (encode (rZero b.fRem.length)) = memDen0.map encode := by
      simp [memDen0]
    rw [hmap_den0] at h4a
    have h5 := restore_space (encode (b, st.1)) (arrayBits (memDen0.map encode) ++ memTail) u
    have hew0 : (encode (rZero b.fRem.length)).width ≤ elemWidthBound (b.p, b.fRem) :=
      width_encode_ringElem_le (validElem_rZero hv.1.1.2.1)
    have hMd_sz : Mlen_den.size + (encode (rZero b.fRem.length)).width + 2 ≤ D0 := by
      have hsz : Mlen_den.size ≤ B_max.size := Nat.size_le_size (le_max_right B Mlen_den)
      have : B_max.size + elemWidthBound (b.p, b.fRem) + 2 ≤ D_unit (b.p, b.fRem) B_max := by
        have h1' : elemWidthBound (b.p, b.fRem) ≤ rowWidthBound (b.p, b.fRem) := by unfold rowWidthBound numSlots; omega
        unfold D_unit ctrlWidthBound numIRegs; omega
      omega
    have hpow_pm := hpow_2 k_pm (by omega)
    have hpow_al : (Mlen_den.size + (encode (rZero b.fRem.length)).width + 2) ^ k_al ≤
        (Mlen_den.size + elemWidthBound (b.p, b.fRem) + 2) ^ k_al :=
      Nat.pow_le_pow_left (by omega) k_al
    have hpow_alD : (Mlen_den.size + (encode (rZero b.fRem.length)).width + 2) ^ k_al ≤ D0 ^ (kMax + 2) :=
      (Nat.pow_le_pow_left hMd_sz k_al).trans (Nat.pow_le_pow_right hD0_pos (by omega))
    have hw_p2 : (encode (Mlen_den, encode (rZero b.fRem.length))).width ≤ D0 := by
      change (encode Mlen_den).width + (encode (rZero b.fRem.length)).width + 1 ≤ D0
      rw [width_encode_nat]; omega
    have hmul_den : Mlen_den * (2 * (encode (rZero b.fRem.length)).width + 1) + 1 ≤
        memWidthBound (b.p, b.fRem) Mlen_den := by
      unfold memWidthBound; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))
    have hcal : C_al * (Mlen_den.size + (encode (rZero b.fRem.length)).width + 2) ^ k_al ≤
        C_sum * D0 ^ (kMax + 2) := Nat.mul_le_mul (by omega) hpow_alD
    have h1' := h1.mono le_rfl (by
      refine hW_max ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hpair_w, hpow_pm, h4kD_le, hD0_big, hD0_pos])
    have h2' := h2.mono le_rfl (by
      refine hW_max0 ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hpair_w, hw_p2, hD0_big, hD0_pos])
    have h3' := h3.mono le_rfl (by
      simp only [List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hpair_w, hw_p2, hD0_big, hD0_pos])
    have h4a' := h4a.mono le_rfl (by
      simp only [List.length_append, Tree.bits_length]
      refine hW_addmax ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hpair_w, hmul_den, hcal, hCsumD_le, hD0_big, hD0_pos])
    have h5' := h5.mono le_rfl (by
      simp only [List.length_append]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hpair_w, hD0_big, hD0_pos])
    refine (seq_S h1' (seq_S h2' (seq_S h3' (seq_S h4a' h5')))).mono ?_ le_rfl
    have := Nat.mul_le_mul_left (C_al * (Mlen_den + 1)) hpow_al; omega
  -- Phase 3: `M_allocRs`
  have hP3 : SpaceRuns M_allocRs
      (io ((encode (b, st.1)).bits ++ (arrayBits (memDen0.map encode) ++ memTail)) u)
      (io ((encode (b, st.1)).bits ++ (arrayBits (rsDen0.map encode) ++ (arrayBits (memDen0.map encode) ++ memTail))) u)
      (C_al * (L + 1) * (L.size + rowWidthBound (b.p, b.fRem) + 2) ^ k_al +
        4 ^ kMax * D0 ^ kMax + 12 * (encode (b, st.1)).width + 7) W_tot := by
    rw [hM_allocRs]
    set memDenTail := arrayBits (memDen0.map encode) ++ memTail
    have h1 := hM_pr (b, st.1) memDenTail u
    rw [h4] at h1
    have h2 := unpairTag_space (encode (b, st.1)) (encode (L, encode (mkZeroRow (b.p, b.fRem)))) memDenTail u
    have h3 := stash_space (encode (b, st.1)) ((encode (L, encode (mkZeroRow (b.p, b.fRem)))).bits ++ memDenTail) u
    have h4a := hAlloc L (encode (mkZeroRow (b.p, b.fRem))) memDenTail ((encode (b, st.1)).bits ++ u)
    have hmap_rs0 : List.replicate L (encode (mkZeroRow (b.p, b.fRem))) = rsDen0.map encode := by simp [rsDen0]
    rw [hmap_rs0] at h4a
    have h5 := restore_space (encode (b, st.1)) (arrayBits (rsDen0.map encode) ++ memDenTail) u
    have hrw0 : (encode (mkZeroRow (b.p, b.fRem))).width ≤ rowWidthBound (b.p, b.fRem) :=
      width_encode_row_le (validRow_mkZeroRow hv.1.1.2.1)
    have hL_sz : L.size + (encode (mkZeroRow (b.p, b.fRem))).width + 2 ≤ D0 := by
      have hsz : L.size ≤ B_max.size := Nat.size_le_size (hL_le_Mden.trans (le_max_right B Mlen_den))
      have : B_max.size + rowWidthBound (b.p, b.fRem) + 2 ≤ D_unit (b.p, b.fRem) B_max := by
        unfold D_unit ctrlWidthBound numIRegs; omega
      omega
    have hpow_pr := hpow_2 k_pr (by omega)
    have hpow_al : (L.size + (encode (mkZeroRow (b.p, b.fRem))).width + 2) ^ k_al ≤
        (L.size + rowWidthBound (b.p, b.fRem) + 2) ^ k_al := Nat.pow_le_pow_left (by omega) k_al
    have hpow_alD : (L.size + (encode (mkZeroRow (b.p, b.fRem))).width + 2) ^ k_al ≤ D0 ^ (kMax + 2) :=
      (Nat.pow_le_pow_left hL_sz k_al).trans (Nat.pow_le_pow_right hD0_pos (by omega))
    have hw_rs0 := arrayBits_rows_le hvDen0.1.2.1 hvDen0.1.2.2
    have hw_p2 : (encode (L, encode (mkZeroRow (b.p, b.fRem)))).width ≤ D0 := by
      change (encode L).width + (encode (mkZeroRow (b.p, b.fRem))).width + 1 ≤ D0
      rw [width_encode_nat]; omega
    have hmul_rs : L * (2 * (encode (mkZeroRow (b.p, b.fRem))).width + 1) + 1 ≤
        arrayWidthBound (b.p, b.fRem) L := by
      unfold arrayWidthBound; exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))
    have hcal : C_al * (L.size + (encode (mkZeroRow (b.p, b.fRem))).width + 2) ^ k_al ≤
        C_sum * D0 ^ (kMax + 2) := Nat.mul_le_mul (by omega) hpow_alD
    have h1' := h1.mono le_rfl (by
      simp only [memDenTail, List.length_append]
      refine hW_max ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hpair_w, hpow_pr, h4kD_le, hD0_big, hD0_pos])
    have h2' := h2.mono le_rfl (by
      simp only [memDenTail, List.length_append]
      refine hW_max0 ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hpair_w, hw_p2, hD0_big, hD0_pos])
    have h3' := h3.mono le_rfl (by
      simp only [memDenTail, List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hpair_w, hw_p2, hD0_big, hD0_pos])
    have h4a' := h4a.mono le_rfl (by
      simp only [memDenTail, List.length_append, Tree.bits_length]
      refine hW_addmax ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hpair_w, hmul_rs, hcal, hCsumD_le, hD0_big, hD0_pos])
    have h5' := h5.mono le_rfl (by
      simp only [memDenTail, List.length_append]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hw_rs0, hpair_w, hD0_big, hD0_pos])
    refine (seq_S h1' (seq_S h2' (seq_S h3' (seq_S h4a' h5')))).mono ?_ le_rfl
    have := Nat.mul_le_mul_left (C_al * (L + 1)) hpow_al; omega
  -- Phase 4: `M_enterDen`
  have hP4 : SpaceRuns M_enterDen
      (io ((encode (b, st.1)).bits ++ (arrayBits (rsDen0.map encode) ++ (arrayBits (memDen0.map encode) ++ memTail))) u)
      (smallMemStore b stDen0 memTail uCW)
      (4 ^ kMax * D0 ^ kMax + 6 * (encode st.1).width + 4) W_tot := by
    rw [hM_enterDen]
    set denArrays := arrayBits (rsDen0.map encode) ++ (arrayBits (memDen0.map encode) ++ memTail)
    have h1 := hM_md (b, st.1) denArrays u
    rw [h4, hnzlen] at h1
    have h2 := unpairTag_space (encode st.1) (encode (b, cDen0)) denArrays u
    have h3 := stash_space (encode st.1) ((encode (b, cDen0)).bits ++ denArrays) u
    have hpow_md := hpow_2 k_md (by omega)
    have hw_rs0 := arrayBits_rows_le hvDen0.1.2.1 hvDen0.1.2.2
    have hw_cd0 : (encode cDen0).width ≤ ctrlWidthBound (b.p, b.fRem) Mlen_den := width_encode_ctrl_le hvDen0.1.1
    have hw_bc0 : (encode (b, cDen0)).width ≤ D0 := by
      have : ctrlWidthBound (b.p, b.fRem) Mlen_den ≤ D_unit (b.p, b.fRem) Mlen_den := by unfold D_unit; omega
      change (encode b).width + (encode cDen0).width + 1 ≤ D0; omega
    have h1' := h1.mono le_rfl (by
      simp only [denArrays, List.length_append]
      refine hW_max ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hw_rs0, hpair_w, hpow_md, h4kD_le, hD0_big, hD0_pos])
    have h2' := h2.mono le_rfl (by
      simp only [denArrays, List.length_append]
      refine hW_max0 ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hw_rs0, hcw_w, hcw_le_D0, hw_bc0, hD0_big, hD0_pos])
    have h3' := h3.mono le_rfl (by
      simp only [denArrays, List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hmemTail_len, hw_mem_d0, hw_rs0, hcw_w, hcw_le_D0, hw_bc0, hD0_big, hD0_pos])
    exact (seq_S h1' (seq_S h2' h3')).mono (by omega) le_rfl
  -- Phase 5: `M_runDen` (`M_fl; M_fc; M_fn; underSmall M_den; M_pw`)
  have hP5 : SpaceRuns M_runDen
      (smallMemStore b stDen0 memTail uCW)
      (smallMemStore b stDen5 memTail uCW)
      ((C_fl + C_fc + C_fn + C_pw) * ((Mlen_den + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax +
        C_dt * N_den ^ 3 * L ^ 4 * D_ring (b.p, b.fRem) ^ k_dt + 12 * (encode b).width + 8) W_tot := by
    rw [hM_runDen]
    have h1 := hM_fl (b.p, b.fRem) L Mlen_den Mlen_den Wx b stDen0 memTail uCW hvDen0 hwb
    rw [show denomFillLinesFn (b, stDen0) = (b, stDen1) from Prod.ext hfst1 hstDen1.symm] at h1
    have h2 := hM_fc (b.p, b.fRem) L Mlen_den Mlen_den Wx b stDen1 memTail uCW hvDen1 hwb hbs
    rw [show denomFillColLoopFn (b, stDen1) = (b, stDen2) from Prod.ext hfst2 hstDen2.symm] at h2
    have h3 := hM_fn (b.p, b.fRem) L Mlen_den Mlen_den Wx b stDen2 memTail uCW hvDen2 hwb hbs
    rw [show denomFillNzLoopFn (b, stDen2) = (b, stDen3) from Prod.ext hfst3 hstDen3.symm] at h3
    have h4_raw := hM_den (b.p, b.fRem) m K stDen3 memTail ((encode b).bits ++ uCW) hvDen3 h59_den3.1 h59_den3.2
    rw [← hstDen4] at h4_raw
    have h4u := underSmall_space (x := b) (st := stDen3) (st' := stDen4) h4_raw
    have h5 := hM_pw (b.p, b.fRem) L Mlen_den Mlen_den Wx b stDen4 memTail uCW hvDen4 hwb
    rw [show denomBinPowFn (b, stDen4) = (b, stDen5) from Prod.ext hfst5 hstDen5.symm] at h5
    have hDden_le : D_unit (b.p, b.fRem) Mlen_den + Wx + 2 ≤ D0 := by omega
    have hpowD : ∀ e ≤ kMax, (D_unit (b.p, b.fRem) Mlen_den + Wx + 2) ^ e ≤ D0 ^ kMax := fun e he =>
      (Nat.pow_le_pow_left hDden_le e).trans (hD0_pow_mono e he)
    have h1' := h1.mono (Nat.mul_le_mul_left _ (hpowD k_fl (by omega))) le_rfl
    have h2' := h2.mono (Nat.mul_le_mul_left _ (hpowD k_fc (by omega))) le_rfl
    have h3' := h3.mono (Nat.mul_le_mul_left _ (hpowD k_fn (by omega))) le_rfl
    have h5' := h5.mono (Nat.mul_le_mul_left _ (hpowD k_pw (by omega))) le_rfl
    have hw_rs3 := arrayBits_rows_le hvDen3.1.2.1 hvDen3.1.2.2
    have hw_mem3 := arrayBits_mem_length_le hvDen3.2.1 hvDen3.2.2.1
    have hw_rs4 := arrayBits_rows_le hvDen4.1.2.1 hvDen4.1.2.2
    have hw_mem4 := arrayBits_mem_length_le hvDen4.2.1 hvDen4.2.2.1
    have hw_c3 := width_encode_ctrl_le hvDen3.1.1
    have hw_c4 := width_encode_ctrl_le hvDen4.1.1
    have hCfl := Nat.mul_le_mul (show C_fl ≤ C_sum by omega)
      ((hpowD k_fl (by omega)).trans hD0_k)
    have hCfc := Nat.mul_le_mul (show C_fc ≤ C_sum by omega)
      ((hpowD k_fc (by omega)).trans hD0_k)
    have hCfn := Nat.mul_le_mul (show C_fn ≤ C_sum by omega)
      ((hpowD k_fn (by omega)).trans hD0_k)
    have hCpw := Nat.mul_le_mul (show C_pw ≤ C_sum by omega)
      ((hpowD k_pw (by omega)).trans hD0_k)
    have hCds : C_ds * N_den * L * D_ring (b.p, b.fRem) ^ k_ds ≤
        C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2)) := by
      have h1a : C_ds * (N_den * L * D_ring (b.p, b.fRem) ^ k_ds) ≤
          C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hDr_k)
      first | omega | linarith only [h1a]
    have h2'' : C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2)) ≤
        4 ^ kMax * C_sum * (N_den * L * D_ring (b.p, b.fRem) ^ (kMax + 2)) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h4k_pos)
    have hcw3_le_D0 : (encode stDen3.1).width ≤ D0 := by
      have : ctrlWidthBound (b.p, b.fRem) Mlen_den ≤ D_unit (b.p, b.fRem) Mlen_den := by unfold D_unit; omega
      omega
    have hcw4_le_D0 : (encode stDen4.1).width ≤ D0 := by
      have : ctrlWidthBound (b.p, b.fRem) Mlen_den ≤ D_unit (b.p, b.fRem) Mlen_den := by unfold D_unit; omega
      omega
    have h1'' := to_S W_tot h1' (by
      simp only [uCW, List.length_append, Tree.bits_length]; rw [hW_tot_eq]
      first | omega | linarith only [hZ_nn, hmemTail_len, hcw_w, hcw_le_D0, hCfl, hCsumD_le, hD0_big])
    have h2_'' := to_S W_tot h2' (by
      simp only [uCW, List.length_append, Tree.bits_length]; rw [hW_tot_eq]
      first | omega | linarith only [hZ_nn, hmemTail_len, hcw_w, hcw_le_D0, hCfc, hCsumD_le, hD0_big])
    have h3'' := to_S W_tot h3' (by
      simp only [uCW, List.length_append, Tree.bits_length]; rw [hW_tot_eq]
      first | omega | linarith only [hZ_nn, hmemTail_len, hcw_w, hcw_le_D0, hCfn, hCsumD_le, hD0_big])
    have h4u'' := to_S W_tot h4u (by
      simp only [uCW, List.length_append, Tree.bits_length]; rw [hW_tot_eq]
      dsimp only [N_den, L] at hCds h2'' hZ_nn ⊢
      simp only [max_add_eq, add_max_eq]; repeat any_goals apply max_le
      all_goals first | omega | linarith only [hZ_nn, hmemTail_len, hw_rs3, hw_mem3, hw_rs4, hw_mem4,
        hcw_w, hcw_le_D0, hwb_le_D0, hcw3_le_D0, hcw4_le_D0, hCds, h2'', hD0_big, hD0_pos])
    have h5'' := to_S W_tot h5' (by
      simp only [uCW, List.length_append, Tree.bits_length]; rw [hW_tot_eq]
      first | omega | linarith only [hZ_nn, hmemTail_len, hcw_w, hcw_le_D0, hCpw, hCsumD_le, hD0_big])
    refine (seq_S h1'' (seq_S h2_'' (seq_S h3'' (seq_S h4u'' h5'')))).mono ?_ le_rfl
    exact le_of_eq (by ring)
  -- Phase 6: `M_exitDen` (stash `(b, cDen5)`, `arrayRevToAux` `rsDen5`, `discardArrayMachine` `memDen5`,
  -- `arrayRevFromAux` `rsDen5`, restore `(b, cDen5)` and `c_w`, `pairTag`, `M_unmk` → `(b, c_w)`)
  have hP6 : SpaceRuns M_exitDen
      (smallMemStore b stDen5 memTail uCW)
      (smallMemStore b (st.1, stDen5.2.1, st.2.2) s u)
      (2 * (L * (6 * rowWidthBound (b.p, b.fRem) + 6) + 3) +
        Mlen_den * (6 * elemWidthBound (b.p, b.fRem) + 5) + 2 +
        4 ^ kMax * D0 ^ kMax + 24 * D0 + 30) W_tot := by
    rw [hM_exitDen]
    set rs5T := stDen5.2.1.map encode
    set mem5T := stDen5.2.2.map encode
    set u1 := (encode (b, stDen5.1)).bits ++ uCW
    have hw_c5 : (encode stDen5.1).width ≤ ctrlWidthBound (b.p, b.fRem) Mlen_den := width_encode_ctrl_le hvDen5.1.1
    have hcw5_le_Du : ctrlWidthBound (b.p, b.fRem) Mlen_den ≤ D_unit (b.p, b.fRem) Mlen_den := by unfold D_unit; omega
    have hw_bc5 : (encode (b, stDen5.1)).width ≤ D0 := by
      change (encode b).width + (encode stDen5.1).width + 1 ≤ D0; omega
    have hs1 := stash_space (encode (b, stDen5.1)) (arrayBits rs5T ++ (arrayBits mem5T ++ memTail)) uCW
    have hs2 := arrayRevToAux_space rs5T (arrayBits mem5T ++ memTail) u1 (rowWidthBound (b.p, b.fRem))
      (fun t ht => by rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvDen5.1.2.2 r hr))
    rw [List.length_map, hvDen5.1.2.1] at hs2
    have hs3 := discardArray_space mem5T memTail (arrayBits rs5T.reverse ++ u1) (elemWidthBound (b.p, b.fRem))
      (fun t ht => by rw [List.mem_map] at ht; obtain ⟨e, he, rfl⟩ := ht; exact width_encode_ringElem_le (hvDen5.2.2.1 e he))
    rw [List.length_map, hvDen5.2.1] at hs3
    have hs4 := arrayRevFromAux_space rs5T.reverse memTail u1 (rowWidthBound (b.p, b.fRem))
      (fun t ht => by rw [List.mem_reverse, List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvDen5.1.2.2 r hr))
    rw [List.reverse_reverse, List.length_reverse, List.length_map, hvDen5.1.2.1] at hs4
    have hs5 := restore_space (encode (b, stDen5.1)) (arrayBits rs5T ++ memTail) uCW
    have hs6 := restore_space (encode st.1) ((encode (b, stDen5.1)).bits ++ (arrayBits rs5T ++ memTail)) u
    have hs7 := pairTag_space (encode st.1) (encode (b, stDen5.1)) (arrayBits rs5T ++ memTail) u
    have hs8 := hM_um (st.1, (b, stDen5.1)) (arrayBits rs5T ++ memTail) u
    have hw_um : (encode (st.1, (b, stDen5.1))).width + 2 ≤ 2 * D0 := by
      have hcw_le_Du : ctrlWidthBound (b.p, b.fRem) B ≤ D_unit (b.p, b.fRem) B := by unfold D_unit; omega
      change (encode st.1).width + ((encode b).width + (encode stDen5.1).width + 1) + 1 + 2 ≤ 2 * D0
      omega
    have hpow_um : ((encode (st.1, (b, stDen5.1))).width + 2) ^ k_um ≤ 4 ^ kMax * D0 ^ kMax := by
      calc ((encode (st.1, (b, stDen5.1))).width + 2) ^ k_um ≤ (2 * D0) ^ k_um := Nat.pow_le_pow_left hw_um k_um
        _ = 2 ^ k_um * D0 ^ k_um := mul_pow 2 D0 k_um
        _ ≤ 4 ^ kMax * D0 ^ kMax :=
            Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide) k_um).trans (Nat.pow_le_pow_right (by decide) (by omega)))
              (hD0_pow_mono k_um (by omega))
    have hmul_md : Mlen_den * (2 * elemWidthBound (b.p, b.fRem) + 1) + 1 = memWidthBound (b.p, b.fRem) Mlen_den := rfl
    have hs1' := hs1.mono le_rfl (by
      simp only [uCW, List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hw_mem_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hD0_big, hD0_pos])
    have hs2' := hs2.mono le_rfl (by
      simp only [u1, uCW, List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hw_mem_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hrw_le_D0, hD0_big, hD0_pos])
    have hs3' := to_S W_tot hs3 (by
      simp only [u1, uCW, arrayBits_reverse_length, List.length_append, Tree.bits_length]; rw [hmul_md]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hew_le_D0, hD0_big, hD0_pos])
    have hs4' := hs4.mono le_rfl (by
      simp only [u1, uCW, arrayBits_reverse_length, List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hrw_le_D0, hD0_big, hD0_pos])
    have hs5' := hs5.mono le_rfl (by
      simp only [uCW, List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hD0_big, hD0_pos])
    have hs6' := hs6.mono le_rfl (by
      simp only [List.length_append, Tree.bits_length]
      refine hW_max2 ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hD0_big, hD0_pos])
    have hs7' := hs7.mono le_rfl (by
      simp only [List.length_append]
      refine hW_max0 ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hmemTail_len, hw_bc5, hcw_w, hcw_le_D0, hD0_big, hD0_pos])
    have hs8' := hs8.mono le_rfl (by
      simp only [List.length_append]
      refine hW_max ?_ ?_ ?_ <;> first | omega | linarith only [hA_base, hB_big, hw_rs_d5, hmemTail_len, hw_um, hpow_um, h4kD_le, hD0_big, hD0_pos])
    exact (seq_S hs1' (seq_S hs2' (seq_S hs3' (seq_S hs4'
      (seq_S hs5' (seq_S hs6' (seq_S hs7' hs8'))))))).mono (by omega) le_rfl
  -- Phase 7: `M_st` (`storeColToMemFn 3 bwD0Pow`)
  have hvMid : ValidMemState (b.p, b.fRem) L B Mlen (st.1, stDen5.2.1, st.2.2) :=
    ⟨⟨hv.1.1, hvDen5.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  have hP7_raw := hM_st (b.p, b.fRem) L B Mlen Wx b (st.1, stDen5.2.1, st.2.2) s u hvMid hwb
  have hP7 : SpaceRuns M_st
      (smallMemStore b (st.1, stDen5.2.1, st.2.2) s u)
      (smallMemStore (denomPowMemFn (b, st)).1 (denomPowMemFn (b, st)).2 s u)
      (C_st * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax) W_tot := by
    have hpow_st : (D_unit (b.p, b.fRem) B + Wx + 2) ^ k_st ≤ D0 ^ kMax :=
      (Nat.pow_le_pow_left (by omega) k_st).trans (hD0_pow_mono k_st (by omega))
    have hres_eq : denomPowMemFn (b, st) = storeColToMemFn 3 (fun _ => bwD0Pow) (b, (st.1, stDen5.2.1, st.2.2)) := by
      unfold denomPowMemFn; rw [← hstDen5_eq]
    rw [hres_eq]
    refine hP7_raw.mono (Nat.mul_le_mul_left _ hpow_st) ?_
    have h1 : C_st * (D_unit (b.p, b.fRem) B + Wx + 2) ^ k_st ≤ 4 ^ kMax * C_sum * D0 ^ (kMax + 2) :=
      Nat.mul_le_mul (le_trans (show C_st ≤ C_sum by omega)
        (Nat.le_mul_of_pos_left _ h4k_pos)) (hpow_st.trans hD0_k)
    rw [hW_tot_eq]; first | omega | linarith only [hZ_nn, h1, hD0_big, hD0_pos]
  -- Combine all 7 phases:
  have hAll := seq_space hP1 (seq_space hP2 (seq_space hP3 (seq_space hP4 (seq_space hP5 (seq_space hP6 hP7)))))
  rw [hM_all]
  refine hAll.mono ?_ (by simp only [max_self]; rw [← hD0])
  -- Final arithmetic time bound:
  have hfac_pos : 1 ≤ N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L); omega
  have hDr_dt : D_ring (b.p, b.fRem) ^ k_dt ≤ D0 ^ (kMax + 2) :=
    (Nat.pow_le_pow_left (by omega) k_dt).trans (Nat.pow_le_pow_right hD0_pos (by omega))
  have hMd_sz_le : Mlen_den.size + elemWidthBound (b.p, b.fRem) + 2 ≤ D0 := by
    have hsz : Mlen_den.size ≤ B_max.size := Nat.size_le_size (le_max_right B Mlen_den)
    have : B_max.size + elemWidthBound (b.p, b.fRem) + 2 ≤ D_unit (b.p, b.fRem) B_max := by
      have h1' : elemWidthBound (b.p, b.fRem) ≤ rowWidthBound (b.p, b.fRem) := by unfold rowWidthBound numSlots; omega
      unfold D_unit ctrlWidthBound numIRegs; omega
    omega
  have hL_sz_le : L.size + rowWidthBound (b.p, b.fRem) + 2 ≤ D0 := by
    have hsz : L.size ≤ B_max.size := Nat.size_le_size (hL_le_Mden.trans (le_max_right B Mlen_den))
    have : B_max.size + rowWidthBound (b.p, b.fRem) + 2 ≤ D_unit (b.p, b.fRem) B_max := by
      unfold D_unit ctrlWidthBound numIRegs; omega
    omega
  set U := (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ (kMax + 2)
  have hU_ge_D : D0 ^ (kMax + 2) ≤ U := by
    dsimp only [U]; exact Nat.le_mul_of_pos_left _ hfac_pos
  have hU_ge_4kD : 4 ^ kMax * D0 ^ kMax ≤ 4 ^ kMax * U :=
    Nat.mul_le_mul_left _ (hD0_k.trans hU_ge_D)
  have hU_ge_MD : (Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2) ≤ U := by
    have h1 : Mlen_den + Mlen + L + 1 ≤
        N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
      have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)
      have := Nat.le_mul_of_pos_right (Mlen_den + Mlen + L + 1) this; omega
    exact Nat.mul_le_mul_right _ h1
  have hU_ge_sm : ((Mlen_den + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax ≤ U := by
    have h1 : (Mlen_den + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 ≤
        N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
      have := Nat.mul_le_mul_right ((L + 1) ^ 2) (show Mlen_den + L + 1 ≤ Mlen_den + Mlen + L + 1 by omega)
      omega
    exact Nat.mul_le_mul h1 hD0_k
  have hU_ge_st : ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax ≤ U := by
    have h1 : (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 ≤
        N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
      have := Nat.mul_le_mul_right ((L + 1) ^ 2) (show Mlen + L + 1 ≤ Mlen_den + Mlen + L + 1 by omega)
      omega
    exact Nat.mul_le_mul h1 hD0_k
  have hU_ge_dt : N_den ^ 3 * L ^ 4 * D_ring (b.p, b.fRem) ^ k_dt ≤ U := by
    have h1 : N_den ^ 3 * L ^ 4 ≤ N_den ^ 3 * (L + 1) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) 4)
    exact Nat.mul_le_mul (by omega) hDr_dt
  have hAl1 : C_al * (Mlen_den + 1) * (Mlen_den.size + elemWidthBound (b.p, b.fRem) + 2) ^ k_al ≤ C_al * U := by
    have h1 : (Mlen_den + 1) * (Mlen_den.size + elemWidthBound (b.p, b.fRem) + 2) ^ k_al ≤ U :=
      (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hMd_sz_le k_al).trans
        (Nat.pow_le_pow_right hD0_pos (by omega)))).trans hU_ge_MD
    calc _ = C_al * ((Mlen_den + 1) * (Mlen_den.size + elemWidthBound (b.p, b.fRem) + 2) ^ k_al) := by ring
      _ ≤ C_al * U := Nat.mul_le_mul_left C_al h1
  have hAl2 : C_al * (L + 1) * (L.size + rowWidthBound (b.p, b.fRem) + 2) ^ k_al ≤ C_al * U := by
    have h1 : (L + 1) * (L.size + rowWidthBound (b.p, b.fRem) + 2) ^ k_al ≤ U :=
      (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hL_sz_le k_al).trans
        (Nat.pow_le_pow_right hD0_pos (by omega)))).trans hU_ge_MD
    calc _ = C_al * ((L + 1) * (L.size + rowWidthBound (b.p, b.fRem) + 2) ^ k_al) := by ring
      _ ≤ C_al * U := Nat.mul_le_mul_left C_al h1
  have hLin1 : L * (6 * rowWidthBound (b.p, b.fRem) + 5) ≤ 12 * U := by
    have : L * (6 * rowWidthBound (b.p, b.fRem) + 5) ≤ 12 * ((Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2)) := by
      have : 6 * rowWidthBound (b.p, b.fRem) + 5 ≤ 12 * D0 ^ (kMax + 2) := by omega
      calc L * (6 * rowWidthBound (b.p, b.fRem) + 5) ≤ (Mlen_den + Mlen + L + 1) * (12 * D0 ^ (kMax + 2)) :=
            Nat.mul_le_mul (by omega) this
        _ = 12 * ((Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2)) := by ring
    exact this.trans (Nat.mul_le_mul_left 12 hU_ge_MD)
  have hLin2 : L * (6 * rowWidthBound (b.p, b.fRem) + 6) ≤ 12 * U := by
    have : L * (6 * rowWidthBound (b.p, b.fRem) + 6) ≤ 12 * ((Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2)) := by
      have : 6 * rowWidthBound (b.p, b.fRem) + 6 ≤ 12 * D0 ^ (kMax + 2) := by omega
      calc L * (6 * rowWidthBound (b.p, b.fRem) + 6) ≤ (Mlen_den + Mlen + L + 1) * (12 * D0 ^ (kMax + 2)) :=
            Nat.mul_le_mul (by omega) this
        _ = 12 * ((Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2)) := by ring
    exact this.trans (Nat.mul_le_mul_left 12 hU_ge_MD)
  have hLin3 : Mlen_den * (6 * elemWidthBound (b.p, b.fRem) + 5) ≤ 12 * U := by
    have : Mlen_den * (6 * elemWidthBound (b.p, b.fRem) + 5) ≤ 12 * ((Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2)) := by
      have : 6 * elemWidthBound (b.p, b.fRem) + 5 ≤ 12 * D0 ^ (kMax + 2) := by omega
      calc Mlen_den * (6 * elemWidthBound (b.p, b.fRem) + 5) ≤ (Mlen_den + Mlen + L + 1) * (12 * D0 ^ (kMax + 2)) :=
            Nat.mul_le_mul (by omega) this
        _ = 12 * ((Mlen_den + Mlen + L + 1) * D0 ^ (kMax + 2)) := by ring
    exact this.trans (Nat.mul_le_mul_left 12 hU_ge_MD)
  have hRhs : 100 * 4 ^ kMax * C_sum *
      (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ (kMax + 2) =
      100 * (4 ^ kMax * C_sum * U) := by dsimp only [U]; ring
  rw [← hD0, hRhs]
  have hsm_le : (C_fl + C_fc + C_fn + C_pw) * ((Mlen_den + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax ≤
      C_sum * U := by
    calc _ = (C_fl + C_fc + C_fn + C_pw) * (((Mlen_den + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax) := by ring
      _ ≤ C_sum * U := Nat.mul_le_mul (by omega) hU_ge_sm
  have hdt_le : C_dt * N_den ^ 3 * L ^ 4 * D_ring (b.p, b.fRem) ^ k_dt ≤ C_sum * U := by
    calc _ = C_dt * (N_den ^ 3 * L ^ 4 * D_ring (b.p, b.fRem) ^ k_dt) := by simp only [mul_assoc]
      _ ≤ C_sum * U := Nat.mul_le_mul (by omega) hU_ge_dt
  have hst_le : C_st * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax ≤ C_sum * U := by
    calc _ = C_st * (((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * D0 ^ kMax) := by simp only [mul_assoc]
      _ ≤ C_sum * U := Nat.mul_le_mul (by omega) hU_ge_st
  have hsmall_le : 12 * (encode (b, st.1)).width + 8 +
      (12 * (encode (b, st.1)).width + 7) + (12 * (encode (b, st.1)).width + 7) +
      (6 * (encode st.1).width + 4) + (12 * (encode b).width + 8) + (24 * D0 + 38) ≤ 200 * U := by
    have hD0_U : D0 ≤ U := hD0_1.trans hU_ge_D
    have h1_U : 1 ≤ U := hD0_pos.trans hD0_U
    first | omega | linarith only [hpair_w, hcw_w, hcw_le_D0, hwb_le_D0, hD0_U, h1_U]
  have hCsumU : C_sum * U ≤ 4 ^ kMax * C_sum * U := Nat.mul_le_mul_right U (Nat.le_mul_of_pos_left _ h4k_pos)
  have h4kU : 4 ^ kMax * U ≤ 4 ^ kMax * C_sum * U :=
    Nat.mul_le_mul_right U (Nat.le_mul_of_pos_right _ hcsum_pos)
  have h200U : 200 * U ≤ 4 ^ kMax * C_sum * U :=
    Nat.mul_le_mul_right U (le_trans (show 200 ≤ C_sum by omega)
      (Nat.le_mul_of_pos_left _ h4k_pos))
  have hCalU : C_al * U ≤ 4 ^ kMax * C_sum * U :=
    Nat.mul_le_mul_right U (le_trans (show C_al ≤ C_sum by omega)
      (Nat.le_mul_of_pos_left _ h4k_pos))
  have hU_nn : 0 ≤ U := Nat.zero_le _
  have hX_nn : 0 ≤ 4 ^ kMax * C_sum * U := Nat.zero_le _
  first | omega | linarith only [hAl1, hAl2, hLin1, hLin2, hLin3, hU_ge_4kD, hsm_le, hdt_le, hst_le, hsmall_le,
    hCsumU, h4kU, h200U, hCalU, hU_nn, hX_nn]


end DenomPow

end Sqrt12.OuterBranchVM

#print axioms Sqrt12.OuterBranchVM.pairLoopFn_spaceRuns
#print axioms Sqrt12.OuterBranchVM.pairLoopFn_agrees
#print axioms Sqrt12.OuterBranchVM.denomPowMachine_spaceRuns
