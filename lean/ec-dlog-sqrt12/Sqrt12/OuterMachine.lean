import Sqrt12.OuterQueryVM
import Sqrt12.OuterPrepPT
import Sqrt12.OuterBudgets
import Sqrt12.SphereSearchEquiv
import Sqrt12.CurveSetupPT
import Sqrt12.TwoZoneDSL
import Sqrt12.ArrayScanVM
import ECSolve.Wire
import ECSolve.Coverage
import Mathlib.Tactic

/-!
# Complete Outer Two-Zone Machine (`OuterMachine`)

Assembles the fixed two-zone single-tape Turing machine programs `outerProgPair` and
`outerProgLog` (calling `InnerMachine.innerMachine` on the left zone via `OuterQueryVM.queryProg`)
that unconditionally solve elliptic-curve order and discrete logarithm over every finite field
presentation `D : ECSolve.Primary.CurveInput` in `TwoZoneTape` schedule `√12`:

1. **Section 1 (`TwoZoneProg` Control Combinators):**
   `branchPairTZ` and `ctrlWhileTZ` for `BinaryPT.P`-guarded conditionals and while-loops
   on `TwoZoneProg`.
2. **Section 2 (Padding Builder `buildXPadMachine`):**
   Constructs `X_pad D = Tree.pair D.word (encode (padTreeOv (bits D.q)))` from `D.word`
   in `O(padLenOv n * (D.word.width + 2)^k)` steps and `O(padLenOv n + (D.word.width + 2)^k)` space
   via `ArrayScanVM.ctrlWhile`.
3. **Section 3 (Small-Field Fallback, Small-Order Fast Path, & Large-Order Sphere Search Loop):**
   - `D.q < outerQ0`: runs `CurveSetupPT.finiteOddSolve outerQ0` + `OuterPrepPT.outerPost`.
   - `outerQ0 ≤ D.q`: builds `X_pad`, runs `OuterPrepPT.smallOrderAndLog`.
     - If `some ans`: finishes with `OuterPrepPT.outerPost`.
     - If `none` (`D : BigInput`): runs `ctrlWhileTZ` executing `SphereSearchPT.currentQuery`,
       `OuterQueryVM.queryProg`, and `SphereSearchPT.searchStep` for `≤ queryLimit a B` queries,
       recovers the odd answer via `Normalize.Route.recover`, and finishes with `OuterPrepPT.outerPost`.
4. **Section 4 (Universal Correctness & `SqrtTwelveRate.Schedule` Resource Bounds):**
   Exports `outerSystemPair`, `outerSystemLog`, universal correctness for ALL `D : CurveInput`,
   and the five asymptotic `TwoZoneTape` bounds yielding `OrderAndSearchAt √12` and `SearchAt √12`.
-/

namespace Sqrt12.OuterMachine

open Finset Filter Real BigOperators
open ECSolve ECSolve.Primary ECSolve.Specification
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECIdentity.Rate ECIdentity.Search
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.EllipticNetSphere
open Sqrt12.CurveSetupPT Sqrt12.SphereSearch Sqrt12.SphereSearchPT Sqrt12.SphereSearchEquiv
open Sqrt12.TateSphereBridge Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.ArrayScanVM
open Sqrt12.InnerMachine Sqrt12.OuterQueryVM

/-! ## Section 1: `TwoZoneProg` Control Combinators (`branchPairTZ`, `ctrlWhileTZ`) -/

section TwoZoneControl

variable {inner : StackVM.Machine}

private lemma encode_true_bits : (encode true).bits = [true, true, false, false] := rfl
private lemma encode_false_bits : (encode false).bits = [false, false] := rfl

private def pop2M : StackVM.Machine := popMain.seq popMain
private def pop4M : StackVM.Machine := pop2M.seq pop2M

private def pop2R : TwoZoneProg inner := TwoZoneProg.liftR pop2M
private def pop4R : TwoZoneProg inner := TwoZoneProg.liftR pop4M

private theorem pop2M_space (b₁ b₂ : Bool) (w u : Word) :
    SpaceRuns pop2M (io (b₁ :: b₂ :: w) u) (io w u) 2 (max (w.length + 2) u.length) := by
  have h1 := popMain_space b₁ (b₂ :: w) u
  have h2 := popMain_space b₂ w u
  refine (seq_space h1 h2).mono le_rfl ?_
  simp only [width_io_two, List.length_cons]
  omega

private theorem pop4M_space (b₁ b₂ b₃ b₄ : Bool) (w u : Word) :
    SpaceRuns pop4M (io (b₁ :: b₂ :: b₃ :: b₄ :: w) u) (io w u) 4 (max (w.length + 4) u.length) := by
  have h1 := pop2M_space b₁ b₂ (b₃ :: b₄ :: w) u
  have h2 := pop2M_space b₃ b₄ w u
  refine (seq_space h1 h2).mono le_rfl ?_
  simp only [List.length_cons]
  omega

/-- Guarded conditional on `TwoZoneProg`: `prepM` transforms `x` into `Tree.pair (encode b) y`;
runs `pT` on `y` if `b = true`, else `pF` on `y`. -/
def branchPairTZ (prepM : StackVM.Machine) (pT pF : TwoZoneProg inner) : TwoZoneProg inner :=
  (TwoZoneProg.liftR (prepM.seq unpairTag)).seq
    (TwoZoneProg.branchOn (fun vR _ => vR.main.1 == some true) (pop4R.seq pT) (pop2R.seq pF))

theorem branchPairTZ_true_runs {prepM : StackVM.Machine} {pT pF : TwoZoneProg inner}
    {x y : Tree} {s u : Word} {r' l' : Store}
    {T_prep W_prep S_T L₀ S₀ G_T N_T : ℕ}
    (hprep : SpaceRuns prepM (io (x.bits ++ s) u)
      (io ((Tree.pair (encode true) y).bits ++ s) u) T_prep W_prep)
    (hT : pT.Runs S_T L₀ S₀ (io (y.bits ++ s) u) (io [] []) r' l' G_T N_T) :
    (branchPairTZ prepM pT pF).Runs (max W_prep S_T + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] []) r' l' (T_prep + G_T + 6) N_T := by
  have hwend := spaceRuns_width_end hprep
  have hu : SpaceRuns unpairTag
      (io ((Tree.pair (encode true) y).bits ++ s) u)
      (io ((encode true).bits ++ (y.bits ++ s)) u) 1 W_prep := by
    refine (unpairTag_space (encode true) y s u).mono le_rfl ?_
    simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
    omega
  have hprepU : (TwoZoneProg.liftR (inner := inner) (prepM.seq unpairTag)).Runs
      (max W_prep S_T + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] [])
      (io ((encode true).bits ++ (y.bits ++ s)) u) (io [] []) (T_prep + 1) 0 := by
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hprep hu)
    refine h1.mono (by omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  obtain ⟨hry, _⟩ := hT.width_start
  have hp4 : (pop4R (inner := inner)).Runs (max W_prep S_T + 4) L₀ S₀
      (io ((encode true).bits ++ (y.bits ++ s)) u) (io [] [])
      (io (y.bits ++ s) u) (io [] []) 4 0 := by
    rw [encode_true_bits]
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop4M_space true true false false (y.bits ++ s) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two] at hry
    omega
  have hbranch := TwoZoneProg.branchOn_true_runs
    (g := fun vR _ => vR.main.1 == some true)
    (P₁ := pop4R.seq pT) (P₂ := pop2R.seq pF)
    (by rw [encode_true_bits]; simp [observe, io, peek])
    (TwoZoneProg.seq_runs hp4 hT)
  exact (TwoZoneProg.seq_runs hprepU hbranch).mono
    (by omega) (by simp) (by simp) (by omega) (by omega)

theorem branchPairTZ_false_runs {prepM : StackVM.Machine} {pT pF : TwoZoneProg inner}
    {x y : Tree} {s u : Word} {r' l' : Store}
    {T_prep W_prep S_F L₀ S₀ G_F N_F : ℕ}
    (hprep : SpaceRuns prepM (io (x.bits ++ s) u)
      (io ((Tree.pair (encode false) y).bits ++ s) u) T_prep W_prep)
    (hF : pF.Runs S_F L₀ S₀ (io (y.bits ++ s) u) (io [] []) r' l' G_F N_F) :
    (branchPairTZ prepM pT pF).Runs (max W_prep S_F + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] []) r' l' (T_prep + G_F + 4) N_F := by
  have hwend := spaceRuns_width_end hprep
  have hu : SpaceRuns unpairTag
      (io ((Tree.pair (encode false) y).bits ++ s) u)
      (io ((encode false).bits ++ (y.bits ++ s)) u) 1 W_prep := by
    refine (unpairTag_space (encode false) y s u).mono le_rfl ?_
    simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
    omega
  have hprepU : (TwoZoneProg.liftR (inner := inner) (prepM.seq unpairTag)).Runs
      (max W_prep S_F + 4) L₀ S₀
      (io (x.bits ++ s) u) (io [] [])
      (io ((encode false).bits ++ (y.bits ++ s)) u) (io [] []) (T_prep + 1) 0 := by
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hprep hu)
    refine h1.mono (by omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  obtain ⟨hry, _⟩ := hF.width_start
  have hp2 : (pop2R (inner := inner)).Runs (max W_prep S_F + 4) L₀ S₀
      (io ((encode false).bits ++ (y.bits ++ s)) u) (io [] [])
      (io (y.bits ++ s) u) (io [] []) 2 0 := by
    rw [encode_false_bits]
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop2M_space false false (y.bits ++ s) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two] at hry
    omega
  have hbranch := TwoZoneProg.branchOn_false_runs
    (g := fun vR _ => vR.main.1 == some true)
    (P₁ := pop4R.seq pT) (P₂ := pop2R.seq pF)
    (by rw [encode_false_bits]; simp [observe, io, peek])
    (TwoZoneProg.seq_runs hp2 hF)
  exact (TwoZoneProg.seq_runs hprepU hbranch).mono
    (by omega) (by simp) (by simp) (by omega) (by omega)

/-- Control-guarded while-loop on `TwoZoneProg`: `condOp` maps `x ↦ Tree.pair (encode b) x`.
While `b = true`, pops `(encode true).bits`, runs `body`, and re-evaluates `condOp`. -/
def ctrlWhileTZ (condOp : StackVM.Machine) (body : TwoZoneProg inner) : TwoZoneProg inner :=
  (TwoZoneProg.liftR (condOp.seq unpairTag)).seq
    ((TwoZoneProg.loop (fun vR _ => vR.main.1 == some true)
      (pop4R.seq (body.seq (TwoZoneProg.liftR (condOp.seq unpairTag))))).seq pop2R)

theorem ctrlWhileTZ_runs (condOp : StackVM.Machine) (body : TwoZoneProg inner)
    (xs : ℕ → Tree) (bs : ℕ → Bool) (s u : Word)
    (N T_cond W_cond G_body N_body S_body L₀ S₀ : ℕ)
    (hgo : ∀ j < N, bs j = true)
    (hend : bs N = false)
    (hcond : ∀ j ≤ N,
      SpaceRuns condOp (io ((xs j).bits ++ s) u)
        (io ((Tree.pair (encode (bs j)) (xs j)).bits ++ s) u) T_cond W_cond)
    (hbody : ∀ j < N,
      body.Runs S_body L₀ S₀
        (io ((xs j).bits ++ s) u) (io [] [])
        (io ((xs (j + 1)).bits ++ s) u) (io [] []) G_body N_body) :
    (ctrlWhileTZ condOp body).Runs (max W_cond S_body + 4) L₀ S₀
      (io ((xs 0).bits ++ s) u) (io [] [])
      (io ((xs N).bits ++ s) u) (io [] [])
      (N * (G_body + T_cond + 6) + T_cond + 4) (N * N_body) := by
  let S_tot := max W_cond S_body + 4
  have hcondU : ∀ j ≤ N,
      (TwoZoneProg.liftR (inner := inner) (condOp.seq unpairTag)).Runs S_tot L₀ S₀
        (io ((xs j).bits ++ s) u) (io [] [])
        (io ((encode (bs j)).bits ++ ((xs j).bits ++ s)) u) (io [] []) (T_cond + 1) 0 := by
    intro j hj
    have hc := hcond j hj
    have hwend := spaceRuns_width_end hc
    have hu : SpaceRuns unpairTag
        (io ((Tree.pair (encode (bs j)) (xs j)).bits ++ s) u)
        (io ((encode (bs j)).bits ++ ((xs j).bits ++ s)) u) 1 W_cond := by
      refine (unpairTag_space (encode (bs j)) (xs j) s u).mono le_rfl ?_
      simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
      omega
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (seq_space hc hu)
    refine h1.mono (by dsimp only [S_tot]; omega) le_rfl (by simp [width_io_two]) le_rfl le_rfl
  let rs : ℕ → Store := fun j => io ((encode (bs j)).bits ++ ((xs j).bits ++ s)) u
  let ls : ℕ → Store := fun _ => io [] []
  have hloop : (TwoZoneProg.loop (fun vR _ => vR.main.1 == some true)
      (pop4R.seq (body.seq (TwoZoneProg.liftR (condOp.seq unpairTag))))).Runs
      S_tot L₀ S₀ (rs 0) (ls 0) (rs N) (ls N)
      (N * ((4 + (G_body + (T_cond + 1))) + 1) + 1) (N * N_body) := by
    refine TwoZoneProg.loop_series _ rs ls N (4 + (G_body + (T_cond + 1))) N_body S_tot L₀ S₀
      ?_ ?_ ?_ ?_ (by simp [ls, width_io_two])
    · intro j hj
      dsimp only [rs]
      rw [hgo j hj, encode_true_bits]
      simp [observe, io, peek]
    · intro j hj
      have hbj := hbody j hj
      obtain ⟨hrj, _⟩ := hbj.width_start
      have hp4 : (pop4R (inner := inner)).Runs S_tot L₀ S₀
          (rs j) (ls j) (io ((xs j).bits ++ s) u) (io [] []) 4 0 := by
        dsimp only [rs, ls]
        rw [hgo j hj, encode_true_bits]
        have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
          (pop4M_space true true false false ((xs j).bits ++ s) u)
        refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
        simp only [width_io_two] at hrj
        dsimp only [S_tot]
        omega
      have hstep := TwoZoneProg.seq_runs hp4 (TwoZoneProg.seq_runs hbj (hcondU (j + 1) hj))
      exact hstep.mono (by dsimp only [S_tot]; omega) (by simp) (by simp) le_rfl (by omega)
    · dsimp only [rs]
      rw [hend, encode_false_bits]
      simp [observe, io, peek]
    · have hcN := hcond N le_rfl
      have hwend := spaceRuns_width_end hcN
      simp only [rs, width_io_two, List.length_append, Tree.bits_length, Tree.width] at hwend ⊢
      dsimp only [S_tot]
      omega
  have hpop2 : (pop2R (inner := inner)).Runs S_tot L₀ S₀
      (rs N) (ls N) (io ((xs N).bits ++ s) u) (io [] []) 2 0 := by
    dsimp only [rs, ls]
    rw [hend, encode_false_bits]
    have hws := spaceRuns_width_start (hcond N le_rfl)
    have h1 := TwoZoneProg.liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀)
      (pop2M_space false false ((xs N).bits ++ s) u)
    refine h1.mono ?_ le_rfl (by simp [width_io_two]) le_rfl le_rfl
    simp only [width_io_two] at hws
    dsimp only [S_tot]
    omega
  have hall := TwoZoneProg.seq_runs (hcondU 0 (Nat.zero_le N)) (TwoZoneProg.seq_runs hloop hpop2)
  refine hall.mono (by dsimp only [S_tot]; omega) (by simp) (by simp) ?_ (by omega)
  have htime : T_cond + 1 + (N * (4 + (G_body + (T_cond + 1)) + 1) + 1 + 2) =
      N * (G_body + T_cond + 6) + T_cond + 4 := by ring
  omega

theorem branchPairTZ_true_nil {prepM : StackVM.Machine} {pT pF : TwoZoneProg inner}
    {x y : Tree} {r' l' : Store}
    {T_prep W_prep S_T L₀ S₀ G_T N_T : ℕ}
    (hprep : SpaceRuns prepM (io x.bits []) (io (Tree.pair (encode true) y).bits []) T_prep W_prep)
    (hT : pT.Runs S_T L₀ S₀ (io y.bits []) (io [] []) r' l' G_T N_T) :
    (branchPairTZ prepM pT pF).Runs (max W_prep S_T + 4) L₀ S₀
      (io x.bits []) (io [] []) r' l' (T_prep + G_T + 6) N_T := by
  have h := branchPairTZ_true_runs (s := []) (u := []) (pF := pF)
    (by simpa only [List.append_nil] using hprep)
    (by simpa only [List.append_nil] using hT)
  simpa only [List.append_nil] using h

theorem branchPairTZ_false_nil {prepM : StackVM.Machine} {pT pF : TwoZoneProg inner}
    {x y : Tree} {r' l' : Store}
    {T_prep W_prep S_F L₀ S₀ G_F N_F : ℕ}
    (hprep : SpaceRuns prepM (io x.bits []) (io (Tree.pair (encode false) y).bits []) T_prep W_prep)
    (hF : pF.Runs S_F L₀ S₀ (io y.bits []) (io [] []) r' l' G_F N_F) :
    (branchPairTZ prepM pT pF).Runs (max W_prep S_F + 4) L₀ S₀
      (io x.bits []) (io [] []) r' l' (T_prep + G_F + 4) N_F := by
  have h := branchPairTZ_false_runs (s := []) (u := []) (pT := pT)
    (by simpa only [List.append_nil] using hprep)
    (by simpa only [List.append_nil] using hF)
  simpa only [List.append_nil] using h

theorem ctrlWhileTZ_nil (condOp : StackVM.Machine) (body : TwoZoneProg inner)
    (xs : ℕ → Tree) (bs : ℕ → Bool)
    (N T_cond W_cond G_body N_body S_body L₀ S₀ : ℕ)
    (hgo : ∀ j < N, bs j = true)
    (hend : bs N = false)
    (hcond : ∀ j ≤ N,
      SpaceRuns condOp (io (xs j).bits [])
        (io (Tree.pair (encode (bs j)) (xs j)).bits []) T_cond W_cond)
    (hbody : ∀ j < N,
      body.Runs S_body L₀ S₀
        (io (xs j).bits []) (io [] [])
        (io (xs (j + 1)).bits []) (io [] []) G_body N_body) :
    (ctrlWhileTZ condOp body).Runs (max W_cond S_body + 4) L₀ S₀
      (io (xs 0).bits []) (io [] [])
      (io (xs N).bits []) (io [] [])
      (N * (G_body + T_cond + 6) + T_cond + 4) (N * N_body) := by
  have h := ctrlWhileTZ_runs condOp body xs bs [] []
    N T_cond W_cond G_body N_body S_body L₀ S₀ hgo hend
    (fun j hj => by simpa only [List.append_nil] using hcond j hj)
    (fun j hj => by simpa only [List.append_nil] using hbody j hj)
  simpa only [List.append_nil] using h

end TwoZoneControl

/-! ## Section 2: `buildXPadMachine` — Constructing `X_pad D` from `D.word` -/

section PadBuilder

private lemma curveInput_q_ge_two (D : CurveInput) : 2 ≤ D.q :=
  le_trans D.presentation.prime_p.two_le
    (Nat.le_self_pow D.presentation.degree_pos.ne' D.presentation.p)

private lemma clog_two_eq_pred_size {q : ℕ} (hq : 2 ≤ q) : Nat.clog 2 q = (q - 1).size := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have := Nat.lt_size_self (q - 1)
    omega
  · apply Nat.size_le.mpr
    have := Nat.le_pow_clog (by decide : 1 < 2) q
    omega

private theorem P_curveInput_id : P CurveInput.word (fun D : CurveInput => D) :=
  P.of_raw (P.input CurveInput.word)

private theorem P_curveInput_q : P CurveInput.word (fun D : CurveInput => D.q) :=
  InputBits.order (InputBits.presentation P_curveInput_id)

private theorem P_curveInput_bits :
    P CurveInput.word (fun D : CurveInput => ECIdentity.Rate.bits D.q) := by
  have hsz : P CurveInput.word (fun D : CurveInput => (D.q - 1).size) :=
    (P_curveInput_q.nsub (P.const CurveInput.word 1)).size
  exact ((P.const CurveInput.word 3).nadd hsz).congr fun D => by
    unfold ECIdentity.Rate.bits
    rw [clog_two_eq_pred_size (curveInput_q_ge_two D)]

private theorem small_curveInput_bits :
    Small CurveInput.word (fun D : CurveInput => ECIdentity.Rate.bits D.q) := by
  refine ((Small.const CurveInput.word 3).add P_curveInput_q.bitSize).mono fun D => ?_
  unfold ECIdentity.Rate.bits
  rw [clog_two_eq_pred_size (curveInput_q_ge_two D)]
  have := Nat.size_le_size (Nat.sub_le D.q 1)
  omega

private theorem P_curveInput_padLen :
    P CurveInput.word (fun D : CurveInput => padLenOv (ECIdentity.Rate.bits D.q)) :=
  OuterParams.P.padLenOv P_curveInput_bits small_curveInput_bits

private theorem P_nat_id : P (fun k : ℕ => encode k) (fun k => k) :=
  P.of_raw (P.input _)

private theorem P_decNat : P (fun k : ℕ => encode k) (fun k => k - 1) :=
  P_nat_id.nsub (P.const _ 1)

private theorem P_padCond : P (fun k : ℕ => encode k) (fun k => (decide (0 < k), k)) :=
  ((P.const _ 0).nlt P_nat_id).pair P_nat_id

private noncomputable def decNatM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight (X := fun k : ℕ => encode k) (f := fun k => k - 1) P_decNat)

private noncomputable def decNatK : ℕ :=
  Classical.choose (Classical.choose_spec
    (P_spaceRuns_tight (X := fun k : ℕ => encode k) (f := fun k => k - 1) P_decNat))

private theorem decNatM_space (k : ℕ) (s u : Word) :
    SpaceRuns decNatM
      (io ((encode k).bits ++ s) u)
      (io ((encode (k - 1)).bits ++ s) u)
      (((encode k).width + 2) ^ decNatK)
      (max (2 * (encode k).width + s.length) u.length + 2 * ((encode k).width + 2) ^ decNatK) :=
  Classical.choose_spec (Classical.choose_spec
    (P_spaceRuns_tight (X := fun k : ℕ => encode k) (f := fun k => k - 1) P_decNat)) k s u

private noncomputable def padCondM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight (X := fun k : ℕ => encode k)
    (f := fun k => (decide (0 < k), k)) P_padCond)

private noncomputable def padCondK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight (X := fun k : ℕ => encode k)
    (f := fun k => (decide (0 < k), k)) P_padCond))

private theorem padCondM_space (k : ℕ) (s u : Word) :
    SpaceRuns padCondM
      (io ((encode k).bits ++ s) u)
      (io ((encode (decide (0 < k), k)).bits ++ s) u)
      (((encode k).width + 2) ^ padCondK)
      (max (2 * (encode k).width + s.length) u.length + 2 * ((encode k).width + 2) ^ padCondK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight (X := fun k : ℕ => encode k)
    (f := fun k => (decide (0 < k), k)) P_padCond)) k s u

private noncomputable def padLenM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_curveInput_padLen)

private noncomputable def padLenK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_curveInput_padLen))

private theorem padLenM_space (D : CurveInput) (s u : Word) :
    SpaceRuns padLenM
      (io (D.word.bits ++ s) u)
      (io ((encode (padLenOv (ECIdentity.Rate.bits D.q))).bits ++ s) u)
      ((D.word.width + 2) ^ padLenK)
      (max (2 * D.word.width + s.length) u.length + 2 * (D.word.width + 2) ^ padLenK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_curveInput_padLen)) D s u

/-- Builds `encode (List.replicate L false)` from `encode L` in `O((L + 1) * (L.size + 3)^k)`
steps and `O(L + max s.length u.length + (L.size + 3)^k)` space. -/
noncomputable def buildReplicateFalseMachine : StackVM.Machine :=
  let initAcc : StackVM.Machine :=
    stash.seq ((pushWord (encode ([] : List Bool)).bits).seq restore)
  let body : StackVM.Machine :=
    decNatM.seq (stash.seq ((pushWord (encode false).bits).seq (pairTag.seq restore)))
  initAcc.seq ((ctrlWhile padCondM body).seq discard)

theorem buildReplicateFalse_space :
    ∃ C k : ℕ,
      ∀ (L : ℕ) (s u : Word),
        SpaceRuns buildReplicateFalseMachine
          (io ((encode L).bits ++ s) u)
          (io ((encode (List.replicate L false)).bits ++ s) u)
          (C * (L + 1) * (L.size + 3) ^ k)
          (8 * L + max s.length u.length + C * (L.size + 3) ^ k) := by
  let kMax : ℕ := max decNatK (max padCondK 1)
  refine ⟨100 * 4 ^ kMax, kMax + 1, fun L s u => ?_⟩
  let D : ℕ := L.size + 3
  have hD2 : 2 ≤ D := by dsimp only [D]; omega
  have h4k : 1 ≤ 4 ^ kMax := Nat.one_le_pow _ _ (by decide)
  have hDpow : D ≤ D ^ (kMax + 1) := Nat.le_self_pow (by omega) D
  let B0 : ℕ := 4 ^ kMax * D ^ (kMax + 1)
  have hD_le_B0 : D ≤ B0 := by
    have : 1 * D ≤ 4 ^ kMax * D ^ (kMax + 1) := Nat.mul_le_mul h4k hDpow
    simpa using this
  have hpow_le : ∀ a ≤ kMax, ∀ w ≤ L.size + 1, (w + 2) ^ a ≤ B0 := by
    intro a ha w hw
    have hw_le : w + 2 ≤ D := by dsimp only [D]; omega
    calc (w + 2) ^ a
        ≤ D ^ a := Nat.pow_le_pow_left hw_le a
      _ ≤ 1 * D ^ (kMax + 1) := by
          rw [one_mul]
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 4 ^ kMax * D ^ (kMax + 1) := Nat.mul_le_mul_right _ h4k
  let W_big : ℕ := 8 * L + max s.length u.length + 50 * B0
  have hw_nat : ∀ k ≤ L, (encode k).width ≤ L.size + 1 := fun k hk => by
    rw [width_encode_nat]
    exact Nat.succ_le_succ (Nat.size_le_size hk)
  have hnil_bits : (encode ([] : List Bool)).bits.length = 2 := by decide
  have hfalse_w : (encode false).width = 1 := by decide
  have hfalse_bits : (encode false).bits.length = 2 := by decide
  have hrep_w : ∀ j ≤ L, (encode (List.replicate j false)).width ≤ 4 * L + 1 := fun j hj => by
    have h1 := (width_encode_bool_list (List.replicate j false)).2
    rw [List.length_replicate] at h1
    omega
  -- Step 1: `initAcc`
  have hInit : SpaceRuns (stash.seq ((pushWord (encode ([] : List Bool)).bits).seq restore))
      (io ((encode L).bits ++ s) u)
      (io ((encode L).bits ++ ((encode (List.replicate 0 false)).bits ++ s)) u)
      (12 * (L.size + 1) + 10) W_big := by
    have hwL := hw_nat L le_rfl
    have h1 := stash_space (encode L) s u
    have h2 := pushWord_space (encode ([] : List Bool)).bits s ((encode L).bits ++ u)
    have h3 := restore_space (encode L) ((encode ([] : List Bool)).bits ++ s) u
    have hseq := seq_space h1 (seq_space h2 h3)
    refine hseq.mono (by rw [hnil_bits]; omega) ?_
    simp only [List.length_append, Tree.bits_length, hnil_bits]
    dsimp only [W_big, D] at hD_le_B0 ⊢
    omega
  -- Step 2: `ctrlWhile padCondM body`
  let body : StackVM.Machine :=
    decNatM.seq (stash.seq ((pushWord (encode false).bits).seq (pairTag.seq restore)))
  let cs : ℕ → ℕ := fun j => L - j
  let rests : ℕ → Word := fun j => (encode (List.replicate j false)).bits ++ s
  have hrest_len : ∀ j ≤ L, (rests j).length ≤ 8 * L + 2 + s.length := fun j hj => by
    dsimp only [rests]
    rw [List.length_append, Tree.bits_length]
    have := hrep_w j hj
    omega
  have hCond_runs : ∀ j ≤ L,
      SpaceRuns padCondM
        (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (decide (0 < cs j), cs j)).bits ++ rests j) u)
        B0 W_big := fun j hj => by
    have h1 := padCondM_space (cs j) (rests j) u
    have hwj : (encode (cs j)).width ≤ L.size + 1 := hw_nat (cs j) (Nat.sub_le L j)
    have hp := hpow_le padCondK ((le_max_left _ _).trans (le_max_right _ _)) (encode (cs j)).width hwj
    have hrl := hrest_len j hj
    refine h1.mono hp ?_
    dsimp only [W_big, D] at hD_le_B0 ⊢
    omega
  have hBody_runs : ∀ j < L,
      SpaceRuns body
        (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
        (20 * B0) W_big := fun j hj => by
    have hsub : L - j - 1 = L - (j + 1) := by omega
    have hw1 : (encode (cs j)).width ≤ L.size + 1 := hw_nat (cs j) (Nat.sub_le L j)
    have hw2 : (encode (cs (j + 1))).width ≤ L.size + 1 := hw_nat (cs (j + 1)) (Nat.sub_le L (j + 1))
    have hdec := hpow_le decNatK (le_max_left _ _) (encode (cs j)).width hw1
    have hrl := hrest_len j hj.le
    have hrl1 := hrest_len (j + 1) hj
    have hrw := hrep_w j hj.le
    have hs1 : SpaceRuns decNatM
        (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cs (j + 1))).bits ++ rests j) u) B0 W_big := by
      have h1 := decNatM_space (cs j) (rests j) u
      have hsub' : cs j - 1 = cs (j + 1) := hsub
      rw [hsub'] at h1
      refine h1.mono hdec ?_
      dsimp only [W_big, D] at hD_le_B0 ⊢; omega
    have hs2 : SpaceRuns stash
        (io ((encode (cs (j + 1))).bits ++ rests j) u)
        (io (rests j) ((encode (cs (j + 1))).bits ++ u))
        (6 * (encode (cs (j + 1))).width + 3) W_big :=
      (stash_space (encode (cs (j + 1))) (rests j) u).mono le_rfl (by
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs3 : SpaceRuns (pushWord (encode false).bits)
        (io (rests j) ((encode (cs (j + 1))).bits ++ u))
        (io ((encode false).bits ++ rests j) ((encode (cs (j + 1))).bits ++ u))
        ((encode false).bits.length + 1) W_big :=
      (pushWord_space (encode false).bits (rests j) ((encode (cs (j + 1))).bits ++ u)).mono le_rfl (by
        simp only [List.length_append, Tree.bits_length, hfalse_bits]
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hs4 : SpaceRuns pairTag
        (io ((encode false).bits ++ ((encode (List.replicate j false)).bits ++ s))
          ((encode (cs (j + 1))).bits ++ u))
        (io ((Tree.pair (encode false) (encode (List.replicate j false))).bits ++ s)
          ((encode (cs (j + 1))).bits ++ u))
        1 W_big :=
      (pairTag_space (encode false) (encode (List.replicate j false)) s
        ((encode (cs (j + 1))).bits ++ u)).mono le_rfl (by
        simp only [List.length_append, Tree.bits_length, hfalse_w]
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hpair_eq : (Tree.pair (encode false) (encode (List.replicate j false))).bits ++ s =
        rests (j + 1) := by
      simp only [rests, List.replicate_succ]
      rfl
    rw [hpair_eq] at hs4
    have hs5 : SpaceRuns restore
        (io (rests (j + 1)) ((encode (cs (j + 1))).bits ++ u))
        (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
        (6 * (encode (cs (j + 1))).width + 3) W_big :=
      (restore_space (encode (cs (j + 1))) (rests (j + 1)) u).mono le_rfl (by
        dsimp only [W_big, D] at hD_le_B0 ⊢; omega)
    have hseq := seq_space hs1 (seq_space hs2 (seq_space hs3 (seq_space hs4 hs5)))
    refine hseq.mono ?_ (by simp)
    rw [hfalse_bits]
    dsimp only [D] at hD_le_B0 ⊢
    omega
  have hWhile := ctrlWhile_space padCondM body (fun k => decide (0 < k)) cs rests u
    L B0 (20 * B0) W_big
    (fun j hj => by dsimp only [cs]; exact decide_eq_true (by omega))
    (by rw [show cs L = 0 from Nat.sub_self L]; rfl)
    hCond_runs hBody_runs
  have hcs0 : cs 0 = L := by simp [cs]
  have hcsL : cs L = 0 := by simp [cs]
  rw [hcs0, hcsL] at hWhile
  -- Step 3: `discard` `(encode 0)`
  have hDisc := discard_space (encode (0 : ℕ)) (rests L) u
  have h0w : (encode (0 : ℕ)).width = 1 := by decide
  have hAll := seq_space hInit (seq_space hWhile hDisc)
  have hrlL := hrest_len L le_rfl
  refine hAll.mono ?_ ?_
  · have hmul : (100 * 4 ^ kMax) * (L + 1) * D ^ (kMax + 1) = 100 * (L + 1) * B0 := by
      dsimp only [B0]; ring
    rw [hmul, h0w]
    have h1 : 20 * B0 + B0 + 6 ≤ 50 * B0 := by omega
    have h2 : L * (20 * B0 + B0 + 6) + B0 + 4 ≤ (L + 1) * (50 * B0) := by
      have ha : L * (20 * B0 + B0 + 6) ≤ L * (50 * B0) := Nat.mul_le_mul_left L h1
      have hb : (L + 1) * (50 * B0) = L * (50 * B0) + 50 * B0 := by ring
      omega
    have h3 : 12 * (L.size + 1) + 10 + (6 * 1 + 3) ≤ 50 * B0 := by
      dsimp only [D] at hD_le_B0; omega
    have h4 : 50 * B0 ≤ (L + 1) * (50 * B0) := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
    have h5 : (L + 1) * (50 * B0) + (L + 1) * (50 * B0) = 100 * (L + 1) * B0 := by ring
    omega
  · have hmul : (100 * 4 ^ kMax) * D ^ (kMax + 1) = 100 * B0 := by dsimp only [B0]; ring
    rw [hmul, h0w]
    dsimp only [W_big]
    omega

/-- Builds `X_pad D = Tree.pair D.word (encode (padTreeOv (bits D.q)))` from `D.word`. -/
noncomputable def buildXPadMachine : StackVM.Machine :=
  duplicate.seq (padLenM.seq (buildReplicateFalseMachine.seq (restore.seq pairTag)))

theorem buildXPad_space :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : LargeInput),
        let n := ECIdentity.Rate.bits D.val.q
        ∃ T W : ℕ,
          SpaceRuns buildXPadMachine
            (io D.val.word.bits [])
            (io (X_pad D).bits []) T W ∧
          (T : ℝ) ≤ overhead C n ∧
          (W : ℝ) ≤ overhead C n := by
  obtain ⟨C_rep, k_rep, hRep⟩ := buildReplicateFalse_space
  let kMax := max 1 (max padLenK k_rep)
  obtain ⟨C_c, hCc_nn, hCc⟩ := const_le_overhead ((C_rep : ℝ) + 64)
  refine ⟨C_c + (6 * (kMax : ℝ) + 20), by positivity, fun D => ?_⟩
  set n := ECIdentity.Rate.bits D.val.q
  have hspec := outerQ0_spec D.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn1 : 1 ≤ n := by omega
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl hn1
  have hk1 : (1 : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast le_max_left 1 (max padLenK k_rep)
  have hpadLenK_le : padLenK ≤ kMax := (le_max_left _ _).trans (le_max_right _ _)
  have hkRep_le : k_rep ≤ kMax := (le_max_right _ _).trans (le_max_right _ _)
  have hDw_le : (D.val.word.width : ℝ) ≤ overhead 5 n := by
    have h1 : D.val.word.width ≤ (X_pad D).width := by
      have : (X_pad D).width = D.val.word.width + (encode (padTreeOv n)).width + 1 := rfl
      omega
    exact (by exact_mod_cast h1 : (D.val.word.width : ℝ) ≤ ((X_pad D).width : ℝ)).trans
      (X_pad_width_le_overhead D)
  have hpadLen_ov : (padLenOv n : ℝ) ≤ overhead 2 n := by
    have h1 := padLenOv_le_two_overhead n
    calc (padLenOv n : ℝ)
        ≤ 2 * overhead 1 n := h1
      _ ≤ overhead 1 n * overhead 1 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 2 n := by rw [overhead_mul]; norm_num
  have hLsz_tight : ((padLenOv n).size + 1 : ℝ) ≤ overhead 5 n := by
    have hlt : padLenOv n < 2 ^ (ParamsPT.ceilSqrt n + 1) := by
      unfold padLenOv; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hsz : (padLenOv n).size ≤ ParamsPT.ceilSqrt n + 1 := Nat.size_le.mpr hlt
    have hcs : ParamsPT.ceilSqrt n ≤ n := by
      unfold ParamsPT.ceilSqrt
      have hsq := Nat.sqrt_le_self n
      dsimp only
      split_ifs
      · exact hsq
      · have : Nat.sqrt n < n := by
          by_contra hge
          have heq : Nat.sqrt n = n := by omega
          have hle := Nat.sqrt_le n
          rw [heq] at hle; nlinarith
        omega
    have h1 : ((padLenOv n).size + 1 : ℝ) ≤ (n : ℝ) + 2 := by
      have : (padLenOv n).size + 1 ≤ n + 2 := by omega
      exact_mod_cast this
    have h2 := nat_le_overhead_four hn1
    have h3 : (2 : ℝ) ≤ overhead 4 n := h2_ov.trans (overhead_mono (by norm_num))
    calc ((padLenOv n).size + 1 : ℝ)
        ≤ 2 * overhead 4 n := by linarith
      _ ≤ overhead 1 n * overhead 4 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 5 n := by rw [overhead_mul]; norm_num
  have hbaseD : ((D.val.word.width + 2 : ℕ) : ℝ) ^ padLenK ≤ overhead (6 * (kMax : ℝ)) n := by
    have hstep1 : ((D.val.word.width + 2 : ℕ) : ℝ) ^ padLenK ≤ (overhead 5 n + 2) ^ padLenK := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _); push_cast; linarith
    have hstep2 := overhead_add_two_pow_le (C := 5) hn1 padLenK
    have hmax5 : max (5 : ℝ) 1 + 1 = 6 := by norm_num
    rw [hmax5] at hstep2
    exact (hstep1.trans hstep2).trans
      (overhead_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hpadLenK_le) (by norm_num)))
  have hbaseR' : (((padLenOv n).size + 3 : ℕ) : ℝ) ^ k_rep ≤ overhead (6 * (kMax : ℝ)) n := by
    have hstep1 : (((padLenOv n).size + 3 : ℕ) : ℝ) ≤ overhead 5 n + 2 := by push_cast; linarith
    have hpow1 : (((padLenOv n).size + 3 : ℕ) : ℝ) ^ k_rep ≤ (overhead 5 n + 2) ^ k_rep :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hstep1 k_rep
    have hstep2 := overhead_add_two_pow_le (C := 5) hn1 k_rep
    have hmax5 : max (5 : ℝ) 1 + 1 = 6 := by norm_num
    rw [hmax5] at hstep2
    exact (hpow1.trans hstep2).trans
      (overhead_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hkRep_le) (by norm_num)))
  have hCc_n : (C_rep : ℝ) + 64 ≤ overhead C_c n := hCc hn1
  have h1_6k : (1 : ℝ) ≤ overhead (6 * (kMax : ℝ)) n := one_le_overhead (by positivity)
  have h1 := duplicate_space D.val.word [] []
  have h2 := padLenM_space D.val [] D.val.word.bits
  have h3 := hRep (padLenOv n) [] D.val.word.bits
  have h4 := restore_space D.val.word (encode (padTreeOv n)).bits []
  have h5 := pairTag_space D.val.word (encode (padTreeOv n)) [] []
  simp only [List.append_nil] at h1 h2 h3 h4 h5
  have hseq := seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4 h5)))
  refine ⟨_, _, hseq, ?_, ?_⟩
  · -- Time bound
    have hL1 : ((padLenOv n + 1 : ℕ) : ℝ) ≤ overhead 3 n := by
      have h1 : (1 : ℝ) ≤ overhead 2 n := one_le_overhead (by norm_num)
      push_cast
      calc (padLenOv n : ℝ) + 1
          ≤ 2 * overhead 2 n := by linarith
        _ ≤ overhead 1 n * overhead 2 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
        _ = overhead 3 n := by rw [overhead_mul]; norm_num
    have h5_le : overhead 5 n ≤ overhead 3 n * overhead (6 * (kMax : ℝ)) n := by
      calc overhead 5 n ≤ overhead 3 n * overhead 2 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 3 n * overhead (6 * (kMax : ℝ)) n :=
            mul_le_mul_of_nonneg_left (overhead_mono (by linarith)) (overhead_pos _ _).le
    have hterm_rep : (C_rep : ℝ) * ((padLenOv n : ℝ) + 1) * (((padLenOv n).size : ℝ) + 3) ^ k_rep ≤
        (C_rep : ℝ) * (overhead 3 n * overhead (6 * (kMax : ℝ)) n) := by
      have hprod := mul_le_mul hL1 hbaseR' (pow_nonneg (Nat.cast_nonneg _) _) (overhead_pos _ _).le
      have hprod' : ((padLenOv n : ℝ) + 1) * (((padLenOv n).size : ℝ) + 3) ^ k_rep ≤
          overhead 3 n * overhead (6 * (kMax : ℝ)) n := by
        simpa [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hprod
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod' (Nat.cast_nonneg _)
    have hterm_pad : ((D.val.word.width : ℝ) + 2) ^ padLenK ≤
        overhead 3 n * overhead (6 * (kMax : ℝ)) n := by
      have h1 : (1 : ℝ) ≤ overhead 3 n := one_le_overhead (by norm_num)
      have h2 : ((D.val.word.width : ℝ) + 2) ^ padLenK ≤ overhead (6 * (kMax : ℝ)) n := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using hbaseD
      calc ((D.val.word.width : ℝ) + 2) ^ padLenK
          ≤ 1 * overhead (6 * (kMax : ℝ)) n := by linarith
        _ ≤ overhead 3 n * overhead (6 * (kMax : ℝ)) n :=
            mul_le_mul_of_nonneg_right h1 (overhead_pos _ _).le
    have h1_prod : (1 : ℝ) ≤ overhead 3 n * overhead (6 * (kMax : ℝ)) n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) h1_6k
    push_cast
    calc 6 * (D.val.word.width : ℝ) + 3 +
          (((D.val.word.width : ℝ) + 2) ^ padLenK +
            ((C_rep : ℝ) * ((padLenOv n : ℝ) + 1) * (((padLenOv n).size : ℝ) + 3) ^ k_rep +
              (6 * (D.val.word.width : ℝ) + 3 + 1)))
        ≤ ((C_rep : ℝ) + 64) * (overhead 3 n * overhead (6 * (kMax : ℝ)) n) := by
          linarith
      _ ≤ overhead C_c n * (overhead 3 n * overhead (6 * (kMax : ℝ)) n) :=
          mul_le_mul_of_nonneg_right hCc_n (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
      _ = overhead (C_c + (6 * (kMax : ℝ) + 3)) n := by
          rw [← mul_assoc, overhead_mul, overhead_mul]; congr 1; ring
      _ ≤ overhead (C_c + (6 * (kMax : ℝ) + 20)) n := overhead_mono (by linarith)
  · -- Space bound
    have hpw_le : ((encode (padTreeOv n)).width : ℝ) ≤ overhead 5 n := by
      have h1 : (encode (padTreeOv n)).width ≤ (X_pad D).width := by
        have : (X_pad D).width = D.val.word.width + (encode (padTreeOv n)).width + 1 := rfl
        omega
      exact (by exact_mod_cast h1 : ((encode (padTreeOv n)).width : ℝ) ≤ ((X_pad D).width : ℝ)).trans
        (X_pad_width_le_overhead D)
    have h5_6k : overhead 5 n ≤ overhead (6 * (kMax : ℝ)) n := overhead_mono (by linarith)
    have h2_6k : overhead 2 n ≤ overhead (6 * (kMax : ℝ)) n :=
      (overhead_mono (by norm_num : (2 : ℝ) ≤ 5)).trans h5_6k
    have hB_fin : ((C_rep : ℝ) + 64) * overhead (6 * (kMax : ℝ)) n ≤
        overhead (C_c + (6 * (kMax : ℝ) + 20)) n := by
      calc ((C_rep : ℝ) + 64) * overhead (6 * (kMax : ℝ)) n
          ≤ overhead C_c n * overhead (6 * (kMax : ℝ)) n :=
            mul_le_mul_of_nonneg_right hCc_n (overhead_pos _ _).le
        _ = overhead (C_c + 6 * (kMax : ℝ)) n := overhead_mul _ _ _
        _ ≤ overhead (C_c + (6 * (kMax : ℝ) + 20)) n := overhead_mono (by linarith)
    have h64_fin : 64 * overhead (6 * (kMax : ℝ)) n ≤
        overhead (C_c + (6 * (kMax : ℝ) + 20)) n := by
      have hnonneg : 0 ≤ (C_rep : ℝ) * overhead (6 * (kMax : ℝ)) n :=
        mul_nonneg (Nat.cast_nonneg _) (overhead_pos _ _).le
      linarith
    simp only [List.length_nil, Tree.bits_length, Nat.add_zero, Nat.max_zero, Nat.zero_max]
    have hmax_le : ∀ a b : ℕ, (a : ℝ) ≤ overhead (C_c + (6 * (kMax : ℝ) + 20)) n →
        (b : ℝ) ≤ overhead (C_c + (6 * (kMax : ℝ) + 20)) n →
        ((max a b : ℕ) : ℝ) ≤ overhead (C_c + (6 * (kMax : ℝ) + 20)) n := fun a b ha hb => by
      rw [Nat.cast_max]; exact max_le ha hb
    refine hmax_le _ _ ?_ (hmax_le _ _ ?_ (hmax_le _ _ ?_ (hmax_le _ _ ?_ ?_)))
    · push_cast; linarith
    · push_cast; rw [max_self]
      have hbaseD' : ((D.val.word.width : ℝ) + 2) ^ padLenK ≤ overhead (6 * (kMax : ℝ)) n := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using hbaseD
      linarith
    · push_cast
      have hbaseR'' : (((padLenOv n).size : ℝ) + 3) ^ k_rep ≤ overhead (6 * (kMax : ℝ)) n := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using hbaseR'
      have hC_mul : (C_rep : ℝ) * (((padLenOv n).size : ℝ) + 3) ^ k_rep ≤
          (C_rep : ℝ) * overhead (6 * (kMax : ℝ)) n :=
        mul_le_mul_of_nonneg_left hbaseR'' (Nat.cast_nonneg _)
      linarith
    · push_cast
      have hm1 : max (2 * (D.val.word.width : ℝ)) (2 * ((encode (padTreeOv n)).width : ℝ)) ≤
          2 * overhead (6 * (kMax : ℝ)) n := max_le (by linarith) (by linarith)
      linarith
    · push_cast; linarith

end PadBuilder

/-! ## Section 3: Small-Field, Small-Order, & Large-Order Sphere Search Programs -/

section OuterPrograms

/-! ### 3.1 Small-Field Branch (`D.q < outerQ0`) -/

private theorem P_smallFieldCond :
    P CurveInput.word (fun D : CurveInput => Tree.pair (encode (decide (D.q < outerQ0))) D.word) :=
  (P_curveInput_q.nlt (P.const CurveInput.word outerQ0)).raw.treePair (P.input CurveInput.word)

private theorem P_smallFieldSolve :
    P CurveInput.word (fun D : CurveInput => outerPost D (finiteOddSolve outerQ0 D)) :=
  Primary.Program.complete P_curveInput_id Count.annihilator_pt (finiteOddSolve_P outerQ0)

private noncomputable def smallFieldCondM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_smallFieldCond)

private noncomputable def smallFieldCondK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_smallFieldCond))

private theorem smallFieldCondM_space (D : CurveInput) (s u : Word) :
    SpaceRuns smallFieldCondM
      (io (D.word.bits ++ s) u)
      (io ((Tree.pair (encode (decide (D.q < outerQ0))) D.word).bits ++ s) u)
      ((D.word.width + 2) ^ smallFieldCondK)
      (max (2 * D.word.width + s.length) u.length + 2 * (D.word.width + 2) ^ smallFieldCondK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_smallFieldCond)) D s u

private noncomputable def smallFieldSolveM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_smallFieldSolve)

private noncomputable def smallFieldSolveK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_smallFieldSolve))

private theorem smallFieldSolveM_space (D : CurveInput) (s u : Word) :
    SpaceRuns smallFieldSolveM
      (io (D.word.bits ++ s) u)
      (io ((encode (outerPost D (finiteOddSolve outerQ0 D))).bits ++ s) u)
      ((D.word.width + 2) ^ smallFieldSolveK)
      (max (2 * D.word.width + s.length) u.length + 2 * (D.word.width + 2) ^ smallFieldSolveK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_smallFieldSolve)) D s u

/-! ### 3.2 Small-Order Check & Fast-Path Finish (`outerQ0 ≤ D.q`) -/

private theorem P_smallOrderPrep :
    P X_pad (fun D : LargeInput =>
      Tree.pair (encode (smallOrderAndLog D.val).isSome)
        (Tree.pair (encode (smallOrderAndLog D.val)) (X_pad D))) :=
  smallOrderAndLog_P.isSome.raw.treePair (smallOrderAndLog_P.raw.treePair (P.input X_pad))

private noncomputable def smallOrderPrepM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_smallOrderPrep)

private noncomputable def smallOrderPrepK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_smallOrderPrep))

private theorem smallOrderPrepM_space (D : LargeInput) (s u : Word) :
    SpaceRuns smallOrderPrepM
      (io ((X_pad D).bits ++ s) u)
      (io ((Tree.pair (encode (smallOrderAndLog D.val).isSome)
        (Tree.pair (encode (smallOrderAndLog D.val)) (X_pad D))).bits ++ s) u)
      (((X_pad D).width + 2) ^ smallOrderPrepK)
      (max (2 * (X_pad D).width + s.length) u.length + 2 * ((X_pad D).width + 2) ^ smallOrderPrepK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_smallOrderPrep)) D s u

private def finishSmallOrder (p : Option Answer × (CurveInput × List Bool)) : Answer :=
  outerPost p.2.1 (p.1.getD (0, none))

private theorem P_finishSmallOrder :
    P (fun p : Option Answer × (CurveInput × List Bool) => encode p) finishSmallOrder := by
  have hIn : P (fun p : Option Answer × (CurveInput × List Bool) => encode p) id :=
    P.of_raw (P.input _)
  have hD := hIn.snd.fst
  have hann : P (fun p : Option Answer × (CurveInput × List Bool) => encode p)
      (fun p => Count.annihilator p.2.1) :=
    Count.annihilator_pt.pull hD
  have hz := hIn.fst.getD (P.const _ (0, none))
  exact Primary.Program.complete hD hann hz

private noncomputable def smallOrderFinishM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_finishSmallOrder)

private noncomputable def smallOrderFinishK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_finishSmallOrder))

private theorem smallOrderFinishM_space (p : Option Answer × (CurveInput × List Bool)) (s u : Word) :
    SpaceRuns smallOrderFinishM
      (io ((encode p).bits ++ s) u)
      (io ((encode (finishSmallOrder p)).bits ++ s) u)
      (((encode p).width + 2) ^ smallOrderFinishK)
      (max (2 * (encode p).width + s.length) u.length + 2 * ((encode p).width + 2) ^ smallOrderFinishK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_finishSmallOrder)) p s u

/-! ### 3.3 Large-Order Sphere Search Loop (`D : BigInput`) -/

/-- Valid loop state pairing `D : BigInput` with a `SearchState` satisfying `ValidState`. -/
abbrev ValidLoopInput : Type :=
  { p : BigInput × SearchState //
      let n := ECIdentity.Rate.bits p.1.val.val.q
      ValidState (aComp n) (BComp n : ℤ) p.2 }

/-- Packed tree encoding `Tree.pair (encode st) (X_big D)`. -/
def X_loop (p : ValidLoopInput) : Tree :=
  Tree.pair (encode p.val.2) (X_big p.val.1)

/-- Valid step state pairing a `ValidLoopInput` with the Boolean query hit `hit`. -/
abbrev ValidStepInput : Type := ValidLoopInput × Bool

/-- Packed tree encoding `Tree.pair (X_loop p) (encode hit)`. -/
def X_step (q : ValidStepInput) : Tree :=
  Tree.pair (X_loop q.1) (encode q.2)

private theorem sub_X_loop_big :
    TraceCRT.BinaryPT.Sub X_big X_loop (fun p => p.val.1) :=
  (P.input X_loop).right

private theorem sub_X_loop_pad :
    TraceCRT.BinaryPT.Sub X_pad X_loop (fun p => p.val.1.val) :=
  sub_X_big.trans sub_X_loop_big

private theorem P_X_loop_st : P X_loop (fun p : ValidLoopInput => p.val.2) :=
  P.of_raw (P.input X_loop).left

private theorem small_X_loop_a :
    Small X_loop (fun p : ValidLoopInput => aComp (ECIdentity.Rate.bits p.val.1.val.val.q)) := by
  refine small_of_le_overhead (n := fun p : ValidLoopInput => ECIdentity.Rate.bits p.val.1.val.val.q)
    (C := 3) (by norm_num) ?_ ?_
  · intro p
    dsimp only
    have h1 := padLenOv_le_X_pad_width p.val.1.val
    have hw : (X_loop p).width = (encode p.val.2).width + (X_pad p.val.1.val).width + 1 := rfl
    omega
  · intro p
    set n := ECIdentity.Rate.bits p.val.1.val.val.q
    have hn900 : 900 ≤ n := (outerQ0_spec p.val.1.val.property).2.1
    rw [aComp_eq]
    have ha := a_le_two_sqrt (by omega : 1 < n)
    have hsq := sqrt_le_overhead_two (by omega : 4 ≤ n)
    have h2 := two_le_overhead (n := n) le_rfl (by omega)
    calc (SqrtTwelveRate.a n : ℝ)
        ≤ 2 * √(n : ℝ) := ha
      _ ≤ overhead 1 n * overhead 2 n := mul_le_mul h2 hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead 3 n := by rw [overhead_mul]; norm_num

private theorem P_searchInit :
    P X_big (fun D : BigInput =>
      Tree.pair (encode (initLargeState (aComp (ECIdentity.Rate.bits D.val.val.q)))) (X_big D)) := by
  have ha := P_X_pad_a.pull sub_X_big
  have hst : P X_big (fun D : BigInput => initLargeState (aComp (ECIdentity.Rate.bits D.val.val.q))) :=
    SphereSearchPT.P.mkSearchState
      (P.const X_big 0) (P.const X_big 1) ((P.const X_big (4 : ℤ)).imul ha.intCast) (P.const X_big 0)
      (P.const X_big false) (P.const X_big 0) (P.const X_big 0) (P.const X_big 0)
      (P.const X_big 0) (P.const X_big 0) (P.const X_big 0) (P.const X_big 0)
      (P.const X_big 1) (P.const X_big 0) (P.const X_big false) (P.const X_big 0)
  exact hst.raw.treePair (P.input X_big)

private theorem P_loopCond :
    P X_loop (fun p : ValidLoopInput =>
      Tree.pair (encode (decide (p.val.2.mode ≠ 4))) (X_loop p)) := by
  have hneq : P X_loop (fun p : ValidLoopInput => decide (p.val.2.mode ≠ 4)) :=
    (((SphereSearchPT.P.st_mode P_X_loop_st).eq (P.const X_loop 4)).bnot).congr fun p => by
      by_cases h : p.val.2.mode = 4 <;> simp [h]
  exact hneq.raw.treePair (P.input X_loop)

private theorem P_buildQuery :
    P X_loop (fun p : ValidLoopInput =>
      (X_big p.val.1, currentQuery (BComp (ECIdentity.Rate.bits p.val.1.val.val.q) : ℤ) p.val.2)) := by
  have hB : P X_loop (fun p : ValidLoopInput => (BComp (ECIdentity.Rate.bits p.val.1.val.val.q) : ℤ)) :=
    (P_X_pad_B.pull sub_X_loop_pad).intCast
  have hq := SphereSearchPT.P.currentQuery hB P_X_loop_st
    (small_X_loop_a.mono fun p => p.property.kCur_le)
    (small_X_loop_a.mono fun p => p.property.extK_le)
    (small_X_loop_a.mono fun p => p.property.kScale_le)
  exact (P.input X_loop).right.pair hq

private theorem P_searchStepLoop :
    P X_step (fun q : ValidStepInput =>
      Tree.pair
        (encode (searchStep
          (aComp (ECIdentity.Rate.bits q.1.val.1.val.val.q))
          (BComp (ECIdentity.Rate.bits q.1.val.1.val.val.q) : ℤ)
          q.1.val.2 q.2))
        (X_big q.1.val.1)) := by
  have hsub : TraceCRT.BinaryPT.Sub X_loop X_step Prod.fst := (P.input X_step).left
  have hpad : TraceCRT.BinaryPT.Sub X_pad X_step (fun q => q.1.val.1.val) :=
    sub_X_loop_pad.trans hsub
  have ha := P_X_pad_a.pull hpad
  have hsa := small_X_loop_a.pull hsub
  have hB := (P_X_pad_B.pull hpad).intCast
  have hst := P_X_loop_st.pull hsub
  have hhit : P X_step Prod.snd := P.of_raw (P.input X_step).right
  have hnext := SphereSearchPT.P.searchStep ha hsa hB hst hhit
    (hsa.mono fun q => q.1.property.kCur_le)
    (hsa.mono fun q => q.1.property.extK_le)
    (hsa.mono fun q => q.1.property.kScale_le)
  exact hnext.raw.treePair (sub_X_loop_big.trans hsub).data

/-- Final recovery after the large-order sphere search loop terminates (`st.mode = 4`). -/
def finishBigSearch (p : ValidLoopInput) : Answer :=
  let D := p.val.1
  let st := p.val.2
  let V := (Primary.projected D.val.val).1
  let m := (Primary.projected D.val.val).2
  let u := Normalize.select m V.P V.Q
  let rawAns := SphereSearchPT.extractAnswer st
  outerPost D.val.val (rawAns.1, u.answer rawAns.1 rawAns.2)

private theorem P_finishBigSearch : P X_loop finishBigSearch := by
  have hD := P_X_pad_D.pull sub_X_loop_pad
  have hproj := P_X_pad_projected.pull sub_X_loop_pad
  have hV := hproj.fst
  have hm := hproj.snd
  have hF := InputBits.presentation hV
  have hf := InputBits.field hF
  have hW := InputBits.curve hV
  have hP := InputBits.base hV
  have hQ := InputBits.target hV
  have hu := Normalize.Bits.select_program hf hW hP hQ hm
  have hraw := SphereSearchPT.P.extractAnswer P_X_loop_st
  have hodd := hraw.fst.pair (Normalize.Bits.selected_answer hu hraw.fst hraw.snd)
  have hann : P X_loop (fun p => Count.annihilator p.val.1.val.val) :=
    Count.annihilator_pt.pull hD
  exact Primary.Program.complete hD hann hodd

private noncomputable def searchInitM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_searchInit)
private noncomputable def searchInitK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_searchInit))
private theorem searchInitM_space (D : BigInput) (s u : Word) :
    SpaceRuns searchInitM
      (io ((X_big D).bits ++ s) u)
      (io ((Tree.pair (encode (initLargeState (aComp (ECIdentity.Rate.bits D.val.val.q)))) (X_big D)).bits ++ s) u)
      (((X_big D).width + 2) ^ searchInitK)
      (max (2 * (X_big D).width + s.length) u.length + 2 * ((X_big D).width + 2) ^ searchInitK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_searchInit)) D s u

private noncomputable def loopCondM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_loopCond)
private noncomputable def loopCondK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_loopCond))
private theorem loopCondM_space (p : ValidLoopInput) (s u : Word) :
    SpaceRuns loopCondM
      (io ((X_loop p).bits ++ s) u)
      (io ((Tree.pair (encode (decide (p.val.2.mode ≠ 4))) (X_loop p)).bits ++ s) u)
      (((X_loop p).width + 2) ^ loopCondK)
      (max (2 * (X_loop p).width + s.length) u.length + 2 * ((X_loop p).width + 2) ^ loopCondK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_loopCond)) p s u

private noncomputable def buildQueryM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_buildQuery)
private noncomputable def buildQueryK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_buildQuery))
private theorem buildQueryM_space (p : ValidLoopInput) (s u : Word) :
    SpaceRuns buildQueryM
      (io ((X_loop p).bits ++ s) u)
      (io ((encode (X_big p.val.1,
        currentQuery (BComp (ECIdentity.Rate.bits p.val.1.val.val.q) : ℤ) p.val.2)).bits ++ s) u)
      (((X_loop p).width + 2) ^ buildQueryK)
      (max (2 * (X_loop p).width + s.length) u.length + 2 * ((X_loop p).width + 2) ^ buildQueryK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_buildQuery)) p s u

private noncomputable def searchStepM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_searchStepLoop)
private noncomputable def searchStepK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_searchStepLoop))
private theorem searchStepM_space (q : ValidStepInput) (s u : Word) :
    SpaceRuns searchStepM
      (io ((X_step q).bits ++ s) u)
      (io ((Tree.pair
        (encode (searchStep
          (aComp (ECIdentity.Rate.bits q.1.val.1.val.val.q))
          (BComp (ECIdentity.Rate.bits q.1.val.1.val.val.q) : ℤ)
          q.1.val.2 q.2))
        (X_big q.1.val.1)).bits ++ s) u)
      (((X_step q).width + 2) ^ searchStepK)
      (max (2 * (X_step q).width + s.length) u.length + 2 * ((X_step q).width + 2) ^ searchStepK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_searchStepLoop)) q s u

private noncomputable def searchFinishM : StackVM.Machine :=
  Classical.choose (P_spaceRuns_tight P_finishBigSearch)
private noncomputable def searchFinishK : ℕ :=
  Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_finishBigSearch))
private theorem searchFinishM_space (p : ValidLoopInput) (s u : Word) :
    SpaceRuns searchFinishM
      (io ((X_loop p).bits ++ s) u)
      (io ((encode (finishBigSearch p)).bits ++ s) u)
      (((X_loop p).width + 2) ^ searchFinishK)
      (max (2 * (X_loop p).width + s.length) u.length + 2 * ((X_loop p).width + 2) ^ searchFinishK) :=
  Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_finishBigSearch)) p s u

/-! ### 3.4 Assembly of `outerProgPair`, `outerProgLog`, `outerSystemPair`, `outerSystemLog` -/

/-- One query-and-advance iteration of the sphere search loop. -/
noncomputable def searchBodyProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR (duplicate.seq buildQueryM)).seq
    (queryProg.seq
      (TwoZoneProg.liftR (restore.seq (pairTag.seq searchStepM))))

/-- Full large-order sphere search program from `X_big D` to `encode (Primary.reference D)`. -/
noncomputable def bigSearchProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR searchInitM).seq
    ((ctrlWhileTZ loopCondM searchBodyProg).seq
      (TwoZoneProg.liftR searchFinishM))

/-- Large-field program (`outerQ0 ≤ D.q`) from `D.word` to `encode (Primary.reference D)`. -/
noncomputable def largeFieldProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR buildXPadMachine).seq
    (branchPairTZ smallOrderPrepM
      (TwoZoneProg.liftR smallOrderFinishM)
      ((TwoZoneProg.liftR (unpairTag.seq discard)).seq bigSearchProg))

/-- Complete outer two-zone program computing `(order, log)` for EVERY `D : CurveInput`. -/
noncomputable def outerProgPair : TwoZoneProg innerMachine :=
  branchPairTZ smallFieldCondM
    (TwoZoneProg.liftR smallFieldSolveM)
    largeFieldProg

/-- Complete outer two-zone program computing `log` alone for EVERY `D : CurveInput`. -/
noncomputable def outerProgLog : TwoZoneProg innerMachine :=
  outerProgPair.seq (TwoZoneProg.liftR (unpairTag.seq discard))

/-- Lowered `TwoZone.System` for `(order, log)`. -/
noncomputable def outerSystemPair : TwoZone.System := outerProgPair.toSystem

/-- Lowered `TwoZone.System` for `log` alone. -/
noncomputable def outerSystemLog : TwoZone.System := outerProgLog.toSystem

end OuterPrograms

/-! ## Section 4: Query Preconditions, Mathematical Correctness, & `Schedule` Bounds -/

section Verification

private lemma outerOps_nonneg (n : ℕ) : 0 ≤ outerOps n := by unfold outerOps; positivity
private lemma scan_nonneg (n : ℕ) : 0 ≤ SqrtTwelveRate.scan n := by unfold SqrtTwelveRate.scan; positivity
private lemma nodes_nonneg (n : ℕ) : 0 ≤ nodes n := by unfold nodes; positivity
private lemma nodeTime_nonneg (n : ℕ) : 0 ≤ nodeTime n := by unfold nodeTime; positivity

private lemma rate_scales_ge_one {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ outerOps n ∧ 1 ≤ SqrtTwelveRate.scan n ∧ 1 ≤ nodes n ∧ 1 ≤ nodeTime n := by
  have hn1 : 1 < n := by omega
  have hB5 : 5 ≤ SqrtTwelveRate.B n := B_ge_five hn1
  have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) := by
    unfold SqrtTwelveRate.Y
    exact_mod_cast Nat.one_le_pow (SqrtTwelveRate.g n) (SqrtTwelveRate.B n) (by omega)
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold outerOps; exact one_le_pow₀ hY1
  · unfold SqrtTwelveRate.scan; exact one_le_pow₀ hY1
  · unfold nodes; exact one_le_pow₀ hY1
  · unfold nodeTime
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1)
      (Real.one_le_rpow hn_r (by positivity))

private lemma thirtytwo_a_lt_B {n : ℕ} (hn : 900 ≤ n) :
    32 * SqrtTwelveRate.a n < SqrtTwelveRate.B n := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  have ha := a_le_two_sqrt hn1
  have hB := B_ge_two_rpow_half_sqrt hn4
  have hexp : 64 * √(n : ℝ) < (2 : ℝ) ^ (√(n : ℝ) / 2) := by
    have hshift : (2 : ℝ) ^ (√(n : ℝ) / 2) = 32768 * (2 : ℝ) ^ (√(n : ℝ) / 2 - 15) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hlog : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hpow_ge : 1 + (√(n : ℝ) / 2 - 15) * Real.log 2 ≤ (2 : ℝ) ^ (√(n : ℝ) / 2 - 15) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      linarith [Real.add_one_le_exp ((√(n : ℝ) / 2 - 15) * Real.log 2)]
    rw [hshift]
    nlinarith
  have hlt : (32 * SqrtTwelveRate.a n : ℝ) < (SqrtTwelveRate.B n : ℝ) := by linarith
  exact_mod_cast hlt

/-- Every non-terminal `ValidState` emits a query satisfying all four preconditions of
`OuterQueryVM.queryProg_spec`! -/
private theorem currentQuery_preconditions {n : ℕ} (hn : 900 ≤ n) {st : SearchState}
    (hv : ValidState (aComp n) (BComp n : ℤ) st) (hne4 : st.mode ≠ 4) :
    let q := currentQuery (BComp n : ℤ) st
    q.2.1 ≤ aComp n ∧
    q.2.2.1.natAbs < (BComp n) ^ (2 * aComp n + 4) ∧
    0 ≤ q.2.2.2 ∧
    q.2.2.2 ≤ ECIdentity.Shell.budget (aComp n) (BComp n : ℤ) := by
  have hn1 : 1 < n := by omega
  set a := aComp n
  set B := BComp n
  have ha_eq : a = SqrtTwelveRate.a n := aComp_eq n
  have hB_eq : B = SqrtTwelveRate.B n := BComp_eq hn1
  have ha1 : 1 ≤ a := by rw [ha_eq]; exact a_ge_one hn1
  have hB5 : 5 ≤ B := by rw [hB_eq]; exact B_ge_five hn1
  have h32a : 32 * a < B := by rw [ha_eq, hB_eq]; exact thirtytwo_a_lt_B hn
  have hB_toNat : (B : ℤ).toNat = B := Int.toNat_natCast B
  have hM1_le : stateM1 a B ≤ 16 * a ^ 2 * B ^ (a + 1) := by
    unfold stateM1
    have ha_sq : a ≤ a ^ 2 := by nlinarith
    have h1 : 8 * a * B + 1 + a * (a * B) ≤ 10 * a ^ 2 * B := by
      have hab : 1 ≤ a ^ 2 * B := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      nlinarith
    have h2 : (8 * a * B + 1 + a * (a * B)) * B ^ a ≤ 10 * a ^ 2 * B ^ (a + 1) := by
      calc (8 * a * B + 1 + a * (a * B)) * B ^ a
          ≤ (10 * a ^ 2 * B) * B ^ a := Nat.mul_le_mul_right _ h1
        _ = 10 * a ^ 2 * B ^ (a + 1) := by rw [pow_succ]; ring
    have h4 : 4 ≤ 6 * a ^ 2 * B ^ (a + 1) := by
      have : 1 ≤ a ^ 2 * B ^ (a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      nlinarith
    have hsum : 10 * a ^ 2 * B ^ (a + 1) + 6 * a ^ 2 * B ^ (a + 1) = 16 * a ^ 2 * B ^ (a + 1) := by ring
    omega
  have hM2_le : stateM2 a B ≤ 32 * a ^ 2 * B ^ (2 * a + 1) := by
    unfold stateM2
    have hB1 : B ≤ B ^ (a + 1) := by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : stateM1 a B + 1 + a * (a * B) ≤ 20 * a ^ 2 * B ^ (a + 1) := by
      have h3 : a * (a * B) ≤ a ^ 2 * B ^ (a + 1) := by
        have : a * (a * B) = a ^ 2 * B := by ring
        rw [this]; exact Nat.mul_le_mul_left _ hB1
      have h4 : 1 ≤ a ^ 2 * B ^ (a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      linarith
    have h2 : (stateM1 a B + 1 + a * (a * B)) * B ^ a ≤ 20 * a ^ 2 * B ^ (2 * a + 1) := by
      calc (stateM1 a B + 1 + a * (a * B)) * B ^ a
          ≤ (20 * a ^ 2 * B ^ (a + 1)) * B ^ a := Nat.mul_le_mul_right _ h1
        _ = 20 * a ^ 2 * B ^ (2 * a + 1) := by
            have : (a + 1) + a = 2 * a + 1 := by omega
            rw [mul_assoc, ← pow_add, this]
    have h4 : 4 ≤ 12 * a ^ 2 * B ^ (2 * a + 1) := by
      have : 1 ≤ a ^ 2 * B ^ (2 * a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      nlinarith
    have hsum : 20 * a ^ 2 * B ^ (2 * a + 1) + 12 * a ^ 2 * B ^ (2 * a + 1) = 32 * a ^ 2 * B ^ (2 * a + 1) := by ring
    omega
  have hM2_lt : stateM2 a B < B ^ (2 * a + 4) := by
    have h32a2 : 32 * a ^ 2 < B ^ 3 := by
      have h1 : 32 * a ^ 2 = (32 * a) * a := by ring
      have h2 : (32 * a) * a < B * B := Nat.mul_lt_mul_of_lt_of_lt h32a (by omega)
      have h3 : B * B ≤ B ^ 3 := by
        calc B * B = B ^ 2 := (sq B).symm
          _ ≤ B ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hpow : B ^ 3 * B ^ (2 * a + 1) = B ^ (2 * a + 4) := by
      rw [← pow_add]; congr 1; omega
    calc stateM2 a B
        ≤ 32 * a ^ 2 * B ^ (2 * a + 1) := hM2_le
      _ < B ^ 3 * B ^ (2 * a + 1) := Nat.mul_lt_mul_of_pos_right h32a2 (pow_pos (by omega) _)
      _ = B ^ (2 * a + 4) := hpow
  have hBpow : ∀ k ≤ a, B ^ k ≤ B ^ a := fun k hk => Nat.pow_le_pow_right (by omega) hk
  have hCmul : ∀ (A : ℤ) (k : ℕ) (M : ℕ), A.natAbs ≤ M → k ≤ a →
      (A * (B : ℤ) ^ k).natAbs ≤ M * B ^ a := by
    intro A k M hA hk
    have hBk : ((B : ℤ) ^ k).natAbs = B ^ k := by rw [Int.natAbs_pow, Int.natAbs_natCast]
    rw [Int.natAbs_mul, hBk]
    exact Nat.mul_le_mul hA (hBpow k hk)
  have hM1_le_M2 : stateM1 a B ≤ stateM2 a B := by
    unfold stateM2
    have h1 : 1 ≤ B ^ a := Nat.one_le_pow a B (by omega)
    have h2 : stateM1 a B * 1 ≤ (stateM1 a B + 1 + a * (a * B)) * B ^ a :=
      Nat.mul_le_mul (by omega) h1
    omega
  have hu_sq : st.extU ^ 2 ≤ st.extH := by
    have habs : st.extU.natAbs ≤ st.extRLim.natAbs := by
      have := hv.extU_lo; have := hv.extU_hi; have := hv.extRLim_nonneg; omega
    have hsq1 : st.extU ^ 2 ≤ st.extRLim ^ 2 := by
      rw [← Int.natAbs_sq st.extU, ← Int.natAbs_sq st.extRLim]
      exact_mod_cast Nat.pow_le_pow_left habs 2
    exact hsq1.trans hv.extRLim_sq
  have hu_le : st.extU.natAbs ≤ a * B := by
    have hhalf : ((B : ℤ) - 1) / 2 ≤ (B : ℤ) := by omega
    have hhalf0 : 0 ≤ ((B : ℤ) - 1) / 2 := by omega
    have hsqH : st.extH ≤ (a : ℤ) * (B : ℤ) ^ 2 :=
      hv.extH_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhalf0 hhalf 2) (Nat.cast_nonneg a))
    have hU2 : ((st.extU.natAbs ^ 2 : ℕ) : ℤ) ≤ ((a * B * (a * B) : ℕ) : ℤ) := by
      have h1 : ((st.extU.natAbs ^ 2 : ℕ) : ℤ) ≤ (a : ℤ) * (B : ℤ) ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]; exact hu_sq.trans hsqH
      have h2 : a * B ^ 2 ≤ (a * B) * (a * B) := by
        calc a * B ^ 2 ≤ (a * a) * B ^ 2 := Nat.mul_le_mul_right _ (Nat.le_mul_self a)
          _ = (a * B) * (a * B) := by ring
      have h2' : (a : ℤ) * (B : ℤ) ^ 2 ≤ ((a * B * (a * B) : ℕ) : ℤ) := by exact_mod_cast h2
      exact h1.trans h2'
    have hU2_nat : st.extU.natAbs ^ 2 ≤ (a * B) * (a * B) := by exact_mod_cast hU2
    exact (Nat.le_sqrt.mpr (by simpa [sq] using hU2_nat)).trans (by rw [Nat.sqrt_eq])
  unfold currentQuery
  by_cases hm0 : st.mode = 0
  · rw [if_pos hm0]
    refine ⟨hv.kCur_le, ?_, hv.HCur_nonneg, hv.HCur_le⟩
    have hA : st.ACur.natAbs ≤ 8 * a * B + 1 := by
      simpa [hB_toNat] using hv.ACur_p1 (Or.inl hm0)
    have h1 := hCmul st.ACur st.kCur (8 * a * B + 1) hA hv.kCur_le
    have h2 : (8 * a * B + 1) * B ^ a ≤ stateM1 a B := by
      unfold stateM1
      exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    exact lt_of_le_of_lt (h1.trans (h2.trans hM1_le_M2)) hM2_lt
  · rw [if_neg hm0]
    by_cases hm1 : st.mode = 1
    · rw [if_pos hm1]
      have hkpos : 1 ≤ st.extK := hv.extK_pos (Or.inl hm1)
      have hk' : st.extK - 1 ≤ a := by have := hv.extK_le; omega
      refine ⟨hk', ?_, by dsimp only; omega, by dsimp only; have := sq_nonneg st.extU; linarith [hv.extH_le]⟩
      have hprev : st.extC.natAbs ≤ (8 * a * B + 1 + (a - st.extK) * (a * B)) * B ^ a := by
        simpa [hB_toNat] using hv.extC_p1 hm1
      have htri := Int.natAbs_add_le st.extC (st.extU * (B : ℤ) ^ (st.extK - 1))
      have hterm := hCmul st.extU (st.extK - 1) (a * B) hu_le hk'
      have hsub : (a - st.extK) + 1 ≤ a := by omega
      have hle1 : (st.extC + st.extU * (B : ℤ) ^ (st.extK - 1)).natAbs ≤ stateM1 a B := by
        unfold stateM1
        have hring : (8 * a * B + 1 + (a - st.extK) * (a * B)) * B ^ a + (a * B) * B ^ a =
            (8 * a * B + 1 + ((a - st.extK) + 1) * (a * B)) * B ^ a := by ring
        have hmul := Nat.mul_le_mul_right (B ^ a)
          (Nat.add_le_add_left (Nat.mul_le_mul_right (a * B) hsub) (8 * a * B + 1))
        omega
      exact lt_of_le_of_lt (hle1.trans hM1_le_M2) hM2_lt
    · rw [if_neg hm1]
      by_cases hm2 : st.mode = 2
      · rw [if_pos hm2]
        refine ⟨hv.kScale_le, ?_, hv.HCur_nonneg, hv.HCur_le⟩
        have hA : st.ACur.natAbs ≤ stateM1 a B := by
          simpa [hB_toNat] using hv.ACur_p2 (Or.inl hm2)
        have h1 := hCmul st.ACur st.kScale (stateM1 a B) hA hv.kScale_le
        have h2 : stateM1 a B * B ^ a ≤ stateM2 a B := by
          unfold stateM2
          exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
        exact lt_of_le_of_lt (h1.trans h2) hM2_lt
      · rw [if_neg hm2]
        have hm3 : st.mode = 3 := by have := hv.mode_le; omega
        have hkpos : 1 ≤ st.extK := hv.extK_pos (Or.inr hm3)
        have hk' : st.extK - 1 ≤ a := by have := hv.extK_le; omega
        refine ⟨hk', ?_, by dsimp only; omega, by dsimp only; have := sq_nonneg st.extU; linarith [hv.extH_le]⟩
        have hprev : st.extC.natAbs ≤ (stateM1 a B + (a - st.extK) * (a * B)) * B ^ a := by
          simpa [hB_toNat] using hv.extC_p2 hm3
        have htri := Int.natAbs_add_le st.extC (st.extU * (B : ℤ) ^ (st.extK - 1))
        have hterm := hCmul st.extU (st.extK - 1) (a * B) hu_le hk'
        have hsub : (a - st.extK) + 1 ≤ a := by omega
        have hle2 : (st.extC + st.extU * (B : ℤ) ^ (st.extK - 1)).natAbs ≤ stateM2 a B := by
          unfold stateM2
          have hring : (stateM1 a B + (a - st.extK) * (a * B)) * B ^ a + (a * B) * B ^ a =
              (stateM1 a B + ((a - st.extK) + 1) * (a * B)) * B ^ a := by ring
          have hmul := Nat.mul_le_mul_right (B ^ a)
            (Nat.add_le_add_left (Nat.mul_le_mul_right (a * B) hsub) (stateM1 a B))
          have hmul2 : (stateM1 a B + a * (a * B)) * B ^ a ≤
              (stateM1 a B + 1 + a * (a * B)) * B ^ a :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact lt_of_le_of_lt hle2 hM2_lt

/-- Uniform `overhead 14 n` width bound on `X_loop p` for any `p : ValidLoopInput`. -/
private theorem X_loop_width_le_overhead (p : ValidLoopInput) :
    ((X_loop p).width : ℝ) ≤ overhead 14 (ECIdentity.Rate.bits p.val.1.val.val.q) := by
  set n := ECIdentity.Rate.bits p.val.1.val.val.q
  have hn900 : 900 ≤ n := (outerQ0_spec p.val.1.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  set a := aComp n
  set B := BComp n
  have ha_eq : a = SqrtTwelveRate.a n := aComp_eq n
  have hB_eq : B = SqrtTwelveRate.B n := BComp_eq hn1
  have ha1 : 1 ≤ a := by rw [ha_eq]; exact a_ge_one hn1
  have hB5 : 5 ≤ B := by rw [hB_eq]; exact B_ge_five hn1
  have hstw := validState_width_le ha1 (by omega : 2 ≤ (B : ℤ)) p.property
  rw [Int.toNat_natCast] at hstw
  have hBsz : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self
  have ha_ov : (a : ℝ) ≤ overhead 3 n := by
    rw [ha_eq]
    have h1 := a_le_two_sqrt hn1
    have h2 := sqrt_le_overhead_two hn4
    have h3 := two_le_overhead (n := n) le_rfl (by omega)
    calc (SqrtTwelveRate.a n : ℝ) ≤ 2 * √(n : ℝ) := h1
      _ ≤ overhead 1 n * overhead 2 n := mul_le_mul h3 h2 (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead 3 n := by rw [overhead_mul]; norm_num
  have hB_ov : (B : ℝ) ≤ overhead 3 n := by rw [hB_eq]; exact B_le_overhead_three hn4
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h512 : (512 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
  have ha2 : (a : ℝ) + 2 ≤ overhead 4 n := by
    have h23 : (2 : ℝ) ≤ overhead 3 n := h2_ov.trans (overhead_mono (by norm_num))
    calc (a : ℝ) + 2 ≤ 2 * overhead 3 n := by linarith
      _ ≤ overhead 1 n * overhead 3 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 4 n := by rw [overhead_mul]; norm_num
  have hB4 : (B.size : ℝ) + 4 ≤ overhead 5 n := by
    have h1 : (B.size : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBsz
    have h4 : (4 : ℝ) ≤ overhead 4 n := by
      have hsq2 := pow_le_pow_left₀ (by norm_num) h2_ov 2
      rw [overhead_pow] at hsq2; norm_num at hsq2; exact hsq2.trans (overhead_mono (by norm_num))
    have hB4' : (B : ℝ) ≤ overhead 4 n := hB_ov.trans (overhead_mono (by norm_num))
    calc (B.size : ℝ) + 4 ≤ 2 * overhead 4 n := by linarith
      _ ≤ overhead 1 n * overhead 4 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 5 n := by rw [overhead_mul]; norm_num
  have h128 : (128 : ℝ) ≤ overhead 3 n := by
    have hsq : (30 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    unfold overhead
    calc (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (3 * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hstw_r : ((encode p.val.2).width : ℝ) ≤ overhead 13 n := by
    have hcast : ((encode p.val.2).width : ℝ) ≤ 128 * ((a : ℝ) + 2) * ((B.size : ℝ) + 4) + 512 := by
      exact_mod_cast hstw
    have hprod : 128 * ((a : ℝ) + 2) * ((B.size : ℝ) + 4) ≤ overhead 12 n := by
      have hm1 := mul_le_mul h128 ha2 (by positivity) (overhead_pos _ _).le
      have hm2 := mul_le_mul hm1 hB4 (by positivity) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
      calc 128 * ((a : ℝ) + 2) * ((B.size : ℝ) + 4)
          ≤ overhead 3 n * overhead 4 n * overhead 5 n := hm2
        _ = overhead 12 n := by rw [overhead_mul, overhead_mul]; norm_num
    have h512_12 : (512 : ℝ) ≤ overhead 12 n := h512.trans (overhead_mono (by norm_num))
    calc ((encode p.val.2).width : ℝ)
        ≤ 2 * overhead 12 n := by linarith
      _ ≤ overhead 1 n * overhead 12 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 13 n := by rw [overhead_mul]; norm_num
  have hXbig : ((X_big p.val.1).width : ℝ) ≤ overhead 5 n := X_pad_width_le_overhead p.val.1.val
  have hw : (X_loop p).width = (encode p.val.2).width + (X_big p.val.1).width + 1 := rfl
  rw [hw]
  push_cast
  have h51 : overhead 5 n + 1 ≤ overhead 13 n := by
    have h1 : (1 : ℝ) ≤ overhead 5 n := one_le_overhead (by norm_num)
    calc overhead 5 n + 1 ≤ 2 * overhead 5 n := by linarith
      _ ≤ overhead 1 n * overhead 5 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 6 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 13 n := overhead_mono (by norm_num)
  calc ((encode p.val.2).width : ℝ) + ((X_big p.val.1).width : ℝ) + 1
      ≤ 2 * overhead 13 n := by linarith
    _ ≤ overhead 1 n * overhead 13 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
    _ = overhead 14 n := by rw [overhead_mul]; norm_num

private theorem ready_valid_recover {V : CurveInput} {M s : ℕ}
    (hproj : Primary.Ready V M)
    (hbey : Normalize.Beyond V.P s)
    (r : ℕ) (l : Option ℕ)
    (hord : r = addOrderOf V.P)
    (hvalid_C : ECIdentity.Search.Valid
      ((hbey.route M V.Q).ready.input.P)
      ((hbey.route M V.Q).ready.input.Q ((hbey.route M V.Q).ready.smooth V.smooth)) l) :
    Primary.Correct V.P V.Q (r, (Normalize.select M V.P V.Q).answer r l) := by
  have hroute := hbey.route M V.Q
  have hready := hroute.ready
  have hvalid_u : ECIdentity.Search.Valid V.P ((Normalize.select M V.P V.Q).point V.P V.Q) l :=
    (hready.valid V.smooth l).mp hvalid_C
  exact ⟨hord, hroute.recover hproj.odd.pos hproj.base r l hord hvalid_u⟩

private theorem finishBigSearch_eq_reference (D : BigInput)
    (r : ℕ) (l : Option ℕ)
    (hord : r = addOrderOf (Primary.projected D.val.val).1.P)
    (hvalid_C :
      let V := (Primary.projected D.val.val).1
      let M := (Primary.projected D.val.val).2
      let hnone := smallOrderAndLog_none D.val.property D.property
      let hready := (hnone.2.1.route M V.Q).ready
      ECIdentity.Search.Valid (bigChartInput D).P ((bigChartInput D).Q (hready.smooth V.smooth)) l)
    (p : ValidLoopInput) (hp1 : p.val.1 = D)
    (hext : SphereSearchPT.extractAnswer p.val.2 = (r, l)) :
    finishBigSearch p = Primary.reference D.val.val := by
  rcases p with ⟨⟨D', st⟩, hv⟩
  dsimp only at hp1 hext
  subst hp1
  have hcorr_V := ready_valid_recover
    (Primary.projected_ready D'.val.val)
    (smallOrderAndLog_none D'.val.property D'.property).2.1
    r l hord hvalid_C
  have h1 : (SphereSearchPT.extractAnswer st).1 = r := congrArg Prod.fst hext
  have h2 : (SphereSearchPT.extractAnswer st).2 = l := congrArg Prod.snd hext
  unfold finishBigSearch
  dsimp only
  rw [h1, h2]
  exact outerPost_correct hcorr_V

private theorem bigSearch_math_correct_aux (D : BigInput) (n a d B Y : ℕ)
    (hn_def : n = ECIdentity.Rate.bits D.val.val.q)
    (ha_def : a = aComp n) (hd_def : d = dComp n) (hB_def : B = BComp n) (hY_def : Y = YComp n) :
    let V := (Primary.projected D.val.val).1
    let M := (Primary.projected D.val.val).2
    let hcard : 9 ≤ Fintype.card V.K := (smallOrderAndLog_none D.val.property D.property).2.2.2.2
    let z₂ := Chart.Input.chosen hcard
    let hz₂ : Chart.Seeds z₂ 0 := Chart.Input.chosen_ok hcard
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k₀ center H_sh =>
      decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M 0)
        (B : ℤ) k₀ center H_sh ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k₀ center H_sh =>
      decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M Chart.Input.second)
        (B : ℤ) k₀ center H_sh ≠ 0)
    let stSeq : ℕ → SearchState := fun j => runSearch a (B : ℤ) hOrd hLog j (initLargeState a)
    ∃ N ≤ queryLimit a B,
      (∀ j < N, (stSeq j).mode ≠ 4) ∧
      (stSeq N).mode = 4 ∧
      (∀ j, ValidState a (B : ℤ) (stSeq j)) ∧
      ∀ hv : ValidState (aComp (ECIdentity.Rate.bits D.val.val.q))
        (BComp (ECIdentity.Rate.bits D.val.val.q) : ℤ) (stSeq N),
        finishBigSearch ⟨(D, stSeq N), hv⟩ = Primary.reference D.val.val := by
  intro V M hcard z₂ hz₂ hOrd hLog stSeq
  have hspec := outerQ0_spec D.val.property
  rw [← hn_def] at hspec
  have hnone := smallOrderAndLog_none D.val.property D.property
  rw [← hn_def] at hnone
  have hproj := Primary.projected_ready D.val.val
  have hn900 : 900 ≤ n := hspec.2.1
  have hn1 : 1 < n := by omega
  have ha_eq : a = SqrtTwelveRate.a n := ha_def.trans (aComp_eq n)
  have hd_eq : d = SqrtTwelveRate.d n := hd_def.trans (dComp_eq hn1)
  have hB_eq : B = SqrtTwelveRate.B n := hB_def.trans (BComp_eq hn1)
  have hY_eq : Y = SqrtTwelveRate.Y n := hY_def.trans (YComp_eq hn1)
  have ha1 : 1 ≤ a := by rw [ha_eq]; exact a_ge_one hn1
  have hB5 : 5 ≤ B := by rw [hB_eq]; exact B_ge_five hn1
  have hB2 : 2 ≤ (B : ℤ) := by omega
  have hB_odd_nat : Odd B := by rw [hB_eq]; exact B_odd hn1
  have hB_odd : Odd (B : ℤ) := by
    obtain ⟨t, ht⟩ := hB_odd_nat
    exact ⟨t, by omega⟩
  have hY_odd : Odd Y := by rw [hY_eq]; exact Y_odd hn1
  have hg1 : 1 ≤ SqrtTwelveRate.g n := by
    unfold SqrtTwelveRate.g
    have ha_pos := a_positive hn1
    have hd_pos := tuning.dim_pos hn1
    exact Nat.ceil_pos.mpr (by positivity)
  have hY_gt1 : 1 < Y := by
    rw [hY_eq]; unfold SqrtTwelveRate.Y
    exact one_lt_pow₀ (by rw [← hB_eq]; omega) (by omega)
  have hM_le : M ≤ 2 * (D.val.val.q + 1) := Primary.oddModulus_le D.val.val
  have hM_lt_Ba : M < B ^ a := by
    have h2 : 2 * (D.val.val.q + 1) < B ^ a := by rw [hB_eq, ha_eq]; exact hspec.2.2.2.2.2.1
    omega
  have hM_lt_Yd : M < Y ^ d := by
    have h2 : 2 * (D.val.val.q + 1) < Y ^ d := by rw [hY_eq, hd_eq]; exact hspec.2.2.2.2.2.2.1
    omega
  let u := Normalize.select M V.P V.Q
  have hroute : Normalize.Route V.P V.Q M u := hnone.2.1.route M V.Q
  have hready : Normalize.Ready V.P (u.point V.P V.Q) := hroute.ready
  let C := bigChartInput D
  let F := C.frame hz₂
  let hΔC : C.curve.Δ ≠ 0 := hready.smooth V.smooth
  let hlongC : Long C.P := hready.base_long
  let reg := C.regular hz₂ hΔC
  let sp := C.spans hz₂
  have hP_kill : M • F.base = 0 := (hready.base_kill M).mpr hproj.base
  have hQ_kill : M • F.hom reg sp hlongC Chart.Input.second = 0 := by
    change M • C.π hz₂ hΔC hlongC Chart.Input.second = 0
    rw [C.second_eq hz₂ hΔC hlongC]
    exact (hready.mark_kill V.smooth M).mpr (hroute.kill hproj.base)
  let w_ord := chainWeight F Y d M 0
  let w_log := chainWeight F Y d M Chart.Input.second
  let S_ord : ℕ → ℤ → ℤ → V.K := fun k₀ center H_sh => ECIdentity.Shell.sumAt w_ord (B : ℤ) k₀ center H_sh
  let S_log : ℕ → ℤ → ℤ → V.K := fun k₀ center H_sh => ECIdentity.Shell.sumAt w_log (B : ℤ) k₀ center H_sh
  have hw_ord : ∀ j : ℤ, w_ord j ≠ 0 ↔ j • C.P = 0 := fun j => by
    have h := chainWeight_ne_zero_iff F reg sp hlongC hY_gt1 hY_odd hM_lt_Yd
      hproj.odd hproj.cast hP_kill 0 (by simp) j
    simp only [map_zero] at h; exact h
  have hw_log : ∀ j : ℤ, w_log j ≠ 0 ↔ j • C.P = C.Q hΔC := fun j => by
    have h := chainWeight_ne_zero_iff F reg sp hlongC hY_gt1 hY_odd hM_lt_Yd
      hproj.odd hproj.cast hP_kill Chart.Input.second hQ_kill j
    have hsec : F.hom reg sp hlongC Chart.Input.second = C.Q hΔC := C.second_eq hz₂ hΔC hlongC
    rwa [hsec] at h
  have hord_eq : addOrderOf C.P = addOrderOf V.P := hready.order
  have hord_pos : 0 < addOrderOf C.P :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hproj.odd.pos, hP_kill⟩)
  have hord_le_M : addOrderOf C.P ≤ M := addOrderOf_le_of_nsmul_eq_zero hproj.odd.pos hP_kill
  have hgt_8aB : 8 * a * B < addOrderOf C.P := by
    rw [hord_eq, ha_eq, hB_eq]; exact hnone.1
  have hge : 8 * (a : ℤ) * (B : ℤ) ≤ (addOrderOf C.P : ℤ) := by
    have : ((8 * a * B : ℕ) : ℤ) < (addOrderOf C.P : ℤ) := by exact_mod_cast hgt_8aB
    push_cast at this; omega
  have htop : (addOrderOf C.P : ℤ) < 8 * (a : ℤ) * (B : ℤ) ^ a := by
    have h1 : (addOrderOf C.P : ℤ) < (B : ℤ) ^ a := by
      have : addOrderOf C.P < B ^ a := lt_of_le_of_lt hord_le_M hM_lt_Ba
      exact_mod_cast this
    have h2 : (1 : ℤ) ≤ 8 * (a : ℤ) := by omega
    have h3 : (0 : ℤ) < (B : ℤ) ^ a := pow_pos (by omega) a
    calc (addOrderOf C.P : ℤ)
        < 1 * (B : ℤ) ^ a := by simpa using h1
      _ ≤ (8 * (a : ℤ)) * (B : ℤ) ^ a := mul_le_mul_of_nonneg_right h2 h3.le
      _ = 8 * (a : ℤ) * (B : ℤ) ^ a := by ring
  have hr_eq : (largeOrder S_ord a (B : ℤ) : ℤ) = (addOrderOf C.P : ℤ) :=
    largeOrder_eq w_ord S_ord (fun _ _ _ => rfl) ha1 hB2 hB_odd hge htop
      (fun j => (hw_ord j).trans addOrderOf_dvd_iff_zsmul_eq_zero.symm)
  have hr_nat : largeOrder S_ord a (B : ℤ) = addOrderOf C.P := Int.ofNat.inj hr_eq
  have hord_bound : (largeOrder S_ord a (B : ℤ) : ℤ) < 8 * (a : ℤ) * (B : ℤ) ^ a :=
    hr_eq.symm ▸ htop
  have hrunEq := runSearch_eq_large a (B : ℤ) S_ord S_log ha1 hB2 hord_bound
  rw [Int.toNat_natCast] at hrunEq
  have hex : ∃ j, (stSeq j).mode = 4 := ⟨queryLimit a B, hrunEq.1⟩
  classical
  let N := Nat.find hex
  have hN_le : N ≤ queryLimit a B := Nat.find_min' hex hrunEq.1
  have hN_ne : ∀ j < N, (stSeq j).mode ≠ 4 := fun j hj => Nat.find_min hex hj
  have hN_eq4 : (stSeq N).mode = 4 := Nat.find_spec hex
  have hstN_eq : stSeq N = stSeq (queryLimit a B) := by
    have hsplit : queryLimit a B = N + (queryLimit a B - N) := by omega
    dsimp only [stSeq]
    conv_rhs => rw [hsplit, runSearch_add]
    exact (runSearch_of_mode4 a (B : ℤ) hOrd hLog hN_eq4 (queryLimit a B - N)).symm
  have hv_all : ∀ j, ValidState a (B : ℤ) (stSeq j) := fun j =>
    validState_runSearch a (B : ℤ) hOrd hLog ha1 hB2 j (initLargeState a)
      (validState_init a (B : ℤ) ha1 hB2)
  refine ⟨N, hN_le, hN_ne, hN_eq4, hv_all, fun hv => ?_⟩
  have hext_eq : SphereSearchPT.extractAnswer (stSeq N) =
      (largeOrder S_ord a (B : ℤ), largeLog S_log a (B : ℤ)
        (largeOrder S_ord a (B : ℤ)) (findScale a (B : ℤ) (largeOrder S_ord a (B : ℤ) : ℤ))) := by
    rw [hstN_eq]
    exact hrunEq.2
  have hscale : ECIdentity.Shell.Scale a (B : ℤ) (largeOrder S_ord a (B : ℤ) : ℤ)
      (findScale a (B : ℤ) (largeOrder S_ord a (B : ℤ) : ℤ)) := by
    rw [hr_eq]
    exact findScale_spec ha1 hge htop
  have hvalid_C : ECIdentity.Search.Valid C.P (C.Q hΔC)
      (largeLog S_log a (B : ℤ) (largeOrder S_ord a (B : ℤ))
        (findScale a (B : ℤ) (largeOrder S_ord a (B : ℤ) : ℤ))) :=
    largeLog_valid w_log S_log (fun _ _ _ => rfl) ha1 hB2 hB_odd hr_nat.symm (hr_nat ▸ hord_pos)
      hscale hw_log
  exact finishBigSearch_eq_reference D _ _ (hr_nat.trans hord_eq) hvalid_C ⟨(D, stSeq N), hv⟩ rfl hext_eq

/-- **Large-Order Sphere Search Correctness & Exactness:**
For any `D : BigInput`, running `runSearch` against the `chainWeight` shell-sum oracles
terminates in `N ≤ queryLimit (aComp n) (BComp n)` steps at a `ValidLoopInput` whose
`finishBigSearch` equals `Primary.reference D.val.val`! -/
private theorem bigSearch_math_correct (D : BigInput) :
    let V := (Primary.projected D.val.val).1
    let M := (Primary.projected D.val.val).2
    let n := ECIdentity.Rate.bits D.val.val.q
    let a := aComp n
    let d := dComp n
    let B := BComp n
    let Y := YComp n
    let hcard : 9 ≤ Fintype.card V.K := (smallOrderAndLog_none D.val.property D.property).2.2.2.2
    let z₂ := Chart.Input.chosen hcard
    let hz₂ : Chart.Seeds z₂ 0 := Chart.Input.chosen_ok hcard
    let hOrd : ℕ → ℤ → ℤ → Bool := fun k₀ center H_sh =>
      decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M 0)
        (B : ℤ) k₀ center H_sh ≠ 0)
    let hLog : ℕ → ℤ → ℤ → Bool := fun k₀ center H_sh =>
      decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M Chart.Input.second)
        (B : ℤ) k₀ center H_sh ≠ 0)
    let stSeq : ℕ → SearchState := fun j => runSearch a (B : ℤ) hOrd hLog j (initLargeState a)
    ∃ N ≤ queryLimit a B,
      (∀ j < N, (stSeq j).mode ≠ 4) ∧
      (stSeq N).mode = 4 ∧
      (∀ j, ValidState a (B : ℤ) (stSeq j)) ∧
      ∀ hv : ValidState a (B : ℤ) (stSeq N),
        finishBigSearch ⟨(D, stSeq N), hv⟩ = Primary.reference D.val.val :=
  bigSearch_math_correct_aux D (ECIdentity.Rate.bits D.val.val.q)
    (aComp (ECIdentity.Rate.bits D.val.val.q)) (dComp (ECIdentity.Rate.bits D.val.val.q))
    (BComp (ECIdentity.Rate.bits D.val.val.q)) (YComp (ECIdentity.Rate.bits D.val.val.q))
    rfl rfl rfl rfl rfl

/-- Asymptotic resource theorem for `bigSearchProg` on any `D : BigInput`. -/
private theorem bigSearchProg_runs :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ D : BigInput,
        let n := ECIdentity.Rate.bits D.val.val.q
        ∃ G S N₀ L₀ S₀ : ℕ,
          bigSearchProg.Runs S L₀ S₀
            (io (X_big D).bits []) (io [] [])
            (io (encode (Primary.reference D.val.val)).bits []) (io [] [])
            G N₀ ∧
          (G : ℝ) ≤ overhead C n * outerOps n ∧
          (S : ℝ) ≤ overhead C n * SqrtTwelveRate.scan n ∧
          (N₀ : ℝ) ≤ overhead C n * nodes n ∧
          (L₀ : ℝ) ≤ overhead C n * nodeTime n ∧
          (S₀ : ℝ) ≤ overhead C n := by
  obtain ⟨C_q, _, hqSpec⟩ := OuterQueryVM.queryProg_spec
  let kMax : ℕ := max searchInitK (max loopCondK (max buildQueryK (max searchStepK searchFinishK)))
  let C_poly : ℝ := 16 * (kMax : ℝ) + 20
  let C_step : ℝ := max C_q C_poly + 20
  have hCstep_nn : 0 ≤ C_step := by
    dsimp only [C_step, C_poly]
    linarith [le_max_right C_q (16 * (kMax : ℝ) + 20), Nat.cast_nonneg (α := ℝ) kMax]
  refine ⟨C_step + 40, by positivity, fun D => ?_⟩
  set V := (Primary.projected D.val.val).1
  set M := (Primary.projected D.val.val).2
  set n := ECIdentity.Rate.bits D.val.val.q
  set a := aComp n
  set d := dComp n
  set B := BComp n
  set Y := YComp n
  have hspec := outerQ0_spec D.val.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hOO1, hSc1, _, _⟩ := rate_scales_ge_one hn4
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl hn1
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have h32_4 : (32 : ℝ) ≤ overhead 4 n := by
    unfold overhead
    calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let hcard : 9 ≤ Fintype.card V.K := (smallOrderAndLog_none D.val.property D.property).2.2.2.2
  let z₂ := Chart.Input.chosen hcard
  let hz₂ : Chart.Seeds z₂ 0 := Chart.Input.chosen_ok hcard
  let hOrd : ℕ → ℤ → ℤ → Bool := fun k₀ center H_sh =>
    decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M 0)
      (B : ℤ) k₀ center H_sh ≠ 0)
  let hLog : ℕ → ℤ → ℤ → Bool := fun k₀ center H_sh =>
    decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M Chart.Input.second)
      (B : ℤ) k₀ center H_sh ≠ 0)
  let stSeq : ℕ → SearchState := fun j => runSearch a (B : ℤ) hOrd hLog j (initLargeState a)
  obtain ⟨N, hN_le, hN_ne, hN_eq4, hv_all, hfin_eq⟩ := bigSearch_math_correct D
  let pSeq : ℕ → ValidLoopInput := fun j => ⟨(D, stSeq j), hv_all j⟩
  -- Helper: any `(w + 2)^k` for `w ≤ overhead 15 n` and `k ≤ kMax` is `≤ overhead C_poly n`!
  have hpoly_bd : ∀ (w k : ℕ), (w : ℝ) ≤ overhead 15 n → k ≤ kMax →
      (((w + 2) ^ k : ℕ) : ℝ) ≤ overhead C_poly n := by
    intro w k hw hk
    have h1 : (((w + 2) ^ k : ℕ) : ℝ) ≤ (overhead 15 n + 2) ^ k := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have h2 := overhead_add_two_pow_le (C := 15) hn1 k
    have hmax15 : max (15 : ℝ) 1 + 1 = 16 := by norm_num
    rw [hmax15] at h2
    refine (h1.trans h2).trans (overhead_mono ?_)
    have hk_r : (k : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast hk
    dsimp only [C_poly]; linarith
  have h15_poly : overhead 15 n ≤ overhead C_poly n :=
    overhead_mono (by dsimp only [C_poly]; linarith [Nat.cast_nonneg (α := ℝ) kMax])
  have hpoly_step : overhead C_poly n ≤ overhead C_step n :=
    overhead_mono (by dsimp only [C_step]; linarith [le_max_right C_q C_poly])
  have hCq_step : overhead C_q n ≤ overhead C_step n :=
    overhead_mono (by dsimp only [C_step]; linarith [le_max_left C_q C_poly])
  have hXbig_w : ((X_big D).width : ℝ) ≤ overhead 15 n :=
    (X_pad_width_le_overhead D.val).trans (overhead_mono (by norm_num))
  have hXloop_w : ∀ j, ((X_loop (pSeq j)).width : ℝ) ≤ overhead 14 n := fun j =>
    X_loop_width_le_overhead (pSeq j)
  -- Uniform Nat ceilings/floors for loop budgets:
  let G_cond := Nat.floor (overhead C_poly n)
  let W_cond := Nat.floor (overhead (C_poly + 4) n)
  let G_body := Nat.floor (overhead (C_step + 4) n * outerOps n)
  let S_body := Nat.floor (overhead (C_step + 4) n * SqrtTwelveRate.scan n)
  let N_body := Nat.floor (overhead C_q n * nodes n)
  let L_body := Nat.floor (overhead C_q n * nodeTime n)
  let S₀_body := Nat.floor (overhead C_q n)
  -- Step 1: `searchInitM`
  have hInit_raw := searchInitM_space D [] []
  simp only [List.append_nil] at hInit_raw
  have hInit_T : ((((X_big D).width + 2) ^ searchInitK : ℕ) : ℝ) ≤ overhead C_poly n :=
    hpoly_bd (X_big D).width searchInitK hXbig_w (le_max_left _ _)
  have hInit_W : ((max (2 * (X_big D).width + ([] : Word).length) ([] : Word).length +
      2 * ((X_big D).width + 2) ^ searchInitK : ℕ) : ℝ) ≤ overhead (C_poly + 4) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    push_cast
    calc 2 * ((X_big D).width : ℝ) + 2 * (((X_big D).width : ℝ) + 2) ^ searchInitK
        ≤ 32 * overhead C_poly n := by
          have h1 : ((X_big D).width : ℝ) ≤ overhead C_poly n := hXbig_w.trans h15_poly
          have h2 : (((X_big D).width : ℝ) + 2) ^ searchInitK ≤ overhead C_poly n := by
            simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hInit_T
          linarith
      _ ≤ overhead 4 n * overhead C_poly n := mul_le_mul_of_nonneg_right h32_4 (overhead_pos _ _).le
      _ = overhead (C_poly + 4) n := by rw [overhead_mul]; congr 1; ring
  have hInit : (TwoZoneProg.liftR (inner := innerMachine) searchInitM).Runs
      W_cond L_body S₀_body
      (io (X_big D).bits []) (io [] [])
      (io (X_loop (pSeq 0)).bits []) (io [] []) G_cond 0 :=
    (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_body) hInit_raw).mono
      (Nat.le_floor hInit_W) le_rfl (by simp [width_io_two]) (Nat.le_floor hInit_T) le_rfl
  -- Step 2: `ctrlWhileTZ loopCondM searchBodyProg`
  have hCond_runs : ∀ j ≤ N,
      SpaceRuns loopCondM
        (io (X_loop (pSeq j)).bits [])
        (io (Tree.pair (encode (decide ((stSeq j).mode ≠ 4))) (X_loop (pSeq j))).bits [])
        G_cond W_cond := by
    intro j _
    have hraw := loopCondM_space (pSeq j) [] []
    simp only [List.append_nil] at hraw
    have hwj : ((X_loop (pSeq j)).width : ℝ) ≤ overhead 15 n :=
      (hXloop_w j).trans (overhead_mono (by norm_num))
    have hT : ((((X_loop (pSeq j)).width + 2) ^ loopCondK : ℕ) : ℝ) ≤ overhead C_poly n :=
      hpoly_bd (X_loop (pSeq j)).width loopCondK hwj ((le_max_left _ _).trans (le_max_right _ _))
    have hW : ((max (2 * (X_loop (pSeq j)).width + ([] : Word).length) ([] : Word).length +
        2 * ((X_loop (pSeq j)).width + 2) ^ loopCondK : ℕ) : ℝ) ≤ overhead (C_poly + 4) n := by
      simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
      push_cast
      have h2 : (((X_loop (pSeq j)).width : ℝ) + 2) ^ loopCondK ≤ overhead C_poly n := by
        simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hT
      have h1 : ((X_loop (pSeq j)).width : ℝ) ≤ overhead C_poly n := hwj.trans h15_poly
      calc 2 * ((X_loop (pSeq j)).width : ℝ) + 2 * (((X_loop (pSeq j)).width : ℝ) + 2) ^ loopCondK
          ≤ 32 * overhead C_poly n := by linarith
        _ ≤ overhead 4 n * overhead C_poly n := mul_le_mul_of_nonneg_right h32_4 (overhead_pos _ _).le
        _ = overhead (C_poly + 4) n := by rw [overhead_mul]; congr 1; ring
    exact hraw.mono (Nat.le_floor hT) (Nat.le_floor hW)
  have hBody_runs : ∀ j < N,
      searchBodyProg.Runs S_body L_body S₀_body
        (io (X_loop (pSeq j)).bits []) (io [] [])
        (io (X_loop (pSeq (j + 1))).bits []) (io [] [])
        G_body N_body := by
    intro j hj
    have hne4 : (stSeq j).mode ≠ 4 := hN_ne j hj
    have hpre := currentQuery_preconditions hn900 (hv_all j) hne4
    have hXloop_j : ((X_loop (pSeq j)).width : ℝ) ≤ overhead 14 n := hXloop_w j
    have hXloop_j15 : ((X_loop (pSeq j)).width : ℝ) ≤ overhead 15 n :=
      hXloop_j.trans (overhead_mono (by norm_num))
    -- B1: `duplicate`
    have hB1 := duplicate_space (X_loop (pSeq j)) [] []
    -- B2: `buildQueryM`
    have hB2 := buildQueryM_space (pSeq j) [] (X_loop (pSeq j)).bits
    -- Destructure `currentQuery (B : ℤ) (stSeq j)` into free variables so `encode` never unfolds `stSeq`:
    rcases hq_def : currentQuery (B : ℤ) (stSeq j) with ⟨isLog, k₀, center, H_sh⟩
    have hq_def' : currentQuery (BComp (ECIdentity.Rate.bits (pSeq j).val.1.val.val.q) : ℤ) (pSeq j).val.2 =
        (isLog, k₀, center, H_sh) := hq_def
    rw [hq_def'] at hB2
    dsimp only at hpre
    rw [hq_def] at hpre
    -- B3: `OuterQueryVM.queryProg`
    obtain ⟨G_q, S_q, N_q, L_q, S₀_q, hB3_raw, hGq, hSq, hNq, hLq, hS₀q⟩ :=
      hqSpec D hz₂ isLog k₀ center H_sh [] (X_loop (pSeq j)).bits hpre.1 hpre.2.2.1 hpre.2.2.2 hpre.2.1
    have hhit_eq :
        decide (ECIdentity.Shell.sumAt
          (chainWeight ((bigChartInput D).frame hz₂) Y d M (if isLog = true then Chart.Input.second else 0))
          (B : ℤ) k₀ center H_sh ≠ 0) =
        (if isLog then hLog k₀ center H_sh else hOrd k₀ center H_sh) := by
      dsimp only [hOrd, hLog]; cases isLog <;> rfl
    have hst_succ : stSeq (j + 1) =
        searchStep a (B : ℤ) (stSeq j)
          (decide (ECIdentity.Shell.sumAt
            (chainWeight ((bigChartInput D).frame hz₂) Y d M (if isLog = true then Chart.Input.second else 0))
            (B : ℤ) k₀ center H_sh ≠ 0)) := by
      dsimp only [stSeq]
      rw [runSearch_add, runSearch_one a (B : ℤ) hOrd hLog hne4, hq_def, ← hhit_eq]
    -- Generalize the Boolean query result to a free variable `hit` so `encode hit` never unfolds `sumAt`:
    generalize hhit_var :
      decide (ECIdentity.Shell.sumAt
        (chainWeight ((bigChartInput D).frame hz₂) Y d M (if isLog = true then Chart.Input.second else 0))
        (B : ℤ) k₀ center H_sh ≠ 0) = hit at hB3_raw hst_succ
    -- B4: `restore`, `pairTag`, `searchStepM`
    have hB4a := restore_space (X_loop (pSeq j)) (encode hit).bits []
    have hB4b := pairTag_space (X_loop (pSeq j)) (encode hit) [] []
    have hB4c := searchStepM_space (pSeq j, hit) [] []
    simp only [List.append_nil] at hB1 hB2 hB3_raw hB4a hB4b hB4c
    have hB12 := seq_space hB1 hB2
    have hB4 := seq_space hB4a (seq_space hB4b hB4c)
    have hstep_out : Tree.pair (encode (searchStep a (B : ℤ) (stSeq j) hit)) (X_big D) =
        X_loop (pSeq (j + 1)) := by
      unfold X_loop; dsimp only [pSeq]; rw [hst_succ]
    rw [hstep_out] at hB4
    have hAll := TwoZoneProg.seq_runs
      (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_q) hB12)
      (TwoZoneProg.seq_runs hB3_raw
        (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_q) hB4))
    -- Bound widths & steps of B12 and B4 by `overhead C_step n`:
    have hhit_w : (encode hit).width ≤ 2 := by cases hit <;> decide
    have hXstep_w : ((X_step (pSeq j, hit)).width : ℝ) ≤ overhead 15 n := by
      have hw : (X_step (pSeq j, hit)).width = (X_loop (pSeq j)).width + (encode hit).width + 1 := rfl
      rw [hw]; push_cast
      have h3 : (3 : ℝ) ≤ overhead 14 n :=
        (show (3 : ℝ) ≤ 32 by norm_num).trans (h32_4.trans (overhead_mono (by norm_num)))
      have hhit_r : ((encode hit).width : ℝ) ≤ 2 := by exact_mod_cast hhit_w
      calc ((X_loop (pSeq j)).width : ℝ) + ((encode hit).width : ℝ) + 1
          ≤ 2 * overhead 14 n := by linarith only [hXloop_j, hhit_r, h3]
        _ ≤ overhead 1 n * overhead 14 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
        _ = overhead 15 n := by rw [overhead_mul]; norm_num
    have hBQ_T : ((((X_loop (pSeq j)).width + 2) ^ buildQueryK : ℕ) : ℝ) ≤ overhead C_poly n :=
      hpoly_bd (X_loop (pSeq j)).width buildQueryK hXloop_j15
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hSS_T : ((((X_step (pSeq j, hit)).width + 2) ^ searchStepK : ℕ) : ℝ) ≤ overhead C_poly n :=
      hpoly_bd (X_step (pSeq j, hit)).width searchStepK hXstep_w
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hG_tot : ((6 * (X_loop (pSeq j)).width + 3 + ((X_loop (pSeq j)).width + 2) ^ buildQueryK +
        (G_q + (6 * (X_loop (pSeq j)).width + 3 + (1 + ((X_step (pSeq j, hit)).width + 2) ^ searchStepK))) : ℕ) : ℝ) ≤
        overhead (C_step + 4) n * outerOps n := by
      have h1_st : (1 : ℝ) ≤ overhead C_step n := one_le_overhead hCstep_nn
      have hXl_st : ((X_loop (pSeq j)).width : ℝ) ≤ overhead C_step n :=
        (hXloop_j15.trans h15_poly).trans hpoly_step
      have hBQ_st : (((X_loop (pSeq j)).width : ℝ) + 2) ^ buildQueryK ≤ overhead C_step n :=
        le_trans (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hBQ_T) hpoly_step
      have hSS_st : (((X_step (pSeq j, hit)).width : ℝ) + 2) ^ searchStepK ≤ overhead C_step n :=
        le_trans (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hSS_T) hpoly_step
      have hGq_st : (G_q : ℝ) ≤ overhead C_step n * outerOps n :=
        hGq.trans (mul_le_mul_of_nonneg_right hCq_step (outerOps_nonneg n))
      have hst_oo : overhead C_step n ≤ overhead C_step n * outerOps n :=
        le_mul_of_one_le_right (overhead_pos _ _).le hOO1
      push_cast
      have hsum : 6 * ((X_loop (pSeq j)).width : ℝ) + 3 + (((X_loop (pSeq j)).width : ℝ) + 2) ^ buildQueryK +
          ((G_q : ℝ) + (6 * ((X_loop (pSeq j)).width : ℝ) + 3 + (1 + (((X_step (pSeq j, hit)).width : ℝ) + 2) ^ searchStepK))) ≤
          32 * (overhead C_step n * outerOps n) := by
        linarith only [h1_st, hXl_st, hBQ_st, hSS_st, hGq_st, hst_oo]
      calc _ ≤ 32 * (overhead C_step n * outerOps n) := hsum
        _ ≤ overhead 4 n * (overhead C_step n * outerOps n) :=
            mul_le_mul_of_nonneg_right h32_4 (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
        _ = overhead (C_step + 4) n * outerOps n := by
            rw [← mul_assoc, overhead_mul]; ring_nf
    have hS_tot : ((max (max (max (2 * (X_loop (pSeq j)).width + ([] : Word).length) ([] : Word).length +
            12 * (X_loop (pSeq j)).width + 6)
            (max (2 * (X_loop (pSeq j)).width + ([] : Word).length) (X_loop (pSeq j)).bits.length +
              2 * ((X_loop (pSeq j)).width + 2) ^ buildQueryK))
          (max S_q (max (max (2 * (X_loop (pSeq j)).width + ([] : Word).length) (encode hit).bits.length +
              12 * (X_loop (pSeq j)).width + 6)
            (max (max (2 * (X_loop (pSeq j)).width + 2 * (encode hit).width + ([] : Word).length + 2) ([] : Word).length)
              (max (2 * (X_step (pSeq j, hit)).width + ([] : Word).length) ([] : Word).length +
                2 * ((X_step (pSeq j, hit)).width + 2) ^ searchStepK)))) : ℕ) : ℝ) ≤
        overhead (C_step + 4) n * SqrtTwelveRate.scan n := by
      have h1_st : (1 : ℝ) ≤ overhead C_step n := one_le_overhead hCstep_nn
      have hXl_st : ((X_loop (pSeq j)).width : ℝ) ≤ overhead C_step n :=
        (hXloop_j15.trans h15_poly).trans hpoly_step
      have hXs_st : ((X_step (pSeq j, hit)).width : ℝ) ≤ overhead C_step n :=
        (hXstep_w.trans h15_poly).trans hpoly_step
      have hBQ_st : (((X_loop (pSeq j)).width : ℝ) + 2) ^ buildQueryK ≤ overhead C_step n :=
        le_trans (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hBQ_T) hpoly_step
      have hSS_st : (((X_step (pSeq j, hit)).width : ℝ) + 2) ^ searchStepK ≤ overhead C_step n :=
        le_trans (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hSS_T) hpoly_step
      have hst_sc : overhead C_step n ≤ overhead C_step n * SqrtTwelveRate.scan n :=
        le_mul_of_one_le_right (overhead_pos _ _).le hSc1
      have h32_sc : 32 * overhead C_step n ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n := by
        calc 32 * overhead C_step n
            ≤ 32 * (overhead C_step n * SqrtTwelveRate.scan n) := by linarith only [hst_sc]
          _ ≤ overhead 4 n * (overhead C_step n * SqrtTwelveRate.scan n) :=
              mul_le_mul_of_nonneg_right h32_4 (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
          _ = overhead (C_step + 4) n * SqrtTwelveRate.scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
      have hSq_le : (S_q : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n := by
        simp only [List.length_nil, Tree.bits_length, Nat.zero_add] at hSq
        have hSq' : (S_q : ℝ) ≤ 2 * ((X_loop (pSeq j)).width : ℝ) + overhead C_q n * SqrtTwelveRate.scan n := by
          simpa [Nat.cast_mul, Nat.cast_ofNat] using hSq
        have h1 : overhead C_q n * SqrtTwelveRate.scan n ≤ overhead C_step n * SqrtTwelveRate.scan n :=
          mul_le_mul_of_nonneg_right hCq_step (scan_nonneg n)
        have h2 : (S_q : ℝ) ≤ 3 * (overhead C_step n * SqrtTwelveRate.scan n) := by
          linarith only [hSq', h1, hXl_st, hst_sc]
        have hnn : 0 ≤ overhead C_step n * SqrtTwelveRate.scan n :=
          mul_nonneg (overhead_pos C_step n).le (scan_nonneg n)
        calc (S_q : ℝ) ≤ 3 * (overhead C_step n * SqrtTwelveRate.scan n) := h2
          _ ≤ 32 * (overhead C_step n * SqrtTwelveRate.scan n) := by linarith only [hnn]
          _ ≤ overhead 4 n * (overhead C_step n * SqrtTwelveRate.scan n) :=
              mul_le_mul_of_nonneg_right h32_4 hnn
          _ = overhead (C_step + 4) n * SqrtTwelveRate.scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
      have hmax_le : ∀ x y : ℕ, (x : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n →
          (y : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n →
          ((max x y : ℕ) : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n := fun x y hx hy => by
        rw [Nat.cast_max]; exact max_le hx hy
      simp only [List.length_nil, Tree.bits_length, Nat.add_zero, Nat.max_zero]
      refine hmax_le _ _ (hmax_le _ _ ?_ ?_) (hmax_le _ _ hSq_le (hmax_le _ _ ?_ (hmax_le _ _ ?_ ?_)))
      · push_cast; linarith only [h1_st, hXl_st, h32_sc]
      · push_cast; rw [max_self]
        linarith only [hXl_st, hBQ_st, h32_sc]
      · push_cast
        have hh : ((encode hit).width : ℝ) ≤ 2 := by exact_mod_cast hhit_w
        have hm : max (2 * ((X_loop (pSeq j)).width : ℝ)) (2 * ((encode hit).width : ℝ)) ≤ 4 * overhead C_step n :=
          max_le (by linarith only [hXl_st, h1_st]) (by linarith only [hh, h1_st])
        linarith only [hm, hXl_st, h1_st, h32_sc]
      · push_cast
        have hh : ((encode hit).width : ℝ) ≤ 2 := by exact_mod_cast hhit_w
        linarith only [hXl_st, hh, h1_st, h32_sc]
      · push_cast; linarith only [hXs_st, hSS_st, h32_sc]
    refine hAll.mono (Nat.le_floor hS_tot) ?_ ?_ (Nat.le_floor hG_tot) ?_
    · simp only [max_self]; exact Nat.le_floor hLq
    · simp only [width_io_two, List.length_nil, max_self, Nat.zero_max, Nat.max_zero]
      exact Nat.le_floor hS₀q
    · simp only [Nat.zero_add, Nat.add_zero]; exact Nat.le_floor hNq
  have hWhile := ctrlWhileTZ_nil loopCondM searchBodyProg
    (fun j => X_loop (pSeq j)) (fun j => decide ((stSeq j).mode ≠ 4))
    N G_cond W_cond G_body N_body S_body L_body S₀_body
    (fun j hj => decide_eq_true (hN_ne j hj))
    (decide_eq_false (not_not.mpr hN_eq4))
    hCond_runs hBody_runs
  -- Step 3: `searchFinishM`
  have hfinN : finishBigSearch (pSeq N) = Primary.reference D.val.val := hfin_eq (hv_all N)
  have hFin_raw := searchFinishM_space (pSeq N) [] []
  simp only [List.append_nil] at hFin_raw
  rw [hfinN] at hFin_raw
  have hXloopN : ((X_loop (pSeq N)).width : ℝ) ≤ overhead 15 n :=
    (hXloop_w N).trans (overhead_mono (by norm_num))
  have hFin_T : ((((X_loop (pSeq N)).width + 2) ^ searchFinishK : ℕ) : ℝ) ≤ overhead C_poly n :=
    hpoly_bd (X_loop (pSeq N)).width searchFinishK hXloopN
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hFin_W : ((max (2 * (X_loop (pSeq N)).width + ([] : Word).length) ([] : Word).length +
      2 * ((X_loop (pSeq N)).width + 2) ^ searchFinishK : ℕ) : ℝ) ≤ overhead (C_poly + 4) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    have h4 : (4 : ℝ) ≤ overhead 4 n := by
      have h1 := pow_le_pow_left₀ (by norm_num) h2_ov 2
      rw [overhead_pow] at h1; norm_num at h1; exact h1.trans (overhead_mono (by norm_num))
    push_cast
    have h2 : (((X_loop (pSeq N)).width : ℝ) + 2) ^ searchFinishK ≤ overhead C_poly n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hFin_T
    have h1 : ((X_loop (pSeq N)).width : ℝ) ≤ overhead C_poly n := hXloopN.trans h15_poly
    calc 2 * ((X_loop (pSeq N)).width : ℝ) + 2 * (((X_loop (pSeq N)).width : ℝ) + 2) ^ searchFinishK
        ≤ 4 * overhead C_poly n := by linarith only [h1, h2]
      _ ≤ overhead 4 n * overhead C_poly n := mul_le_mul_of_nonneg_right h4 (overhead_pos _ _).le
      _ = overhead (C_poly + 4) n := by rw [overhead_mul]; congr 1; ring
  have hFin : (TwoZoneProg.liftR (inner := innerMachine) searchFinishM).Runs
      W_cond L_body S₀_body
      (io (X_loop (pSeq N)).bits []) (io [] [])
      (io (encode (Primary.reference D.val.val)).bits []) (io [] []) G_cond 0 :=
    (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_body) hFin_raw).mono
      (Nat.le_floor hFin_W) le_rfl (by simp [width_io_two]) (Nat.le_floor hFin_T) le_rfl
  -- Combine all 3 phases!
  have hAll := TwoZoneProg.seq_runs hInit (TwoZoneProg.seq_runs hWhile hFin)
  have hCq_le_step40 : C_q + 24 ≤ C_step + 40 := by
    dsimp only [C_step]; linarith only [le_max_left C_q C_poly]
  have hCq_le_step : C_q ≤ C_step + 40 := by linarith only [hCq_le_step40]
  have hCpoly_le_step : C_poly + 4 ≤ C_step + 4 := by
    dsimp only [C_step]; linarith only [le_max_right C_q C_poly]
  refine ⟨_, _, _, _, _, hAll, ?_, ?_, ?_, ?_, ?_⟩
  · -- Total outer steps `G`
    have hN_ov : (N : ℝ) ≤ overhead 24 n := by
      have h1 : (N : ℝ) ≤ (queryLimit a B : ℝ) := by exact_mod_cast hN_le
      have h2 : queryLimit a B = queryLimit (SqrtTwelveRate.a n) (SqrtTwelveRate.B n) := by
        dsimp only [a, B]; rw [aComp_eq, BComp_eq (by omega)]
      rw [h2] at h1
      exact h1.trans (queryLimit_le_overhead hn4)
    have hGc : (G_cond : ℝ) ≤ overhead C_poly n := Nat.floor_le (overhead_pos _ _).le
    have hGb : (G_body : ℝ) ≤ overhead (C_step + 4) n * outerOps n :=
      Nat.floor_le (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
    have h1_st4 : (1 : ℝ) ≤ overhead (C_step + 4) n * outerOps n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead (by linarith only [hCstep_nn])) hOO1
    have hpoly_st4 : overhead C_poly n ≤ overhead (C_step + 4) n * outerOps n :=
      (hpoly_step.trans (overhead_mono (by linarith only))).trans
        (le_mul_of_one_le_right (overhead_pos _ _).le hOO1)
    have h1_24 : (1 : ℝ) ≤ overhead 24 n := one_le_overhead (by norm_num)
    push_cast
    have hlin : (G_cond : ℝ) + ((N : ℝ) * ((G_body : ℝ) + (G_cond : ℝ) + 6) + (G_cond : ℝ) + 4 + (G_cond : ℝ)) ≤
        32 * (overhead 24 n * (overhead (C_step + 4) n * outerOps n)) := by
      have hprod : (N : ℝ) * ((G_body : ℝ) + (G_cond : ℝ) + 6) ≤
          overhead 24 n * (8 * (overhead (C_step + 4) n * outerOps n)) :=
        mul_le_mul hN_ov (by linarith only [hGb, hGc, hpoly_st4, h1_st4])
          (by positivity) (overhead_pos _ _).le
      have hrest : 3 * (G_cond : ℝ) + 4 ≤ 8 * (overhead 24 n * (overhead (C_step + 4) n * outerOps n)) := by
        have hle : overhead (C_step + 4) n * outerOps n ≤
            overhead 24 n * (overhead (C_step + 4) n * outerOps n) :=
          le_mul_of_one_le_left (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n)) h1_24
        linarith only [hGc, hpoly_st4, h1_st4, hle]
      linarith only [hprod, hrest]
    calc _ ≤ 32 * (overhead 24 n * (overhead (C_step + 4) n * outerOps n)) := hlin
      _ ≤ overhead 4 n * (overhead 24 n * (overhead (C_step + 4) n * outerOps n)) :=
          mul_le_mul_of_nonneg_right h32_4
            (mul_nonneg (overhead_pos _ _).le (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n)))
      _ = overhead (C_step + 32) n * outerOps n := by
          rw [← mul_assoc, ← mul_assoc, overhead_mul, overhead_mul]; ring_nf
      _ ≤ overhead (C_step + 40) n * outerOps n :=
          mul_le_mul_of_nonneg_right (overhead_mono (by linarith only)) (outerOps_nonneg n)
  · -- Peak outer space `S`
    have hWc : (W_cond : ℝ) ≤ overhead (C_poly + 4) n := Nat.floor_le (overhead_pos _ _).le
    have hSb : (S_body : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n :=
      Nat.floor_le (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
    have hWc_le : (W_cond : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n :=
      hWc.trans ((overhead_mono hCpoly_le_step).trans
        (le_mul_of_one_le_right (overhead_pos _ _).le hSc1))
    have h4_le : (4 : ℝ) ≤ overhead (C_step + 4) n * SqrtTwelveRate.scan n :=
      (((show (4 : ℝ) ≤ 32 by norm_num).trans h32_4).trans (overhead_mono (by linarith only [hCstep_nn]))).trans
        (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
    have h2_mul : 2 * (overhead (C_step + 4) n * SqrtTwelveRate.scan n) ≤ overhead (C_step + 40) n * SqrtTwelveRate.scan n := by
      calc 2 * (overhead (C_step + 4) n * SqrtTwelveRate.scan n)
          ≤ overhead 1 n * (overhead (C_step + 4) n * SqrtTwelveRate.scan n) :=
            mul_le_mul_of_nonneg_right h2_ov (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
        _ = overhead (C_step + 5) n * SqrtTwelveRate.scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
        _ ≤ overhead (C_step + 40) n * SqrtTwelveRate.scan n :=
            mul_le_mul_of_nonneg_right (overhead_mono (by linarith only)) (scan_nonneg n)
    have hmax1 : ((max W_cond S_body + 4 : ℕ) : ℝ) ≤ overhead (C_step + 40) n * SqrtTwelveRate.scan n := by
      rw [Nat.cast_add, Nat.cast_max, Nat.cast_ofNat]
      have hm := max_le hWc_le hSb
      linarith only [hm, h4_le, h2_mul]
    have hWc_fin : (W_cond : ℝ) ≤ overhead (C_step + 40) n * SqrtTwelveRate.scan n :=
      hWc_le.trans (mul_le_mul_of_nonneg_right (overhead_mono (by linarith only)) (scan_nonneg n))
    rw [Nat.cast_max, Nat.cast_max]
    exact max_le hWc_fin (max_le hmax1 hWc_fin)
  · -- Total inner calls `N₀`
    have hN_ov : (N : ℝ) ≤ overhead 24 n := by
      have h1 : (N : ℝ) ≤ (queryLimit a B : ℝ) := by exact_mod_cast hN_le
      have h2 : queryLimit a B = queryLimit (SqrtTwelveRate.a n) (SqrtTwelveRate.B n) := by
        dsimp only [a, B]; rw [aComp_eq, BComp_eq (by omega)]
      rw [h2] at h1
      exact h1.trans (queryLimit_le_overhead hn4)
    have hNb : (N_body : ℝ) ≤ overhead C_q n * nodes n :=
      Nat.floor_le (mul_nonneg (overhead_pos _ _).le (nodes_nonneg n))
    simp only [Nat.zero_add, Nat.add_zero, Nat.cast_mul]
    calc (N : ℝ) * (N_body : ℝ)
        ≤ overhead 24 n * (overhead C_q n * nodes n) :=
          mul_le_mul hN_ov hNb (Nat.cast_nonneg _) (overhead_pos _ _).le
      _ = overhead (C_q + 24) n * nodes n := by rw [← mul_assoc, overhead_mul]; ring_nf
      _ ≤ overhead (C_step + 40) n * nodes n :=
          mul_le_mul_of_nonneg_right (overhead_mono hCq_le_step40) (nodes_nonneg n)
  · -- Per-call inner time `L₀`
    simp only [max_self]
    exact (Nat.floor_le (mul_nonneg (overhead_pos _ _).le (nodeTime_nonneg n))).trans
      (mul_le_mul_of_nonneg_right (overhead_mono hCq_le_step) (nodeTime_nonneg n))
  · -- Inner space `S₀`
    simp only [max_self]
    exact (Nat.floor_le (overhead_pos _ _).le).trans (overhead_mono hCq_le_step)

/-- Large-field small-order fast path (`smallOrderAndLog D.val = some ans`). -/
private theorem outerProgPair_large_some_runs :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : LargeInput) (ans : Answer),
        smallOrderAndLog D.val = some ans →
        let n := ECIdentity.Rate.bits D.val.q
        ∃ G S N₀ L₀ S₀ : ℕ,
          outerProgPair.Runs S L₀ S₀
            (io D.val.word.bits []) (io [] [])
            (io (encode (Primary.reference D.val)).bits []) (io [] [])
            G N₀ ∧
          (G : ℝ) ≤ overhead C n * outerOps n ∧
          (S : ℝ) ≤ overhead C n * SqrtTwelveRate.scan n ∧
          (N₀ : ℝ) ≤ overhead C n * nodes n ∧
          (L₀ : ℝ) ≤ overhead C n * nodeTime n ∧
          (S₀ : ℝ) ≤ overhead C n := by
  obtain ⟨C_pad, _, hPad⟩ := buildXPad_space
  let kMax := max smallFieldCondK (max smallOrderPrepK smallOrderFinishK)
  let C_prep : ℝ := 6 * (kMax : ℝ) + 10
  let C_fin : ℝ := (C_prep + 6) * (kMax : ℝ) + 10
  let C_base : ℝ := max C_pad (max C_prep C_fin)
  have hCpad_base : C_pad ≤ C_base := le_max_left _ _
  have hCprep_base : C_prep ≤ C_base := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCfin_base : C_fin ≤ C_base := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCbase_nn : 0 ≤ C_base := by
    have h1 : 0 ≤ C_prep := by dsimp only [C_prep]; positivity
    exact h1.trans hCprep_base
  refine ⟨C_base + 20, by positivity, fun D ans hso => ?_⟩
  set n := ECIdentity.Rate.bits D.val.q
  have hspec := outerQ0_spec D.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hOO1, hSc1, _, _⟩ := rate_scales_ge_one hn4
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have h32_ov : (32 : ℝ) ≤ overhead 4 n := by
    unfold overhead
    calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq30])
  have hXpad_w : ((X_pad D).width : ℝ) ≤ overhead 5 n := X_pad_width_le_overhead D
  have hDw_w : (D.val.word.width : ℝ) ≤ overhead 5 n := by
    have h1 : D.val.word.width ≤ (X_pad D).width := by
      have : (X_pad D).width = D.val.word.width + (encode (padTreeOv n)).width + 1 := rfl
      omega
    exact (by exact_mod_cast h1 : (D.val.word.width : ℝ) ≤ ((X_pad D).width : ℝ)).trans hXpad_w
  have hnotSmall : decide (D.val.q < outerQ0) = false := decide_eq_false (not_lt.mpr D.property)
  have hCond := smallFieldCondM_space D.val [] []
  rw [hnotSmall] at hCond
  simp only [List.append_nil] at hCond
  have hCond_T : (((D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead C_prep n := by
    have h1 : (((D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ (overhead 5 n + 2) ^ smallFieldCondK := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith only [hDw_w]) _
    have h2 := overhead_add_two_pow_le (C := 5) hn1 smallFieldCondK
    have hmax5 : max (5 : ℝ) 1 + 1 = 6 := by norm_num
    rw [hmax5] at h2
    refine (h1.trans h2).trans (overhead_mono ?_)
    have hk : (smallFieldCondK : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast le_max_left _ _
    dsimp only [C_prep]; linarith only [hk]
  have hCond_W : ((max (2 * D.val.word.width + ([] : Word).length) ([] : Word).length +
      2 * (D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead (C_prep + 4) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    have h1 : (D.val.word.width : ℝ) ≤ overhead C_prep n :=
      hDw_w.trans (overhead_mono (by dsimp only [C_prep]; linarith only [Nat.cast_nonneg (α := ℝ) kMax]))
    have h2 : ((D.val.word.width : ℝ) + 2) ^ smallFieldCondK ≤ overhead C_prep n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hCond_T
    push_cast
    calc 2 * (D.val.word.width : ℝ) + 2 * ((D.val.word.width : ℝ) + 2) ^ smallFieldCondK
        ≤ 32 * overhead C_prep n := by linarith only [h1, h2, overhead_pos C_prep n]
      _ ≤ overhead 4 n * overhead C_prep n := mul_le_mul_of_nonneg_right h32_ov (overhead_pos _ _).le
      _ = overhead (C_prep + 4) n := by rw [overhead_mul]; ring_nf
  obtain ⟨T_pad, W_pad, hPadRun, hTpad, hWpad⟩ := hPad D
  have hSO := smallOrderPrepM_space D [] []
  simp only [List.append_nil] at hSO
  have hSO_T : ((((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead C_prep n := by
    have h1 : ((((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ (overhead 5 n + 2) ^ smallOrderPrepK := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith only [hXpad_w]) _
    have h2 := overhead_add_two_pow_le (C := 5) hn1 smallOrderPrepK
    have hmax5 : max (5 : ℝ) 1 + 1 = 6 := by norm_num
    rw [hmax5] at h2
    refine (h1.trans h2).trans (overhead_mono ?_)
    have hk : (smallOrderPrepK : ℝ) ≤ (kMax : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    dsimp only [C_prep]; linarith only [hk]
  have hSO_W : ((max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
      2 * ((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead (C_prep + 4) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    have h1 : ((X_pad D).width : ℝ) ≤ overhead C_prep n :=
      hXpad_w.trans (overhead_mono (by dsimp only [C_prep]; linarith only [Nat.cast_nonneg (α := ℝ) kMax]))
    have h2 : (((X_pad D).width : ℝ) + 2) ^ smallOrderPrepK ≤ overhead C_prep n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hSO_T
    push_cast
    calc 2 * ((X_pad D).width : ℝ) + 2 * (((X_pad D).width : ℝ) + 2) ^ smallOrderPrepK
        ≤ 32 * overhead C_prep n := by linarith only [h1, h2, overhead_pos C_prep n]
      _ ≤ overhead 4 n * overhead C_prep n := mul_le_mul_of_nonneg_right h32_ov (overhead_pos _ _).le
      _ = overhead (C_prep + 4) n := by rw [overhead_mul]; ring_nf
  have hisSome : (smallOrderAndLog D.val).isSome = true := by rw [hso]; rfl
  rw [hisSome, hso] at hSO
  let payload : Option Answer × (CurveInput × List Bool) := (some ans, (D.val, padTreeOv n))
  have hpay_enc : encode payload = Tree.pair (encode (some ans)) (X_pad D) := rfl
  have hpay_w : ((encode payload).width : ℝ) ≤ overhead (C_prep + 4) n := by
    have hwend := spaceRuns_width_end hSO
    simp only [width_io_two, List.length_nil, Nat.max_zero, Tree.bits_length, Tree.width] at hwend
    rw [hpay_enc]
    have hnat : (Tree.pair (encode (some ans)) (X_pad D)).width ≤
        max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
          2 * ((X_pad D).width + 2) ^ smallOrderPrepK := by
      simp only [Tree.width]; omega
    exact le_trans (by exact_mod_cast hnat) hSO_W
  have hFinM_raw := smallOrderFinishM_space payload [] []
  simp only [List.append_nil] at hFinM_raw
  have hfin_val : finishSmallOrder payload = Primary.reference D.val := by
    unfold finishSmallOrder; dsimp only [payload]
    exact outerPost_correct (smallOrderAndLog_some hso)
  have hFinM : SpaceRuns smallOrderFinishM
      (io (Tree.pair (encode (some ans)) (X_pad D)).bits [])
      (io (encode (Primary.reference D.val)).bits [])
      (((encode payload).width + 2) ^ smallOrderFinishK)
      (max (2 * (encode payload).width + ([] : Word).length) ([] : Word).length +
        2 * ((encode payload).width + 2) ^ smallOrderFinishK) := by
    rwa [← hpay_enc, ← hfin_val]
  have hFin_T : ((((encode payload).width + 2) ^ smallOrderFinishK : ℕ) : ℝ) ≤ overhead C_fin n := by
    have h1 : ((((encode payload).width + 2) ^ smallOrderFinishK : ℕ) : ℝ) ≤
        (overhead (C_prep + 4) n + 2) ^ smallOrderFinishK := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith only [hpay_w]) _
    have h2 := overhead_add_two_pow_le (C := C_prep + 4) hn1 smallOrderFinishK
    have hmax : max (C_prep + 4) 1 + 1 = C_prep + 5 := by
      rw [max_eq_left (by dsimp only [C_prep]; linarith only [Nat.cast_nonneg (α := ℝ) kMax])]; ring
    rw [hmax] at h2
    refine (h1.trans h2).trans (overhead_mono ?_)
    have hk : (smallOrderFinishK : ℝ) ≤ (kMax : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    have hCp5 : 0 ≤ C_prep + 5 := by dsimp only [C_prep]; linarith only [Nat.cast_nonneg (α := ℝ) kMax]
    have hmul : (C_prep + 5) * (smallOrderFinishK : ℝ) ≤ (C_prep + 5) * (kMax : ℝ) :=
      mul_le_mul_of_nonneg_left hk hCp5
    dsimp only [C_fin]; linarith only [hmul, Nat.cast_nonneg (α := ℝ) kMax]
  have hFin_W' : ((max (2 * (encode payload).width + ([] : Word).length) ([] : Word).length +
      2 * ((encode payload).width + 2) ^ smallOrderFinishK : ℕ) : ℝ) ≤ overhead (C_base + 8) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    have h1 : ((encode payload).width : ℝ) ≤ overhead (C_base + 4) n :=
      hpay_w.trans (overhead_mono (by linarith only [hCprep_base]))
    have h2 : (((encode payload).width : ℝ) + 2) ^ smallOrderFinishK ≤ overhead (C_base + 4) n :=
      le_trans (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hFin_T)
        (overhead_mono (by linarith only [hCfin_base]))
    push_cast
    calc 2 * ((encode payload).width : ℝ) + 2 * (((encode payload).width : ℝ) + 2) ^ smallOrderFinishK
        ≤ 32 * overhead (C_base + 4) n := by linarith only [h1, h2, overhead_pos (C_base + 4) n]
      _ ≤ overhead 4 n * overhead (C_base + 4) n := mul_le_mul_of_nonneg_right h32_ov (overhead_pos _ _).le
      _ = overhead (C_base + 8) n := by rw [overhead_mul]; ring_nf
  have hLargeRun := TwoZoneProg.seq_runs
    (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := 0) hPadRun)
    (branchPairTZ_true_nil (pF := (TwoZoneProg.liftR (unpairTag.seq discard)).seq bigSearchProg) hSO
      (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := 0) hFinM))
  have hOuterRun := branchPairTZ_false_nil (pT := TwoZoneProg.liftR smallFieldSolveM) hCond hLargeRun
  refine ⟨_, _, _, _, _, hOuterRun, ?_, ?_, ?_, ?_, ?_⟩
  · have h1_b : (1 : ℝ) ≤ overhead C_base n := one_le_overhead hCbase_nn
    have hCb_oo : overhead C_base n ≤ overhead C_base n * outerOps n :=
      le_mul_of_one_le_right (overhead_pos _ _).le hOO1
    have hT1 : (((D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead C_base n :=
      hCond_T.trans (overhead_mono hCprep_base)
    have hT2 : (T_pad : ℝ) ≤ overhead C_base n := hTpad.trans (overhead_mono hCpad_base)
    have hT3 : ((((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead C_base n :=
      hSO_T.trans (overhead_mono hCprep_base)
    have hT4 : ((((encode payload).width + 2) ^ smallOrderFinishK : ℕ) : ℝ) ≤ overhead C_base n :=
      hFin_T.trans (overhead_mono hCfin_base)
    push_cast at hT1 hT3 hT4 ⊢
    calc _ ≤ 32 * (overhead C_base n * outerOps n) := by linarith only [h1_b, hCb_oo, hT1, hT2, hT3, hT4]
      _ ≤ overhead 4 n * (overhead C_base n * outerOps n) :=
          mul_le_mul_of_nonneg_right h32_ov (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
      _ = overhead (C_base + 4) n * outerOps n := by rw [← mul_assoc, overhead_mul]; ring_nf
      _ ≤ overhead (C_base + 20) n * outerOps n :=
          mul_le_mul_of_nonneg_right (overhead_mono (by linarith only)) (outerOps_nonneg n)
  · have h1_b : (1 : ℝ) ≤ overhead (C_base + 8) n := one_le_overhead (by linarith only [hCbase_nn])
    have hCW : ((max (2 * D.val.word.width + ([] : Word).length) ([] : Word).length +
        2 * (D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead (C_base + 8) n :=
      hCond_W.trans (overhead_mono (by linarith only [hCprep_base]))
    have hPW : (W_pad : ℝ) ≤ overhead (C_base + 8) n :=
      hWpad.trans (overhead_mono (by linarith only [hCpad_base]))
    have hSW : ((max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
        2 * ((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead (C_base + 8) n :=
      hSO_W.trans (overhead_mono (by linarith only [hCprep_base]))
    have hinner : ((max (max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
          2 * ((X_pad D).width + 2) ^ smallOrderPrepK)
        (max (2 * (encode payload).width + ([] : Word).length) ([] : Word).length +
          2 * ((encode payload).width + 2) ^ smallOrderFinishK) : ℕ) : ℝ) ≤ overhead (C_base + 8) n := by
      rw [Nat.cast_max]; exact max_le hSW hFin_W'
    have hinner4 : ((max (max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
          2 * ((X_pad D).width + 2) ^ smallOrderPrepK)
        (max (2 * (encode payload).width + ([] : Word).length) ([] : Word).length +
          2 * ((encode payload).width + 2) ^ smallOrderFinishK) + 4 : ℕ) : ℝ) ≤ overhead (C_base + 8) n + 4 := by
      rw [Nat.cast_add, Nat.cast_ofNat]; exact add_le_add hinner le_rfl
    have hmid : ((max W_pad (max (max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
          2 * ((X_pad D).width + 2) ^ smallOrderPrepK)
        (max (2 * (encode payload).width + ([] : Word).length) ([] : Word).length +
          2 * ((encode payload).width + 2) ^ smallOrderFinishK) + 4) : ℕ) : ℝ) ≤ overhead (C_base + 8) n + 4 := by
      rw [Nat.cast_max]; exact max_le (hPW.trans (le_add_of_nonneg_right (by norm_num))) hinner4
    have htop : ((max (max (2 * D.val.word.width + ([] : Word).length) ([] : Word).length +
          2 * (D.val.word.width + 2) ^ smallFieldCondK)
        (max W_pad (max (max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
          2 * ((X_pad D).width + 2) ^ smallOrderPrepK)
        (max (2 * (encode payload).width + ([] : Word).length) ([] : Word).length +
          2 * ((encode payload).width + 2) ^ smallOrderFinishK) + 4)) : ℕ) : ℝ) ≤ overhead (C_base + 8) n + 4 := by
      rw [Nat.cast_max]; exact max_le (hCW.trans (le_add_of_nonneg_right (by norm_num))) hmid
    have hfin : overhead (C_base + 8) n + 4 + 4 ≤ overhead (C_base + 20) n * SqrtTwelveRate.scan n := by
      have h1 : overhead (C_base + 8) n + 4 + 4 ≤ 32 * overhead (C_base + 8) n := by linarith only [h1_b]
      have h2 : 32 * overhead (C_base + 8) n ≤ overhead (C_base + 12) n := by
        calc 32 * overhead (C_base + 8) n
            ≤ overhead 4 n * overhead (C_base + 8) n := mul_le_mul_of_nonneg_right h32_ov (overhead_pos _ _).le
          _ = overhead (C_base + 12) n := by rw [overhead_mul]; ring_nf
      exact (h1.trans h2).trans
        ((overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1))
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact (add_le_add htop le_rfl).trans hfin
  · simp; exact mul_nonneg (overhead_pos _ _).le (nodes_nonneg n)
  · simp; exact mul_nonneg (overhead_pos _ _).le (nodeTime_nonneg n)
  · simp [width_io_two]; exact (overhead_pos _ _).le

/-- Large-field large-order sphere-search path (`smallOrderAndLog D.val = none`). -/
private theorem outerProgPair_large_none_runs :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ D : BigInput,
        let n := ECIdentity.Rate.bits D.val.val.q
        ∃ G S N₀ L₀ S₀ : ℕ,
          outerProgPair.Runs S L₀ S₀
            (io D.val.val.word.bits []) (io [] [])
            (io (encode (Primary.reference D.val.val)).bits []) (io [] [])
            G N₀ ∧
          (G : ℝ) ≤ overhead C n * outerOps n ∧
          (S : ℝ) ≤ overhead C n * SqrtTwelveRate.scan n ∧
          (N₀ : ℝ) ≤ overhead C n * nodes n ∧
          (L₀ : ℝ) ≤ overhead C n * nodeTime n ∧
          (S₀ : ℝ) ≤ overhead C n := by
  obtain ⟨C_pad, _, hPad⟩ := buildXPad_space
  obtain ⟨C_big, _, hBig⟩ := bigSearchProg_runs
  let kMax := max smallFieldCondK smallOrderPrepK
  let C_prep : ℝ := 6 * (kMax : ℝ) + 10
  let C_base : ℝ := max (max C_pad C_big) C_prep
  have hCpad_base : C_pad ≤ C_base := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCbig_base : C_big ≤ C_base := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCprep_base : C_prep ≤ C_base := le_max_right _ _
  have hCbase_nn : 0 ≤ C_base := by
    have h1 : 0 ≤ C_prep := by dsimp only [C_prep]; positivity
    exact h1.trans hCprep_base
  refine ⟨C_base + 20, by positivity, fun D_big => ?_⟩
  let D := D_big.val
  have hso : smallOrderAndLog D.val = none := D_big.property
  set n := ECIdentity.Rate.bits D.val.q
  have hspec := outerQ0_spec D.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hOO1, hSc1, _, _⟩ := rate_scales_ge_one hn4
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl hn1
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have h32_ov : (32 : ℝ) ≤ overhead 4 n := by
    unfold overhead
    calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq30])
  have hXpad_w : ((X_pad D).width : ℝ) ≤ overhead 5 n := X_pad_width_le_overhead D
  have hDw_w : (D.val.word.width : ℝ) ≤ overhead 5 n := by
    have h1 : D.val.word.width ≤ (X_pad D).width := by
      have : (X_pad D).width = D.val.word.width + (encode (padTreeOv n)).width + 1 := rfl
      omega
    exact (by exact_mod_cast h1 : (D.val.word.width : ℝ) ≤ ((X_pad D).width : ℝ)).trans hXpad_w
  have hnotSmall : decide (D.val.q < outerQ0) = false := decide_eq_false (not_lt.mpr D.property)
  have hCond := smallFieldCondM_space D.val [] []
  rw [hnotSmall] at hCond
  simp only [List.append_nil] at hCond
  have hCond_T : (((D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead C_prep n := by
    have h1 : (((D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ (overhead 5 n + 2) ^ smallFieldCondK := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith only [hDw_w]) _
    have h2 := overhead_add_two_pow_le (C := 5) hn1 smallFieldCondK
    have hmax5 : max (5 : ℝ) 1 + 1 = 6 := by norm_num
    rw [hmax5] at h2
    refine (h1.trans h2).trans (overhead_mono ?_)
    have hk : (smallFieldCondK : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast le_max_left _ _
    dsimp only [C_prep]; linarith only [hk]
  have hCond_W : ((max (2 * D.val.word.width + ([] : Word).length) ([] : Word).length +
      2 * (D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead (C_prep + 4) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    have h1 : (D.val.word.width : ℝ) ≤ overhead C_prep n :=
      hDw_w.trans (overhead_mono (by dsimp only [C_prep]; linarith only [Nat.cast_nonneg (α := ℝ) kMax]))
    have h2 : ((D.val.word.width : ℝ) + 2) ^ smallFieldCondK ≤ overhead C_prep n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hCond_T
    push_cast
    calc 2 * (D.val.word.width : ℝ) + 2 * ((D.val.word.width : ℝ) + 2) ^ smallFieldCondK
        ≤ 32 * overhead C_prep n := by linarith only [h1, h2, overhead_pos C_prep n]
      _ ≤ overhead 4 n * overhead C_prep n := mul_le_mul_of_nonneg_right h32_ov (overhead_pos _ _).le
      _ = overhead (C_prep + 4) n := by rw [overhead_mul]; ring_nf
  obtain ⟨T_pad, W_pad, hPadRun, hTpad, hWpad⟩ := hPad D
  have hSO := smallOrderPrepM_space D [] []
  simp only [List.append_nil] at hSO
  have hSO_T : ((((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead C_prep n := by
    have h1 : ((((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ (overhead 5 n + 2) ^ smallOrderPrepK := by
      push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith only [hXpad_w]) _
    have h2 := overhead_add_two_pow_le (C := 5) hn1 smallOrderPrepK
    have hmax5 : max (5 : ℝ) 1 + 1 = 6 := by norm_num
    rw [hmax5] at h2
    refine (h1.trans h2).trans (overhead_mono ?_)
    have hk : (smallOrderPrepK : ℝ) ≤ (kMax : ℝ) := by exact_mod_cast le_max_right _ _
    dsimp only [C_prep]; linarith only [hk]
  have hSO_W : ((max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
      2 * ((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead (C_prep + 4) n := by
    simp only [List.length_nil, Nat.add_zero, Nat.max_zero]
    have h1 : ((X_pad D).width : ℝ) ≤ overhead C_prep n :=
      hXpad_w.trans (overhead_mono (by dsimp only [C_prep]; linarith only [Nat.cast_nonneg (α := ℝ) kMax]))
    have h2 : (((X_pad D).width : ℝ) + 2) ^ smallOrderPrepK ≤ overhead C_prep n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hSO_T
    push_cast
    calc 2 * ((X_pad D).width : ℝ) + 2 * (((X_pad D).width : ℝ) + 2) ^ smallOrderPrepK
        ≤ 32 * overhead C_prep n := by linarith only [h1, h2, overhead_pos C_prep n]
      _ ≤ overhead 4 n * overhead C_prep n := mul_le_mul_of_nonneg_right h32_ov (overhead_pos _ _).le
      _ = overhead (C_prep + 4) n := by rw [overhead_mul]; ring_nf
  have hisSome : (smallOrderAndLog D.val).isSome = false := by rw [hso]; rfl
  rw [hisSome, hso] at hSO
  obtain ⟨G_b, S_b, N_b, L_b, S₀_b, hBigRun, hGb, hSb, hNb, hLb, hS₀b⟩ := hBig D_big
  have hnone_w : (encode (none : Option Answer)).width = 1 := by decide
  have hDrop1 := unpairTag_space (encode (none : Option Answer)) (X_big D_big) [] []
  have hDrop2 := discard_space (encode (none : Option Answer)) (X_big D_big).bits []
  simp only [List.append_nil] at hDrop1 hDrop2
  have hDrop := seq_space hDrop1 hDrop2
  have hNoneBranch := TwoZoneProg.seq_runs
    (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_b) hDrop)
    hBigRun
  have hLargeRun := TwoZoneProg.seq_runs
    (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_b) hPadRun)
    (branchPairTZ_false_nil (pT := TwoZoneProg.liftR smallOrderFinishM) hSO hNoneBranch)
  have hOuterRun := branchPairTZ_false_nil (pT := TwoZoneProg.liftR smallFieldSolveM) hCond hLargeRun
  refine ⟨_, _, _, _, _, hOuterRun, ?_, ?_, ?_, ?_, ?_⟩
  · have h1_b : (1 : ℝ) ≤ overhead C_base n := one_le_overhead hCbase_nn
    have hCb_oo : overhead C_base n ≤ overhead C_base n * outerOps n :=
      le_mul_of_one_le_right (overhead_pos _ _).le hOO1
    have hT1 : (((D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead C_base n :=
      hCond_T.trans (overhead_mono hCprep_base)
    have hT2 : (T_pad : ℝ) ≤ overhead C_base n := hTpad.trans (overhead_mono hCpad_base)
    have hT3 : ((((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead C_base n :=
      hSO_T.trans (overhead_mono hCprep_base)
    have hGb' : (G_b : ℝ) ≤ overhead C_base n * outerOps n :=
      hGb.trans (mul_le_mul_of_nonneg_right (overhead_mono hCbig_base) (outerOps_nonneg n))
    rw [hnone_w]
    push_cast at hT1 hT3 ⊢
    calc _ ≤ 32 * (overhead C_base n * outerOps n) := by linarith only [h1_b, hCb_oo, hT1, hT2, hT3, hGb']
      _ ≤ overhead 4 n * (overhead C_base n * outerOps n) :=
          mul_le_mul_of_nonneg_right h32_ov (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
      _ = overhead (C_base + 4) n * outerOps n := by rw [← mul_assoc, overhead_mul]; ring_nf
      _ ≤ overhead (C_base + 20) n * outerOps n :=
          mul_le_mul_of_nonneg_right (overhead_mono (by linarith only)) (outerOps_nonneg n)
  · have h1_b : (1 : ℝ) ≤ overhead (C_base + 8) n := one_le_overhead (by linarith only [hCbase_nn])
    have hB8_sc : overhead (C_base + 8) n ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n :=
      le_mul_of_one_le_right (overhead_pos _ _).le hSc1
    have hCW : ((max (2 * D.val.word.width + ([] : Word).length) ([] : Word).length +
        2 * (D.val.word.width + 2) ^ smallFieldCondK : ℕ) : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n :=
      (hCond_W.trans (overhead_mono (by linarith only [hCprep_base]))).trans hB8_sc
    have hPW : (W_pad : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n :=
      (hWpad.trans (overhead_mono (by linarith only [hCpad_base]))).trans hB8_sc
    have hSW : ((max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
        2 * ((X_pad D).width + 2) ^ smallOrderPrepK : ℕ) : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n :=
      (hSO_W.trans (overhead_mono (by linarith only [hCprep_base]))).trans hB8_sc
    have hSb' : (S_b : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n :=
      hSb.trans (mul_le_mul_of_nonneg_right (overhead_mono (by linarith only [hCbig_base])) (scan_nonneg n))
    have hDW : ((max (max (2 * (encode (none : Option Answer)).width + 2 * (X_big D_big).width + ([] : Word).length + 2) ([] : Word).length)
        (max (2 * (encode (none : Option Answer)).width + (X_big D_big).bits.length) ([] : Word).length +
          12 * (encode (none : Option Answer)).width + 6) : ℕ) : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n := by
      simp only [List.length_nil, Tree.bits_length, Nat.add_zero, Nat.max_zero, hnone_w]
      have hX5 : ((X_big D_big).width : ℝ) ≤ overhead 5 n := hXpad_w
      have h20 : 2 * overhead 5 n + 20 ≤ overhead 8 n := by
        have h1 : (20 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
        have h4_3 : (4 : ℝ) ≤ overhead 3 n := by
          have := pow_le_pow_left₀ (by norm_num) h2_ov 2
          rw [overhead_pow] at this; norm_num at this; exact this.trans (overhead_mono (by norm_num))
        calc 2 * overhead 5 n + 20 ≤ 4 * overhead 5 n := by linarith only [h1]
          _ ≤ overhead 3 n * overhead 5 n := mul_le_mul_of_nonneg_right h4_3 (overhead_pos _ _).le
          _ = overhead 8 n := by rw [overhead_mul]; norm_num
      have h8_le : overhead 8 n ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n :=
        (overhead_mono (by linarith only [hCbase_nn])).trans hB8_sc
      rw [Nat.cast_max]
      exact max_le (by push_cast; linarith only [hX5, h20, h8_le]) (by push_cast; linarith only [hX5, h20, h8_le])
    have hfin : overhead (C_base + 8) n * SqrtTwelveRate.scan n + 4 + 4 ≤ overhead (C_base + 20) n * SqrtTwelveRate.scan n := by
      have h1 : overhead (C_base + 8) n * SqrtTwelveRate.scan n + 4 + 4 ≤ 32 * (overhead (C_base + 8) n * SqrtTwelveRate.scan n) := by
        linarith only [h1_b, hB8_sc]
      have h2 : 32 * (overhead (C_base + 8) n * SqrtTwelveRate.scan n) ≤ overhead (C_base + 12) n * SqrtTwelveRate.scan n := by
        calc 32 * (overhead (C_base + 8) n * SqrtTwelveRate.scan n)
            ≤ overhead 4 n * (overhead (C_base + 8) n * SqrtTwelveRate.scan n) :=
              mul_le_mul_of_nonneg_right h32_ov (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
          _ = overhead (C_base + 12) n * SqrtTwelveRate.scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
      exact (h1.trans h2).trans
        (mul_le_mul_of_nonneg_right (overhead_mono (by linarith only)) (scan_nonneg n))
    have hmax_sc : ∀ a b : ℕ, (a : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n + 4 →
        (b : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n + 4 →
        ((max a b : ℕ) : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n + 4 := fun a b ha hb => by
      rw [Nat.cast_max]; exact max_le ha hb
    have h1 : ((max (max (max (2 * (encode (none : Option Answer)).width + 2 * (X_big D_big).width + ([] : Word).length + 2) ([] : Word).length)
        (max (2 * (encode (none : Option Answer)).width + (X_big D_big).bits.length) ([] : Word).length +
          12 * (encode (none : Option Answer)).width + 6)) S_b : ℕ) : ℝ) ≤ overhead (C_base + 8) n * SqrtTwelveRate.scan n := by
      rw [Nat.cast_max]; exact max_le hDW hSb'
    have h2 : ((max (max (2 * (X_pad D).width + ([] : Word).length) ([] : Word).length +
          2 * ((X_pad D).width + 2) ^ smallOrderPrepK)
        (max (max (max (2 * (encode (none : Option Answer)).width + 2 * (X_big D_big).width + ([] : Word).length + 2) ([] : Word).length)
          (max (2 * (encode (none : Option Answer)).width + (X_big D_big).bits.length) ([] : Word).length +
            12 * (encode (none : Option Answer)).width + 6)) S_b) + 4 : ℕ) : ℝ) ≤
        overhead (C_base + 8) n * SqrtTwelveRate.scan n + 4 := by
      rw [Nat.cast_add, Nat.cast_max, Nat.cast_ofNat]
      exact add_le_add (max_le hSW h1) le_rfl
    have h3 := hmax_sc _ _ (hPW.trans (le_add_of_nonneg_right (by norm_num))) h2
    have h4 := hmax_sc _ _ (hCW.trans (le_add_of_nonneg_right (by norm_num))) h3
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact (add_le_add h4 le_rfl).trans hfin
  · simp only [Nat.zero_add]
    exact hNb.trans (mul_le_mul_of_nonneg_right (overhead_mono (by linarith only [hCbig_base])) (nodes_nonneg n))
  · simp only [max_self]
    exact hLb.trans (mul_le_mul_of_nonneg_right (overhead_mono (by linarith only [hCbig_base])) (nodeTime_nonneg n))
  · simp only [width_io_two, List.length_nil, max_self, Nat.zero_max]
    exact hS₀b.trans (overhead_mono (by linarith only [hCbig_base]))

/-- Asymptotic resource theorem for `outerProgPair` on ALL large-field inputs (`outerQ0 ≤ D.q`). -/
private theorem outerProgPair_large_runs :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ D : LargeInput,
        let n := ECIdentity.Rate.bits D.val.q
        ∃ G S N₀ L₀ S₀ : ℕ,
          outerProgPair.Runs S L₀ S₀
            (io D.val.word.bits []) (io [] [])
            (io (encode (Primary.reference D.val)).bits []) (io [] [])
            G N₀ ∧
          (G : ℝ) ≤ overhead C n * outerOps n ∧
          (S : ℝ) ≤ overhead C n * SqrtTwelveRate.scan n ∧
          (N₀ : ℝ) ≤ overhead C n * nodes n ∧
          (L₀ : ℝ) ≤ overhead C n * nodeTime n ∧
          (S₀ : ℝ) ≤ overhead C n := by
  obtain ⟨C₁, hC₁, hSome⟩ := outerProgPair_large_some_runs
  obtain ⟨C₂, hC₂, hNone⟩ := outerProgPair_large_none_runs
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun D => ?_⟩
  cases hso : smallOrderAndLog D.val with
  | some ans =>
    obtain ⟨G, S, N₀, L₀, S₀, hRun, hG, hS, hN, hL, hS₀⟩ := hSome D ans hso
    exact ⟨G, S, N₀, L₀, S₀, hRun,
      hG.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_left _ _)) (outerOps_nonneg _)),
      hS.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_left _ _)) (scan_nonneg _)),
      hN.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_left _ _)) (nodes_nonneg _)),
      hL.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_left _ _)) (nodeTime_nonneg _)),
      hS₀.trans (overhead_mono (le_max_left _ _))⟩
  | none =>
    let D_big : BigInput := ⟨D, hso⟩
    obtain ⟨G, S, N₀, L₀, S₀, hRun, hG, hS, hN, hL, hS₀⟩ := hNone D_big
    have hEq : D_big.val.val = D.val := rfl
    rw [hEq] at hRun hG hS hN hL hS₀
    exact ⟨G, S, N₀, L₀, S₀, hRun,
      hG.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_right _ _)) (outerOps_nonneg _)),
      hS.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_right _ _)) (scan_nonneg _)),
      hN.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_right _ _)) (nodes_nonneg _)),
      hL.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_right _ _)) (nodeTime_nonneg _)),
      hS₀.trans (overhead_mono (le_max_right _ _))⟩

/-- Uniform constant `C_pair ≥ 0` for `outerProgPair`. -/
noncomputable def C_pair : ℝ := Classical.choose outerProgPair_large_runs

theorem C_pair_nonneg : 0 ≤ C_pair := (Classical.choose_spec outerProgPair_large_runs).1

private theorem outerProgPair_large_runs_spec (D : LargeInput) :
    let n := ECIdentity.Rate.bits D.val.q
    ∃ G S N₀ L₀ S₀ : ℕ,
      outerProgPair.Runs S L₀ S₀
        (io D.val.word.bits []) (io [] [])
        (io (encode (Primary.reference D.val)).bits []) (io [] [])
        G N₀ ∧
      (G : ℝ) ≤ overhead C_pair n * outerOps n ∧
      (S : ℝ) ≤ overhead C_pair n * SqrtTwelveRate.scan n ∧
      (N₀ : ℝ) ≤ overhead C_pair n * nodes n ∧
      (L₀ : ℝ) ≤ overhead C_pair n * nodeTime n ∧
      (S₀ : ℝ) ≤ overhead C_pair n :=
  (Classical.choose_spec outerProgPair_large_runs).2 D

private def smallWidth (q : ℕ) : ℕ := 42 * q.size + 23

private noncomputable def G_small (q : ℕ) : ℕ :=
  (smallWidth q + 2) ^ smallFieldCondK + (smallWidth q + 2) ^ smallFieldSolveK + 6

private noncomputable def S_small (q : ℕ) : ℕ :=
  max (2 * smallWidth q + 2 * (smallWidth q + 2) ^ smallFieldCondK)
    (2 * smallWidth q + 2 * (smallWidth q + 2) ^ smallFieldSolveK) + 4

/-- Explicit five-parameter budget functions for `outerSystemPair` depending only on `q = D.q`. -/
noncomputable def G_pair (q : ℕ) : ℕ :=
  if q < outerQ0 then G_small q else Nat.floor (overhead C_pair (bits q) * outerOps (bits q))

noncomputable def S_pair (q : ℕ) : ℕ :=
  if q < outerQ0 then S_small q else Nat.floor (overhead C_pair (bits q) * SqrtTwelveRate.scan (bits q))

noncomputable def N₀_pair (q : ℕ) : ℕ :=
  if q < outerQ0 then 0 else Nat.floor (overhead C_pair (bits q) * nodes (bits q))

noncomputable def L₀_pair (q : ℕ) : ℕ :=
  if q < outerQ0 then 0 else Nat.floor (overhead C_pair (bits q) * nodeTime (bits q))

noncomputable def S₀_pair (q : ℕ) : ℕ :=
  if q < outerQ0 then 0 else Nat.floor (overhead C_pair (bits q))

/-- Universal correctness & resource theorem for `outerProgPair` on EVERY `D : CurveInput`. -/
theorem outerProgPair_runs_all (D : CurveInput) :
    outerProgPair.Runs (S_pair D.q) (L₀_pair D.q) (S₀_pair D.q)
      (io D.word.bits []) (io [] [])
      (io (encode (Primary.reference D)).bits []) (io [] [])
      (G_pair D.q) (N₀_pair D.q) := by
  by_cases hq : D.q < outerQ0
  · simp only [G_pair, S_pair, N₀_pair, L₀_pair, S₀_pair, hq, ↓reduceIte]
    have hCond := smallFieldCondM_space D [] []
    rw [decide_eq_true hq] at hCond
    have hSolve := smallFieldSolveM_space D [] []
    have href : outerPost D (finiteOddSolve outerQ0 D) = Primary.reference D :=
      outerPost_correct (finiteOddSolve_correct hq)
    rw [href] at hSolve
    simp only [List.append_nil] at hCond hSolve
    have hRun := branchPairTZ_true_nil (pF := largeFieldProg) hCond
      (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := 0) hSolve)
    have hDw : D.word.width ≤ smallWidth D.q := D.width_le
    have hpow1 := Nat.pow_le_pow_left (by omega : D.word.width + 2 ≤ smallWidth D.q + 2) smallFieldCondK
    have hpow2 := Nat.pow_le_pow_left (by omega : D.word.width + 2 ≤ smallWidth D.q + 2) smallFieldSolveK
    refine hRun.mono ?_ le_rfl (by simp [width_io_two]) ?_ le_rfl
    · simp only [List.length_nil, Nat.add_zero, Nat.max_zero, S_small]
      omega
    · unfold G_small; omega
  · simp only [G_pair, S_pair, N₀_pair, L₀_pair, S₀_pair, hq, ↓reduceIte]
    let D' : LargeInput := ⟨D, not_lt.mp hq⟩
    obtain ⟨G, S, N₀, L₀, S₀, hRun, hG, hS, hN, hL, hS₀⟩ :=
      outerProgPair_large_runs_spec D'
    have hD'_eq : D'.val = D := rfl
    rw [hD'_eq] at hRun hG hS hN hL hS₀
    exact hRun.mono (Nat.le_floor hS) (Nat.le_floor hL) (Nat.le_floor hS₀)
      (Nat.le_floor hG) (Nat.le_floor hN)

/-- Exact specification correctness of `Primary.reference D`. -/
theorem reference_correctPair (D : CurveInput) :
    correctPair D (Primary.reference D).1 (Primary.reference D).2 := by
  refine ⟨?_, Primary.result_correct D⟩
  rw [Primary.reference_period D]
  obtain ⟨hn, _, h⟩ := Count.annihilator_spec D
  exact ⟨⟨addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, h D.P⟩),
    addOrderOf_nsmul_eq_zero _⟩, fun _ hm => addOrderOf_le_of_nsmul_eq_zero hm.1 hm.2⟩

/-- Universal correctness & resource theorem for `outerSystemPair` on EVERY `D : CurveInput`. -/
theorem outerSystemPair_runs_all (D : CurveInput) :
    ∃ r : ℕ, ∃ z : Option ℕ,
      correctPair D r z ∧
      outerSystemPair.Runs (input D) (pair (number r) (output z))
        (G_pair D.q) (S_pair D.q) (N₀_pair D.q) (L₀_pair D.q) (S₀_pair D.q) := by
  refine ⟨(Primary.reference D).1, (Primary.reference D).2, reference_correctPair D, ?_⟩
  rw [input_eq, pair_output_eq]
  exact TwoZoneProg.toSystem_runs (outerProgPair_runs_all D)

/-- Five `SqrtTwelveRate.Schedule` asymptotic bounds for `outerSystemPair`. -/
theorem outerSystemPair_bounds :
    (∀ᶠ q in atTop, (G_pair q : ℝ) ≤ overhead C_pair (bits q) * outerOps (bits q)) ∧
    (∀ᶠ q in atTop, (S_pair q : ℝ) ≤ overhead C_pair (bits q) * SqrtTwelveRate.scan (bits q)) ∧
    (∀ᶠ q in atTop, (N₀_pair q : ℝ) ≤ overhead C_pair (bits q) * nodes (bits q)) ∧
    (∀ᶠ q in atTop, (L₀_pair q : ℝ) ≤ overhead C_pair (bits q) * nodeTime (bits q)) ∧
    (∀ᶠ q in atTop, (S₀_pair q : ℝ) ≤ overhead C_pair (bits q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eventually_atTop.mpr ⟨outerQ0, fun q hq => by
      simp only [G_pair, not_lt.mpr hq, ↓reduceIte]
      exact Nat.floor_le (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg _))⟩
  · exact eventually_atTop.mpr ⟨outerQ0, fun q hq => by
      simp only [S_pair, not_lt.mpr hq, ↓reduceIte]
      exact Nat.floor_le (mul_nonneg (overhead_pos _ _).le (scan_nonneg _))⟩
  · exact eventually_atTop.mpr ⟨outerQ0, fun q hq => by
      simp only [N₀_pair, not_lt.mpr hq, ↓reduceIte]
      exact Nat.floor_le (mul_nonneg (overhead_pos _ _).le (nodes_nonneg _))⟩
  · exact eventually_atTop.mpr ⟨outerQ0, fun q hq => by
      simp only [L₀_pair, not_lt.mpr hq, ↓reduceIte]
      exact Nat.floor_le (mul_nonneg (overhead_pos _ _).le (nodeTime_nonneg _))⟩
  · exact eventually_atTop.mpr ⟨outerQ0, fun q hq => by
      simp only [S₀_pair, not_lt.mpr hq, ↓reduceIte]
      exact Nat.floor_le (overhead_pos _ _).le⟩

/-! ### Budgets and Correctness for `outerSystemLog` -/

noncomputable def G_log (q : ℕ) : ℕ := G_pair q + 6 * S_pair q + 4
noncomputable def S_log (q : ℕ) : ℕ := 14 * S_pair q + 8

/-- Universal correctness & resource theorem for `outerSystemLog` on EVERY `D : CurveInput`. -/
theorem outerSystemLog_runs_all (D : CurveInput) :
    ∃ z : Option ℕ,
      ECSolve.Specification.correct D z ∧
      outerSystemLog.Runs (input D) (output z)
        (G_log D.q) (S_log D.q) (N₀_pair D.q) (L₀_pair D.q) (S₀_pair D.q) := by
  refine ⟨(Primary.reference D).2, Primary.result_correct D, ?_⟩
  rw [input_eq, output_eq]
  have hPair := outerProgPair_runs_all D
  generalize hRef : Primary.reference D = ref
  rw [hRef] at hPair
  rcases ref with ⟨r, z⟩
  change outerProgPair.Runs (S_pair D.q) (L₀_pair D.q) (S₀_pair D.q)
    (io D.word.bits []) (io [] [])
    (io (Tree.pair (encode r) (encode z)).bits []) (io [] [])
    (G_pair D.q) (N₀_pair D.q) at hPair
  obtain ⟨hEndW, _⟩ := hPair.width_end
  have hrz_w : 2 * (encode r).width + 2 * (encode z).width + 2 ≤ S_pair D.q := by
    simp only [width_io_two, List.length_nil, Nat.max_zero, Tree.bits_length] at hEndW
    have hw : (Tree.pair (encode r) (encode z)).width = (encode r).width + (encode z).width + 1 := rfl
    omega
  have hDrop1 := unpairTag_space (encode r) (encode z) [] []
  have hDrop2 := discard_space (encode r) (encode z).bits []
  simp only [List.append_nil] at hDrop1 hDrop2
  have hDrop := seq_space hDrop1 hDrop2
  have hLog := TwoZoneProg.seq_runs hPair
    (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L₀_pair D.q) hDrop)
  refine TwoZoneProg.toSystem_runs (hLog.mono ?_ (by simp) (by simp [width_io_two]) ?_ (by omega))
  · simp only [List.length_nil, Tree.bits_length, Nat.add_zero, Nat.max_zero, S_log]
    omega
  · unfold G_log; omega

/-- Five `SqrtTwelveRate.Schedule` asymptotic bounds for `outerSystemLog`. -/
theorem outerSystemLog_bounds :
    (∀ᶠ q in atTop, (G_log q : ℝ) ≤ overhead (C_pair + 6) (bits q) * outerOps (bits q)) ∧
    (∀ᶠ q in atTop, (S_log q : ℝ) ≤ overhead (C_pair + 6) (bits q) * SqrtTwelveRate.scan (bits q)) ∧
    (∀ᶠ q in atTop, (N₀_pair q : ℝ) ≤ overhead (C_pair + 6) (bits q) * nodes (bits q)) ∧
    (∀ᶠ q in atTop, (L₀_pair q : ℝ) ≤ overhead (C_pair + 6) (bits q) * nodeTime (bits q)) ∧
    (∀ᶠ q in atTop, (S₀_pair q : ℝ) ≤ overhead (C_pair + 6) (bits q)) := by
  obtain ⟨hG, hS, hN, hL, hS₀⟩ := outerSystemPair_bounds
  have hmono : ∀ q, overhead C_pair (bits q) ≤ overhead (C_pair + 6) (bits q) := fun _ =>
    overhead_mono (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hG, hS, eventually_ge_atTop outerQ0] with q hGq hSq hq
    set n := bits q
    have hn4 : 4 ≤ n := by have := (outerQ0_spec hq).2.1; omega
    obtain ⟨hOO1, _, _, _⟩ := rate_scales_ge_one hn4
    have hscan_le_oo : SqrtTwelveRate.scan n ≤ outerOps n := by
      unfold SqrtTwelveRate.scan outerOps
      have hY1 : (1 : ℝ) ≤ (Y n : ℝ) := by
        unfold Y
        have := B_ge_five (by omega : 1 < n)
        exact_mod_cast Nat.one_le_pow (g n) (B n) (by omega)
      exact pow_le_pow_right₀ hY1 (by decide)
    have hSq_oo : (S_pair q : ℝ) ≤ overhead C_pair n * outerOps n :=
      hSq.trans (mul_le_mul_of_nonneg_left hscan_le_oo (overhead_pos _ _).le)
    have h1_oo : (1 : ℝ) ≤ overhead C_pair n * outerOps n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead C_pair_nonneg) hOO1
    have h16 : (16 : ℝ) ≤ overhead 6 n := by
      have h2 := two_le_overhead (n := n) le_rfl (by omega)
      have h := pow_le_pow_left₀ (by norm_num) h2 4
      rw [overhead_pow] at h; norm_num at h
      exact h.trans (overhead_mono (by norm_num))
    unfold G_log; push_cast
    calc (G_pair q : ℝ) + 6 * (S_pair q : ℝ) + 4
        ≤ 16 * (overhead C_pair n * outerOps n) := by linarith
      _ ≤ overhead 6 n * (overhead C_pair n * outerOps n) :=
          mul_le_mul_of_nonneg_right h16 (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
      _ = overhead (C_pair + 6) n * outerOps n := by rw [← mul_assoc, overhead_mul]; ring_nf
  · filter_upwards [hS, eventually_ge_atTop outerQ0] with q hSq hq
    set n := bits q
    have hn4 : 4 ≤ n := by have := (outerQ0_spec hq).2.1; omega
    obtain ⟨_, hSc1, _, _⟩ := rate_scales_ge_one hn4
    have h1_sc : (1 : ℝ) ≤ overhead C_pair n * SqrtTwelveRate.scan n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead C_pair_nonneg) hSc1
    have h32 : (32 : ℝ) ≤ overhead 6 n := by
      have h2 := two_le_overhead (n := n) le_rfl (by omega)
      have h := pow_le_pow_left₀ (by norm_num) h2 5
      rw [overhead_pow] at h; norm_num at h
      exact h.trans (overhead_mono (by norm_num))
    unfold S_log; push_cast
    calc 14 * (S_pair q : ℝ) + 8
        ≤ 32 * (overhead C_pair n * SqrtTwelveRate.scan n) := by linarith
      _ ≤ overhead 6 n * (overhead C_pair n * SqrtTwelveRate.scan n) :=
          mul_le_mul_of_nonneg_right h32 (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
      _ = overhead (C_pair + 6) n * SqrtTwelveRate.scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
  · filter_upwards [hN] with q hNq
    exact hNq.trans (mul_le_mul_of_nonneg_right (hmono q) (nodes_nonneg _))
  · filter_upwards [hL] with q hLq
    exact hLq.trans (mul_le_mul_of_nonneg_right (hmono q) (nodeTime_nonneg _))
  · filter_upwards [hS₀] with q hS₀q
    exact hS₀q.trans (hmono q)

end Verification

end Sqrt12.OuterMachine
