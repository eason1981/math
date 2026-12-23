import Sqrt12.OuterNodeEvalVM
import Sqrt12.OuterQueryHelpers
import Mathlib.Tactic

/-!
# Single-Group Two-Zone Execution & Recovery VM (`OuterQueryGroupVM`)

Implements and proves correctness + sharp `TwoZoneProg.Runs` resource bounds for ONE sphere
chain-step group `(εIdx, j, σIdx)` over the lifted ring `ctx_w = (p ^ (e_w + 1), fRem)`:

1. **Section 1 — Reusable Stack-Array Primitives (`hideArrM`, `showArrM`, `swapTwoArrM`, `rModPScanM`)**:
   - Linear-time, linear-space `StackVM.Machine` combinators (starting and ending in `io` stores)
     for moving one array past a header tree to/from `aux`, swapping two adjacent arrays underneath
     a header tree, and restoring `ValidElem (p, fRem)` across `mem_br` via a 1-pass `rModP p` scan.
   - `BinaryPT.P` helper `P_zipNodeBasePairs`.
2. **Section 2 — `GroupRunCtx`, `GroupRunCtx.Ok`, & Pure Semantics `runGroupFn`**:
   - Packs the group parameters `(p, e_w, m, fRem, s, K_deg, N, dInv, gd, gui, unitSlots, expCols, cEList, univBasis, pad)`.
   - Defines `runGroupFn grc c_tot rs_tot mem_br` step-by-step (Stage B1 `groupUnitsFn` →
     `r < N` loop running `evalNodeBasesFn` + `maskLoopFn` + writing `(lam_r, val_r)` to `rs_node` →
     `lagrangePolyFn 0 1 2 3` → `lateDivFn 2` → accumulating `k < K_deg + 1` mod `p` into col `0`
     of `rs_tot` → 1-pass `rModP p` restore on `mem_br`).
3. **Section 3 — Two-Zone Program `runGroupProg` & Sharp Resource Bounds (`runGroupProg_runs`)**:
   - Realizes `runGroupFn` as a `TwoZoneProg InnerMachine.innerMachine` operating on
     `io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ (arrayBits (rs_tot.map encode) ++ s))) u`.
   - Proves sharp `TwoZoneProg.Runs` bounds:
     - `G ≤ C * ((Mlen_br + L + N + 1) * (L + 1)^2 * (N + 1) + (N + 1)^3) * (2 ^ σ.length + 1) * W_base ^ k`
     - `S ≤ s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C * W_base ^ k`
     - `N₀ ≤ N * 2 ^ grc.gd.σCodes.length`, `L₀ = L_node`, `S₀ = max S0_node (2 * W_base)`.
4. **Section 4 — Exact Algebraic Recovery (`runGroupFn_agrees`)**:
   - Connects `groupUnitsFn_spec` → `evalNodeBasesFn_matches_sphereGroup_nodeValues` →
     `maskLoopFn_agrees` → `lagrangePolyVM_spec` → `lateDivFn_agrees` →
     `SphereRecovery.sphereGroup_liftedSpec` → `LiftedGroupSpec.recover_eq_trunc`!
-/

namespace Sqrt12.OuterQueryGroupVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.PadicLift Sqrt12.TateSphereBridge Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereRecovery
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2
open Sqrt12.OuterNodeEvalVM Sqrt12.OuterQueryHelpers Sqrt12.InnerMachine

/-! ## Section 1: General Stack-Array Primitives & `rModP` Restoration Scan -/

section ArrayPrimitives

/-- Move `arrayBits ts` from immediately below a header tree `t` onto `aux` (reversed), leaving
`t` on top of `ms` and restoring `work = fun _ => []`. -/
def hideArrM : StackVM.Machine :=
  (swapAuxWorkMachine 0 stash).seq (arrayRevToAux.seq (swapAuxWorkMachine 0 restore))

/-- Inverse of `hideArrM`: restore `arrayBits ts` from `aux` (reversed) back under header tree `t`. -/
def showArrM : StackVM.Machine :=
  (swapAuxWorkMachine 0 stash).seq (arrayRevFromAux.seq (swapAuxWorkMachine 0 restore))

/-- Swap two adjacent arrays `arrayBits ts₁ ++ arrayBits ts₂` underneath a header tree `t`,
starting and ending in `io` stores (`work = fun _ => []`). -/
def swapTwoArrM : StackVM.Machine :=
  (swapAuxWorkMachine 0 stash).seq
    (arrayRevToAux.seq
      ((swapAuxWorkMachine 1 arrayRevToAux).seq
        (arrayRevFromAux.seq
          ((swapAuxWorkMachine 1 arrayRevFromAux).seq
            (swapAuxWorkMachine 0 restore)))))

theorem hideArrM_space (t : Tree) (ts : List Tree) (ms u : Word) (D_t D_e : ℕ)
    (hDt : t.width ≤ D_t) (hDe : ∀ x ∈ ts, x.width ≤ D_e) :
    let arrW := ts.length * (2 * D_e + 1) + 1
    SpaceRuns hideArrM
      (io (t.bits ++ (arrayBits ts ++ ms)) u)
      (io (t.bits ++ ms) (arrayBits ts.reverse ++ u))
      (ts.length * (6 * D_e + 6) + 12 * D_t + 9)
      (max (arrW + ms.length) (arrW + u.length) + 16 * D_t + 16 * D_e + 20) := by
  intro arrW
  have hts_len : (arrayBits ts).length ≤ arrW := arrayBits_length_le ts D_e hDe
  let wT : Fin 64 → Word := Function.update (fun _ => []) 0 t.bits
  have hwwT : workWidth wT ≤ 2 * D_t := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wT, Tree.bits_length]; omega
    · simp [wT, hi]
  let W := max (arrW + ms.length) (arrW + u.length) + 16 * D_t + 16 * D_e + 20
  have h1 : SpaceRuns (swapAuxWorkMachine 0 stash)
      (io (t.bits ++ (arrayBits ts ++ ms)) u)
      (ioWork (arrayBits ts ++ ms) u wT) (6 * D_t + 3) W := by
    have hst := stash_space t (arrayBits ts ++ ms) []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst u (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, W]
    omega
  have h2 : SpaceRuns arrayRevToAux
      (ioWork (arrayBits ts ++ ms) u wT)
      (ioWork ms (arrayBits ts.reverse ++ u) wT)
      (ts.length * (6 * D_e + 6) + 3) W := by
    have hr := workFree_arrayRevToAux.spaceRuns (arrayRevToAux_space ts ms u D_e hDe) wT
    refine hr.mono le_rfl ?_
    dsimp only [W]; omega
  have h3 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork ms (arrayBits ts.reverse ++ u) wT)
      (io (t.bits ++ ms) (arrayBits ts.reverse ++ u)) (6 * D_t + 3) W := by
    have hre := restore_space t ms []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre (arrayBits ts.reverse ++ u) wT (by simp [wT])
    have hw_emp : Function.update wT 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wT, hi]
    rw [hw_emp, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, arrayBits_reverse_length, W]
    omega
  exact (seq_space h1 (seq_space h2 h3)).mono (by omega) (by dsimp only [W]; omega)

theorem showArrM_space (t : Tree) (ts : List Tree) (ms u : Word) (D_t D_e : ℕ)
    (hDt : t.width ≤ D_t) (hDe : ∀ x ∈ ts, x.width ≤ D_e) :
    let arrW := ts.length * (2 * D_e + 1) + 1
    SpaceRuns showArrM
      (io (t.bits ++ ms) (arrayBits ts.reverse ++ u))
      (io (t.bits ++ (arrayBits ts ++ ms)) u)
      (ts.length * (6 * D_e + 6) + 12 * D_t + 9)
      (max (arrW + ms.length) (arrW + u.length) + 16 * D_t + 16 * D_e + 20) := by
  intro arrW
  have hts_len : (arrayBits ts).length ≤ arrW := arrayBits_length_le ts D_e hDe
  have hrev_w : ∀ x ∈ ts.reverse, x.width ≤ D_e := fun x hx => hDe x (List.mem_reverse.mp hx)
  let wT : Fin 64 → Word := Function.update (fun _ => []) 0 t.bits
  have hwwT : workWidth wT ≤ 2 * D_t := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wT, Tree.bits_length]; omega
    · simp [wT, hi]
  let W := max (arrW + ms.length) (arrW + u.length) + 16 * D_t + 16 * D_e + 20
  have h1 : SpaceRuns (swapAuxWorkMachine 0 stash)
      (io (t.bits ++ ms) (arrayBits ts.reverse ++ u))
      (ioWork ms (arrayBits ts.reverse ++ u) wT) (6 * D_t + 3) W := by
    have hst := stash_space t ms []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst (arrayBits ts.reverse ++ u) (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, arrayBits_reverse_length, W]
    omega
  have h2 : SpaceRuns arrayRevFromAux
      (ioWork ms (arrayBits ts.reverse ++ u) wT)
      (ioWork (arrayBits ts ++ ms) u wT)
      (ts.length * (6 * D_e + 6) + 3) W := by
    have hr := workFree_arrayRevFromAux.spaceRuns (arrayRevFromAux_space ts.reverse ms u D_e hrev_w) wT
    simp only [List.reverse_reverse, List.length_reverse, arrayBits_reverse_length] at hr
    refine hr.mono le_rfl ?_
    dsimp only [W]; omega
  have h3 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork (arrayBits ts ++ ms) u wT)
      (io (t.bits ++ (arrayBits ts ++ ms)) u) (6 * D_t + 3) W := by
    have hre := restore_space t (arrayBits ts ++ ms) []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre u wT (by simp [wT])
    have hw_emp : Function.update wT 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wT, hi]
    rw [hw_emp, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, W]
    omega
  exact (seq_space h1 (seq_space h2 h3)).mono (by omega) (by dsimp only [W]; omega)

theorem swapTwoArrM_space (t : Tree) (ts₁ ts₂ : List Tree) (ms u : Word) (D_t D₁ D₂ : ℕ)
    (hDt : t.width ≤ D_t) (hD₁ : ∀ x ∈ ts₁, x.width ≤ D₁) (hD₂ : ∀ x ∈ ts₂, x.width ≤ D₂) :
    let arrW₁ := ts₁.length * (2 * D₁ + 1) + 1
    let arrW₂ := ts₂.length * (2 * D₂ + 1) + 1
    SpaceRuns swapTwoArrM
      (io (t.bits ++ (arrayBits ts₁ ++ (arrayBits ts₂ ++ ms))) u)
      (io (t.bits ++ (arrayBits ts₂ ++ (arrayBits ts₁ ++ ms))) u)
      (2 * ts₁.length * (6 * D₁ + 6) + 2 * ts₂.length * (6 * D₂ + 6) + 12 * D_t + 18)
      (arrW₁ + arrW₂ + max ms.length u.length + 16 * D_t + 16 * D₁ + 16 * D₂ + 30) := by
  intro arrW₁ arrW₂
  have hlen₁ : (arrayBits ts₁).length ≤ arrW₁ := arrayBits_length_le ts₁ D₁ hD₁
  have hlen₂ : (arrayBits ts₂).length ≤ arrW₂ := arrayBits_length_le ts₂ D₂ hD₂
  have hrev₁ : ∀ x ∈ ts₁.reverse, x.width ≤ D₁ := fun x hx => hD₁ x (List.mem_reverse.mp hx)
  have hrev₂ : ∀ x ∈ ts₂.reverse, x.width ≤ D₂ := fun x hx => hD₂ x (List.mem_reverse.mp hx)
  let w0 : Fin 64 → Word := Function.update (fun _ => []) 0 t.bits
  let w01 : Fin 64 → Word := Function.update w0 1 (arrayBits ts₂.reverse)
  have hww0 : workWidth w0 ≤ 2 * D_t := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [w0, Tree.bits_length]; omega
    · simp [w0, hi]
  have hww01 : workWidth w01 ≤ max (2 * D_t) arrW₂ := by
    rw [workWidth_le_iff]; intro i
    by_cases hi1 : i = 1
    · subst hi1; simp [w01, arrayBits_reverse_length]; omega
    · by_cases hi0 : i = 0
      · subst hi0; simp [w01, w0, Tree.bits_length]; omega
      · simp [w01, w0, hi1, hi0]
  let W := arrW₁ + arrW₂ + max ms.length u.length + 16 * D_t + 16 * D₁ + 16 * D₂ + 30
  have h1 : SpaceRuns (swapAuxWorkMachine 0 stash)
      (io (t.bits ++ (arrayBits ts₁ ++ (arrayBits ts₂ ++ ms))) u)
      (ioWork (arrayBits ts₁ ++ (arrayBits ts₂ ++ ms)) u w0) (6 * D_t + 3) W := by
    have hst := stash_space t (arrayBits ts₁ ++ (arrayBits ts₂ ++ ms)) []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst u (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, W]
    omega
  have h2 : SpaceRuns arrayRevToAux
      (ioWork (arrayBits ts₁ ++ (arrayBits ts₂ ++ ms)) u w0)
      (ioWork (arrayBits ts₂ ++ ms) (arrayBits ts₁.reverse ++ u) w0)
      (ts₁.length * (6 * D₁ + 6) + 3) W := by
    have hr := workFree_arrayRevToAux.spaceRuns (arrayRevToAux_space ts₁ (arrayBits ts₂ ++ ms) u D₁ hD₁) w0
    refine hr.mono le_rfl ?_
    simp only [List.length_append, W]; omega
  have h3 : SpaceRuns (swapAuxWorkMachine 1 arrayRevToAux)
      (ioWork (arrayBits ts₂ ++ ms) (arrayBits ts₁.reverse ++ u) w0)
      (ioWork ms (arrayBits ts₁.reverse ++ u) w01)
      (ts₂.length * (6 * D₂ + 6) + 3) W := by
    have hr := arrayRevToAux_space ts₂ ms [] D₂ hD₂
    rw [List.append_nil] at hr
    have hs := workFree_arrayRevToAux.swapAuxWork_spaceRuns 1 hr (arrayBits ts₁.reverse ++ u) w0 (by simp [w0])
    refine hs.mono le_rfl ?_
    simp only [List.length_nil, List.length_append, arrayBits_reverse_length, W]; omega
  have h4 : SpaceRuns arrayRevFromAux
      (ioWork ms (arrayBits ts₁.reverse ++ u) w01)
      (ioWork (arrayBits ts₁ ++ ms) u w01)
      (ts₁.length * (6 * D₁ + 6) + 3) W := by
    have hr := workFree_arrayRevFromAux.spaceRuns (arrayRevFromAux_space ts₁.reverse ms u D₁ hrev₁) w01
    simp only [List.reverse_reverse, List.length_reverse, arrayBits_reverse_length] at hr
    refine hr.mono le_rfl ?_
    dsimp only [W]; omega
  have h5 : SpaceRuns (swapAuxWorkMachine 1 arrayRevFromAux)
      (ioWork (arrayBits ts₁ ++ ms) u w01)
      (ioWork (arrayBits ts₂ ++ (arrayBits ts₁ ++ ms)) u w0)
      (ts₂.length * (6 * D₂ + 6) + 3) W := by
    have hr := arrayRevFromAux_space ts₂.reverse (arrayBits ts₁ ++ ms) [] D₂ hrev₂
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at hr
    have hs := workFree_arrayRevFromAux.swapAuxWork_spaceRuns 1 hr u w01 (by simp [w01])
    have hw_eq : Function.update w01 1 [] = w0 := by
      funext i; by_cases hi : i = 1
      · subst hi; simp [w01, w0]
      · simp [w01, hi]
    rw [hw_eq] at hs
    refine hs.mono le_rfl ?_
    simp only [List.length_nil, List.length_append, arrayBits_reverse_length, W]; omega
  have h6 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork (arrayBits ts₂ ++ (arrayBits ts₁ ++ ms)) u w0)
      (io (t.bits ++ (arrayBits ts₂ ++ (arrayBits ts₁ ++ ms))) u)
      (6 * D_t + 3) W := by
    have hre := restore_space t (arrayBits ts₂ ++ (arrayBits ts₁ ++ ms)) []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre u w0 (by simp [w0])
    have hw_emp : Function.update w0 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [w0, hi]
    rw [hw_emp, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, W]; omega
  have hmul1 : 2 * (ts₁.length * (6 * D₁ + 6)) = (2 * ts₁.length) * (6 * D₁ + 6) := by ring
  have hmul2 : 2 * (ts₂.length * (6 * D₂ + 6)) = (2 * ts₂.length) * (6 * D₂ + 6) := by ring
  exact (seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4 (seq_space h5 h6))))).mono
    (by omega) (by dsimp only [W]; omega)

/-- 1-pass `arrayScan` restoring `rModP p` across every `RingElem` in `mem`. -/
theorem P_rModPStep :
    P (fun pr : ℕ × RingElem => encode pr) (fun pr => (pr.1, rModP pr.1 pr.2)) := by
  have h := P.input (fun pr : ℕ × RingElem => encode pr)
  exact h.fst.pair (h.snd.map fun {_ _ _} hσ _ _ hx => hx.nmod (h.fst.pull hσ))

noncomputable def rModPScanM : StackVM.Machine :=
  arrayScan (Classical.choose (P_spaceRuns_tight P_rModPStep))

theorem rModPScanM_space :
    ∃ k_m : ℕ,
      ∀ (p M₀ Mlen : ℕ) (fRem : RingElem) (mem : List RingElem) (s u : Word),
        0 < p → p ≤ M₀ →
        mem.length = Mlen →
        (∀ e ∈ mem, ValidElem (M₀, fRem) e) →
        SpaceRuns rModPScanM
          (io ((encode p).bits ++ (arrayBits (mem.map encode) ++ s)) u)
          (io ((encode p).bits ++ (arrayBits ((mem.map (rModP p)).map encode) ++ s)) u)
          ((Mlen + 1) * (p.size + elemWidthBound (M₀, fRem) + 2) ^ (k_m + 3) * 100)
          (memWidthBound (M₀, fRem) Mlen + max s.length u.length +
            100 * (p.size + elemWidthBound (M₀, fRem) + 2) ^ (k_m + 3)) := by
  obtain ⟨k_s, hMs⟩ := Classical.choose_spec (P_spaceRuns_tight P_rModPStep)
  let M_s := Classical.choose (P_spaceRuns_tight P_rModPStep)
  refine ⟨2 * k_s, fun p M₀ Mlen fRem mem s u hp hpM hlen hmem => ?_⟩
  let step : ℕ × RingElem → ℕ × RingElem := fun pr => (pr.1, rModP pr.1 pr.2)
  have hscan_map : ∀ l : List RingElem, scanList step p l = (p, l.map (rModP p)) := by
    intro l; induction l with
    | nil => rfl
    | cons a rest ih => simp [scanList, step, ih]
  classical
  let stepT : Tree × Tree → Tree × Tree := fun pr =>
    if h : ∃ a : RingElem, pr.2 = encode a then (pr.1, encode (rModP p h.choose)) else pr
  have hstepT_eq : ∀ a : RingElem, stepT (encode p, encode a) = (encode p, encode (rModP p a)) := by
    intro a
    have hex : ∃ b : RingElem, encode a = encode b := ⟨a, rfl⟩
    dsimp only [stepT]; rw [dif_pos hex]
    have hba : hex.choose = a := encode_injective hex.choose_spec.symm
    rw [hba]
  have hscanT : ∀ l : List RingElem,
      scanList stepT (encode p) (l.map encode) = (encode p, (l.map (rModP p)).map encode) := by
    intro l; induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, scanList]
      rw [hstepT_eq a, ih]
  have hp_w : (encode p).width = p.size + 1 := width_encode_nat p
  have hrem_valid : ∀ e ∈ mem, ValidElem (M₀, fRem) (rModP p e) := fun e he => by
    have hv := hmem e he
    refine ⟨by simp [rModP, hv.1], fun x hx => ?_⟩
    simp only [rModP, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact (Nat.mod_lt y hp).trans_le hpM
  have hmem_in_len : (arrayBits (mem.map encode)).length ≤ memWidthBound (M₀, fRem) Mlen :=
    arrayBits_mem_length_le hlen hmem
  have hmem_out_len : (arrayBits ((mem.map (rModP p)).map encode)).length ≤ memWidthBound (M₀, fRem) Mlen :=
    arrayBits_mem_length_le (by simp [hlen]) (fun e he => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he; exact hrem_valid y hy)
  set D := p.size + elemWidthBound (M₀, fRem) + 2
  have hD2 : 2 ≤ D := by dsimp only [D]; omega
  have hD_pow1 : D ≤ D ^ (2 * k_s + 3) := Nat.le_self_pow (by omega) D
  have hD_powk : D ^ (2 * k_s) ≤ D ^ (2 * k_s + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  let T_op := D ^ (2 * k_s)
  let W_op := memWidthBound (M₀, fRem) Mlen + max s.length u.length + 20 * D ^ (2 * k_s + 3)
  have hraw := arrayScan_space M_s stepT (encode p) (mem.map encode) s u
    (p.size + 1) (elemWidthBound (M₀, fRem)) T_op W_op
    (fun j _ => by
      rw [← List.map_take, hscanT]; dsimp only; omega)
    (fun t ht => by
      rw [hscanT] at ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      exact width_encode_ringElem_le (hrem_valid y hy))
    (fun j hj => by
      have hjm : j < mem.length := by simpa using hj
      rw [← List.map_take, hscanT]
      dsimp only
      have hget : (mem.map encode)[j]'hj = encode (mem[j]'hjm) := by simp
      rw [hget, hstepT_eq]
      have he_w : (encode (mem[j]'hjm)).width ≤ elemWidthBound (M₀, fRem) :=
        width_encode_ringElem_le (hmem _ (List.getElem_mem hjm))
      have hpair_w : (encode (p, mem[j]'hjm)).width + 2 ≤ D ^ 2 := by
        have hlin : (encode (p, mem[j]'hjm)).width + 2 ≤ 2 * D := by
          change (encode p).width + (encode (mem[j]'hjm)).width + 1 + 2 ≤ 2 * D
          dsimp only [D]; omega
        have hsq : 2 * D ≤ D ^ 2 := by nlinarith
        exact hlin.trans hsq
      have hpow_T : ((encode (p, mem[j]'hjm)).width + 2) ^ k_s ≤ T_op := by
        calc ((encode (p, mem[j]'hjm)).width + 2) ^ k_s ≤ (D ^ 2) ^ k_s := Nat.pow_le_pow_left hpair_w k_s
          _ = D ^ (2 * k_s) := (pow_mul D 2 k_s).symm
      have hrun := hMs (p, mem[j]'hjm)
        (arrayBits ((mem.map encode).drop (j + 1)) ++ s)
        (arrayBits (((mem.take j).map (rModP p)).map encode).reverse ++ u)
      refine hrun.mono hpow_T ?_
      have hdrop_len : (arrayBits ((mem.map encode).drop (j + 1))).length ≤ memWidthBound (M₀, fRem) Mlen := by
        have hlen' := congrArg List.length
          (arrayPrefix_append_arrayBits ((mem.map encode).take (j + 1)) ((mem.map encode).drop (j + 1)))
        rw [List.take_append_drop, List.length_append] at hlen'
        omega
      have hout_len : (arrayBits (((mem.take j).map (rModP p)).map encode).reverse).length ≤
          memWidthBound (M₀, fRem) Mlen := by
        have h1 := scanList_prefix_length_le stepT (encode p) (mem.map encode) j
        rw [← List.map_take, hscanT, hscanT] at h1
        exact h1.trans hmem_out_len
      simp only [List.length_append]
      have hpow : ((encode (p, mem[j]'hjm)).width + 2) ^ k_s ≤ D ^ (2 * k_s + 3) :=
        hpow_T.trans hD_powk
      have hpair_le_D : 2 * (encode (p, mem[j]'hjm)).width ≤ 4 * D := by
        change 2 * ((encode p).width + (encode (mem[j]'hjm)).width + 1) ≤ 4 * D
        dsimp only [D]; omega
      dsimp only [W_op]; omega)
  rw [hscanT, List.length_map, hlen] at hraw
  refine hraw.mono ?_ ?_
  · have hlin1 : 24 * (p.size + 1) + 12 * elemWidthBound (M₀, fRem) + 26 ≤ 49 * D := by
      dsimp only [D]; omega
    have hlin2 : 36 * (p.size + 1) + 24 ≤ 50 * D := by
      dsimp only [D]; omega
    have h1 : T_op + 24 * (p.size + 1) + 12 * elemWidthBound (M₀, fRem) + 26 ≤ 50 * D ^ (2 * k_s + 3) := by
      dsimp only [T_op]; omega
    have h2 : 36 * (p.size + 1) + 24 ≤ 50 * D ^ (2 * k_s + 3) := by omega
    have h3 : Mlen * (T_op + 24 * (p.size + 1) + 12 * elemWidthBound (M₀, fRem) + 26) ≤
        Mlen * (50 * D ^ (2 * k_s + 3)) := Nat.mul_le_mul_left Mlen h1
    have h4 : (Mlen + 1) * D ^ (2 * k_s + 3) * 100 =
        Mlen * (50 * D ^ (2 * k_s + 3)) + Mlen * (50 * D ^ (2 * k_s + 3)) + 50 * D ^ (2 * k_s + 3) + 50 * D ^ (2 * k_s + 3) := by ring
    omega
  · dsimp only [W_op]
    have hmaxD : max (p.size + 1) (elemWidthBound (M₀, fRem)) ≤ D := by dsimp only [D]; omega
    omega

/-- `BinaryPT.P` builder for `zipNodeBasePairs dim pairs` given `pairs` and `univBasis = univBasisQF dim`. -/
theorem P_zipWith_basePairs {I : Type} {X : I → Tree}
    {pairs : I → List (RingElem × RingElem)} {qs : I → List QuadFormData}
    (hp : P X pairs) (hq : P X qs) :
    P X (fun i => List.zipWith (fun pr q => (pr.1, pr.2, q)) (pairs i) (qs i)) := by
  have hlen : P X (fun i => min (pairs i).length (qs i).length) :=
    P_nmin hp.length hq.length
  have hslen : Small X (fun i => min (pairs i).length (qs i).length) :=
    hp.length_small.mono fun _ => Nat.min_le_left _ _
  let f : (i : I) → Fin (min (pairs i).length (qs i).length) → RingElem × RingElem × QuadFormData :=
    fun i k =>
      let pr := (pairs i).getD k.val ([], [])
      (pr.1, pr.2, (qs i).getD k.val (quadZero 0))
  refine (P.ofFn (f := f) hlen hslen fun {_ _ _} hσ k hk => ?_).congr fun i => ?_
  · have hpr : P _ (fun j => (pairs _).getD (k j).val ([], [])) :=
      (((hp.pull hσ).get? (P.of_raw hk.raw)).getD (P.const _ (([] : RingElem), ([] : RingElem)))).congr
        fun _ => List.getD_eq_getElem?_getD.symm
    have hqi : P _ (fun j => (qs _).getD (k j).val (quadZero 0)) :=
      (((hq.pull hσ).get? (P.of_raw hk.raw)).getD (P.const _ (quadZero 0))).congr
        fun _ => List.getD_eq_getElem?_getD.symm
    exact hpr.fst.pair (hpr.snd.pair hqi)
  · apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.length_ofFn] at h1
    have h1a : idx < (pairs i).length := lt_of_lt_of_le h1 (Nat.min_le_left _ _)
    have h1b : idx < (qs i).length := lt_of_lt_of_le h1 (Nat.min_le_right _ _)
    simp only [List.getElem_ofFn, List.getElem_zipWith]
    dsimp only [f]
    rw [List.getD_eq_getElem _ _ h1a, List.getD_eq_getElem _ _ h1b]

end ArrayPrimitives

/-! ## Section 2: `GroupRunCtx`, `GroupRunCtx.Ok`, & Pure Single-Group Semantics `runGroupFn` -/

section GroupSemantics

/-- Packed per-group execution context passed into `runGroupProg` by `OuterQueryVM`. -/
structure GroupRunCtx where
  p : ℕ
  e_w : ℕ
  m : ℕ
  fRem : List ℕ
  s : ℕ
  K_deg : ℕ
  N : ℕ
  dInv : ℕ
  gd : GroupData
  gui : GroupUnitsInput
  unitSlots : List ℕ
  expCols : List (List ℤ)
  cEList : List ℤ
  univBasis : List QuadFormData
  pad : List Bool

instance : Pack GroupRunCtx where
  encode g := encode
    (((g.p, g.e_w), (g.m, g.fRem)),
     (((g.s, g.K_deg), (g.N, g.dInv)),
      ((g.gd, g.gui), ((g.unitSlots, g.expCols), (g.cEList, (g.univBasis, g.pad))))))

theorem P_mkGroupRunCtx {I : Type} {X : I → Tree}
    {p e_w m : I → ℕ} {fRem : I → List ℕ} {s K_deg N dInv : I → ℕ}
    {gd : I → GroupData} {gui : I → GroupUnitsInput}
    {unitSlots : I → List ℕ} {expCols : I → List (List ℤ)} {cEList : I → List ℤ}
    {univBasis : I → List QuadFormData} {pad : I → List Bool}
    (hp : P X p) (he_w : P X e_w) (hm : P X m) (hfRem : P X fRem)
    (hs : P X s) (hK : P X K_deg) (hN : P X N) (hdInv : P X dInv)
    (hgd : P X gd) (hgui : P X gui) (huSlots : P X unitSlots)
    (hexpCols : P X expCols) (hcE : P X cEList) (hub : P X univBasis) (hpad : P X pad) :
    P X (fun i => GroupRunCtx.mk (p i) (e_w i) (m i) (fRem i) (s i) (K_deg i) (N i) (dInv i)
      (gd i) (gui i) (unitSlots i) (expCols i) (cEList i) (univBasis i) (pad i)) :=
  ((hp.pair he_w).pair (hm.pair hfRem)).pair
    (((hs.pair hK).pair (hN.pair hdInv)).pair
      ((hgd.pair hgui).pair ((huSlots.pair hexpCols).pair (hcE.pair (hub.pair hpad)))))

lemma grc_proj_P {I : Type} {X : I → Tree} {g : I → GroupRunCtx} (h : P X g) :
    P X (fun i => (g i).p) ∧ P X (fun i => (g i).e_w) ∧ P X (fun i => (g i).m) ∧
    P X (fun i => (g i).fRem) ∧ P X (fun i => (g i).s) ∧ P X (fun i => (g i).K_deg) ∧
    P X (fun i => (g i).N) ∧ P X (fun i => (g i).dInv) ∧ P X (fun i => (g i).gd) ∧
    P X (fun i => (g i).gui) ∧ P X (fun i => (g i).unitSlots) ∧ P X (fun i => (g i).expCols) ∧
    P X (fun i => (g i).cEList) ∧ P X (fun i => (g i).univBasis) ∧ P X (fun i => (g i).pad) := by
  have hL : P X (fun i => (((g i).p, (g i).e_w), ((g i).m, (g i).fRem))) := P.of_raw h.raw.left
  have hR : P X (fun i =>
      ((((g i).s, (g i).K_deg), ((g i).N, (g i).dInv)),
       (((g i).gd, (g i).gui), (((g i).unitSlots, (g i).expCols), ((g i).cEList, ((g i).univBasis, (g i).pad)))))) :=
    P.of_raw h.raw.right
  exact ⟨hL.fst.fst, hL.fst.snd, hL.snd.fst, hL.snd.snd,
    hR.fst.fst.fst, hR.fst.fst.snd, hR.fst.snd.fst, hR.fst.snd.snd,
    hR.snd.fst.fst, hR.snd.fst.snd, hR.snd.snd.fst.fst, hR.snd.snd.fst.snd,
    hR.snd.snd.snd.fst, hR.snd.snd.snd.snd.fst, hR.snd.snd.snd.snd.snd⟩

/-- Well-formedness of a `GroupRunCtx` for executing `runGroupProg` over `ctx_w = (p^(e_w+1), fRem)`. -/
def GroupRunCtx.Ok (g : GroupRunCtx) : Prop :=
  1 < g.p ∧
  0 < g.m ∧
  0 < g.s ∧
  0 < g.K_deg ∧
  g.K_deg + 1 ≤ g.N ∧
  g.fRem.length = g.m ∧
  (∀ x ∈ g.fRem, x < g.p) ∧
  g.dInv < g.p ∧
  g.e_w ≤ g.pad.length ∧
  g.m ≤ g.pad.length ∧
  g.s ≤ g.pad.length ∧
  g.gd.k₀ ≤ g.pad.length ∧
  g.gd.h₀ ≤ g.pad.length ∧
  g.gd.toSpec.dim ≤ g.pad.length ∧
  g.gd.g ≤ g.pad.length ∧
  g.gd.A ≤ g.pad.length ∧
  g.gd.J_sh ≤ g.pad.length ∧
  g.gd.V_top ≤ g.pad.length ∧
  2 ^ g.gd.σCodes.length ≤ g.pad.length ∧
  g.unitSlots = groupUnitSlotList g.s ∧
  g.univBasis = univBasisQF g.gd.toSpec.dim ∧
  g.cEList.length = (univBasisQF g.gd.toSpec.dim).length

/-- Build `NodeEvalInput` for canonical node index `r` from `GroupRunCtx`. -/
def mkGroupNodeEvalInput (g : GroupRunCtx) (r : ℕ) : NodeEvalInput :=
  let M₀ := g.p ^ (g.e_w + 1)
  let lam := nodeDigits g.p g.m r
  let lamInv := rHenselInv g.p M₀ g.fRem lam
  { slotOff := branchWorkSlots g.s
    lam := lam
    lamInv := lamInv
    unitSlots := g.unitSlots
    expCols := g.expCols
    cEList := g.cEList }

/-- Build `MaskCtx` for node `r` from `GroupRunCtx` and `evalNodeBasesFn` output pairs. -/
def mkGroupMaskCtx (g : GroupRunCtx) (pairs : List (RingElem × RingElem)) : MaskCtx :=
  let M₀ := g.p ^ (g.e_w + 1)
  { gd := g.gd
    p := g.p
    e_w := g.e_w
    m := g.m
    fRem := g.fRem
    constPoly := rOne M₀ g.m
    basePairs := List.zipWith (fun pr q => (pr.1, pr.2, q)) pairs g.univBasis
    pad := g.pad }

/-- Pure single-node step (`r < g.N`): evaluates node base pairs on `(c_work, rs_work, mem_br)`,
runs `maskLoopFn`, and writes `(lam_r, val_r)` into row `r` of `(c_node, rs_node)`. -/
noncomputable def nodeEvalWriteStepFn (g : GroupRunCtx)
    (st : ℕ × (Ctrl × List Row) × MemState) :
    ℕ × (Ctrl × List Row) × MemState :=
  let r := st.1
  let c_node := st.2.1.1
  let rs_node := st.2.1.2
  let st_work := st.2.2
  let nei := mkGroupNodeEvalInput g r
  let ev := evalNodeBasesFn ((nei, []), st_work)
  let pairs := ev.1.2
  let st_work' := ev.2
  let mc := mkGroupMaskCtx g pairs
  let val := maskLoopFn mc
  let cn0 := setSReg (setSReg (setIReg c_node 2 r) 0 nei.lam) 1 val
  let cn1 := runScanFn 11 0 2 0 (cn0, rs_node)
  let cn2 := runScanFn 11 1 2 1 cn1
  (r + 1, cn2, st_work')

/-- Pure single-coefficient accumulation step (`k < g.K_deg + 1`): reads col `2` of row `k` from
`(c_node, rs_node)` and adds it mod `p` into col `0` of row `k` of `(c_tot, rs_tot)`. -/
def accPolyStepFn (st : ℕ × (Ctrl × List Row) × (Ctrl × List Row)) :
    ℕ × (Ctrl × List Row) × (Ctrl × List Row) :=
  let k := st.1
  let c_node := st.2.1.1
  let rs_node := st.2.1.2
  let c_tot := st.2.2.1
  let rs_tot := st.2.2.2
  let rd := runScanFn 10 2 2 0 (setIReg c_node 2 k, rs_node)
  let val := getSReg rd.1 0
  let ct0 := setSReg (setIReg c_tot 2 k) 0 val
  let ct1 := runScanFn 12 0 2 0 (ct0, rs_tot)
  (k + 1, rd, ct1)

/-- Pure end-to-end single-group semantics `runGroupFn`:
returns `(c_tot', rs_tot', mem_br')` over `ctx_p = (g.p, g.fRem)`. -/
noncomputable def runGroupFn (g : GroupRunCtx) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem) :
    Ctrl × List Row × List RingElem :=
  let ctx_w : RingCtx := (g.p ^ (g.e_w + 1), g.fRem)
  let L := g.K_deg + 1
  -- Phase 1 & 2: lift controller + allocate `rs_work` over `ctx_w` + run Stage B1 (`groupUnitsFn`)
  let c_work0 := liftCtxCtrl ctx_w.1 c_tot
  let rs_work0 := List.replicate L (mkZeroRow ctx_w)
  let st_b1 := (groupUnitsFn (g.gui, (c_work0, rs_work0, mem_br))).2
  -- Phase 3 & 4: allocate `rs_node` (`N` rows over `ctx_w`) and run `N` node evaluations
  let c_node0 := mkInitCtrl ctx_w g.N g.p 0
  let rs_node0 := List.replicate g.N (mkZeroRow ctx_w)
  let afterNodes := (nodeEvalWriteStepFn g)^[g.N] (0, (c_node0, rs_node0), st_b1)
  let cn_nd := afterNodes.2.1.1
  let rs_nd := afterNodes.2.1.2
  let mem_b1 := afterNodes.2.2.2.2
  -- Phase 5 & 6: Lagrange interpolation (`col 0, 1 → col 2`, scratch `col 3`) + late division (`col 2`)
  let cn_lag0 := setIReg cn_nd 5 g.p
  let afterLag := lagrangePolyFn 0 1 2 3 (cn_lag0, rs_nd)
  let cn_ld0 := setIReg (setIReg (setIReg afterLag.1 5 g.p) 6 (g.p ^ g.e_w)) 7 g.dInv
  let afterLD := lateDivFn 2 (cn_ld0, afterLag.2)
  -- Phase 7: accumulate coefficients `k = 0 .. K_deg` from `afterLD` col `2` into `rs_tot` col `0`
  let afterAcc := accPolyStepFn^[L] (0, afterLD, (c_tot, rs_tot))
  -- Phase 8: 1-pass `rModP g.p` restore on `mem_b1`
  let mem_rest := mem_b1.map (rModP g.p)
  (afterAcc.2.2.1, afterAcc.2.2.2, mem_rest)

end GroupSemantics

/-! ## Section 3: Two-Zone Program `runGroupProg` & Sharp Resource Bounds (`runGroupProg_runs`) -/

section GroupProg

/-- Subtype of valid `GroupRunCtx`s (for `BinaryPT.P` transitions needing `Small` bounds). -/
abbrev OkGRC := { g : GroupRunCtx // g.Ok }

lemma P_okGRC_pad_len {I : Type} {X : I → Tree} {g : I → GroupRunCtx}
    (hg : P X g) : Small X (fun i => (g i).pad.length) :=
  (grc_proj_P hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.length_small

/-- `BinaryPT.P` builder for `mkGroupNodeEvalInput g r` on valid `(g, r)`. -/
theorem P_mkGroupNodeEvalInput :
    P (fun q : OkGRC × ℕ => encode (q.1.val, q.2))
      (fun q => mkGroupNodeEvalInput q.1.val q.2) := by
  have hq : P (fun q : OkGRC × ℕ => encode (q.1.val, q.2)) (fun q => (q.1.val, q.2)) :=
    P.of_raw (P.input _).raw
  have gp := grc_proj_P hq.fst
  have hpad := P_okGRC_pad_len hq.fst
  have hp_pos : ∀ q : OkGRC × ℕ, 0 < q.1.val.p := fun q => by have := q.1.property.1; omega
  have hsew : Small (fun q : OkGRC × ℕ => encode (q.1.val, q.2)) (fun q => q.1.val.e_w) :=
    hpad.mono fun q => q.1.property.2.2.2.2.2.2.2.2.1
  have hsm : Small (fun q : OkGRC × ℕ => encode (q.1.val, q.2)) (fun q => q.1.val.m) :=
    hpad.mono fun q => q.1.property.2.2.2.2.2.2.2.2.2.1
  have hM₀ := gp.1.npow (gp.2.1.nadd (P.const _ 1)) hsew.succ
  have hlam := P_nodeDigits gp.1 hp_pos gp.2.2.1 hsm hq.snd
  have hlamInv := P_rHenselInv gp.1 hM₀ gp.2.2.2.1 hlam
  have hoff : P _ (fun q : OkGRC × ℕ => branchWorkSlots q.1.val.s) :=
    ((((P.const _ 11).nadd ((P.const _ 4).nmul gp.2.2.2.2.1)).nadd
      (gp.2.2.2.2.1.nmul gp.2.2.2.2.1)).congr fun _ => by unfold branchWorkSlots; rfl)
  exact (hoff.pair (hlam.pair hlamInv)).pair
    (gp.2.2.2.2.2.2.2.2.2.2.1.pair (gp.2.2.2.2.2.2.2.2.2.2.2.1.pair gp.2.2.2.2.2.2.2.2.2.2.2.2.1))

/-- `BinaryPT.P` builder for `mkGroupMaskCtx g pairs` on valid `(g, pairs)`. -/
theorem P_mkGroupMaskCtx :
    P (fun q : OkGRC × List (RingElem × RingElem) => encode (q.1.val, q.2))
      (fun q => mkGroupMaskCtx q.1.val q.2) := by
  have hq : P (fun q : OkGRC × List (RingElem × RingElem) => encode (q.1.val, q.2))
      (fun q => (q.1.val, q.2)) := P.of_raw (P.input _).raw
  have gp := grc_proj_P hq.fst
  have hpad := P_okGRC_pad_len hq.fst
  have hsew : Small (fun q : OkGRC × List (RingElem × RingElem) => encode (q.1.val, q.2))
      (fun q => q.1.val.e_w) := hpad.mono fun q => q.1.property.2.2.2.2.2.2.2.2.1
  have hsm : Small (fun q : OkGRC × List (RingElem × RingElem) => encode (q.1.val, q.2))
      (fun q => q.1.val.m) := hpad.mono fun q => q.1.property.2.2.2.2.2.2.2.2.2.1
  have hM₀ := gp.1.npow (gp.2.1.nadd (P.const _ 1)) hsew.succ
  have hcPoly := P_rOne hM₀ gp.2.2.1 hsm
  have hbp := P_zipWith_basePairs hq.snd gp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ((gp.2.2.2.2.2.2.2.2.1.pair (gp.1.pair (gp.2.1.pair gp.2.2.1))).pair
    (gp.2.2.2.1.pair (hcPoly.pair (hbp.pair gp.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))

/-- Phase 1–2 wiring `BinaryPT.P` steps (compiling to `StackVM.Machine`s via `P_spaceRuns_tight`). -/
theorem P_grpAllocWork :
    P (fun q : OkGRC × Ctrl => encode (q.1.val, q.2))
      (fun q => ((q.1.val, q.2), (q.1.val.K_deg + 1, encode (mkZeroRow (q.1.val.p ^ (q.1.val.e_w + 1), q.1.val.fRem))))) := by
  have hq : P (fun q : OkGRC × Ctrl => encode (q.1.val, q.2)) (fun q => (q.1.val, q.2)) :=
    P.of_raw (P.input _).raw
  have gp := grc_proj_P hq.fst
  have hpad := P_okGRC_pad_len hq.fst
  have hsew : Small (fun q : OkGRC × Ctrl => encode (q.1.val, q.2)) (fun q => q.1.val.e_w) :=
    hpad.mono fun q => q.1.property.2.2.2.2.2.2.2.2.1
  have hM₀ := gp.1.npow (gp.2.1.nadd (P.const _ 1)) hsew.succ
  have hrow := P_mkZeroRow (hM₀.pair gp.2.2.2.1) gp.2.2.2.1.length_small
  exact hq.pair ((gp.2.2.2.2.2.1.nadd (P.const _ 1)).pair (P.of_raw hrow.raw))

theorem P_grpStartB1 :
    P (fun q : OkGRC × Ctrl => encode (q.1.val, q.2))
      (fun q => ((q.1.val, q.2), (q.1.val.gui, liftCtxCtrl (q.1.val.p ^ (q.1.val.e_w + 1)) q.2))) := by
  have hq : P (fun q : OkGRC × Ctrl => encode (q.1.val, q.2)) (fun q => (q.1.val, q.2)) :=
    P.of_raw (P.input _).raw
  have gp := grc_proj_P hq.fst
  have hpad := P_okGRC_pad_len hq.fst
  have hsew : Small (fun q : OkGRC × Ctrl => encode (q.1.val, q.2)) (fun q => q.1.val.e_w) :=
    hpad.mono fun q => q.1.property.2.2.2.2.2.2.2.2.1
  have hM₀ := gp.1.npow (gp.2.1.nadd (P.const _ 1)) hsew.succ
  have hc_lift : P _ (fun q : OkGRC × Ctrl => liftCtxCtrl (q.1.val.p ^ (q.1.val.e_w + 1)) q.2) :=
    (hM₀.pair hq.snd.fst.snd).pair hq.snd.snd
  exact hq.pair (gp.2.2.2.2.2.2.2.2.2.1.pair hc_lift)

theorem P_grpAllocNode :
    P (fun q : (OkGRC × Ctrl) × (GroupUnitsInput × Ctrl) => encode ((q.1.1.val, q.1.2), q.2))
      (fun q =>
        let ctx_w := (q.1.1.val.p ^ (q.1.1.val.e_w + 1), q.1.1.val.fRem)
        ((((q.1.1.val, q.1.2), (0, (mkInitCtrl ctx_w q.1.1.val.N q.1.1.val.p 0, q.2.2))),
          (q.1.1.val.N, encode (mkZeroRow ctx_w))))) := by
  have hq : P (fun q : (OkGRC × Ctrl) × (GroupUnitsInput × Ctrl) => encode ((q.1.1.val, q.1.2), q.2))
      (fun q => ((q.1.1.val, q.1.2), q.2)) := P.of_raw (P.input _).raw
  have gp := grc_proj_P hq.fst.fst
  have hpad := P_okGRC_pad_len hq.fst.fst
  have hsew : Small _ (fun q : (OkGRC × Ctrl) × (GroupUnitsInput × Ctrl) => q.1.1.val.e_w) :=
    hpad.mono fun q => q.1.1.property.2.2.2.2.2.2.2.2.1
  have hM₀ := gp.1.npow (gp.2.1.nadd (P.const _ 1)) hsew.succ
  have hctx := hM₀.pair gp.2.2.2.1
  have hrem_sm := gp.2.2.2.1.length_small
  have hcn0 := P_mkInitCtrl hctx hrem_sm gp.2.2.2.2.2.2.1 gp.1 (P.const _ 0)
  have hrow := P_mkZeroRow hctx hrem_sm
  exact (hq.fst.pair ((P.const _ 0).pair (hcn0.pair hq.snd.snd))).pair
    (gp.2.2.2.2.2.2.1.pair (P.of_raw hrow.raw))

/-- Node-loop header: `((grc, c_tot), (r, (c_node, c_work)))`. -/
abbrev NodeLoopHdr := (GroupRunCtx × Ctrl) × (ℕ × (Ctrl × Ctrl))

theorem P_nodeLoopCond :
    P (fun h : NodeLoopHdr => encode h)
      (fun h => (decide (h.2.1 < h.1.1.N), h)) := by
  have hh := P.input (fun h : NodeLoopHdr => encode h)
  have gp := grc_proj_P hh.fst.fst
  exact (hh.snd.fst.nlt gp.2.2.2.2.2.2.1).pair hh

theorem P_nodePrepEval :
    P (fun q : (OkGRC × Ctrl) × (ℕ × (Ctrl × Ctrl)) => encode ((q.1.1.val, q.1.2), q.2))
      (fun q =>
        let nei := mkGroupNodeEvalInput q.1.1.val q.2.1
        ((((q.1.1.val, q.1.2), (q.2.1, (q.2.2.1, nei.lam))),
          ((nei, ([] : List (RingElem × RingElem))), q.2.2.2)))) := by
  have hq : P (fun q : (OkGRC × Ctrl) × (ℕ × (Ctrl × Ctrl)) => encode ((q.1.1.val, q.1.2), q.2))
      (fun q => ((q.1.1.val, q.1.2), q.2)) := P.of_raw (P.input _).raw
  have hnei : P _ (fun q : (OkGRC × Ctrl) × (ℕ × (Ctrl × Ctrl)) => mkGroupNodeEvalInput q.1.1.val q.2.1) :=
    P_mkGroupNodeEvalInput.pull (σ := fun q : (OkGRC × Ctrl) × (ℕ × (Ctrl × Ctrl)) => (q.1.1, q.2.1))
      (hq.fst.fst.pair hq.snd.fst)
  have hlam : P _ (fun q : (OkGRC × Ctrl) × (ℕ × (Ctrl × Ctrl)) => (mkGroupNodeEvalInput q.1.1.val q.2.1).lam) :=
    P.of_raw hnei.raw.left.right.left
  exact (hq.fst.pair (hq.snd.fst.pair (hq.snd.snd.fst.pair hlam))).pair
    ((hnei.pair (P.const _ ([] : List (RingElem × RingElem)))).pair hq.snd.snd.snd)

theorem P_nodePrepMask :
    P (fun q : ((OkGRC × Ctrl) × (ℕ × (Ctrl × RingElem))) × (NodeEvalState × Ctrl) =>
        encode (((q.1.1.1.val, q.1.1.2), q.1.2), q.2))
      (fun q =>
        (((q.1.1.1.val, q.1.1.2), (q.1.2.1, (q.1.2.2.1, (q.2.2, q.1.2.2.2)))),
         mkGroupMaskCtx q.1.1.1.val q.2.1.2)) := by
  have hq : P (fun q : ((OkGRC × Ctrl) × (ℕ × (Ctrl × RingElem))) × (NodeEvalState × Ctrl) =>
        encode (((q.1.1.1.val, q.1.1.2), q.1.2), q.2))
      (fun q => (((q.1.1.1.val, q.1.1.2), q.1.2), q.2)) := P.of_raw (P.input _).raw
  have hmc : P _ (fun q : ((OkGRC × Ctrl) × (ℕ × (Ctrl × RingElem))) × (NodeEvalState × Ctrl) =>
        mkGroupMaskCtx q.1.1.1.val q.2.1.2) :=
    P_mkGroupMaskCtx.pull (σ := fun q : ((OkGRC × Ctrl) × (ℕ × (Ctrl × RingElem))) × (NodeEvalState × Ctrl) =>
        (q.1.1.1, q.2.1.2)) (hq.fst.fst.fst.pair hq.snd.fst.snd)
  exact (hq.fst.fst.pair (hq.fst.snd.fst.pair (hq.fst.snd.snd.fst.pair (hq.snd.snd.pair hq.fst.snd.snd.snd)))).pair hmc

theorem P_nodePrepWrite :
    P (fun q : ((GroupRunCtx × Ctrl) × (ℕ × (Ctrl × (Ctrl × RingElem)))) × RingElem => encode q)
      (fun q =>
        let r := q.1.2.1
        let cn := q.1.2.2.1
        let cw := q.1.2.2.2.1
        let lam := q.1.2.2.2.2
        let val := q.2
        (((q.1.1, (r + 1, cw)), setSReg (setSReg (setIReg cn 2 r) 0 lam) 1 val))) := by
  have hq := P.input (fun q : ((GroupRunCtx × Ctrl) × (ℕ × (Ctrl × (Ctrl × RingElem)))) × RingElem => encode q)
  have hr := hq.fst.snd.fst
  have hcn := hq.fst.snd.snd.fst
  have hcw := hq.fst.snd.snd.snd.fst
  have hlam := hq.fst.snd.snd.snd.snd
  have hval := hq.snd
  have hcn' := P_setSReg (P_setSReg (P_setIReg hcn 2 hr) 0 hlam) 1 hval
  exact (hq.fst.fst.pair ((hr.nadd (P.const _ 1)).pair hcw)).pair hcn'

theorem P_nodeAfterWrite :
    P (fun q : ((GroupRunCtx × Ctrl) × (ℕ × Ctrl)) × Ctrl => encode q)
      (fun q : ((GroupRunCtx × Ctrl) × (ℕ × Ctrl)) × Ctrl => ((q.1.1, (q.1.2.1, (q.2, q.1.2.2))) : NodeLoopHdr)) := by
  have hq := P.input (fun q : ((GroupRunCtx × Ctrl) × (ℕ × Ctrl)) × Ctrl => encode q)
  exact hq.fst.fst.pair (hq.fst.snd.fst.pair (hq.snd.pair hq.fst.snd.snd))

theorem P_prepLagrange :
    P (fun h : NodeLoopHdr => encode h)
      (fun h => (h.1, setIReg h.2.2.1 5 h.1.1.p)) := by
  have hh := P.input (fun h : NodeLoopHdr => encode h)
  have gp := grc_proj_P hh.fst.fst
  exact hh.fst.pair (P_setIReg hh.snd.snd.fst 5 gp.1)

theorem P_prepLateDiv :
    P (fun q : (OkGRC × Ctrl) × Ctrl => encode ((q.1.1.val, q.1.2), q.2))
      (fun q =>
        ((q.1.1.val, q.1.2),
         setIReg (setIReg (setIReg q.2 5 q.1.1.val.p) 6 (q.1.1.val.p ^ q.1.1.val.e_w)) 7 q.1.1.val.dInv)) := by
  have hq : P (fun q : (OkGRC × Ctrl) × Ctrl => encode ((q.1.1.val, q.1.2), q.2))
      (fun q => ((q.1.1.val, q.1.2), q.2)) := P.of_raw (P.input _).raw
  have gp := grc_proj_P hq.fst.fst
  have hpad := P_okGRC_pad_len hq.fst.fst
  have hsew : Small _ (fun q : (OkGRC × Ctrl) × Ctrl => q.1.1.val.e_w) :=
    hpad.mono fun q => q.1.1.property.2.2.2.2.2.2.2.2.1
  have hpe := gp.1.npow gp.2.1 hsew
  exact hq.fst.pair (P_setIReg (P_setIReg (P_setIReg hq.snd 5 gp.1) 6 hpe) 7 gp.2.2.2.2.2.2.2.1)

/-- Accumulation loop header: `((grc, k), (c_node, c_tot))`. -/
abbrev AccLoopHdr := (GroupRunCtx × ℕ) × (Ctrl × Ctrl)

theorem P_accInit :
    P (fun q : (GroupRunCtx × Ctrl) × Ctrl => encode q)
      (fun q : (GroupRunCtx × Ctrl) × Ctrl => (((q.1.1, 0), (q.2, q.1.2)) : AccLoopHdr)) := by
  have hq := P.input (fun q : (GroupRunCtx × Ctrl) × Ctrl => encode q)
  exact (hq.fst.fst.pair (P.const _ 0)).pair (hq.snd.pair hq.fst.snd)

theorem P_accCond :
    P (fun h : AccLoopHdr => encode h)
      (fun h => (decide (h.1.2 < h.1.1.K_deg + 1), h)) := by
  have hh := P.input (fun h : AccLoopHdr => encode h)
  have gp := grc_proj_P hh.fst.fst
  exact (hh.fst.snd.nlt (gp.2.2.2.2.2.1.nadd (P.const _ 1))).pair hh

theorem P_accPrepRead :
    P (fun h : AccLoopHdr => encode h)
      (fun h => ((h.1, h.2.2), setIReg h.2.1 2 h.1.2)) := by
  have hh := P.input (fun h : AccLoopHdr => encode h)
  exact (hh.fst.pair hh.snd.snd).pair (P_setIReg hh.snd.fst 2 hh.fst.snd)

theorem P_accPrepAdd :
    P (fun q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl => encode q)
      (fun q => ((q.1.1, q.2), setSReg (setIReg q.1.2 2 q.1.1.2) 0 (getSReg q.2 0))) := by
  have hq := P.input (fun q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl => encode q)
  exact (hq.fst.fst.pair hq.snd).pair (P_setSReg (P_setIReg hq.fst.snd 2 hq.fst.fst.snd) 0 (P_getSReg hq.snd 0))

theorem P_accNext :
    P (fun q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl => encode q)
      (fun q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl => (((q.1.1.1, q.1.1.2 + 1), (q.1.2, q.2)) : AccLoopHdr)) := by
  have hq := P.input (fun q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl => encode q)
  exact (hq.fst.fst.fst.pair (hq.fst.fst.snd.nadd (P.const _ 1))).pair (hq.fst.snd.pair hq.snd)

theorem P_accFin :
    P (fun h : AccLoopHdr => encode h)
      (fun h => (h.2.2, h.1.1.p)) := by
  have hh := P.input (fun h : AccLoopHdr => encode h)
  have gp := grc_proj_P hh.fst.fst
  exact hh.snd.snd.pair gp.1

-- Compiled helper `StackVM.Machine`s for `runGroupProg`
noncomputable def grpAllocWorkM := Classical.choose (P_spaceRuns_tight P_grpAllocWork)
noncomputable def grpStartB1M := Classical.choose (P_spaceRuns_tight P_grpStartB1)
noncomputable def grpAllocNodeM := Classical.choose (P_spaceRuns_tight P_grpAllocNode)
noncomputable def nodeLoopCondM := Classical.choose (P_spaceRuns_tight P_nodeLoopCond)
noncomputable def nodePrepEvalM := Classical.choose (P_spaceRuns_tight P_nodePrepEval)
noncomputable def nodePrepMaskM := Classical.choose (P_spaceRuns_tight P_nodePrepMask)
noncomputable def nodePrepWriteM := Classical.choose (P_spaceRuns_tight P_nodePrepWrite)
noncomputable def nodeAfterWriteM := Classical.choose (P_spaceRuns_tight P_nodeAfterWrite)
noncomputable def prepLagrangeM := Classical.choose (P_spaceRuns_tight P_prepLagrange)
noncomputable def prepLateDivM := Classical.choose (P_spaceRuns_tight P_prepLateDiv)
noncomputable def accInitM := Classical.choose (P_spaceRuns_tight P_accInit)
noncomputable def accCondM := Classical.choose (P_spaceRuns_tight P_accCond)
noncomputable def accPrepReadM := Classical.choose (P_spaceRuns_tight P_accPrepRead)
noncomputable def accPrepAddM := Classical.choose (P_spaceRuns_tight P_accPrepAdd)
noncomputable def accNextM := Classical.choose (P_spaceRuns_tight P_accNext)
noncomputable def accFinM := Classical.choose (P_spaceRuns_tight P_accFin)

noncomputable def groupUnitsM := Classical.choose groupUnitsFn_nodeMemStep.rel
noncomputable def evalNodeBasesM := Classical.choose evalNodeBasesFn_realizes
noncomputable def writeLamM := Classical.choose (Realizes.runScan 11 0 2 0)
noncomputable def writeValM := Classical.choose (Realizes.runScan 11 1 2 1)
noncomputable def lagrangeM := Classical.choose (lagrangePolyVM_spec 0 1 2 3)
noncomputable def lateDivM := Classical.choose (lateDivVM_spec 2)
noncomputable def readCol2M := Classical.choose (Realizes.runScan 10 2 2 0)
noncomputable def addCol0M := Classical.choose (Realizes.runScan 12 0 2 0)

/-- One iteration body of the `r < N` node loop (as a `TwoZoneProg InnerMachine.innerMachine`). -/
noncomputable def nodeLoopBodyProg : TwoZoneProg InnerMachine.innerMachine :=
  -- 1. Hide `rs_node` onto `aux`, prepare `(nei_r, [])` and stash outer header on `aux`
  (TwoZoneProg.liftR
    (hideArrM.seq
      (nodePrepEvalM.seq
        (unpairTag.seq
          (stash.seq
            (evalNodeBasesM.seq
              (restore.seq
                (pairTag.seq
                  (nodePrepMaskM.seq
                    (unpairTag.seq stash))))))))))
  -- 2. Execute `maskLoopProg` directly on `mc_r`, producing `val_r`
  |>.seq maskLoopProg
  -- 3. Restore header, show `rs_node` from `aux`, write `lam_r` (col 0) & `val_r` (col 1) at row `r`
  |>.seq
    (TwoZoneProg.liftR
      (restore.seq
        (pairTag.seq
          (nodePrepWriteM.seq
            (showArrM.seq
              (unpairTag.seq
                (stash.seq
                  (writeLamM.seq
                    (writeValM.seq
                      (restore.seq
                        (pairTag.seq nodeAfterWriteM)))))))))))

/-- One iteration body of the `k < K_deg + 1` accumulation loop (pure `StackVM.Machine`). -/
noncomputable def accStepM : StackVM.Machine :=
  accPrepReadM.seq
    (unpairTag.seq
      (stash.seq
        (readCol2M.seq
          (restore.seq
            (pairTag.seq
              (accPrepAddM.seq
                (hideArrM.seq
                  (hideArrM.seq
                    (unpairTag.seq
                      (stash.seq
                        (addCol0M.seq
                          (restore.seq
                            (pairTag.seq
                              (accNextM.seq
                                (showArrM.seq showArrM)))))))))))))))

/-- Pure `StackVM.Machine` executing Phases 5–8 after the node loop finishes:
discard `rs_work`, run `lagrangePolyFn 0 1 2 3` + `lateDivFn 2`, accumulate `k < K_deg + 1`
into `rs_tot` col `0`, discard `rs_node`, and run 1-pass `rModPScanM` on `mem_br`. -/
noncomputable def postNodeLoopM : StackVM.Machine :=
  -- Discard `rs_work` underneath `rs_node`
  hideArrM.seq
    (stash.seq
      (discardArrayMachine.seq
        (restore.seq
          (showArrM.seq
            -- Lagrange interpolation + late division on `rs_node`
            (prepLagrangeM.seq
              (unpairTag.seq
                (stash.seq
                  (lagrangeM.seq
                    (restore.seq
                      (pairTag.seq
                        (prepLateDivM.seq
                          (unpairTag.seq
                            (stash.seq
                              (lateDivM.seq
                                (restore.seq
                                  (pairTag.seq
                                    -- Accumulate `k = 0 .. K_deg` from `rs_node` col 2 into `rs_tot` col 0
                                    (accInitM.seq
                                      ((ctrlWhile accCondM accStepM).seq
                                        -- Discard `rs_node` and run `rModPScanM` on `mem_br`
                                        (accFinM.seq
                                          (stash.seq
                                            (discardArrayMachine.seq
                                              (restore.seq
                                                (unpairTag.seq
                                                  (stash.seq
                                                    (rModPScanM.seq
                                                      (discard.seq restore))))))))))))))))))))))))))

/-- Complete single-group `TwoZoneProg InnerMachine.innerMachine` (`runGroupProg`):
transforms
  `io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ (arrayBits (rs_tot.map encode) ++ s))) u`
into
  `io ((encode c_tot').bits ++ (arrayBits (mem_br'.map encode) ++ (arrayBits (rs_tot'.map encode) ++ s))) u`
where `(c_tot', rs_tot', mem_br') = runGroupFn grc c_tot rs_tot mem_br`! -/
noncomputable def runGroupProg : TwoZoneProg InnerMachine.innerMachine :=
  -- Phases 1–3: allocate `rs_work`, run `groupUnitsFn`, allocate `rs_node`
  (TwoZoneProg.liftR
    (grpAllocWorkM.seq
      (unpairTag.seq
        (stash.seq
          (allocArrayMachine.seq
            (restore.seq
              (grpStartB1M.seq
                (unpairTag.seq
                  (stash.seq
                    (groupUnitsM.seq
                      (restore.seq
                        (pairTag.seq
                          (grpAllocNodeM.seq
                            (unpairTag.seq
                              (stash.seq
                                (allocArrayMachine.seq restore))))))))))))))))
  -- Phase 4: `r = 0 .. N - 1` node loop calling `evalNodeBasesFn` + `maskLoopProg`
  |>.seq (ctrlWhileTZ nodeLoopCondM nodeLoopBodyProg)
  -- Phases 5–8: discard `rs_work`, Lagrange, lateDiv, accumulate into `rs_tot`, restore `mem_br` mod `p`
  |>.seq (TwoZoneProg.liftR postNodeLoopM)

/-! ### Sharp Resource & Functional Specification of `runGroupProg` -/

lemma width_encode_validElem_le' {ctx : RingCtx} {a : RingElem} (hv : ValidElem ctx a) :
    (encode a).width ≤ elemWidthBound ctx :=
  width_encode_ringElem_le hv

lemma ctrlWidth_le_dunit (ctx : RingCtx) (B : ℕ) : ctrlWidthBound ctx B ≤ D_unit ctx B := by
  unfold D_unit; omega

lemma rowWidth_le_dunit (ctx : RingCtx) (B : ℕ) : rowWidthBound ctx ≤ D_unit ctx B := by
  unfold D_unit; omega

lemma elemWidth_le_dunit (ctx : RingCtx) (B : ℕ) : elemWidthBound ctx ≤ D_unit ctx B := by
  have : elemWidthBound ctx ≤ rowWidthBound ctx := by unfold rowWidthBound numSlots; omega
  have := rowWidth_le_dunit ctx B; omega

/-- Helper: validity of `setIReg` + `setSReg` + `runScanFn 11` node-row update. -/
lemma nodeRowWrite_valid {ctx_w : RingCtx} {N B_nd r : ℕ} {c_nd : Ctrl} {rs_nd : List Row}
    {lam val : RingElem}
    (hv : ValidState ctx_w N B_nd c_nd rs_nd) (hr : r ≤ B_nd)
    (hlam : ValidElem ctx_w lam) (hval : ValidElem ctx_w val) :
    let cn0 := setSReg (setSReg (setIReg c_nd 2 r) 0 lam) 1 val
    let cn1 := runScanFn 11 0 2 0 (cn0, rs_nd)
    let cn2 := runScanFn 11 1 2 1 cn1
    ValidState ctx_w N B_nd cn0 rs_nd ∧
    ValidState ctx_w N B_nd cn1.1 cn1.2 ∧
    ValidState ctx_w N B_nd cn2.1 cn2.2 := by
  have hv0 : ValidState ctx_w N B_nd (setSReg (setSReg (setIReg c_nd 2 r) 0 lam) 1 val) rs_nd :=
    ⟨validCtrl_setSReg (k := 1) (validCtrl_setSReg (k := 0)
      (validCtrl_setIReg (k := 2) hv.1 (by decide) hr) hlam) hval, hv.2⟩
  have hv1 := ValidPres.runScan 11 0 2 0 ctx_w N B_nd _ rs_nd hv0
  have hv2 := ValidPres.runScan 11 1 2 1 ctx_w N B_nd _ _ hv1
  exact ⟨hv0, hv1, hv2⟩

/-- Helper: validity of `accPolyStepFn` preserving `ValidState` on both `(c_node, rs_node)` and
`(c_tot, rs_tot)` when col `2` entries of `rs_node` at `k < L` are `ValidElem ctx_p`! -/
lemma accStep_valid {p e_w L N B_nd B_tot k : ℕ} {fRem : RingElem}
    {c_nd c_tot : Ctrl} {rs_nd rs_tot : List Row}
    (hv_nd : ValidState (p ^ (e_w + 1), fRem) N B_nd c_nd rs_nd)
    (hv_tot : ValidState (p, fRem) L B_tot c_tot rs_tot)
    (_hk_L : k < L) (hk_N : k < N) (hk_Bnd : k ≤ B_nd) (hk_Btot : k ≤ B_tot)
    (hcol2_p : ValidElem (p, fRem) (readEntry (p ^ (e_w + 1), fRem) rs_nd k 2)) :
    let res := accPolyStepFn (k, (c_nd, rs_nd), (c_tot, rs_tot))
    res.1 = k + 1 ∧
    ValidState (p ^ (e_w + 1), fRem) N B_nd res.2.1.1 res.2.1.2 ∧
    res.2.1.2 = rs_nd ∧
    ValidState (p, fRem) L B_tot res.2.2.1 res.2.2.2 ∧
    getIReg res.2.2.1 5 = getIReg c_tot 5 ∧
    getIReg res.2.2.1 9 = getIReg c_tot 9 ∧
    (∀ j < L,
      readEntry (p, fRem) res.2.2.2 j 0 =
        if j = k then rAdd p (readEntry (p, fRem) rs_tot j 0) (readEntry (p ^ (e_w + 1), fRem) rs_nd k 2)
        else readEntry (p, fRem) rs_tot j 0) ∧
    (∀ j < L, readEntry (p, fRem) res.2.2.2 j 1 = readEntry (p, fRem) rs_tot j 1) := by
  have hv_nd1 : ValidState (p ^ (e_w + 1), fRem) N B_nd (setIReg c_nd 2 k) rs_nd :=
    ⟨validCtrl_setIReg (k := 2) hv_nd.1 (by decide) hk_Bnd, hv_nd.2⟩
  have hr2_nd : getIReg (setIReg c_nd 2 k) 2 = k :=
    getIReg_set_eq hv_nd.1.2.2.2.1 (by unfold numIRegs; omega)
  have hrd_v := ValidPres.runScan 10 2 2 0 (p ^ (e_w + 1), fRem) N B_nd _ rs_nd hv_nd1
  have hrd_rows : (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).2 = rs_nd :=
    runScanFn_rows_eq (Or.inl rfl) _ _
  have hval_eq : getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0 =
      readEntry (p ^ (e_w + 1), fRem) rs_nd k 2 := by
    have h := runScanFn_readAt (a := 2) (b := 2) (c := 0) hv_nd1
      (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by rw [hr2_nd]; exact hk_N)
    rwa [hr2_nd] at h
  have hct0_v : ValidState (p, fRem) L B_tot
      (setSReg (setIReg c_tot 2 k) 0 (getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0)) rs_tot :=
    ⟨validCtrl_setSReg (k := 0) (validCtrl_setIReg (k := 2) hv_tot.1 (by decide) hk_Btot)
      (by rw [hval_eq]; exact hcol2_p), hv_tot.2⟩
  have hr2_tot : getIReg (setSReg (setIReg c_tot 2 k) 0 (getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0)) 2 = k := by
    change getIReg (setIReg c_tot 2 k) 2 = k
    exact getIReg_set_eq hv_tot.1.2.2.2.1 (by unfold numIRegs; omega)
  have hs0_tot : getSReg (setSReg (setIReg c_tot 2 k) 0 (getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0)) 0 =
      readEntry (p ^ (e_w + 1), fRem) rs_nd k 2 := by
    rw [getSReg_set_eq (by simp [setIReg, hv_tot.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega), hval_eq]
  let c_tot0 := setSReg (setIReg c_tot 2 k) 0 (getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0)
  have hct1_v := ValidPres.runScan 12 0 2 0 (p, fRem) L B_tot c_tot0 rs_tot hct0_v
  have h5_tot : getIReg (runScanFn 12 0 2 0 (c_tot0, rs_tot)).1 5 = getIReg c_tot 5 := by
    rw [runScanFn_getIReg_ne 12 0 2 0 hct0_v (by unfold numIRegs; omega) (by decide)]
    change getIReg (setIReg c_tot 2 k) 5 = getIReg c_tot 5
    exact getIReg_set_ne hv_tot.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  have h9_tot : getIReg (runScanFn 12 0 2 0 (c_tot0, rs_tot)).1 9 = getIReg c_tot 9 := by
    rw [runScanFn_getIReg_ne 12 0 2 0 hct0_v (by unfold numIRegs; omega) (by decide)]
    change getIReg (setIReg c_tot 2 k) 9 = getIReg c_tot 9
    exact getIReg_set_ne hv_tot.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  refine ⟨rfl, hrd_v, hrd_rows, hct1_v, h5_tot, h9_tot, fun j hj => ?_, fun j hj => ?_⟩
  · have h := runScanFn_readEntry_writeAddAt (a := 0) (b := 2) (c := 0) hct0_v hj
      (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
    simpa only [accPolyStepFn, hr2_tot, hs0_tot] using h
  · have h := runScanFn_readEntry_ne (op := 12) (a := 0) (b := 2) (c := 0) hct0_v hj
      (by unfold numSlots; omega) (by decide : (1 : ℕ) ≠ 0) (by omega)
    simpa only [accPolyStepFn] using h

/-- Pure validity preservation of `evalNodeBasesFn` (requiring no algebraic hypotheses). -/
lemma evalNodeBasesFn_valid {ctx : RingCtx} {L B Mlen : ℕ}
    {inp : NodeEvalInput} {st : MemState}
    (hv : ValidMemState ctx L B Mlen st) :
    let res := evalNodeBasesFn ((inp, []), st)
    res.1.1 = inp ∧
    res.1.2.length = inp.cEList.length ∧
    (∀ pr ∈ res.1.2, ValidElem ctx pr.1 ∧ ValidElem ctx pr.2) ∧
    ValidMemState ctx L B Mlen res.2 := by
  have hbody : NodeMemStep (fun q : (NodeEvalState × ℕ) × MemState =>
      doAoS (hornerEvalFn 1 2 4)
        (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
          (doAoS (hornerEvalFn 0 2 3)
            (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
              (evalBasisProdFn q))))) := by
    have hq := P.input (fun q : NodeEvalState × ℕ => encode q)
    have hlamP : P (fun q : NodeEvalState × ℕ => encode q) (fun q => q.1.1.lam) :=
      P.of_raw hq.fst.fst.raw.left.right.left
    exact (((nodeMemStep_evalBasisProd.pipe (NodeMemStep.sr 2 hlamP)).pipe
      (NodeMemStep.aos (aos59_hornerEval 0 2 3) (realizes_hornerEval 0 2 3) (by decide))).pipe
      (NodeMemStep.sr 2 hlamP)).pipe
      (NodeMemStep.aos (aos59_hornerEval 1 2 4) (realizes_hornerEval 1 2 4) (by decide))
  have hbody_fst : ∀ q st0,
      (doAoS (hornerEvalFn 1 2 4)
        (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
          (doAoS (hornerEvalFn 0 2 3)
            (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
              (evalBasisProdFn (q, st0)))))).1 = q := by
    intro q st0
    change (evalBasisProdFn (q, st0)).1 = q
    unfold evalBasisProdFn; dsimp only
    have hstep_fst : ∀ (r : ((NodeEvalState × ℕ) × ℕ) × MemState), (evalBasisUnitStepFn r).1.1 = r.1.1 := fun r => by
      have haos_fst : ∀ {α : Type} (f : Ctrl × List Row → Ctrl × List Row) (p : α × MemState), (doAoS f p).1 = p.1 :=
        fun _ _ => rfl
      have hld_fst : ∀ {α : Type} (col : ℕ) (sf : α → ℕ) (p : α × MemState), (loadMemToColFn col sf p).1 = p.1 :=
        fun _ _ _ => rfl
      have hbp_fst : ∀ {α : Type} (eFn : α → ℕ) (p : α × MemState), (binPowColFn eFn p).1 = p.1 := by
        intro α eFn p
        unfold binPowColFn
        have hs1 : ∀ (q : (α × ℕ) × MemState), (binPowColStepFn q).1.1 = q.1.1 := fun q => by
          unfold binPowColStepFn; dsimp only
          change (if q.1.2 % 2 = 1 then _ else q).1.1 = q.1.1
          split_ifs <;> rfl
        have hiter : ∀ k (q : (α × ℕ) × MemState), (binPowColStepFn^[k] q).1.1 = q.1.1 := by
          intro k q; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', hs1]; exact ih
        exact hiter _ _
      unfold evalBasisUnitStepFn; dsimp only
      rw [haos_fst, haos_fst, hbp_fst, hld_fst, haos_fst, haos_fst, hbp_fst, hld_fst]
    have hf : ∀ n (st1 : MemState), (evalBasisUnitStepFn^[n] ((q, 0), st1)).1.1 = q := by
      intro n st1; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hstep_fst]; exact ih
    exact hf _ _
  have hiter : ∀ j ≤ inp.cEList.length,
      let res := evalSingleBasisFn^[j] (((inp, []), 0), st)
      res.1.1.1 = inp ∧ res.1.2 = j ∧ res.1.1.2.length = j ∧
      (∀ pr ∈ res.1.1.2, ValidElem ctx pr.1 ∧ ValidElem ctx pr.2) ∧
      ValidMemState ctx L B Mlen res.2 := by
    intro j hj; induction j with
    | zero => exact ⟨rfl, rfl, rfl, by simp, hv⟩
    | succ j ih =>
      obtain ⟨hinp_j, hb_j, hlen_j, hpr_j, hv_j⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : evalSingleBasisFn^[j] (((inp, []), 0), st) with ⟨⟨⟨inp_j, pairs_j⟩, b_j⟩, st_j⟩
      rw [heq] at hinp_j hb_j hlen_j hpr_j hv_j
      dsimp only at hinp_j hb_j hlen_j hpr_j hv_j; subst inp_j; subst b_j
      have hvp := (hbody.vp ctx L B Mlen (encode ((inp, pairs_j), j)).width ((inp, pairs_j), j) st_j hv_j le_rfl).1
      set p1 := doAoS (hornerEvalFn 1 2 4)
        (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
          (doAoS (hornerEvalFn 0 2 3)
            (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
              (evalBasisProdFn (((inp, pairs_j), j), st_j)))))
      have hp1_fst : p1.1 = ((inp, pairs_j), j) := hbody_fst ((inp, pairs_j), j) st_j
      have hp1_ctx : p1.2.1.1 = ctx := hvp.1.1.1
      have hMpos : 0 < ctx.1 := hvp.1.1.2.1.1
      have hstep_unfold : evalSingleBasisFn (((inp, pairs_j), j), st_j) =
          (((p1.1.1.1, p1.1.1.2 ++ [(rMulSafe p1.2.1.1.1 p1.2.1.1.2 (getSReg p1.2.1 3)
              (rPow p1.2.1.1.1 p1.2.1.1.2
                (if 0 ≤ p1.1.1.1.cEList.getD p1.1.2 0 then rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lam
                 else rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lamInv)
                (p1.1.1.1.cEList.getD p1.1.2 0).natAbs),
            rMulSafe p1.2.1.1.1 p1.2.1.1.2 (getSReg p1.2.1 4)
              (rPow p1.2.1.1.1 p1.2.1.1.2
                (if 0 ≤ p1.1.1.1.cEList.getD p1.1.2 0 then rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lamInv
                 else rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lam)
                (p1.1.1.1.cEList.getD p1.1.2 0).natAbs))]),
            min (p1.1.2 + 1) p1.1.1.1.cEList.length), p1.2) := rfl
      dsimp only; rw [hstep_unfold]
      refine ⟨by rw [hp1_fst], by rw [hp1_fst]; exact Nat.min_eq_left hj,
        by rw [hp1_fst]; simp [hlen_j], ?_, hvp⟩
      intro pr hpr
      rw [hp1_fst] at hpr
      simp only [List.mem_append, List.mem_singleton] at hpr
      rcases hpr with hpr | rfl
      · exact hpr_j pr hpr
      · rw [hp1_ctx]; exact ⟨rMulSafe_valid hMpos _ _, rMulSafe_valid hMpos _ _⟩
  have hfin := hiter inp.cEList.length le_rfl
  exact ⟨hfin.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2⟩

/-- Pure validity of `lateDivFn` output entries over `ctx_p = (p, fRem)` (requiring no prime/field hypotheses). -/
lemma lateDivFn_readEntry_valid_p {p e_w dInv src N B : ℕ} {fRem : RingElem} {c : Ctrl} {rs : List Row}
    (hp : 0 < p) (hv : ValidState (p ^ (e_w + 1), fRem) N B c rs)
    (hsrc : src < numSlots) (hp_reg : getIReg c 5 = p) (hpe_reg : getIReg c 6 = p ^ e_w)
    (hd_reg : getIReg c 7 = dInv) {j : ℕ} (hj : j < N) :
    ValidElem (p, fRem) (readEntry (p ^ (e_w + 1), fRem) (lateDivFn src (c, rs)).2 j src) := by
  have hp_le : p ≤ p ^ (e_w + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) p
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (lateDivFn src (c, rs)).2.length := by
    rw [lateDivFn, runScanFn, scanList_length]; exact hjr
  have hpre := scanList_runScan_prefix (op := 16) (a := src) (b := 0) (c := 0) hv j (Nat.le_of_lt hj)
  have halen : src < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact hsrc
  have hrow_eq : readEntry (p ^ (e_w + 1), fRem) (lateDivFn src (c, rs)).2 j src =
      rLateDiv p (p ^ e_w) dInv (readEntry (p ^ (e_w + 1), fRem) rs j src) := by
    unfold readEntry
    rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]
    simp only [lateDivFn, runScanFn]
    rw [scanList_getElem _ _ rs hjr]
    simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1,
      hpre.2.2 5 (by unfold numIRegs; omega) (by decide),
      hpre.2.2 6 (by unfold numIRegs; omega) (by decide),
      hpre.2.2 7 (by unfold numIRegs; omega) (by decide),
      hp_reg, hpe_reg, hd_reg, modSafe_eq hp, modSafe_eq hv.1.2.1.1]
    have hval := rLateDiv_valid (ctx := (p ^ (e_w + 1), fRem)) hp hp_le (p ^ e_w) dInv
      (getSlot_valid hv.1.2.1.1 (hv.2.2 _ (List.getElem_mem hjr)) src).1
    refine List.ext_getElem (by simp [rModP]) fun k hk _ => ?_
    simp only [rModP, List.getElem_map]
    exact Nat.mod_eq_of_lt (hval.2 _ (List.getElem_mem (by simpa [rModP] using hk)))
  rw [hrow_eq]
  have hlen : (readEntry (p ^ (e_w + 1), fRem) rs j src).length = fRem.length :=
    (readEntry_valid hv hj src).1
  exact rLateDiv_valid (ctx := (p, fRem)) hp le_rfl (p ^ e_w) dInv hlen

lemma seq_S {M₁ M₂ : StackVM.Machine} {a b c : StackVM.Store} {t₁ t₂ S : ℕ}
    (h₁ : SpaceRuns M₁ a b t₁ S) (h₂ : SpaceRuns M₂ b c t₂ S) :
    SpaceRuns (M₁.seq M₂) a c (t₁ + t₂) S :=
  (seq_space h₁ h₂).mono le_rfl (max_le le_rfl le_rfl)

lemma to_S (S' : ℕ) {M : StackVM.Machine} {a b : StackVM.Store} {t S : ℕ}
    (h : SpaceRuns M a b t S) (hS : S ≤ S') : SpaceRuns M a b t S' :=
  h.mono le_rfl hS

lemma max_add_eq (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
lemma add_max_eq (a b c : ℕ) : a + max b c = max (a + b) (a + c) := by omega


end GroupProg

/-! ## Section 4: Exact Algebraic Recovery (`runGroupFn_agrees`) -/

section GroupAgreement

private lemma evalColSeries_eq_polyToTrunc {p K : ℕ} {fRem : RingElem} {rs : List Row}
    {P : (AdjoinRoot (ctxPoly p fRem))[X]}
    (hcoeff : ∀ k : Fin (K + 1), evalElem (ctxPoly p fRem) (readEntry (p, fRem) rs k.val 0) = P.coeff k.val) :
    evalColSeries (ctxPoly p fRem) (p, fRem) 0 K rs = polyToTrunc K P := by
  funext k
  exact hcoeff k

set_option maxHeartbeats 1600000 in
/-- **Exact Single-Group Algebraic Recovery Theorem (`runGroupFn_agrees`)**:
Given a valid `(p, fRem)` memory state holding the Stage A reverted unit series in slots
`< branchWorkSlots s` and a `GroupRunCtx` matching `G = grc.gd.toSpec`, `runGroupFn`:
1. Returns a valid `(p, fRem)` memory state `(c_tot', rs_tot', mem_br')` with `ctrlMemCap c_tot' = ctrlMemCap c_tot`.
2. Preserves ALL Stage A memory slots `< branchWorkSlots s` in `mem_br'`.
3. Preserves column `1` (`totalJet`) of `rs_tot'`.
4. Adds `polyToTrunc K_deg (PowerSeries.trunc (K_deg + 1) ((groupCanonicalSeries ...).map (reduce hlift)))`
   EXACTLY into column `0` (`recSum`) of `rs_tot'`! -/
theorem runGroupFn_agrees
    {B_tot Mlen_br D' E_max U V : ℕ}
    (grc : GroupRunCtx) (hok : grc.Ok)
    [Fact grc.p.Prime]
    [Fact (Irreducible (ctxPoly grc.p grc.fRem))]
    (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
    (hv : ValidMemState (grc.p, grc.fRem) (grc.K_deg + 1) B_tot Mlen_br (c_tot, rs_tot, mem_br))
    (hK_Btot : grc.K_deg ≤ B_tot)
    (hMlen : totalBranchSlots grc.s * (grc.K_deg + 1) ≤ Mlen_br)
    (hcap : totalBranchSlots grc.s * (grc.K_deg + 1) ≤ ctrlMemCap c_tot)
    (hN_lt_q : grc.N < grc.p ^ grc.m)
    -- `GroupUnitsInput` & `GroupSpec` parameters
    (hgui_p : grc.gui.p = grc.p) (hgui_s : grc.gui.s = grc.s) (hgui_bx : grc.gui.bx.length = grc.s)
    (hcodes_lt : ∀ c ∈ grc.gd.σCodes, c < grc.gd.g + 2)
    (hg_pos : 1 ≤ grc.gd.g) (hA_pos : 1 ≤ grc.gd.A) (hA_even : Even grc.gd.A)
    (hb_pos : ∀ ν : Fin grc.gd.toSpec.σ.length, 0 < grc.gd.toSpec.b_cone.getD ν.val 1)
    (hb_le : ∀ ν : Fin grc.gd.toSpec.σ.length, (grc.gd.toSpec.b_cone.getD ν.val 1) ^ 2 ≤ grc.K_deg)
    (hV_top : SphereGroupBridge.sphereVTop grc.gd.A grc.gd.g grc.K_deg grc.gd.toSpec.numCoords ≤ grc.gd.V_top)
    (hK_gd : grc.gd.K_deg = grc.K_deg)
    (hDw : (SphereGroupBridge.computedClearedShellWeights grc.gd.A (SphereGroupBridge.groupActive grc.gd.toSpec)).totalDen (2 * grc.gd.g) 0 =
      grc.p ^ grc.e_w * D')
    (hD' : ¬ grc.p ∣ D')
    (hdInv : (D' : ZMod grc.p) * (grc.dInv : ZMod grc.p) = 1)
    (hU : grc.K_deg < ECIdentity.Boxes.tri (U + 1))
    (hV : ∀ ν : Fin grc.gd.toSpec.σ.length, grc.gd.toSpec.b_cone.getD ν.val 1 * (U + 1) + grc.K_deg + 1 ≤ V)
    -- Affine/exponent forms and `expCols` / `cEList` match
    (ordVecs : Fin grc.gd.toSpec.h₀ → Fin grc.s → AffForm)
    (quotVecs : Fin grc.gd.toSpec.σ.length → ℕ × (Fin grc.s → AffForm))
    (ordF : Fin grc.gd.toSpec.h₀ → (Fin grc.gd.toSpec.k₀ → ℤ) → (Fin grc.s → ℤ))
    (quotF : Fin grc.gd.toSpec.σ.length → (Fin grc.gd.toSpec.k₀ → ℤ) → (Fin grc.s → ℤ))
    (hordF : ∀ μ z i, (ordVecs μ i).evalZ grc.gd.toSpec.dim z =
      ordF μ (fun k => z ⟨k.val, grc.gd.toSpec.sphereVar_lt k.isLt⟩) i)
    (hquotF_b : ∀ ν, (quotVecs ν).1 = grc.gd.toSpec.b_cone.getD ν.val 1)
    (hquotF_v : ∀ ν z i, ((quotVecs ν).2 i).evalZ grc.gd.toSpec.dim z =
      quotF ν (fun k => z ⟨k.val, grc.gd.toSpec.sphereVar_lt k.isLt⟩) i)
    (hexpCols : grc.expCols = (groupUnitExpQFs grc.gd.toSpec ordVecs quotVecs).map (quadBasisCoeffs grc.gd.toSpec.dim))
    (hcEList : grc.cEList = quadBasisCoeffs grc.gd.toSpec.dim (groupTExpQF grc.gd.toSpec))
    (hE_max : ∀ z ∈ groupActiveDom grc.gd.toSpec (grc.p ^ (grc.e_w + 1)),
      ((groupTExpQF grc.gd.toSpec).evalZ grc.gd.toSpec.dim z).toNat ≤ E_max)
    (hN_deg : E_max + 3 * grc.K_deg * (univBasisQF grc.gd.toSpec.dim).length *
      ((max (grc.gd.toSpec.boundC (grc.p ^ (grc.e_w + 1))) 1) ^ 2 + 1) < grc.N)
    -- `MaskCtx.Ok` at each node `r < N`
    (hMaskOk : ∀ r < grc.N,
      let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
      let st_b1 := (groupUnitsFn (grc.gui, (liftCtxCtrl ctx_w.1 c_tot, List.replicate (grc.K_deg + 1) (mkZeroRow ctx_w), mem_br))).2
      let st_r := ((nodeEvalWriteStepFn grc)^[r] (0, (mkInitCtrl ctx_w grc.N grc.p 0, List.replicate grc.N (mkZeroRow ctx_w)), st_b1)).2.2
      (mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_r)).1.2).Ok)
    -- Stage A unit series in `mem_br` over `(p, fRem)` and scalar bases in `grc.gui`
    (g_u lam_u : (PowerSeries (AdjoinRoot (ctxPoly grc.p grc.fRem)))ˣ)
    (U_u Ax_u bx_u : Fin grc.s → (PowerSeries (AdjoinRoot (ctxPoly grc.p grc.fRem)))ˣ)
    (Ay_u by_u : Fin grc.s → Fin grc.s → (PowerSeries (AdjoinRoot (ctxPoly grc.p grc.fRem)))ˣ)
    (hg_mem : memSeriesTrunc (grc.p, grc.fRem) grc.K_deg bwRevG mem_br = truncSeries grc.K_deg g_u.val)
    (hlam_mem : memSeriesTrunc (grc.p, grc.fRem) grc.K_deg bwRevLam mem_br = truncSeries grc.K_deg lam_u.val)
    (hU_mem : ∀ i : Fin grc.s,
      memSeriesTrunc (grc.p, grc.fRem) grc.K_deg (bwRevU grc.s i.val) mem_br = truncSeries grc.K_deg (U_u i).val)
    (hAx_mem : ∀ i : Fin grc.s,
      memSeriesTrunc (grc.p, grc.fRem) grc.K_deg (bwRevAx grc.s i.val) mem_br = truncSeries grc.K_deg (Ax_u i).val)
    (hAy_mem : ∀ i j : Fin grc.s, i < j →
      memSeriesTrunc (grc.p, grc.fRem) grc.K_deg (bwRevAy grc.s i.val j.val) mem_br = truncSeries grc.K_deg (Ay_u i j).val)
    (hbx_val : ∀ i : Fin grc.s, ValidElem (grc.p, grc.fRem) (grc.gui.bx.getD i.val []) ∧
      seriesConst (evalElem (ctxPoly grc.p grc.fRem) (grc.gui.bx.getD i.val [])) = truncSeries grc.K_deg (bx_u i).val)
    (hby_val : ∀ i j : Fin grc.s, i < j →
      ValidElem (grc.p, grc.fRem) ((grc.gui.byMat.getD i.val []).getD j.val []) ∧
      seriesConst (evalElem (ctxPoly grc.p grc.fRem) ((grc.gui.byMat.getD i.val []).getD j.val [])) =
        truncSeries grc.K_deg (by_u i j).val) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let f_p := ctxPoly grc.p grc.fRem
    let fLift := ctxPoly (grc.p ^ (grc.e_w + 1)) grc.fRem
    let hfLift : fLift.Monic := ctxPoly_monic (grc.p ^ (grc.e_w + 1)) grc.fRem
    let hlift : fLift.map (redCoeff grc.p grc.e_w) = f_p := ctxPoly_map_redCoeff_of_lt hok.2.2.2.2.2.2.1
    let g_L := liftUnitSeries (K := grc.K_deg) hfLift hlift g_u
    let lam_L := liftUnitSeries (K := grc.K_deg) hfLift hlift lam_u
    let U_L := fun i => liftUnitSeries (K := grc.K_deg) hfLift hlift (U_u i)
    let Ax_L := fun i => liftUnitSeries (K := grc.K_deg) hfLift hlift (Ax_u i)
    let Ay_L := fun i j => liftUnitSeries (K := grc.K_deg) hfLift hlift (Ay_u i j)
    let bx_L := fun i => liftUnitSeries (K := grc.K_deg) hfLift hlift (bx_u i)
    let by_L := fun i j => liftUnitSeries (K := grc.K_deg) hfLift hlift (by_u i j)
    let H_can := groupCanonicalSeries grc.gd.toSpec U V ordF quotF g_L lam_L U_L Ax_L bx_L Ay_L by_L
    let res := runGroupFn grc c_tot rs_tot mem_br
    ValidMemState ctx_p (grc.K_deg + 1) B_tot Mlen_br (res.1, res.2.1, res.2.2) ∧
    ctrlMemCap res.1 = ctrlMemCap c_tot ∧
    (∀ sl < branchWorkSlots grc.s,
      memSeriesTrunc ctx_p grc.K_deg sl res.2.2 = memSeriesTrunc ctx_p grc.K_deg sl mem_br) ∧
    evalColSeries f_p ctx_p 1 grc.K_deg res.2.1 = evalColSeries f_p ctx_p 1 grc.K_deg rs_tot ∧
    evalColSeries f_p ctx_p 0 grc.K_deg res.2.1 =
      seriesAdd (evalColSeries f_p ctx_p 0 grc.K_deg rs_tot)
        (polyToTrunc grc.K_deg (PowerSeries.trunc (grc.K_deg + 1) (H_can.map (reduce hlift)))) := by
  intro ctx_p f_p fLift hfLift hlift g_L lam_L U_L Ax_L Ay_L bx_L by_L H_can res
  let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  let L := grc.K_deg + 1
  let N := grc.N
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  let G := grc.gd.toSpec
  have hp_prime : grc.p.Prime := Fact.out
  have hp_pos : 0 < grc.p := hp_prime.pos
  haveI : NeZero grc.p := ⟨hp_prime.ne_zero⟩
  haveI : Nontrivial (ZMod grc.p) := inferInstance
  have hm_pos : 0 < grc.fRem.length := by rw [hok.2.2.2.2.2.1]; exact hok.2.1
  have hdeg_f : f_p.natDegree = grc.m := by
    rw [← hok.2.2.2.2.2.1]; exact ctxPoly_natDegree grc.fRem
  have hf_lt : ∀ x ∈ grc.fRem, x < grc.p := hok.2.2.2.2.2.2.1
  have hctx_w : ValidRingCtx ctx_w := validRingCtx_lift hv.1.1.2.1
  have hM0_pos : 0 < ctx_w.1 := hctx_w.1
  -- Step 1: Lifted `groupUnitsFn_spec`
  let c_work0 := liftCtxCtrl ctx_w.1 c_tot
  let rs_work0 := List.replicate L (mkZeroRow ctx_w)
  have hv_w0 : ValidMemState ctx_w L B_tot Mlen_br (c_work0, rs_work0, mem_br) := by
    have hvl := validMemState_liftCtx (e := grc.e_w) hv
    exact ⟨⟨hvl.1.1, by simp [rs_work0], fun r hr => by
        rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩,
      hvl.2.1, hvl.2.2.1, hvl.2.2.2⟩
  have hcap_w0 : ctrlMemCap c_work0 = ctrlMemCap c_tot := rfl
  have hbx_lift : ∀ i : Fin grc.s, ValidElem ctx_w (grc.gui.bx.getD i.val []) ∧
      seriesConst (evalElem fLift (grc.gui.bx.getD i.val [])) = truncSeries grc.K_deg (bx_L i).val := fun i => by
    obtain ⟨hbv, hbe⟩ := hbx_val i
    refine ⟨validElem_lift hbv, ?_⟩
    have hval : (bx_L i).val = liftTruncToSeries hfLift hlift (truncSeries grc.K_deg (bx_u i).val) := by
      unfold bx_L liftUnitSeries; exact IsUnit.unit_spec _
    rw [hval, ← hbe]; unfold liftTruncToSeries; funext k
    simp only [truncSeries, PowerSeries.coeff_mk, coeffOrZero, k.isLt, ↓reduceDIte, ChartSeedLinear.liftTrunc, seriesConst]
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0, if_pos hk0]; exact evalElem_lift_eq_liftElem hf_lt hbv
    · rw [if_neg hk0, if_neg hk0]
      have h0 : (0 : LiftedRing grc.p grc.e_w fLift) = liftElem hfLift hlift 0 := by
        unfold liftElem canonicalLift; simp
      exact h0
  have hby_lift : ∀ i j : Fin grc.s, i < j → ValidElem ctx_w ((grc.gui.byMat.getD i.val []).getD j.val []) ∧
      seriesConst (evalElem fLift ((grc.gui.byMat.getD i.val []).getD j.val [])) = truncSeries grc.K_deg (by_L i j).val :=
    fun i j hij => by
    obtain ⟨hbv, hbe⟩ := hby_val i j hij
    refine ⟨validElem_lift hbv, ?_⟩
    have hval : (by_L i j).val = liftTruncToSeries hfLift hlift (truncSeries grc.K_deg (by_u i j).val) := by
      unfold by_L liftUnitSeries; exact IsUnit.unit_spec _
    rw [hval, ← hbe]; unfold liftTruncToSeries; funext k
    simp only [truncSeries, PowerSeries.coeff_mk, coeffOrZero, k.isLt, ↓reduceDIte, ChartSeedLinear.liftTrunc, seriesConst]
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0, if_pos hk0]; exact evalElem_lift_eq_liftElem hf_lt hbv
    · rw [if_neg hk0, if_neg hk0]
      have h0 : (0 : LiftedRing grc.p grc.e_w fLift) = liftElem hfLift hlift 0 := by
        unfold liftElem canonicalLift; simp
      exact h0
  have hb1_sp := groupUnitsFn_spec (p := grc.p) (e_w := grc.e_w) (s := grc.s) (K := grc.K_deg)
    hm_pos hf_lt grc.gui hgui_p hgui_s hgui_bx hv_w0 hMlen (hcap_w0 ▸ hcap)
    g_L lam_L U_L Ax_L bx_L Ay_L by_L
    (memSeriesTrunc_lift_eq_liftUnitSeries hf_lt hv.2.2.1 g_u hg_mem)
    (memSeriesTrunc_lift_eq_liftUnitSeries hf_lt hv.2.2.1 lam_u hlam_mem)
    (fun i => memSeriesTrunc_lift_eq_liftUnitSeries hf_lt hv.2.2.1 (U_u i) (hU_mem i))
    (fun i => memSeriesTrunc_lift_eq_liftUnitSeries hf_lt hv.2.2.1 (Ax_u i) (hAx_mem i))
    (fun i j hij => memSeriesTrunc_lift_eq_liftUnitSeries hf_lt hv.2.2.1 (Ay_u i j) (hAy_mem i j hij))
    hbx_lift hby_lift
  set st_b1 := (groupUnitsFn (grc.gui, (c_work0, rs_work0, mem_br))).2
  obtain ⟨_, hv_b1, hcap_b1, hbw_b1, hgu_b1⟩ := hb1_sp
  rw [hcap_w0] at hcap_b1
  -- Construct the `LiftedGroupSpec` for `G`
  let lamFn : Fin N → LiftedRing grc.p grc.e_w fLift := fun r =>
    nodeElem fLift grc.m r.val
  have hlam_inj : Function.Injective (fun r : Fin N => reduce hlift (lamFn r)) :=
    nodeElem_reduce_inj hlift (Fact.out : Irreducible f_p).ne_zero hdeg_f hN_lt_q
  let LGS : LiftedGroupSpec hdeg_f G.K_deg (H_can.map (reduce hlift)) :=
    sphereGroup_liftedSpec hdeg_f hfLift hlift G hg_pos hA_pos hA_even (by rw [show G.K_deg = grc.K_deg from hK_gd]; exact hok.2.2.2.1)
      hb_pos (by simpa only [show G.K_deg = grc.K_deg from hK_gd] using hb_le)
      (by rw [show G.K_deg = grc.K_deg from hK_gd]; exact hV_top)
      hDw hD' lamFn hlam_inj
      (by simpa only [show G.K_deg = grc.K_deg from hK_gd] using hU)
      (by simpa only [show G.K_deg = grc.K_deg from hK_gd] using hV)
      ordVecs quotVecs ordF quotF hordF hquotF_b hquotF_v g_L lam_L U_L Ax_L bx_L Ay_L by_L hE_max
      (by simpa only [show G.K_deg = grc.K_deg from hK_gd] using hN_deg)
  -- Step 2: Node loop invariant showing col 0 holds `lamFn r` and col 1 holds `LGS.nodeValues r`!
  let c_node0 := mkInitCtrl ctx_w N grc.p 0
  let rs_node0 := List.replicate N (mkZeroRow ctx_w)
  have hv_nd0 : ValidState ctx_w N B_nd c_node0 rs_node0 :=
    ⟨validCtrl_mkInitCtrl hctx_w (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (Nat.zero_le _),
     by simp [rs_node0], fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩
  let ndAt : ℕ → ℕ × (Ctrl × List Row) × MemState := fun r =>
    (nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)
  have hfl_eq : NodeTypes.fLiftPoly ctx_w.1 grc.fRem = fLift := OuterNodeEvalVM.fLiftPoly_eq_ctxPoly ctx_w.1 grc.fRem
  have hnd_alg : ∀ r ≤ N,
      (ndAt r).1 = r ∧
      ValidState ctx_w N B_nd (ndAt r).2.1.1 (ndAt r).2.1.2 ∧
      ValidMemState ctx_w L B_tot Mlen_br (ndAt r).2.2 ∧
      (ndAt r).2.2.2.2 = st_b1.2.2 ∧
      ctrlMemCap (ndAt r).2.2.1 = ctrlMemCap c_tot ∧
      (∀ i : Fin N, i.val < r →
        evalElem fLift (readEntry ctx_w (ndAt r).2.1.2 i.val 0) = lamFn i ∧
        evalElem fLift (readEntry ctx_w (ndAt r).2.1.2 i.val 1) = LGS.nodeValues i) := by
    intro r hr; induction r with
    | zero => exact ⟨rfl, hv_nd0, hv_b1, rfl, hcap_b1, fun _ hi => by omega⟩
    | succ r ih =>
      obtain ⟨hr1, hv_ndr, hv_wkr, hmem_r, hcap_r, hprev⟩ := ih (by omega)
      have hstep : ndAt (r + 1) = nodeEvalWriteStepFn grc (ndAt r) := Function.iterate_succ_apply' _ _ _
      rw [hstep]; unfold nodeEvalWriteStepFn; rw [hr1]; dsimp only
      let rF : Fin N := ⟨r, hr⟩
      set nei := mkGroupNodeEvalInput grc r
      have hlam_v : ValidElem ctx_w nei.lam :=
        ⟨by rw [show nei.lam = nodeDigits grc.p grc.m r from rfl, nodeDigits_length]; exact hok.2.2.2.2.2.1.symm,
         fun x hx => nodeDigits_lt_pow hp_pos x hx⟩
      have hlamInv_v : ValidElem ctx_w nei.lamInv := rHenselInv_valid hM0_pos grc.p nei.lam
      have hlam_u : IsUnit (lamFn rF) :=
        nodeElem_isUnit hfLift hlift hdeg_f (by omega)
      let lamU : (LiftedRing grc.p grc.e_w fLift)ˣ := hlam_u.unit
      have hlam_eq : evalElem fLift nei.lam = lamU.val := by
        change evalElem fLift (nodeDigits grc.p grc.m r) = (hlam_u.unit : LiftedRing grc.p grc.e_w fLift)
        rw [IsUnit.unit_spec]
        unfold lamFn nodeElem evalElem
        rw [listToPolyZMod_eq_evalPoly]
      have hlamInv_eq : evalElem fLift nei.lamInv = (lamU⁻¹).val := by
        have hred_ne : reduce (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem) (evalElem fLift nei.lam) ≠ 0 := by
          have hred := nodeElem_reduce_ne_zero hlift (Fact.out : Irreducible f_p).ne_zero hdeg_f (by omega : r + 1 < grc.p ^ grc.m)
          have h1 : evalElem fLift nei.lam = nodeElem fLift grc.m r := by
            unfold nei mkGroupNodeEvalInput nodeElem evalElem; dsimp only; rw [listToPolyZMod_eq_evalPoly]
          rw [h1]
          have hmod_eq : rModP grc.p grc.fRem = grc.fRem := rModP_eq_self hf_lt
          intro hz
          apply hred
          -- `ctxPoly_map_redCoeff` and `hlift` differ only by `rModP_eq_self hf_lt`
          have hcast : ∀ (f1 f2 : (ZMod grc.p)[X]) (h12 : f1 = f2) (hA : fLift.map (redCoeff grc.p grc.e_w) = f1)
              (hB : fLift.map (redCoeff grc.p grc.e_w) = f2) (x : LiftedRing grc.p grc.e_w fLift),
              reduce hA x = 0 → reduce hB x = 0 := by
            intro f1 f2 h12; subst h12; intro _ _ _ hx; exact hx
          exact hcast _ _ (congrArg (ctxPoly grc.p) hmod_eq) _ hlift _ hz
        haveI : Fact (Irreducible (ctxPoly grc.p (rModP grc.p grc.fRem))) := by
          rw [rModP_eq_self hf_lt]; infer_instance
        have hinv_r := evalElem_rHenselInv (p := grc.p) (e := grc.e_w) hm_pos hlam_v.1 hred_ne
        change evalElem (ctxPoly (grc.p ^ (grc.e_w + 1)) grc.fRem)
          (rHenselInv grc.p (grc.p ^ (grc.e_w + 1)) grc.fRem nei.lam) = _
        rw [hinv_r, show evalElem (ctxPoly (grc.p ^ (grc.e_w + 1)) grc.fRem) nei.lam = lamU.val from hlam_eq,
          Ring.inverse_unit]
      -- `evalNodeBasesFn_spec` gives mem/cap preservation and `pairs` validity:
      let Xr_L := fun i => bx_L i * (Ax_L i)⁻¹
      let Yr_L := fun i j => by_L i j * (Ay_L i j)⁻¹
      let uList := groupUnitList g_L lam_L U_L Xr_L Yr_L
      have hcap_u : ∀ k < nei.unitSlots.length,
          let u := nei.unitSlots.getD k 0
          (nei.slotOff + 2 * u + 2) * L ≤ Mlen_br ∧
          (nei.slotOff + 2 * u + 2) * L ≤ ctrlMemCap (ndAt r).2.2.1 := fun k hk => by
        have hu_mem : nei.unitSlots.getD k 0 ∈ groupUnitSlotList grc.s := by
          rw [List.getD_eq_getElem _ _ hk]
          have h1 : nei.unitSlots = groupUnitSlotList grc.s := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [← h1]; exact List.getElem_mem hk
        have hu_lt := groupUnitSlotList_lt grc.s _ hu_mem
        have hslot_le : nei.slotOff + 2 * nei.unitSlots.getD k 0 + 2 ≤ totalBranchSlots grc.s := by
          change branchWorkSlots grc.s + 2 * nei.unitSlots.getD k 0 + 2 ≤ branchWorkSlots grc.s + 2 * groupUnitCount grc.s
          omega
        exact ⟨le_trans (Nat.mul_le_mul_right L hslot_le) hMlen,
          by rw [hcap_r]; exact le_trans (Nat.mul_le_mul_right L hslot_le) hcap⟩
      have hunits_mem : ∀ (k : ℕ) (hk : k < uList.length),
          let u := nei.unitSlots.getD k 0
          memSeriesTrunc ctx_w grc.K_deg (nei.slotOff + 2 * u) (ndAt r).2.2.2.2 = truncSeries grc.K_deg (uList[k]'hk).val ∧
          memSeriesTrunc ctx_w grc.K_deg (nei.slotOff + 2 * u + 1) (ndAt r).2.2.2.2 = truncSeries grc.K_deg ((uList[k]'hk)⁻¹).val := by
        intro k hk
        rw [hmem_r]
        have hu_eq : nei.unitSlots = groupUnitSlotList grc.s := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        dsimp only; rw [hu_eq]
        exact hgu_b1 k hk
      have hev_sp := evalNodeBasesFn_spec hv_wkr hm_pos hlam_v hlamInv_v lamU hlam_eq hlamInv_eq uList
        (by
          have hu_eq : nei.unitSlots = groupUnitSlotList grc.s := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          dsimp only [uList]; rw [hu_eq, groupUnitList_length, groupUnitSlotList_length])
        (by
          dsimp only [nei, mkGroupNodeEvalInput, uList]; rw [hexpCols, List.length_map, groupUnitExpQFs_length, groupUnitList_length])
        hcap_u hunits_mem
      -- `maskLoopFn_agrees` + `evalNodeBasesFn_matches_sphereGroup_nodeValues`
      set pairs := (evalNodeBasesFn ((nei, []), (ndAt r).2.2)).1.2
      set mc := mkGroupMaskCtx grc pairs
      have hmc_ok : mc.Ok := hMaskOk r hr
      obtain ⟨hval_v, hval_eq⟩ := maskLoopFn_agrees mc hmc_ok hcodes_lt
      have hval_LGS : evalElem fLift (maskLoopFn mc) = LGS.nodeValues rF := by
        -- Transport `evalNodeBasesFn_matches_sphereGroup_nodeValues` across `fLiftPoly = ctxPoly`!
        have hmatch : ∀ (f1 : (ZMod ctx_w.1)[X]) (hf1 : f1 = NodeTypes.fLiftPoly ctx_w.1 grc.fRem)
            (g1 lam1 : (PowerSeries (LiftedRing grc.p grc.e_w f1))ˣ)
            (U1 Ax1 bx1 : Fin grc.s → (PowerSeries (LiftedRing grc.p grc.e_w f1))ˣ)
            (Ay1 by1 : Fin grc.s → Fin grc.s → (PowerSeries (LiftedRing grc.p grc.e_w f1))ˣ)
            (lam1_r : (LiftedRing grc.p grc.e_w f1)ˣ),
            evalElem f1 nei.lam = lam1_r.val →
            evalElem f1 nei.lamInv = (lam1_r⁻¹).val →
            (∀ (k : ℕ) (hk : k < (groupUnitList g1 lam1 U1 (fun i => bx1 i * (Ax1 i)⁻¹) (fun i j => by1 i j * (Ay1 i j)⁻¹)).length),
              let u := (groupUnitSlotList grc.s).getD k 0
              memSeriesTruncF ctx_w.1 grc.fRem f1 grc.K_deg (guPos grc.s u) (ndAt r).2.2.2.2 =
                truncSeries grc.K_deg ((groupUnitList g1 lam1 U1 (fun i => bx1 i * (Ax1 i)⁻¹) (fun i j => by1 i j * (Ay1 i j)⁻¹))[k]'hk).val ∧
              memSeriesTruncF ctx_w.1 grc.fRem f1 grc.K_deg (guNeg grc.s u) (ndAt r).2.2.2.2 =
                truncSeries grc.K_deg (((groupUnitList g1 lam1 U1 (fun i => bx1 i * (Ax1 i)⁻¹) (fun i j => by1 i j * (Ay1 i j)⁻¹))[k]'hk)⁻¹).val) →
            (∑ τ ∈ G.validTaus, evalElem f1 (nodeTargetRem (buildNodeInput G grc.p grc.e_w grc.m grc.fRem (rOne ctx_w.1 grc.m)
                (zipNodeBasePairs G.dim pairs) τ))) =
              (shiftedGroupPoly (groupActiveDom G ctx_w.1)
                (fun b => PowerSeries.trunc (G.K_deg + 1) (groupBasisUnits G ordVecs quotVecs g1 lam1 U1 Ax1 bx1 Ay1 by1 b).val)
                (fun b => PowerSeries.trunc (G.K_deg + 1) ((groupBasisUnits G ordVecs quotVecs g1 lam1 U1 Ax1 bx1 Ay1 by1 b)⁻¹).val)
                ((max (G.boundC ctx_w.1) 1) ^ 2 + 1)
                (groupSignedWeight G ctx_w.1)
                (fun z => ((groupTExpQF G).evalZ G.dim z).toNat)
                (fun z b => ((univBasisQF G.dim)[b.val]'b.isLt).evalZ G.dim z)).eval lam1_r.val := by
          intro f1 hf1 g1 lam1 U1 Ax1 bx1 Ay1 by1 lam1_r hl1 hl1i hum1
          subst hf1
          have h1 := evalNodeBasesFn_matches_sphereGroup_nodeValues
            (p := grc.p) (m := grc.m) (e_w := grc.e_w) (s := grc.s) (B := B_tot) (Mlen := Mlen_br)
            hp_prime hok.2.1 hok.2.2.2.2.2.1 (fun x hx => (hf_lt x hx).trans_le (Nat.le_self_pow (Nat.succ_ne_zero _) grc.p))
            G hg_pos (by rw [show G.K_deg = grc.K_deg from hK_gd]; exact hok.2.2.2.1)
            ordVecs quotVecs g1 lam1 U1 Ax1 bx1 Ay1 by1 lam1_r
            (constPoly := rOne ctx_w.1 grc.m)
            (by simp [rOne, rConst])
            (fun c hc => by
              have hrv : ValidElem ctx_w (rOne ctx_w.1 grc.m) := by rw [← hok.2.2.2.2.2.1]; exact rOne_valid hM0_pos
              exact hrv.2 c hc)
            (by
              rw [← evalElem_fLiftPoly_eq_toR]
              exact evalElem_rOne _ hok.2.1)
            hlam_v hlamInv_v hl1 hl1i
            (by simpa only [show G.K_deg = grc.K_deg from hK_gd] using hv_wkr)
            (fun u hu => by
              have hle : guNeg grc.s u + 1 ≤ totalBranchSlots grc.s := by unfold guNeg totalBranchSlots groupUnitSlots; omega
              rw [show G.K_deg = grc.K_deg from hK_gd]
              exact ⟨le_trans (Nat.mul_le_mul_right L hle) hMlen, by rw [hcap_r]; exact le_trans (Nat.mul_le_mul_right L hle) hcap⟩)
            (by rw [show G.K_deg = grc.K_deg from hK_gd]; exact hum1)
          have hnei_match :
              ({ slotOff := branchWorkSlots grc.s, lam := nei.lam, lamInv := nei.lamInv,
                 unitSlots := groupUnitSlotList grc.s,
                 expCols := (groupUnitExpQFs G ordVecs quotVecs).map (quadBasisCoeffs G.dim),
                 cEList := quadBasisCoeffs G.dim (groupTExpQF G) } : NodeEvalInput) = nei := by
            unfold nei mkGroupNodeEvalInput
            congr 1
            · exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
            · exact hexpCols.symm
            · exact hcEList.symm
          rw [hnei_match] at h1
          simpa only [evalElem_fLiftPoly_eq_toR] using h1
        have hbp_eq : mc.basePairs = zipNodeBasePairs G.dim pairs := by
          unfold mc mkGroupMaskCtx zipNodeBasePairs; dsimp only
          rw [hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hval_eq' : evalElem fLift (maskLoopFn mc) =
            ∑ τ ∈ G.validTaus, evalElem fLift (nodeTargetRem (buildNodeInput G grc.p grc.e_w grc.m grc.fRem
              (rOne ctx_w.1 grc.m) mc.basePairs τ)) := hval_eq
        rw [hval_eq', hbp_eq]
        have hm := hmatch fLift hfl_eq.symm g_L lam_L U_L Ax_L bx_L Ay_L by_L lamU hlam_eq hlamInv_eq
          (fun k hk => by
            have h := hunits_mem k hk
            have hu_eq : grc.unitSlots = groupUnitSlotList grc.s := hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            dsimp only [nei, mkGroupNodeEvalInput] at h
            rw [hu_eq] at h
            exact h)
        rw [hm]
        unfold LGS LiftedGroupSpec.nodeValues sphereGroup_liftedSpec
        dsimp only
        have hlam_val : lamU.val = lamFn rF := IsUnit.unit_spec hlam_u
        rw [hlam_val]
        have hV1 : (fun b : Fin (univBasisQF G.dim).length =>
            PowerSeries.trunc (G.K_deg + 1) ((groupBasisUnits G ordVecs quotVecs g_L lam_L U_L Ax_L bx_L Ay_L by_L b ^ (1 : ℤ) :
              (PowerSeries (LiftedRing grc.p grc.e_w fLift))ˣ) : PowerSeries (LiftedRing grc.p grc.e_w fLift))) =
            fun b => PowerSeries.trunc (G.K_deg + 1) (groupBasisUnits G ordVecs quotVecs g_L lam_L U_L Ax_L bx_L Ay_L by_L b).val := by
          funext b; simp
        have hV2 : (fun b : Fin (univBasisQF G.dim).length =>
            PowerSeries.trunc (G.K_deg + 1) ((groupBasisUnits G ordVecs quotVecs g_L lam_L U_L Ax_L bx_L Ay_L by_L b ^ (-(1 : ℤ)) :
              (PowerSeries (LiftedRing grc.p grc.e_w fLift))ˣ) : PowerSeries (LiftedRing grc.p grc.e_w fLift))) =
            fun b => PowerSeries.trunc (G.K_deg + 1) ((groupBasisUnits G ordVecs quotVecs g_L lam_L U_L Ax_L bx_L Ay_L by_L b)⁻¹).val := by
          funext b; simp
        rw [hV1, hV2]
      -- Now verify the two `runScanFn 11` writes on `(c_nd, rs_nd)`!
      set cn0 := setSReg (setSReg (setIReg (ndAt r).2.1.1 2 r) 0 nei.lam) 1 (maskLoopFn mc)
      have hwr := nodeRowWrite_valid hv_ndr (le_trans (Nat.le_of_succ_le hr) (le_max_left _ _)) hlam_v hval_v
      have hr2_0 : getIReg cn0 2 = r := getIReg_set_eq hv_ndr.1.2.2.2.1 (by unfold numIRegs; omega)
      have hs0_0 : getSReg cn0 0 = nei.lam := by
        dsimp only [cn0]
        rw [getSReg_set_ne (by simp [setSReg, setIReg, hv_ndr.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega) (by decide),
            getSReg_set_eq (by simp [setIReg, hv_ndr.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega)]
      have hs1_0 : getSReg cn0 1 = maskLoopFn mc :=
        getSReg_set_eq (by simp [setSReg, setIReg, hv_ndr.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega)
      have hr2_1 : getIReg (runScanFn 11 0 2 0 (cn0, (ndAt r).2.1.2)).1 2 = r :=
        (runScanFn_getIReg_ne 11 0 2 0 hwr.1 (by unfold numIRegs; omega) (by decide)).trans hr2_0
      have hs1_1 : getSReg (runScanFn 11 0 2 0 (cn0, (ndAt r).2.1.2)).1 1 = maskLoopFn mc :=
        (runScanFn_getSReg_ne hwr.1 (by unfold numSRegs; omega) ⟨by omega, by omega, by omega, by omega, by omega⟩).trans hs1_0
      refine ⟨rfl, hwr.2.2, hev_sp.2.1, hev_sp.2.2.1.trans hmem_r, hev_sp.2.2.2.1.trans hcap_r, fun i hi => ?_⟩
      have h0_eq : readEntry ctx_w (runScanFn 11 1 2 1 (runScanFn 11 0 2 0 (cn0, (ndAt r).2.1.2))).2 i.val 0 =
          if i.val = r then nei.lam else readEntry ctx_w (ndAt r).2.1.2 i.val 0 := by
        rw [runScanFn_readEntry_ne hwr.2.1 i.isLt (by unfold numSlots; omega) (by decide) (by omega),
            runScanFn_readEntry_writeAt hwr.1 i.isLt (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide),
            hr2_0, hs0_0]
      have h1_eq : readEntry ctx_w (runScanFn 11 1 2 1 (runScanFn 11 0 2 0 (cn0, (ndAt r).2.1.2))).2 i.val 1 =
          if i.val = r then maskLoopFn mc else readEntry ctx_w (ndAt r).2.1.2 i.val 1 := by
        rw [runScanFn_readEntry_writeAt hwr.2.1 i.isLt (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide),
            hr2_1, hs1_1,
            runScanFn_readEntry_ne hwr.1 i.isLt (by unfold numSlots; omega) (by decide) (by omega)]
      rw [h0_eq, h1_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqi
      · rw [if_neg (by omega), if_neg (by omega)]; exact hprev i hlt
      · have hiF : i = rF := Fin.ext heqi; subst hiF
        rw [if_pos rfl, if_pos rfl, hlam_eq, IsUnit.unit_spec, hval_LGS]
        exact ⟨rfl, rfl⟩
  -- Step 3: Lagrange interpolation + late division recovers `trunc (K+1) (H_can.map (reduce hlift))`!
  obtain ⟨_, hv_ndN, hv_wkN, hmem_N, _, hnd_vals⟩ := hnd_alg N le_rfl
  set cn_nd := (ndAt N).2.1.1
  set rs_nd := (ndAt N).2.1.2
  let cn_lag0 := setIReg cn_nd 5 grc.p
  have hv_lag0 : ValidState ctx_w N B_nd cn_lag0 rs_nd :=
    ⟨validCtrl_setIReg (k := 5) hv_ndN.1 (by decide) ((le_max_left _ _).trans (le_max_right _ _)), hv_ndN.2⟩
  have h5_lag0 : getIReg cn_lag0 5 = grc.p := getIReg_set_eq hv_ndN.1.2.2.2.1 (by unfold numIRegs; omega)
  have hcol0_vec : evalColVec fLift ctx_w 0 N rs_nd = lamFn := by
    funext i; exact (hnd_vals i i.isLt).1
  have hcol1_vec : evalColVec fLift ctx_w 1 N rs_nd = LGS.nodeValues := by
    funext i; exact (hnd_vals i i.isLt).2
  have hlag_ag : toPolyN (evalColVec fLift ctx_w 2 N (lagrangePolyFn 0 1 2 3 (cn_lag0, rs_nd)).2) =
      lagrangeInterpolate lamFn LGS.nodeValues := by
    have hmod_eq : rModP grc.p grc.fRem = grc.fRem := rModP_eq_self hf_lt
    haveI : Fact (Irreducible (ctxPoly grc.p (rModP grc.p grc.fRem))) := by rw [hmod_eq]; infer_instance
    have hinj' : Function.Injective (fun i : Fin N =>
        reduce (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem) (evalColVec fLift ctx_w 0 N rs_nd i)) := by
      rw [hcol0_vec]
      intro a b hab
      apply hlam_inj
      have hcast : ∀ (f1 f2 : (ZMod grc.p)[X]) (h12 : f1 = f2) (hA : fLift.map (redCoeff grc.p grc.e_w) = f1)
          (hB : fLift.map (redCoeff grc.p grc.e_w) = f2) (x y : LiftedRing grc.p grc.e_w fLift),
          reduce hA x = reduce hA y → reduce hB x = reduce hB y := by
        intro f1 f2 h12; subst h12; intro _ _ _ _ hxy; exact hxy
      exact hcast _ _ (congrArg (ctxPoly grc.p) hmod_eq) _ hlift _ _ hab
    have h := lagrangePolyFn_agrees (lamSlot := 0) (valSlot := 1) (dstSlot := 2) (basisSlot := 3)
      (p := grc.p) (e := grc.e_w) (N := N) (B := B_nd)
      hm_pos hv_lag0 h5_lag0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hinj'
    rw [h, toPolyN_lagrangePoly_eq_padicLift, hcol0_vec, hcol1_vec]
  set afterLag := lagrangePolyFn 0 1 2 3 (cn_lag0, rs_nd)
  have hv_lag : ValidState ctx_w N B_nd afterLag.1 afterLag.2 :=
    validPres_lagrangePoly 0 1 2 3 ctx_w N B_nd cn_lag0 rs_nd hv_lag0
  let cn_ld0 := setIReg (setIReg (setIReg afterLag.1 5 grc.p) 6 (grc.p ^ grc.e_w)) 7 grc.dInv
  have hv_ld0 : ValidState ctx_w N B_nd cn_ld0 afterLag.2 :=
    ⟨validCtrl_setIReg (k := 7)
      (validCtrl_setIReg (k := 6)
        (validCtrl_setIReg (k := 5) hv_lag.1 (by decide) ((le_max_left _ _).trans (le_max_right _ _)))
        (by decide) ((le_max_right _ _).trans (le_max_right _ _)))
      (by decide) (le_trans hok.2.2.2.2.2.2.2.1.le ((le_max_left _ _).trans (le_max_right _ _))), hv_lag.2⟩
  set afterLD := lateDivFn 2 (cn_ld0, afterLag.2)
  have hv_ld : ValidState ctx_w N B_nd afterLD.1 afterLD.2 :=
    validPres_lateDiv 2 ctx_w N B_nd cn_ld0 afterLag.2 hv_ld0
  have h5_ld0 : getIReg cn_ld0 5 = grc.p := by
    dsimp only [cn_ld0]
    rw [getIReg_set_ne (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_eq hv_lag.1.2.2.2.1 (by unfold numIRegs; omega)]
  have h6_ld0 : getIReg cn_ld0 6 = grc.p ^ grc.e_w := by
    dsimp only [cn_ld0]
    rw [getIReg_set_ne (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_eq (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega)]
  have h7_ld0 : getIReg cn_ld0 7 = grc.dInv :=
    getIReg_set_eq (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega)
  have hld_col2_p : ∀ k < N, ValidElem ctx_p (readEntry ctx_w afterLD.2 k 2) := fun k hk =>
    lateDivFn_readEntry_valid_p hp_pos hv_ld0 (by unfold numSlots; omega) h5_ld0 h6_ld0 h7_ld0 hk
  have hld_coeff : ∀ k : Fin L,
      evalElem f_p (readEntry ctx_w afterLD.2 k.val 2) =
        (PowerSeries.trunc (grc.K_deg + 1) (H_can.map (reduce hlift))).coeff k.val := fun k => by
    have hkN : k.val < N := lt_of_lt_of_le k.isLt hok.2.2.2.2.1
    have hN_eq : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
    have hld_ag := lateDivFn_agrees (p := grc.p) (e := grc.e_w) (D' := D') (dInv := grc.dInv)
      (src := 2) (K := N - 1) (B := B_nd) (hN_eq.symm ▸ hv_ld0) (by unfold numSlots; omega)
      h5_ld0 h6_ld0 h7_ld0 hdInv k.val (by omega)
    have hcoeff_lag : evalElem fLift (readEntry ctx_w afterLag.2 k.val 2) =
        (lagrangeInterpolate lamFn LGS.nodeValues).coeff k.val := by
      rw [← hlag_ag, coeff_toPolyN]; simp [hkN, evalColVec]
    have hmod_eq : rModP grc.p grc.fRem = grc.fRem := rModP_eq_self hf_lt
    have hrec_eq : LGS.recover = PowerSeries.trunc (G.K_deg + 1) (H_can.map (reduce hlift)) :=
      LGS.recover_eq_trunc
    have hk_le : k.val ≤ G.K_deg := by rw [show G.K_deg = grc.K_deg from hK_gd]; exact Nat.lt_succ_iff.mp k.isLt
    have hcoeff_rec := coeff_recoveredGroupPoly hfLift hlift hdeg_f (K := G.K_deg) D' lamFn LGS.nodeValues hk_le
    have hcoeff_rec' : (PowerSeries.trunc (grc.K_deg + 1) (H_can.map (reduce hlift))).coeff k.val =
        lateDivElem hfLift hlift hdeg_f D' ((lagrangeInterpolate lamFn LGS.nodeValues).coeff k.val) := by
      rw [← show G.K_deg = grc.K_deg from hK_gd, ← hrec_eq]
      exact hcoeff_rec
    rw [hcoeff_rec', ← hcoeff_lag]
    -- Match `lateDivElem` across `rModP grc.p grc.fRem = grc.fRem`
    have htrans : ∀ (rem2 : RingElem) (hrem2 : rem2 = grc.fRem)
        (hl2 : fLift.map (redCoeff grc.p grc.e_w) = ctxPoly grc.p rem2)
        (hd2 : (ctxPoly grc.p rem2).natDegree = grc.m),
        evalElem (ctxPoly grc.p rem2) (readEntry ctx_w afterLD.2 k.val 2) =
          lateDivElem hfLift hl2 hd2 D' (evalElem fLift (readEntry ctx_w afterLag.2 k.val 2)) →
        evalElem f_p (readEntry ctx_w afterLD.2 k.val 2) =
          lateDivElem hfLift hlift hdeg_f D' (evalElem fLift (readEntry ctx_w afterLag.2 k.val 2)) := by
      intro rem2 hrem2; subst hrem2; intro _ _ h; exact h
    refine htrans (rModP grc.p grc.fRem) hmod_eq (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem)
      (by simpa [rModP, hok.2.2.2.2.2.1] using ctxPoly_natDegree (M₀ := grc.p) (rModP grc.p grc.fRem)) ?_
    -- `hld_ag` has `fRem.length` instead of `grc.m` in `hdeg`, which are definitionally/propositionally equal!
    have hdeg_cast : ∀ (m1 m2 : ℕ) (hm12 : m1 = m2)
        (hd1 : (ctxPoly grc.p (rModP grc.p grc.fRem)).natDegree = m1)
        (hd2 : (ctxPoly grc.p (rModP grc.p grc.fRem)).natDegree = m2)
        (x : LiftedRing grc.p grc.e_w fLift),
        lateDivElem hfLift (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem) hd1 D' x =
          lateDivElem hfLift (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem) hd2 D' x := by
      intro m1 m2 hm12; subst hm12; intro _ _ _; rfl
    rw [hdeg_cast _ _ hok.2.2.2.2.2.1.symm]
    exact hld_ag
  -- Step 4: Accumulation loop `k = 0 .. L - 1` adds `afterLD` col 2 into `rs_tot` col 0 & preserves col 1!
  let accAt : ℕ → ℕ × (Ctrl × List Row) × (Ctrl × List Row) := fun k =>
    accPolyStepFn^[k] (0, afterLD, (c_tot, rs_tot))
  have hacc_alg : ∀ k ≤ L,
      (accAt k).1 = k ∧
      ValidState ctx_w N B_nd (accAt k).2.1.1 (accAt k).2.1.2 ∧
      (accAt k).2.1.2 = afterLD.2 ∧
      ValidState ctx_p L B_tot (accAt k).2.2.1 (accAt k).2.2.2 ∧
      getIReg (accAt k).2.2.1 5 = getIReg c_tot 5 ∧
      getIReg (accAt k).2.2.1 9 = getIReg c_tot 9 ∧
      (∀ j : Fin L,
        evalElem f_p (readEntry ctx_p (accAt k).2.2.2 j.val 0) =
          if j.val < k then
            evalElem f_p (readEntry ctx_p rs_tot j.val 0) +
              (PowerSeries.trunc (grc.K_deg + 1) (H_can.map (reduce hlift))).coeff j.val
          else evalElem f_p (readEntry ctx_p rs_tot j.val 0)) ∧
      (∀ j : Fin L, readEntry ctx_p (accAt k).2.2.2 j.val 1 = readEntry ctx_p rs_tot j.val 1) := by
    intro k hk; induction k with
    | zero =>
      exact ⟨rfl, hv_ld, rfl, hv.1, rfl, rfl, fun j => by simp [accAt], fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨hk1, hv1, hrs1, hv2, h5, h9, hcol0, hcol1⟩ := ih (by omega)
      have hstep : accAt (k + 1) = accPolyStepFn (accAt k) := Function.iterate_succ_apply' _ _ _
      rw [hstep]
      have hst := accStep_valid (p := grc.p) (e_w := grc.e_w) (L := L) (N := N) (B_nd := B_nd) (B_tot := B_tot)
        (k := k) (fRem := grc.fRem) hv1 hv2 hk (lt_of_lt_of_le hk hok.2.2.2.2.1)
        (le_trans (lt_of_lt_of_le hk hok.2.2.2.2.1).le (le_max_left _ _))
        (by dsimp only [L] at hk; omega) (by rw [hrs1]; exact hld_col2_p k (lt_of_lt_of_le hk hok.2.2.2.2.1))
      have hacc_eq : accPolyStepFn (accAt k) =
          accPolyStepFn (k, ((accAt k).2.1.1, (accAt k).2.1.2), ((accAt k).2.2.1, (accAt k).2.2.2)) :=
        congrArg accPolyStepFn (Prod.ext hk1 rfl)
      rw [hacc_eq]
      refine ⟨hst.1, hst.2.1, hst.2.2.1.trans hrs1, hst.2.2.2.1, hst.2.2.2.2.1.trans h5, hst.2.2.2.2.2.1.trans h9,
        fun j => ?_, fun j => (hst.2.2.2.2.2.2.2 j.val j.isLt).trans (hcol1 j)⟩
      rw [hst.2.2.2.2.2.2.1 j.val j.isLt]
      by_cases hjk : j.val = k
      · rw [if_pos hjk, if_pos (by omega), hrs1]
        have hlen_eq : (readEntry ctx_p (accAt k).2.2.2 j.val 0).length = (readEntry ctx_w afterLD.2 k 2).length := by
          rw [(readEntry_valid hv2 j.isLt 0).1, (hld_col2_p k (lt_of_lt_of_le hk hok.2.2.2.2.1)).1]
        rw [evalElem_rAdd f_p hlen_eq, hcol0 j, if_neg (by omega), ← hjk]
        congr 1; exact hld_coeff j
      · rw [if_neg hjk, hcol0 j]
        by_cases hlt : j.val < k
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  obtain ⟨_, _, _, hv_totF, h5_F, h9_F, hcol0_F, hcol1_F⟩ := hacc_alg L le_rfl
  -- Step 5: `mem_b1.map (rModP grc.p)` is `ValidElem ctx_p` and agrees with `mem_br` on `< branchWorkSlots s`!
  have hmem_rest_v : ∀ e ∈ (ndAt N).2.2.2.2.map (rModP grc.p), ValidElem ctx_p e := fun e he => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    have hvy := hv_wkN.2.2.1 y hy
    refine ⟨by simp [rModP]; exact hvy.1, fun x hx => ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt z hp_pos
  have hmem_rest_len : ((ndAt N).2.2.2.2.map (rModP grc.p)).length = Mlen_br := by
    simp [hv_wkN.2.1]
  have hcap_F : ctrlMemCap (accAt L).2.2.1 = ctrlMemCap c_tot := by
    unfold ctrlMemCap
    rw [h5_F, h9_F]
    change seriesMemLen _ ((accAt L).2.2.1.2.1.getD 4 0) _ = seriesMemLen _ (c_tot.2.1.getD 4 0) _
    rw [hv_totF.1.2.2.2.2.2.1, hv.1.1.2.2.2.2.2.1]
  have hres_eq : res = ((accAt L).2.2.1, (accAt L).2.2.2, (ndAt N).2.2.2.2.map (rModP grc.p)) := rfl
  rw [hres_eq]
  refine ⟨⟨hv_totF, hmem_rest_len, hmem_rest_v, by rw [h5_F, h9_F]; exact hv.2.2.2⟩,
    hcap_F, fun sl hsl => ?_, ?_, ?_⟩
  · -- Stage A slot `sl < branchWorkSlots grc.s` is preserved by `groupUnitsFn`, `evalNodeBasesFn`, AND `rModP grc.p`!
    funext k
    unfold memSeriesTrunc
    have hidx_lt : sl * L + k.val < Mlen_br := by
      have h1 : (sl + 1) * L ≤ Mlen_br :=
        (Nat.mul_le_mul_right L (lt_of_lt_of_le hsl (by unfold totalBranchSlots; omega))).trans hMlen
      have h2 : sl * L + k.val < (sl + 1) * L := by
        have hk' : k.val < L := k.isLt; nlinarith
      omega
    have hidx_len : sl * L + k.val < (ndAt N).2.2.2.2.length := by rw [hv_wkN.2.1]; exact hidx_lt
    have hidx_br : sl * L + k.val < mem_br.length := by rw [hv.2.1]; exact hidx_lt
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx_len), List.getElem_map,
        List.getD_eq_getElem _ _ hidx_br]
    -- Show `(ndAt N).2.2.2.2[idx]` evaluates to the same `AdjoinRoot fLift` as `mem_br[idx]` via `hbw_b1`!
    have hmem_k := congrFun (hbw_b1 sl hsl) k
    unfold memSeriesTrunc at hmem_k
    rw [← hmem_N] at hmem_k
    rw [List.getD_eq_getElem _ _ hidx_len, List.getD_eq_getElem _ _ hidx_br] at hmem_k
    -- Reduce both sides mod `p` using `evalElem_rModP` and `reduce`!
    have hred_eq : reduce (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem)
        (evalElem fLift ((ndAt N).2.2.2.2[sl * L + k.val]'hidx_len)) =
      reduce (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem)
        (evalElem fLift (mem_br[sl * L + k.val]'hidx_br)) := congrArg _ hmem_k
    have hrm_eval : ∀ (a : RingElem),
        reduce (ctxPoly_map_redCoeff grc.p grc.e_w grc.fRem) (evalElem fLift a) =
          evalElem (ctxPoly grc.p (rModP grc.p grc.fRem)) (rModP grc.p a) := fun a => by
      unfold evalElem; rw [reduce_mk]
      congr 1; ext d
      rw [Polynomial.coeff_map, coeff_evalPoly, coeff_evalPoly]
      simp only [rModP, List.length_map, List.getElem_map]
      split_ifs with hd
      · simp only [map_natCast, ZMod.natCast_mod]
      · simp
    rw [hrm_eval, hrm_eval, rModP_eq_self hf_lt,
        rModP_eq_self (hv.2.2.1 _ (List.getElem_mem hidx_br)).2] at hred_eq
    exact hred_eq
  · -- Column 1 (`totalJet`) preserved
    funext k; unfold evalColSeries; rw [hcol1_F k]
  · -- Column 0 (`recSum`) updated by `polyToTrunc K_deg (trunc (K_deg + 1) (H_can.map (reduce hlift)))`!
    funext k
    unfold evalColSeries seriesAdd polyToTrunc
    have h := hcol0_F k
    rw [if_pos k.isLt] at h
    exact h

end GroupAgreement

end Sqrt12.OuterQueryGroupVM

#print axioms Sqrt12.OuterQueryGroupVM.hideArrM_space
#print axioms Sqrt12.OuterQueryGroupVM.showArrM_space
#print axioms Sqrt12.OuterQueryGroupVM.swapTwoArrM_space
#print axioms Sqrt12.OuterQueryGroupVM.rModPScanM_space
#print axioms Sqrt12.OuterQueryGroupVM.runGroupFn_agrees
