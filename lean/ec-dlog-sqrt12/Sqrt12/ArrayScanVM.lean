import Sqrt12.TwoZoneDSL
import Sqrt12.PTKit
import Sqrt12.PadicLift
import Sqrt12.SeriesOps
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Concrete Lifted-Ring Homomorphism, `arrayScan` Combinator, and AoS Series VM

This module provides Part 1 of the space-bounded `StackVM` realization of Lemma 10.1's
outer-stage algorithms (`Sqrt12.SeriesOps` and `Sqrt12.PadicLift`) over the concrete
modular lifted ring `R = (ℤ / M₀ ℤ)[X] / (f̃)`:

1. **Concrete Ring Homomorphism (`RingCtx` → `PadicLift.LiftedRing p e fLift`):**
   - `RingCtx := ℕ × List ℕ` (`(M₀, rem)` representing `f̃ = X^m - rem` with `m = rem.length`),
     `RingElem := List ℕ` (canonical length `m`, entries `< M₀`).
   - `rZero`, `rOne`, `rConst`, `rNeg`, `rAdd`, `rSub`, `rScalar`, `rMulX`, `rMul`, `rPow`,
     `rHenselInv`, `rLateDiv` — all proved in `BinaryPT.P`, preserving `ValidElem`, and
     mapping under `evalElem` to exact ring operations / `Ring.inverse` / `PadicLift.lateDivElem`.
2. **Universal `StackVM` Combinators (`arrayScan`, `arrayRevInPlace`, `ctrlWhile`, `ctrlIf`):**
   - `arrayScan stepOp`: single-pass `mapAccumL` over `arrayBits rows` with accumulator `acc`,
     leaving `work` empty during every `stepOp` call so `P_spaceRuns_tight` applies directly.
   - `arrayRevInPlace` / `arrayRevUnderAcc`: linear-time, space-bounded in-place reversal.
   - `ctrlWhile` / `ctrlIf`: `BinaryPT.P`-guarded loops and conditionals on `ctrl`.
3. **Array-of-Structs (AoS) Series Machine & Core Polynomial/Series VM Routines:**
   - Fixed-slot AoS state (`numSlots = 24`) with compositional `AoSRuns` specification.
   - `seriesMulVM`, `seriesInvVM`, `seriesCompVM`, `hornerEvalVM`, `lateDivVM`, `lagrangePolyVM`,
     all agreeing with `Sqrt12.SeriesOps` and `Sqrt12.PadicLift` with exact Lemma 10.1 bounds.
-/

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps

namespace Sqrt12.ArrayScanVM

/-! ## Section 1: Concrete Lifted Ring `RingCtx` and Homomorphism to `PadicLift.LiftedRing` -/

section ConcreteRing

/-- Concrete ring context `(M₀, rem)` for `R = (ℤ / M₀ ℤ)[X] / (X^m - rem)` where `m = rem.length`. -/
abbrev RingCtx := ℕ × List ℕ

/-- Concrete element of `R`: coefficient list of length `m` with entries in `[0, M₀)`. -/
abbrev RingElem := List ℕ

/-- Safe positive modulus wrapper so total `BinaryPT.P` functions never divide by `0`. -/
def modSafe (M₀ : ℕ) : ℕ := max M₀ 1

lemma modSafe_pos (M₀ : ℕ) : 0 < modSafe M₀ := by
  unfold modSafe; omega

lemma modSafe_eq {M₀ : ℕ} (hM : 0 < M₀) : modSafe M₀ = M₀ := by
  unfold modSafe; omega

/-- Canonical validity predicate for a concrete ring element in `ctx`. -/
def ValidElem (ctx : RingCtx) (a : RingElem) : Prop :=
  a.length = ctx.2.length ∧ ∀ x ∈ a, x < ctx.1

/-- Canonical validity predicate for a ring context `ctx`. -/
def ValidRingCtx (ctx : RingCtx) : Prop :=
  0 < ctx.1 ∧ ∀ x ∈ ctx.2, x < ctx.1

/-- Uniform bit-tree width bound on any valid `RingElem` in `ctx`. -/
def elemWidthBound (ctx : RingCtx) : ℕ :=
  ctx.2.length * (ctx.1.size + 2) + 1

lemma width_encode_ringElem_le {ctx : RingCtx} {a : RingElem} (ha : ValidElem ctx a) :
    (encode a).width ≤ elemWidthBound ctx := by
  have h1 := width_encode_list_le a (w := ctx.1.size + 1) (fun x hx => by
    rw [width_encode_nat]
    exact Nat.succ_le_succ (Nat.size_le_size (ha.2 x hx).le))
  rw [ha.1] at h1
  unfold elemWidthBound
  linarith

/-- Zero element of length `m`. -/
def rZero (m : ℕ) : RingElem := List.replicate m 0

/-- Constant element `c mod M₀` of length `m`. -/
def rConst (M₀ m c : ℕ) : RingElem :=
  List.ofFn (fun i : Fin m => if i.val = 0 then c % M₀ else 0)

/-- Unit element `1 mod M₀` of length `m`. -/
def rOne (M₀ m : ℕ) : RingElem := rConst M₀ m 1

/-- Additive inverse modulo `M₀`. -/
def rNeg (M₀ : ℕ) (a : RingElem) : RingElem :=
  rSub M₀ (List.replicate a.length 0) a

/-- Safe multiplication wrapper using `modSafe M₀`. -/
def rMulSafe (M₀ : ℕ) (rem a b : RingElem) : RingElem :=
  rMul (modSafe M₀) rem a b

lemma rMulSafe_eq {M₀ : ℕ} (hM : 0 < M₀) (rem a b : RingElem) :
    rMulSafe M₀ rem a b = rMul M₀ rem a b := by
  unfold rMulSafe
  rw [modSafe_eq hM]

/-- Exact coordinatewise late division by `pPowE`, reduction mod `p`, and scaling by `dInv` mod `p`. -/
def rLateDiv (p pPowE dInv : ℕ) (a : RingElem) : RingElem :=
  rScalar p dInv (rModP p (rDivNat pPowE a))

/-- Concrete binary exponentiation `a ^ e` in `(ℤ / M₀ ℤ)[X] / (X^m - rem)` via MSB-first
square-and-multiply over `total` bits (`total = e.size`). -/
def rPowLoop (M₀ : ℕ) (rem a : RingElem) (e total : ℕ) : ℕ → RingElem
  | 0 => rOne (modSafe M₀) rem.length
  | j + 1 =>
    let sq := rMulSafe M₀ rem (rPowLoop M₀ rem a e total j) (rPowLoop M₀ rem a e total j)
    if e.testBit (total - 1 - j) then rMulSafe M₀ rem sq a else sq

/-- Concrete ring exponentiation `a ^ e` in `R`. -/
def rPow (M₀ : ℕ) (rem a : RingElem) (e : ℕ) : RingElem :=
  rPowLoop M₀ rem a e e.size e.size

/-- Geometric sum `∑_{j=0}^{k} d^j` in `R` computed by `k` Horner steps `acc := 1 + d * acc`. -/
def rGeomSumLoop (M₀ : ℕ) (rem d : RingElem) : ℕ → RingElem
  | 0 => rOne (modSafe M₀) rem.length
  | k + 1 =>
    rAdd (modSafe M₀) (rOne (modSafe M₀) rem.length) (rMulSafe M₀ rem d (rGeomSumLoop M₀ rem d k))

/-- Natural power `p ^ m` by `m` multiplications (used for `p^m - 2` in finite-field inversion). -/
def natPowLoop (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => natPowLoop p j * p

lemma natPowLoop_eq (p m : ℕ) : natPowLoop p m = p ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natPowLoop, ih, pow_succ]

/-- Self-contained Hensel unit inverse in `R = (ℤ / p^(e+1) ℤ)[X] / (f̃)`:
1. Computes finite-field inverse `b₀ = a^(p^m - 2) mod (p, f)` via `rPow`.
2. Lifts `b₀` to `b₀ * ∑_{j=0}^{M₀.size} (1 - a * b₀)^j mod (M₀, f̃)` via `rGeomSumLoop`. -/
def rHenselInv (p M₀ : ℕ) (rem a : RingElem) : RingElem :=
  let pS := modSafe p
  let mS := modSafe M₀
  let b0 := rPow pS (rModP pS rem) (rModP pS a) (natPowLoop p rem.length - 2)
  let d := rSub mS (rOne mS rem.length) (rMulSafe mS rem a b0)
  rMulSafe mS rem b0 (rGeomSumLoop mS rem d mS.size)

/-! ### Length and `ValidElem` Preservation -/

lemma rZero_valid {ctx : RingCtx} (hM : 0 < ctx.1) : ValidElem ctx (rZero ctx.2.length) := by
  refine ⟨by simp [rZero], fun x hx => ?_⟩
  simp only [rZero, List.mem_replicate] at hx
  rw [hx.2]; exact hM

lemma rConst_valid {ctx : RingCtx} (hM : 0 < ctx.1) (c : ℕ) :
    ValidElem ctx (rConst ctx.1 ctx.2.length c) := by
  refine ⟨by simp [rConst], fun x hx => ?_⟩
  simp only [rConst, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  split_ifs
  · exact Nat.mod_lt _ hM
  · exact hM

lemma rOne_valid {ctx : RingCtx} (hM : 0 < ctx.1) :
    ValidElem ctx (rOne ctx.1 ctx.2.length) :=
  rConst_valid hM 1

lemma rAdd_valid {ctx : RingCtx} (hM : 0 < ctx.1) {a b : RingElem}
    (ha : a.length = ctx.2.length) : ValidElem ctx (rAdd ctx.1 a b) :=
  ⟨by rw [rAdd_length, ha], rAdd_mem_lt hM a b⟩

lemma rSub_mem_lt {M₀ : ℕ} (hM : 0 < M₀) (a b : RingElem) :
    ∀ x ∈ rSub M₀ a b, x < M₀ := by
  intro x hx
  simp only [rSub, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Nat.mod_lt _ hM

lemma rSub_valid {ctx : RingCtx} (hM : 0 < ctx.1) {a b : RingElem}
    (ha : a.length = ctx.2.length) : ValidElem ctx (rSub ctx.1 a b) :=
  ⟨by rw [rSub_length, ha], rSub_mem_lt hM a b⟩

lemma rNeg_valid {ctx : RingCtx} (hM : 0 < ctx.1) {a : RingElem}
    (ha : a.length = ctx.2.length) : ValidElem ctx (rNeg ctx.1 a) :=
  rSub_valid hM (by simp [ha])

lemma rScalar_valid {ctx : RingCtx} (hM : 0 < ctx.1) (c : ℕ) {a : RingElem}
    (ha : a.length = ctx.2.length) : ValidElem ctx (rScalar ctx.1 c a) := by
  refine ⟨by simp [rScalar, ha], fun x hx => ?_⟩
  simp only [rScalar, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact Nat.mod_lt _ hM

lemma rMulX_valid {ctx : RingCtx} (hM : 0 < ctx.1) (a : RingElem) :
    ValidElem ctx (rMulX ctx.1 ctx.2 a) :=
  ⟨rMulX_length ctx.1 ctx.2 a, rMulX_mem_lt hM ctx.2 a⟩

lemma rMul_valid_aux {M₀ : ℕ} (hM : 0 < M₀) (rem b l : List ℕ) :
    let acc := l.foldl (fun acc coeff =>
      rAdd M₀ (rMulX M₀ rem acc) (rScalar M₀ coeff b)) (List.replicate rem.length 0)
    acc.length = rem.length ∧ ∀ x ∈ acc, x < M₀ := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.foldl_nil, List.mem_replicate] at hx
    rw [hx.2]; exact hM
  | append_singleton l c ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨by rw [rAdd_length, rMulX_length], rAdd_mem_lt hM _ _⟩

lemma rMul_valid {ctx : RingCtx} (hM : 0 < ctx.1) (a b : RingElem) :
    ValidElem ctx (rMul ctx.1 ctx.2 a b) :=
  rMul_valid_aux hM ctx.2 b a.reverse

lemma rMulSafe_valid {ctx : RingCtx} (hM : 0 < ctx.1) (a b : RingElem) :
    ValidElem ctx (rMulSafe ctx.1 ctx.2 a b) := by
  rw [rMulSafe_eq hM]
  exact rMul_valid hM a b

lemma rMulSafe_bounds (M₀ : ℕ) (rem a b : RingElem) :
    (rMulSafe M₀ rem a b).length = rem.length ∧ ∀ x ∈ rMulSafe M₀ rem a b, x < modSafe M₀ :=
  rMul_valid_aux (modSafe_pos M₀) rem b a.reverse

lemma rPowLoop_bounds (M₀ : ℕ) (rem a : RingElem) (e total j : ℕ) :
    (rPowLoop M₀ rem a e total j).length = rem.length ∧
      ∀ x ∈ rPowLoop M₀ rem a e total j, x < modSafe M₀ := by
  induction j with
  | zero =>
    exact rOne_valid (ctx := (modSafe M₀, rem)) (modSafe_pos M₀)
  | succ j _ =>
    unfold rPowLoop
    dsimp only
    split_ifs <;> exact rMulSafe_bounds M₀ rem _ _

lemma rPow_valid {ctx : RingCtx} (hM : 0 < ctx.1) (a : RingElem) (e : ℕ) :
    ValidElem ctx (rPow ctx.1 ctx.2 a e) := by
  have h := rPowLoop_bounds ctx.1 ctx.2 a e e.size e.size
  rw [modSafe_eq hM] at h
  exact h

lemma rGeomSumLoop_bounds (M₀ : ℕ) (rem d : RingElem) (k : ℕ) :
    (rGeomSumLoop M₀ rem d k).length = rem.length ∧
      ∀ x ∈ rGeomSumLoop M₀ rem d k, x < modSafe M₀ := by
  induction k with
  | zero =>
    exact rOne_valid (ctx := (modSafe M₀, rem)) (modSafe_pos M₀)
  | succ k _ =>
    unfold rGeomSumLoop
    refine ⟨?_, rAdd_mem_lt (modSafe_pos M₀) _ _⟩
    rw [rAdd_length]
    simp [rOne, rConst]

lemma rHenselInv_bounds (p M₀ : ℕ) (rem a : RingElem) :
    (rHenselInv p M₀ rem a).length = rem.length ∧
      ∀ x ∈ rHenselInv p M₀ rem a, x < modSafe M₀ := by
  unfold rHenselInv
  dsimp only
  simpa only [modSafe_eq (modSafe_pos M₀)] using
    rMulSafe_bounds (modSafe M₀) rem
      (rPow (modSafe p) (rModP (modSafe p) rem) (rModP (modSafe p) a) (natPowLoop p rem.length - 2))
      (rGeomSumLoop (modSafe M₀) rem
        (rSub (modSafe M₀) (rOne (modSafe M₀) rem.length)
          (rMulSafe (modSafe M₀) rem a
            (rPow (modSafe p) (rModP (modSafe p) rem) (rModP (modSafe p) a)
              (natPowLoop p rem.length - 2))))
        (modSafe M₀).size)

lemma rHenselInv_valid {ctx : RingCtx} (hM : 0 < ctx.1) (p : ℕ) (a : RingElem) :
    ValidElem ctx (rHenselInv p ctx.1 ctx.2 a) := by
  have h := rHenselInv_bounds p ctx.1 ctx.2 a
  rw [modSafe_eq hM] at h
  exact h

lemma rLateDiv_length (p pPowE dInv : ℕ) (a : RingElem) :
    (rLateDiv p pPowE dInv a).length = a.length := by
  simp [rLateDiv, rScalar, rModP, rDivNat]

lemma rLateDiv_valid {ctx : RingCtx} {p : ℕ} (hp : 0 < p) (hpM : p ≤ ctx.1)
    (pPowE dInv : ℕ) {a : RingElem} (ha : a.length = ctx.2.length) :
    ValidElem ctx (rLateDiv p pPowE dInv a) := by
  refine ⟨by rw [rLateDiv_length, ha], fun x hx => ?_⟩
  simp only [rLateDiv, rScalar, rModP, rDivNat, List.mem_map] at hx
  obtain ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩ := hx
  exact (Nat.mod_lt _ hp).trans_le hpM

/-! ### `BinaryPT.P` Computability of All Concrete Ring Operations -/

theorem P_modSafe {I : Type} {X : I → Tree} {M₀ : I → ℕ} (hM : P X M₀) :
    P X (fun i => modSafe (M₀ i)) :=
  (hM.nle (P.const X 1)).ite (P.const X 1) hM |>.congr fun i => by
    simp only [modSafe]
    split_ifs <;> omega

theorem P_rZero {I : Type} {X : I → Tree} {m : I → ℕ} (hm : P X m) (hms : BinaryPT.Small X m) :
    P X (fun i => rZero (m i)) :=
  (hm.ofFn (f := fun _ _ => (0 : ℕ)) hms (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
    simp [rZero, List.ofFn_const]

theorem P_rConst {I : Type} {X : I → Tree} {M₀ m c : I → ℕ}
    (hM : P X M₀) (hm : P X m) (hms : BinaryPT.Small X m) (hc : P X c) :
    P X (fun i => rConst (M₀ i) (m i) (c i)) := by
  refine hm.ofFn hms ?_
  intro J Y σ hσ k hk
  exact (hk.finVal.eq (P.const Y 0)).ite ((hc.pull hσ).nmod (hM.pull hσ)) (P.const Y 0)

theorem P_rOne {I : Type} {X : I → Tree} {M₀ m : I → ℕ}
    (hM : P X M₀) (hm : P X m) (hms : BinaryPT.Small X m) :
    P X (fun i => rOne (M₀ i) (m i)) :=
  P_rConst hM hm hms (P.const X 1)

theorem P_rNeg {I : Type} {X : I → Tree} {M₀ : I → ℕ} {a : I → RingElem}
    (hM : P X M₀) (ha : P X a) :
    P X (fun i => rNeg (M₀ i) (a i)) :=
  PTKit.P.rSub hM (P_rZero ha.length ha.length_small) ha

theorem P_rMulSafe {I : Type} {X : I → Tree} {M₀ : I → ℕ} {rem a b : I → RingElem}
    (hM : P X M₀) (hrem : P X rem) (ha : P X a) (hb : P X b) :
    P X (fun i => rMulSafe (M₀ i) (rem i) (a i) (b i)) :=
  PTKit.P.rMul (P_modSafe hM) (fun i => modSafe_pos (M₀ i)) hrem ha hb

theorem P_rLateDiv {I : Type} {X : I → Tree} {p pPowE dInv : I → ℕ} {a : I → RingElem}
    (hp : P X p) (hpe : P X pPowE) (hd : P X dInv) (ha : P X a) :
    P X (fun i => rLateDiv (p i) (pPowE i) (dInv i) (a i)) :=
  PTKit.P.rScalar hp hd (PTKit.P.rModP hp (PTKit.P.rDivNat hpe ha))

private lemma size_pow_le_mul_size (p m : ℕ) : (p ^ m).size ≤ m * p.size + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p ^ (m + 1) = p ^ m * p := pow_succ p m
    rw [h1]
    have hlt1 : p ^ m < 2 ^ (m * p.size + 1) :=
      (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) ih)
    have hlt2 : p < 2 ^ p.size := Nat.lt_size_self p
    have hmul : p ^ m * p < 2 ^ ((m + 1) * p.size + 1) := by
      have hexp : (m + 1) * p.size + 1 = (m * p.size + 1) + p.size := by ring
      rw [hexp, pow_add]
      exact Nat.mul_lt_mul'' hlt1 hlt2
    exact Nat.size_le.mpr hmul

theorem P_natPowLoop {I : Type} {X : I → Tree} {p m : I → ℕ}
    (hp : P X p) (hm : P X m) (hms : BinaryPT.Small X m) :
    P X (fun i => natPowLoop (p i) (m i)) := by
  refine hm.loop hms (fun i j => natPowLoop (p i) j) ?_ (P.const X 1) ?_
  · have hbound : BinaryPT.Small X (fun i => m i * (p i).size + 2) :=
      (hms.mul hp.bitSize).add (BinaryPT.Small.const X 2)
    obtain ⟨k, hk⟩ := hbound
    refine ⟨k, fun i j hj => ?_⟩
    rw [natPowLoop_eq, width_encode_nat]
    have hs1 : (p i ^ j).size ≤ j * (p i).size + 1 := size_pow_le_mul_size (p i) j
    have hs2 : j * (p i).size ≤ m i * (p i).size := Nat.mul_le_mul_right _ hj
    exact (show (p i ^ j).size + 1 ≤ m i * (p i).size + 2 by omega).trans (hk i)
  · intro J Y σ hσ j _ _ hprev
    exact hprev.nmul (hp.pull hσ)

theorem P_rPow {I : Type} {X : I → Tree} {M₀ : I → ℕ} {rem a : I → RingElem} {e : I → ℕ}
    (hM : P X M₀) (hrem : P X rem) (ha : P X a) (he : P X e) :
    P X (fun i => rPow (M₀ i) (rem i) (a i) (e i)) := by
  unfold rPow
  have hM' := P_modSafe hM
  refine he.size.loop he.bitSize
    (fun i j => rPowLoop (M₀ i) (rem i) (a i) (e i) (e i).size j) ?_ ?_ ?_
  · have hw : BinaryPT.Small X (fun i => (rem i).length * ((modSafe (M₀ i)).size + 2) + 1) :=
      (hrem.length_small.mul (hM'.bitSize.add (BinaryPT.Small.const X 2))).succ
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun i j _ => ?_⟩
    obtain ⟨hlen, hlt⟩ := rPowLoop_bounds (M₀ i) (rem i) (a i) (e i) (e i).size j
    have h1 := width_encode_list_le (rPowLoop (M₀ i) (rem i) (a i) (e i) (e i).size j)
      (w := (modSafe (M₀ i)).size + 1) (fun x hx => by
        rw [width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size (hlt x hx).le))
    rw [hlen] at h1
    exact (show _ ≤ (rem i).length * ((modSafe (M₀ i)).size + 2) + 1 by linarith).trans (hk i)
  · exact P_rOne hM' hrem.length hrem.length_small
  · intro J Y σ hσ j _ hjp hprev
    have hsq := P_rMulSafe (hM.pull hσ) (hrem.pull hσ) hprev hprev
    have hbit : P Y (fun t => (e (σ t)).testBit ((e (σ t)).size - 1 - j t)) :=
      (he.pull hσ).testBit (((he.pull hσ).size.nsub (P.const Y 1)).nsub hjp)
    have hmul := P_rMulSafe (hM.pull hσ) (hrem.pull hσ) hsq (ha.pull hσ)
    exact (hbit.eq (P.const Y true)).ite hmul hsq |>.congr fun t => by
      simp [rPowLoop]

theorem P_rGeomSumLoop {I : Type} {X : I → Tree} {M₀ : I → ℕ} {rem d : I → RingElem} {n : I → ℕ}
    (hM : P X M₀) (hrem : P X rem) (hd : P X d) (hn : P X n) (hns : BinaryPT.Small X n) :
    P X (fun i => rGeomSumLoop (M₀ i) (rem i) (d i) (n i)) := by
  have hM' := P_modSafe hM
  refine hn.loop hns (fun i j => rGeomSumLoop (M₀ i) (rem i) (d i) j) ?_ ?_ ?_
  · have hw : BinaryPT.Small X (fun i => (rem i).length * ((modSafe (M₀ i)).size + 2) + 1) :=
      (hrem.length_small.mul (hM'.bitSize.add (BinaryPT.Small.const X 2))).succ
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun i j _ => ?_⟩
    obtain ⟨hlen, hlt⟩ := rGeomSumLoop_bounds (M₀ i) (rem i) (d i) j
    have h1 := width_encode_list_le (rGeomSumLoop (M₀ i) (rem i) (d i) j)
      (w := (modSafe (M₀ i)).size + 1) (fun x hx => by
        rw [width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size (hlt x hx).le))
    rw [hlen] at h1
    exact (show _ ≤ (rem i).length * ((modSafe (M₀ i)).size + 2) + 1 by linarith).trans (hk i)
  · exact P_rOne hM' hrem.length hrem.length_small
  · intro J Y σ hσ j _ _ hprev
    have hM'' := P_modSafe (hM.pull hσ)
    have hrem' := hrem.pull hσ
    exact PTKit.P.rAdd hM'' (P_rOne hM'' hrem'.length hrem'.length_small)
      (P_rMulSafe (hM.pull hσ) hrem' (hd.pull hσ) hprev)

theorem P_rHenselInv {I : Type} {X : I → Tree} {p M₀ : I → ℕ} {rem a : I → RingElem}
    (hp : P X p) (hM : P X M₀) (hrem : P X rem) (ha : P X a) :
    P X (fun i => rHenselInv (p i) (M₀ i) (rem i) (a i)) := by
  unfold rHenselInv
  have hpS := P_modSafe hp
  have hmS := P_modSafe hM
  have hexp : P X (fun i => natPowLoop (p i) (rem i).length - 2) :=
    (P_natPowLoop hp hrem.length hrem.length_small).nsub (P.const X 2)
  have hb0 : P X (fun i =>
      rPow (modSafe (p i)) (rModP (modSafe (p i)) (rem i))
        (rModP (modSafe (p i)) (a i)) (natPowLoop (p i) (rem i).length - 2)) :=
    P_rPow hpS (PTKit.P.rModP hpS hrem) (PTKit.P.rModP hpS ha) hexp
  have hd : P X (fun i =>
      rSub (modSafe (M₀ i)) (rOne (modSafe (M₀ i)) (rem i).length)
        (rMulSafe (modSafe (M₀ i)) (rem i) (a i)
          (rPow (modSafe (p i)) (rModP (modSafe (p i)) (rem i))
            (rModP (modSafe (p i)) (a i)) (natPowLoop (p i) (rem i).length - 2)))) :=
    PTKit.P.rSub hmS (P_rOne hmS hrem.length hrem.length_small)
      (P_rMulSafe hmS hrem ha hb0)
  have hgs := P_rGeomSumLoop hmS hrem hd hmS.size hmS.bitSize
  exact P_rMulSafe hmS hrem hb0 hgs

/-! ### Exact Ring Homomorphism to `PadicLift.LiftedRing p e fLift` -/

/-- Interpret a coefficient list `a : List ℕ` as a polynomial in `(ZMod M₀)[X]`. -/
noncomputable def evalPoly (M₀ : ℕ) (a : RingElem) : (ZMod M₀)[X] :=
  ∑ i : Fin a.length, Polynomial.monomial i.val (a[i.val]'i.isLt : ZMod M₀)

lemma coeff_evalPoly (M₀ : ℕ) (a : RingElem) (n : ℕ) :
    (evalPoly M₀ a).coeff n = if h : n < a.length then (a[n]'h : ZMod M₀) else 0 := by
  unfold evalPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hn : n < a.length
  · rw [dif_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ n := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hn]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k.val ≠ n := by omega
    simp [hne]

lemma evalPoly_degree_lt (M₀ : ℕ) (a : RingElem) :
    (evalPoly M₀ a).degree < (a.length : WithBot ℕ) := by
  unfold evalPoly
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe a.length)).mpr fun k _ => ?_
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.mpr k.isLt)

lemma evalPoly_nil (M₀ : ℕ) : evalPoly M₀ [] = 0 := by
  simp [evalPoly]

lemma evalPoly_cons (M₀ : ℕ) (c : ℕ) (xs : RingElem) :
    evalPoly M₀ (c :: xs) = Polynomial.C (c : ZMod M₀) + Polynomial.X * evalPoly M₀ xs := by
  ext n
  rw [coeff_evalPoly, Polynomial.coeff_add, Polynomial.coeff_C]
  cases n with
  | zero =>
    simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_X_mul, coeff_evalPoly,
      List.length_cons, Nat.succ_lt_succ_iff]
    split_ifs <;> rfl

/-- The monic defining polynomial `X^m - rem` in `(ZMod M₀)[X]` associated to `rem`. -/
noncomputable def ctxPoly (M₀ : ℕ) (rem : List ℕ) : (ZMod M₀)[X] :=
  Polynomial.X ^ rem.length - evalPoly M₀ rem

lemma ctxPoly_monic (M₀ : ℕ) (rem : List ℕ) : (ctxPoly M₀ rem).Monic := by
  unfold ctxPoly
  exact Polynomial.monic_X_pow_sub (evalPoly_degree_lt M₀ rem)

lemma ctxPoly_natDegree {M₀ : ℕ} [Nontrivial (ZMod M₀)] (rem : List ℕ) :
    (ctxPoly M₀ rem).natDegree = rem.length := by
  have hdeg : (ctxPoly M₀ rem).degree = (rem.length : WithBot ℕ) := by
    unfold ctxPoly
    rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow rem.length
    · rw [Polynomial.degree_neg, Polynomial.degree_X_pow]
      exact evalPoly_degree_lt M₀ rem
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

/-- Concrete interpretation of `RingElem` in `AdjoinRoot fLift` (which includes both
`LiftedRing p e fLift` for `M₀ = p^(e+1)` and `AdjoinRoot f` for `M₀ = p`). -/
noncomputable def evalElem {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (a : RingElem) : AdjoinRoot fLift :=
  AdjoinRoot.mk fLift (evalPoly M₀ a)

lemma evalPoly_rZero (M₀ m : ℕ) : evalPoly M₀ (rZero m) = 0 := by
  ext n
  rw [coeff_evalPoly, Polynomial.coeff_zero]
  split_ifs with h
  · simp [rZero]
  · rfl

theorem evalElem_rZero {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (m : ℕ) :
    evalElem fLift (rZero m) = 0 := by
  simp [evalElem, evalPoly_rZero]

lemma evalPoly_rConst (M₀ m c : ℕ) (hm : 0 < m) :
    evalPoly M₀ (rConst M₀ m c) = Polynomial.C (c : ZMod M₀) := by
  ext n
  rw [coeff_evalPoly, Polynomial.coeff_C]
  cases n with
  | zero =>
    simp [rConst, hm, ZMod.natCast_mod]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with h
    · simp [rConst]
    · rfl

theorem evalElem_rConst {M₀ : ℕ} (fLift : (ZMod M₀)[X]) {m : ℕ} (hm : 0 < m) (c : ℕ) :
    evalElem fLift (rConst M₀ m c) = (c : AdjoinRoot fLift) := by
  unfold evalElem
  rw [evalPoly_rConst M₀ m c hm]
  change AdjoinRoot.of fLift (c : ZMod M₀) = (c : AdjoinRoot fLift)
  exact map_natCast (AdjoinRoot.of fLift) c

theorem evalElem_rOne {M₀ : ℕ} (fLift : (ZMod M₀)[X]) {m : ℕ} (hm : 0 < m) :
    evalElem fLift (rOne M₀ m) = 1 := by
  simpa [rOne] using evalElem_rConst fLift hm 1

lemma evalPoly_rAdd (M₀ : ℕ) {a b : RingElem} (hlen : a.length = b.length) :
    evalPoly M₀ (rAdd M₀ a b) = evalPoly M₀ a + evalPoly M₀ b := by
  ext n
  rw [Polynomial.coeff_add, coeff_evalPoly, coeff_evalPoly, coeff_evalPoly]
  by_cases hn : n < a.length
  · have hna : n < (rAdd M₀ a b).length := by rw [rAdd_length]; exact hn
    have hnb : n < b.length := by omega
    rw [dif_pos hna, dif_pos hn, dif_pos hnb]
    simp only [rAdd, List.getElem_ofFn, List.getD_eq_getElem _ _ hn,
      List.getD_eq_getElem _ _ hnb, ZMod.natCast_mod, Nat.cast_add]
  · have hna : ¬ n < (rAdd M₀ a b).length := by rw [rAdd_length]; exact hn
    have hnb : ¬ n < b.length := by omega
    simp [hna, hn, hnb]

theorem evalElem_rAdd {M₀ : ℕ} (fLift : (ZMod M₀)[X]) {a b : RingElem} (hlen : a.length = b.length) :
    evalElem fLift (rAdd M₀ a b) = evalElem fLift a + evalElem fLift b := by
  simp [evalElem, evalPoly_rAdd M₀ hlen]

lemma evalPoly_rSub {M₀ : ℕ} (hM : 0 < M₀) {a b : RingElem} (hlen : a.length = b.length) :
    evalPoly M₀ (rSub M₀ a b) = evalPoly M₀ a - evalPoly M₀ b := by
  ext n
  rw [Polynomial.coeff_sub, coeff_evalPoly, coeff_evalPoly, coeff_evalPoly]
  by_cases hn : n < a.length
  · have hna : n < (rSub M₀ a b).length := by rw [rSub_length]; exact hn
    have hnb : n < b.length := by omega
    rw [dif_pos hna, dif_pos hn, dif_pos hnb]
    simp only [rSub, List.getElem_ofFn, List.getD_eq_getElem _ _ hn,
      List.getD_eq_getElem _ _ hnb, ZMod.natCast_mod]
    have hle : b[n] % M₀ ≤ a[n] + M₀ := by
      have := Nat.mod_lt b[n] hM; omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
  · have hna : ¬ n < (rSub M₀ a b).length := by rw [rSub_length]; exact hn
    have hnb : ¬ n < b.length := by omega
    simp [hna, hn, hnb]

theorem evalElem_rSub {M₀ : ℕ} (hM : 0 < M₀) (fLift : (ZMod M₀)[X]) {a b : RingElem}
    (hlen : a.length = b.length) :
    evalElem fLift (rSub M₀ a b) = evalElem fLift a - evalElem fLift b := by
  simp [evalElem, evalPoly_rSub hM hlen]

theorem evalElem_rNeg {M₀ : ℕ} (hM : 0 < M₀) (fLift : (ZMod M₀)[X]) (a : RingElem) :
    evalElem fLift (rNeg M₀ a) = - evalElem fLift a := by
  unfold rNeg
  rw [evalElem_rSub hM fLift (by simp)]
  change evalElem fLift (rZero a.length) - evalElem fLift a = - evalElem fLift a
  rw [evalElem_rZero, zero_sub]

lemma evalPoly_rScalar (M₀ c : ℕ) (a : RingElem) :
    evalPoly M₀ (rScalar M₀ c a) = Polynomial.C (c : ZMod M₀) * evalPoly M₀ a := by
  ext n
  rw [Polynomial.coeff_C_mul, coeff_evalPoly, coeff_evalPoly]
  simp only [rScalar, List.length_map]
  split_ifs with h
  · simp [ZMod.natCast_mod, Nat.cast_mul]
  · simp

theorem evalElem_rScalar {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (c : ℕ) (a : RingElem) :
    evalElem fLift (rScalar M₀ c a) = (c : AdjoinRoot fLift) * evalElem fLift a := by
  unfold evalElem
  rw [evalPoly_rScalar, map_mul]
  rfl

theorem evalElem_rMulX {M₀ : ℕ} {rem a : RingElem} (hlen : a.length = rem.length) :
    evalElem (ctxPoly M₀ rem) (rMulX M₀ rem a) =
      AdjoinRoot.root (ctxPoly M₀ rem) * evalElem (ctxPoly M₀ rem) a := by
  set f := ctxPoly M₀ rem
  by_cases hm : rem.length = 0
  · have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero hm
    subst ha0 hrem0
    have hnil : rMulX M₀ [] [] = [] := by simp [rMulX]
    rw [hnil]
    simp [evalElem, evalPoly_nil]
  · have hpos : 0 < rem.length := Nat.pos_of_ne_zero hm
    have htop_lt : rem.length - 1 < a.length := by omega
    set top : ℕ := a[rem.length - 1]'htop_lt
    have hpoly_eq :
        evalPoly M₀ (rMulX M₀ rem a) =
          Polynomial.X * evalPoly M₀ a - Polynomial.C (top : ZMod M₀) * ctxPoly M₀ rem := by
      ext n
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_evalPoly]
      unfold ctxPoly
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      cases n with
      | zero =>
        have h0 : 0 < (rMulX M₀ rem a).length := by rw [rMulX_length]; exact hpos
        rw [Polynomial.coeff_X_mul_zero, dif_pos h0]
        simp only [rMulX, List.getElem_ofFn, ↓reduceIte, zero_add,
          List.getD_eq_getElem _ _ htop_lt, List.getD_eq_getElem _ _ hpos,
          ZMod.natCast_mod, Nat.cast_mul, coeff_evalPoly, hpos, ↓reduceDIte]
        have hne : (0 : ℕ) ≠ rem.length := by omega
        simp [hne, top]
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        by_cases hk : k + 1 < rem.length
        · have hk' : k + 1 < (rMulX M₀ rem a).length := by rw [rMulX_length]; exact hk
          have hka : k < a.length := by omega
          have hne : k + 1 ≠ rem.length := by omega
          rw [dif_pos hk', coeff_evalPoly, dif_pos hka, coeff_evalPoly, dif_pos hk, if_neg hne]
          simp only [rMulX, List.getElem_ofFn, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            List.getD_eq_getElem _ _ htop_lt, List.getD_eq_getElem _ _ hka,
            List.getD_eq_getElem _ _ hk, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
            zero_sub, mul_neg, sub_neg_eq_add, top]
        · have hk' : ¬ k + 1 < (rMulX M₀ rem a).length := by rw [rMulX_length]; exact hk
          rw [dif_neg hk', coeff_evalPoly, coeff_evalPoly, dif_neg hk]
          by_cases heq : k + 1 = rem.length
          · have hka : k < a.length := by omega
            rw [if_pos heq, sub_zero, mul_one, dif_pos hka]
            have hidx : k = rem.length - 1 := by omega
            simp [top, hidx]
          · have hka : ¬ k < a.length := by omega
            rw [if_neg heq, sub_zero, mul_zero, sub_zero, dif_neg hka]
    unfold evalElem
    rw [hpoly_eq, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero,
      AdjoinRoot.mk_X]

private lemma evalElem_rMul_foldl {M₀ : ℕ} (rem b l : List ℕ) (hb : b.length = rem.length) :
    evalElem (ctxPoly M₀ rem)
      (l.foldl (fun acc coeff =>
        rAdd M₀ (rMulX M₀ rem acc) (rScalar M₀ coeff b)) (List.replicate rem.length 0)) =
      evalElem (ctxPoly M₀ rem) l.reverse * evalElem (ctxPoly M₀ rem) b := by
  induction l using List.reverseRecOn with
  | nil =>
    change evalElem (ctxPoly M₀ rem) (rZero rem.length) = _
    rw [evalElem_rZero]
    simp [evalElem, evalPoly_nil]
  | append_singleton l c ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    set acc := l.foldl (fun acc coeff =>
      rAdd M₀ (rMulX M₀ rem acc) (rScalar M₀ coeff b)) (List.replicate rem.length 0)
    have hacc_len : acc.length = rem.length := by
      dsimp only [acc]
      cases l using List.reverseRecOn with
      | nil => simp
      | append_singleton _ _ => simp [rAdd_length, rMulX_length]
    have hlen_add : (rMulX M₀ rem acc).length = (rScalar M₀ c b).length := by
      rw [rMulX_length, show (rScalar M₀ c b).length = b.length by simp [rScalar], hb]
    rw [evalElem_rAdd _ hlen_add, evalElem_rMulX hacc_len, ih, evalElem_rScalar]
    unfold evalElem
    rw [evalPoly_cons, map_add, map_mul, AdjoinRoot.mk_X]
    have hC : AdjoinRoot.mk (ctxPoly M₀ rem) (Polynomial.C (c : ZMod M₀)) =
        (c : AdjoinRoot (ctxPoly M₀ rem)) := map_natCast (AdjoinRoot.of (ctxPoly M₀ rem)) c
    rw [hC]
    ring

theorem evalElem_rMul {M₀ : ℕ} {rem a b : RingElem} (hb : b.length = rem.length) :
    evalElem (ctxPoly M₀ rem) (rMul M₀ rem a b) =
      evalElem (ctxPoly M₀ rem) a * evalElem (ctxPoly M₀ rem) b := by
  unfold rMul
  simpa using evalElem_rMul_foldl (M₀ := M₀) rem b a.reverse hb

theorem evalElem_rMulSafe {M₀ : ℕ} (hM : 0 < M₀) {rem a b : RingElem} (hb : b.length = rem.length) :
    evalElem (ctxPoly M₀ rem) (rMulSafe M₀ rem a b) =
      evalElem (ctxPoly M₀ rem) a * evalElem (ctxPoly M₀ rem) b := by
  rw [rMulSafe_eq hM]
  exact evalElem_rMul hb

/-- MSB-first bit-value invariant for `rPowLoop`. -/
private lemma rPowLoop_eval {M₀ : ℕ} (hM : 0 < M₀) {rem a : RingElem}
    (hm : 0 < rem.length) (ha : a.length = rem.length) {e total : ℕ}
    (htot : e >>> total = 0) :
    ∀ j ≤ total,
      evalElem (ctxPoly M₀ rem) (rPowLoop M₀ rem a e total j) =
        (evalElem (ctxPoly M₀ rem) a) ^ (e >>> (total - j)) := by
  intro j hj
  induction j with
  | zero =>
    simp only [rPowLoop, Nat.sub_zero, htot, pow_zero, modSafe_eq hM]
    exact evalElem_rOne _ hm
  | succ j ih =>
    have hj' : j ≤ total := by omega
    have hprev := ih hj'
    have hlen_prev : (rPowLoop M₀ rem a e total j).length = rem.length :=
      (rPowLoop_bounds M₀ rem a e total j).1
    unfold rPowLoop
    dsimp only
    set k := total - (j + 1)
    have hsub : total - j = k + 1 := by omega
    have hdiv_step : e >>> k = 2 * (e >>> (k + 1)) + (if e.testBit k then 1 else 0) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (e / 2 ^ k) 2
      have hlt := Nat.mod_lt (e / 2 ^ k) (by decide : 0 < 2)
      by_cases h1 : e / 2 ^ k % 2 = 1
      · simp [h1]; omega
      · have h0 : e / 2 ^ k % 2 = 0 := by omega
        simp [h0]; omega
    have hk_eq : total - 1 - j = k := by omega
    rw [hk_eq]
    split_ifs with hbit
    · rw [evalElem_rMulSafe hM ha, evalElem_rMulSafe hM hlen_prev, hprev]
      rw [hsub, hdiv_step, if_pos hbit, pow_add, pow_mul, sq, pow_one]
      ring
    · rw [evalElem_rMulSafe hM hlen_prev, hprev]
      rw [hsub, hdiv_step, if_neg hbit, add_zero, two_mul, pow_add]

theorem evalElem_rPow {M₀ : ℕ} (hM : 0 < M₀) {rem a : RingElem}
    (hm : 0 < rem.length) (ha : a.length = rem.length) (e : ℕ) :
    evalElem (ctxPoly M₀ rem) (rPow M₀ rem a e) = (evalElem (ctxPoly M₀ rem) a) ^ e := by
  have htot : e >>> e.size = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_size_self e)
  have h := rPowLoop_eval hM hm ha htot e.size le_rfl
  simpa [rPow] using h

theorem evalElem_rGeomSumLoop {M₀ : ℕ} (hM : 0 < M₀) {rem d : RingElem}
    (hm : 0 < rem.length) (k : ℕ) :
    evalElem (ctxPoly M₀ rem) (rGeomSumLoop M₀ rem d k) =
      ∑ j ∈ Finset.range (k + 1), (evalElem (ctxPoly M₀ rem) d) ^ j := by
  induction k with
  | zero =>
    simp only [rGeomSumLoop, modSafe_eq hM, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      pow_zero]
    exact evalElem_rOne _ hm
  | succ k ih =>
    unfold rGeomSumLoop
    rw [modSafe_eq hM]
    have hlen1 : (rOne M₀ rem.length).length = rem.length := by simp [rOne, rConst]
    have hlen2 : (rGeomSumLoop M₀ rem d k).length = rem.length :=
      (rGeomSumLoop_bounds M₀ rem d k).1
    have hlen3 : (rMulSafe M₀ rem d (rGeomSumLoop M₀ rem d k)).length = rem.length :=
      (rMulSafe_bounds M₀ rem _ _).1
    rw [evalElem_rAdd _ (by rw [hlen1, hlen3]), evalElem_rOne _ hm,
      evalElem_rMulSafe hM hlen2, ih, Finset.mul_sum,
      Finset.sum_range_succ' (fun j => (evalElem (ctxPoly M₀ rem) d) ^ j) (k + 1),
      pow_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']

/-- Mapping `evalPoly (p^(e+1)) a` via `redCoeff p e` equals `evalPoly p (rModP p a)`. -/
lemma evalPoly_map_redCoeff (p e : ℕ) (a : RingElem) :
    (evalPoly (p ^ (e + 1)) a).map (redCoeff p e) = evalPoly p (rModP p a) := by
  ext n
  rw [Polynomial.coeff_map, coeff_evalPoly, coeff_evalPoly]
  simp only [rModP, List.length_map]
  split_ifs with h <;> simp [redCoeff, ZMod.natCast_mod] <;> omega

/-- Reducing `ctxPoly (p^(e+1)) rem` via `redCoeff p e` gives `ctxPoly p (rModP p rem)`. -/
lemma ctxPoly_map_redCoeff (p e : ℕ) (rem : RingElem) :
    (ctxPoly (p ^ (e + 1)) rem).map (redCoeff p e) = ctxPoly p (rModP p rem) := by
  unfold ctxPoly
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, evalPoly_map_redCoeff]
  simp [rModP]

/-- Exact agreement of `rHenselInv` with `Ring.inverse` in `LiftedRing p e (ctxPoly (p^(e+1)) rem)`
whenever `f = ctxPoly p (rModP p rem)` is irreducible and `reduce (evalElem a) ≠ 0`. -/
theorem evalElem_rHenselInv {p e : ℕ} [Fact p.Prime] {rem a : RingElem}
    (hm : 0 < rem.length) (ha : a.length = rem.length)
    [Fact (Irreducible (ctxPoly p (rModP p rem)))]
    (hred_ne : reduce (ctxPoly_map_redCoeff p e rem) (evalElem (ctxPoly (p ^ (e + 1)) rem) a) ≠ 0) :
    evalElem (ctxPoly (p ^ (e + 1)) rem) (rHenselInv p (p ^ (e + 1)) rem a) =
      Ring.inverse (evalElem (ctxPoly (p ^ (e + 1)) rem) a) := by
  set M₀ := p ^ (e + 1)
  set fLift := ctxPoly M₀ rem
  set f := ctxPoly p (rModP p rem)
  have hlift : fLift.map (redCoeff p e) = f := ctxPoly_map_redCoeff p e rem
  have hfLift : fLift.Monic := ctxPoly_monic M₀ rem
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hM_pos : 0 < M₀ := pow_pos hp_pos (e + 1)
  have hrm_len : (rModP p rem).length = rem.length := by simp [rModP]
  have ham_len : (rModP p a).length = (rModP p rem).length := by simp [rModP, ha]
  set b0 := rPow p (rModP p rem) (rModP p a) (natPowLoop p rem.length - 2)
  have hb0_len : b0.length = rem.length := by
    have h := (rPow_valid (ctx := (p, rModP p rem)) hp_pos (rModP p a) (natPowLoop p rem.length - 2)).1
    rwa [hrm_len] at h
  -- Step 1: reduce (evalElem fLift b0) * reduce (evalElem fLift a) = 1 in AdjoinRoot f
  have hred_b0 : reduce hlift (evalElem fLift b0) = evalElem f b0 := by
    unfold evalElem
    rw [reduce_mk, evalPoly_map_redCoeff]
    have hmod_b0 : rModP p b0 = b0 := by
      have hlt := (rPow_valid (ctx := (p, rModP p rem)) hp_pos (rModP p a)
        (natPowLoop p rem.length - 2)).2
      refine List.ext_getElem (by simp [rModP]) fun i hi _ => ?_
      simp only [rModP, List.getElem_map]
      exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem (by simpa [rModP, List.length_map, b0] using hi)))
    rw [hmod_b0]
  have hred_a : reduce hlift (evalElem fLift a) = evalElem f (rModP p a) := by
    unfold evalElem
    rw [reduce_mk, evalPoly_map_redCoeff]
  have hf_deg : f.natDegree = rem.length := by
    haveI : Nontrivial (ZMod p) := inferInstance
    simpa [f, hrm_len] using ctxPoly_natDegree (M₀ := p) (rModP p rem)
  letI : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin rem.length → ZMod p) (residueCoord hfLift hlift hf_deg).toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot f) = p ^ rem.length := by
    have heq : AdjoinRoot f ≃ (Fin rem.length → ZMod p) :=
      (residueCoord hfLift hlift hf_deg).toEquiv
    rw [Fintype.card_congr heq]
    simp [Fintype.card_pi, ZMod.card]
  have hpm_ge2 : 2 ≤ p ^ rem.length := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
      _ ≤ p ^ rem.length := Nat.pow_le_pow_right hp_pos hm
  have hred_mul : reduce hlift (evalElem fLift a) * reduce hlift (evalElem fLift b0) = 1 := by
    rw [hred_b0]
    have hpow_b0 : evalElem f b0 = (evalElem f (rModP p a)) ^ (p ^ rem.length - 2) := by
      dsimp only [b0]
      rw [natPowLoop_eq]
      exact evalElem_rPow hp_pos (by omega) ham_len (p ^ rem.length - 2)
    rw [hpow_b0, ← hred_a, ← pow_succ']
    have hexp : p ^ rem.length - 2 + 1 = p ^ rem.length - 1 := by omega
    rw [hexp, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (reduce hlift (evalElem fLift a)) hred_ne
  -- Step 2: Evaluate rHenselInv as henselInv e (evalElem a) (evalElem b0)
  have hMsize_ge : e ≤ M₀.size := by
    have h1 : 2 ^ (e + 1) ≤ M₀ := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (e + 1)
    have h2 : M₀ < 2 ^ M₀.size := Nat.lt_size_self M₀
    have h3 : 2 ^ (e + 1) < 2 ^ M₀.size := h1.trans_lt h2
    have h4 : e + 1 < M₀.size := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    omega
  set d_elem := rSub M₀ (rOne M₀ rem.length) (rMulSafe M₀ rem a b0)
  have hd_eval : evalElem fLift d_elem = 1 - evalElem fLift a * evalElem fLift b0 := by
    have hlen1 : (rOne M₀ rem.length).length = rem.length := by simp [rOne, rConst]
    have hlen2 : (rMulSafe M₀ rem a b0).length = rem.length := (rMulSafe_bounds M₀ rem a b0).1
    rw [evalElem_rSub hM_pos fLift (by rw [hlen1, hlen2]), evalElem_rOne fLift hm,
      evalElem_rMulSafe hM_pos hb0_len]
  have hnil : (1 - evalElem fLift a * evalElem fLift b0) ^ (e + 1) = 0 := by
    apply pow_succ_eq_zero_of_reduce_eq_zero hfLift hlift
    rw [map_sub, map_one, map_mul, hred_mul, sub_self]
  have hsum_eq :
      ∑ j ∈ Finset.range (M₀.size + 1), (1 - evalElem fLift a * evalElem fLift b0) ^ j =
      ∑ j ∈ Finset.range (e + 1), (1 - evalElem fLift a * evalElem fLift b0) ^ j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [Finset.mem_range] at hj
    have hge : e + 1 ≤ j := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [pow_add, hnil, zero_mul]
  have hinv_eval :
      evalElem fLift (rHenselInv p M₀ rem a) =
        henselInv e (evalElem fLift a) (evalElem fLift b0) := by
    unfold rHenselInv henselInv
    dsimp only
    rw [modSafe_eq hp_pos, modSafe_eq hM_pos]
    have hgs_len : (rGeomSumLoop M₀ rem d_elem M₀.size).length = rem.length :=
      (rGeomSumLoop_bounds M₀ rem d_elem M₀.size).1
    change evalElem fLift (rMulSafe M₀ rem b0 (rGeomSumLoop M₀ rem d_elem M₀.size)) = _
    rw [evalElem_rMulSafe hM_pos hgs_len, evalElem_rGeomSumLoop hM_pos hm, hd_eval, hsum_eq]
  have hmul1 : evalElem fLift a * evalElem fLift (rHenselInv p M₀ rem a) = 1 := by
    rw [hinv_eval]
    exact mul_henselInv_eq_one hfLift hlift hred_mul
  have hu : IsUnit (evalElem fLift a) := IsUnit.of_mul_eq_one _ hmul1
  calc evalElem fLift (rHenselInv p M₀ rem a)
      = 1 * evalElem fLift (rHenselInv p M₀ rem a) := (one_mul _).symm
    _ = (Ring.inverse (evalElem fLift a) * evalElem fLift a) *
          evalElem fLift (rHenselInv p M₀ rem a) := by
        rw [Ring.inverse_mul_cancel _ hu]
    _ = Ring.inverse (evalElem fLift a) *
          (evalElem fLift a * evalElem fLift (rHenselInv p M₀ rem a)) := by ring
    _ = Ring.inverse (evalElem fLift a) := by rw [hmul1, mul_one]

/-- Coordinate agreement: for any valid `RingElem` in `(p^(e+1), rem)`, its entries are literally
the canonical `PadicLift.coordRep` representatives of `evalElem a`. -/
theorem coordRep_evalElem {p e : ℕ} [Fact p.Prime] {rem a : RingElem}
    (ha : ValidElem (p ^ (e + 1), rem) a) (i : Fin rem.length) :
    (coordRep (ctxPoly_monic (p ^ (e + 1)) rem) (ctxPoly_map_redCoeff p e rem)
      (by
        haveI : Nontrivial (ZMod p) := inferInstance
        simpa [rModP] using ctxPoly_natDegree (M₀ := p) (rModP p rem))
      (evalElem (ctxPoly (p ^ (e + 1)) rem) a) i).val = a[i.val]'(ha.1.symm ▸ i.isLt) := by
  haveI : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero (e + 1) (Fact.out : p.Prime).ne_zero⟩
  haveI : Nontrivial (ZMod (p ^ (e + 1))) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero e)).ne'
  rw [coordRep_val, coordZMod_apply, evalElem, AdjoinRoot.modByMonicHom_mk]
  have hdeg_lt : (evalPoly (p ^ (e + 1)) a).degree < (ctxPoly (p ^ (e + 1)) rem).degree := by
    have h1 := evalPoly_degree_lt (p ^ (e + 1)) a
    rw [ha.1] at h1
    have h2 : (ctxPoly (p ^ (e + 1)) rem).degree = (rem.length : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (ctxPoly_monic _ _).ne_zero,
        ctxPoly_natDegree (M₀ := p ^ (e + 1)) rem]
    rwa [h2]
  rw [(Polynomial.modByMonic_eq_self_iff (ctxPoly_monic _ _)).mpr hdeg_lt, coeff_evalPoly]
  have hi : i.val < a.length := ha.1.symm ▸ i.isLt
  rw [dif_pos hi]
  exact ZMod.val_natCast_of_lt (ha.2 _ (List.getElem_mem hi))

/-- **Exact agreement of `rLateDiv` with `PadicLift.lateDivElem`**:
for any `ValidElem (p^(e+1), rem) a` and `dInv` with `(D' : ZMod p) * (dInv : ZMod p) = 1`,
`evalElem f (rLateDiv p (p^e) dInv a) = PadicLift.lateDivElem ... D' (evalElem fLift a)`. -/
theorem evalElem_rLateDiv {p e D' dInv : ℕ} [Fact p.Prime] {rem a : RingElem}
    (ha : ValidElem (p ^ (e + 1), rem) a)
    (hdInv : (D' : ZMod p) * (dInv : ZMod p) = 1) :
    evalElem (ctxPoly p (rModP p rem)) (rLateDiv p (p ^ e) dInv a) =
      lateDivElem (ctxPoly_monic (p ^ (e + 1)) rem) (ctxPoly_map_redCoeff p e rem)
        (by
          haveI : Nontrivial (ZMod p) := inferInstance
          simpa [rModP] using ctxPoly_natDegree (M₀ := p) (rModP p rem))
        D' (evalElem (ctxPoly (p ^ (e + 1)) rem) a) := by
  haveI : Nontrivial (ZMod p) := inferInstance
  set f := ctxPoly p (rModP p rem)
  have hf_monic : f.Monic := ctxPoly_monic p (rModP p rem)
  have hf_deg : f.natDegree = rem.length := by
    simpa [f, rModP] using ctxPoly_natDegree (M₀ := p) (rModP p rem)
  apply (residueCoord (ctxPoly_monic (p ^ (e + 1)) rem) (ctxPoly_map_redCoeff p e rem) hf_deg).injective
  funext i
  rw [lateDivElem, LinearEquiv.apply_symm_apply, residueCoord_apply, evalElem,
    AdjoinRoot.modByMonicHom_mk]
  have hlen : (rLateDiv p (p ^ e) dInv a).length = rem.length := by
    rw [rLateDiv_length, ha.1]
  have hdeg_lt : (evalPoly p (rLateDiv p (p ^ e) dInv a)).degree < f.degree := by
    have h1 := evalPoly_degree_lt p (rLateDiv p (p ^ e) dInv a)
    rw [hlen] at h1
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    exact h1
  rw [(Polynomial.modByMonic_eq_self_iff hf_monic).mpr hdeg_lt, coeff_evalPoly]
  have hi : i.val < (rLateDiv p (p ^ e) dInv a).length := hlen.symm ▸ i.isLt
  rw [dif_pos hi, coordRep_evalElem ha i]
  unfold lateDivCoord
  have hinv_eq : (D' : ZMod p)⁻¹ = (dInv : ZMod p) := by
    have hne : (D' : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdInv; exact zero_ne_one hdInv
    calc (D' : ZMod p)⁻¹ = (D' : ZMod p)⁻¹ * 1 := (mul_one _).symm
      _ = (D' : ZMod p)⁻¹ * ((D' : ZMod p) * (dInv : ZMod p)) := by rw [hdInv]
      _ = ((D' : ZMod p)⁻¹ * (D' : ZMod p)) * (dInv : ZMod p) := by ring
      _ = (dInv : ZMod p) := by rw [inv_mul_cancel₀ hne, one_mul]
  rw [hinv_eq]
  simp only [rLateDiv, rScalar, rModP, rDivNat, List.getElem_map, ZMod.natCast_mod,
    Nat.cast_mul, mul_comm]

end ConcreteRing

/-! ## Section 2: Universal `StackVM` Combinators (`arrayScan`, `arrayRevInPlace`, `ctrlWhile`, `ctrlIf`) -/

section StackVMCombinators

/-! ### 2.1 Pure Left-to-Right Accumulating Map (`scanList`) -/

/-- Left-to-right accumulating scan: transforms `(acc, rows)` into `(acc', rows')`
by threading `acc` through every row with `step`. -/
def scanList {α β : Type*} (step : α × β → α × β) : α → List β → α × List β
  | acc, [] => (acc, [])
  | acc, r :: rs =>
    let p := step (acc, r)
    let rest := scanList step p.1 rs
    (rest.1, p.2 :: rest.2)

@[simp] lemma scanList_nil {α β : Type*} (step : α × β → α × β) (acc : α) :
    scanList step acc [] = (acc, []) := rfl

@[simp] lemma scanList_cons {α β : Type*} (step : α × β → α × β) (acc : α) (r : β) (rs : List β) :
    scanList step acc (r :: rs) =
      let p := step (acc, r)
      let rest := scanList step p.1 rs
      (rest.1, p.2 :: rest.2) := rfl

lemma scanList_length {α β : Type*} (step : α × β → α × β) (acc : α) (rs : List β) :
    (scanList step acc rs).2.length = rs.length := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih => simp [scanList, ih]

lemma scanList_append {α β : Type*} (step : α × β → α × β) (acc : α) (xs ys : List β) :
    scanList step acc (xs ++ ys) =
      let p := scanList step acc xs
      let q := scanList step p.1 ys
      (q.1, p.2 ++ q.2) := by
  induction xs generalizing acc with
  | nil => simp [scanList]
  | cons x xs ih => simp [scanList, ih]

lemma scanList_take_succ {α β : Type*} (step : α × β → α × β) (acc : α) (rs : List β)
    {j : ℕ} (hj : j < rs.length) :
    scanList step acc (rs.take (j + 1)) =
      let prev := scanList step acc (rs.take j)
      let p := step (prev.1, rs[j]'hj)
      (p.1, prev.2 ++ [p.2]) := by
  rw [List.take_succ_eq_append_getElem hj, scanList_append]
  simp [scanList]

lemma scanList_take_length {α β : Type*} (step : α × β → α × β) (acc : α) (rs : List β) :
    scanList step acc (rs.take rs.length) = scanList step acc rs := by
  rw [List.take_length]

lemma scanList_prefix_length_le (step : Tree × Tree → Tree × Tree) (acc : Tree) (rs : List Tree)
    (j : ℕ) :
    (arrayBits (scanList step acc (rs.take j)).2.reverse).length ≤
      (arrayBits (scanList step acc rs).2).length := by
  have hsplit : rs = rs.take j ++ rs.drop j := (List.take_append_drop j rs).symm
  have happ := scanList_append step acc (rs.take j) (rs.drop j)
  rw [← hsplit] at happ
  have h2 : (scanList step acc rs).2 =
      (scanList step acc (rs.take j)).2 ++
        (scanList step (scanList step acc (rs.take j)).1 (rs.drop j)).2 :=
    congrArg Prod.snd happ
  rw [arrayBits_reverse_length, arrayBits_length, arrayBits_length, h2, arrayPrefix_append,
    List.length_append]
  omega

/-! ### 2.2 Universal `arrayScan` Combinator on `StackVM` -/

/-- Sequential composition at a common width bound `W` (avoids nested `max W W`). -/
theorem seq_space_same {m₁ m₂ : StackVM.Machine} {s t u : Store} {n₁ n₂ W : ℕ}
    (h₁ : SpaceRuns m₁ s t n₁ W) (h₂ : SpaceRuns m₂ t u n₂ W) :
    SpaceRuns (m₁.seq m₂) s u (n₁ + n₂) W := by
  simpa only [max_self] using seq_space h₁ h₂

private def arrayScanInit : StackVM.Machine :=
  (swapAuxWorkMachine 0 stash).seq
    ((pushAuxBit false).seq
      ((swapAuxWorkMachine 0 restore).seq stash))

private def arrayScanBody (stepOp : StackVM.Machine) : StackVM.Machine :=
  restore.seq
    (pairTag.seq
      (stepOp.seq
        (unpairTag.seq
          ((swapAuxWorkMachine 0 stash).seq
            (stash.seq
              ((pushAuxBit true).seq
                ((swapAuxWorkMachine 0 restore).seq stash)))))))

private def arrayScanFinish : StackVM.Machine :=
  restore.seq
    ((swapAuxWorkMachine 0 stash).seq
      (arrayRevFromAux.seq (swapAuxWorkMachine 0 restore)))

/-- Universal single-pass accumulating scan over `arrayBits rows` under accumulator `acc`:
`io (acc.bits ++ (arrayBits rows ++ s)) u ──▶ io (acc'.bits ++ (arrayBits rows' ++ s)) u`
where `(acc', rows') = scanList step acc rows`.
Crucially, `work` is EMPTY whenever `stepOp` executes, so `P_spaceRuns_tight` applies directly. -/
def arrayScan (stepOp : StackVM.Machine) : StackVM.Machine :=
  arrayScanInit.seq ((iterLoop (arrayScanBody stepOp)).seq arrayScanFinish)

private lemma arrayScanInit_space (acc : Tree) (rest u : Word) (D_acc W : ℕ)
    (hD : acc.width ≤ D_acc)
    (hW : max (2 * D_acc + rest.length) (2 * D_acc + u.length + 1) + 12 * D_acc + 6 ≤ W) :
    SpaceRuns arrayScanInit (io (acc.bits ++ rest) u) (io rest (acc.bits ++ (false :: u)))
      (18 * D_acc + 10) W := by
  let wAcc0 : Fin 64 → Word := Function.update (fun _ => []) 0 acc.bits
  have hwwAcc0 : workWidth wAcc0 ≤ 2 * D_acc := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wAcc0, Tree.bits_length]; omega
    · simp [wAcc0, hi]
  have hi1 : SpaceRuns (swapAuxWorkMachine 0 stash) (io (acc.bits ++ rest) u)
      (ioWork rest u wAcc0) (6 * D_acc + 3) W := by
    have hst := stash_space acc rest []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst u (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, workWidth_empty]; omega
  have hi2 : SpaceRuns (pushAuxBit false) (ioWork rest u wAcc0)
      (ioWork rest (false :: u) wAcc0) 1 W := by
    have hp := (workFree_pushAuxBit false).spaceRuns (pushAuxBit_space false rest u) wAcc0
    refine hp.mono le_rfl ?_
    simp only [width_io_two, List.length_cons]; omega
  have hi3 : SpaceRuns (swapAuxWorkMachine 0 restore) (ioWork rest (false :: u) wAcc0)
      (io (acc.bits ++ rest) (false :: u)) (6 * D_acc + 3) W := by
    have hre := restore_space acc rest []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre (false :: u) wAcc0 (by simp [wAcc0])
    have hw_empty : Function.update wAcc0 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wAcc0, hi]
    rw [hw_empty, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_cons]; omega
  have hi4 : SpaceRuns stash (io (acc.bits ++ rest) (false :: u))
      (io rest (acc.bits ++ (false :: u))) (6 * D_acc + 3) W := by
    refine (stash_space acc rest (false :: u)).mono (by omega) ?_
    simp only [List.length_cons]; omega
  exact (seq_space_same hi1 (seq_space_same hi2 (seq_space_same hi3 hi4))).mono (by omega) le_rfl

private lemma arrayScanFinish_space (accFinal : Tree) (outFinal : List Tree) (s u : Word)
    (D_acc D_row W : ℕ) (hDa : accFinal.width ≤ D_acc) (hDr : ∀ t ∈ outFinal, t.width ≤ D_row)
    (hW : max ((arrayBits outFinal).length + 2 * D_acc + s.length)
              ((arrayBits outFinal).length + 2 * D_acc + u.length) +
          12 * max D_acc D_row + 7 ≤ W) :
    SpaceRuns arrayScanFinish (io s (accFinal.bits ++ (arrayBits outFinal.reverse ++ u)))
      (io (accFinal.bits ++ (arrayBits outFinal ++ s)) u)
      (outFinal.length * (6 * D_row + 6) + 18 * D_acc + 12) W := by
  let wAccF : Fin 64 → Word := Function.update (fun _ => []) 0 accFinal.bits
  have hwwAccF : workWidth wAccF ≤ 2 * D_acc := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wAccF, Tree.bits_length]; omega
    · simp [wAccF, hi]
  have hf1 : SpaceRuns restore
      (io s (accFinal.bits ++ (arrayBits outFinal.reverse ++ u)))
      (io (accFinal.bits ++ s) (arrayBits outFinal.reverse ++ u)) (6 * D_acc + 3) W := by
    refine (restore_space accFinal s (arrayBits outFinal.reverse ++ u)).mono (by omega) ?_
    simp only [List.length_append, arrayBits_reverse_length]; omega
  have hf2 : SpaceRuns (swapAuxWorkMachine 0 stash)
      (io (accFinal.bits ++ s) (arrayBits outFinal.reverse ++ u))
      (ioWork s (arrayBits outFinal.reverse ++ u) wAccF) (6 * D_acc + 3) W := by
    have hst := stash_space accFinal s []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst
      (arrayBits outFinal.reverse ++ u) (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, arrayBits_reverse_length]; omega
  have hD_out_rev : ∀ t ∈ outFinal.reverse, t.width ≤ D_row :=
    fun t ht => hDr t (List.mem_reverse.mp ht)
  have hf3 : SpaceRuns arrayRevFromAux
      (ioWork s (arrayBits outFinal.reverse ++ u) wAccF)
      (ioWork (arrayBits outFinal ++ s) u wAccF) (outFinal.length * (6 * D_row + 6) + 3) W := by
    have hr := workFree_arrayRevFromAux.spaceRuns
      (arrayRevFromAux_space outFinal.reverse s u D_row hD_out_rev) wAccF
    simp only [List.reverse_reverse, List.length_reverse, arrayBits_reverse_length] at hr
    refine hr.mono le_rfl (by omega)
  have hf4 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork (arrayBits outFinal ++ s) u wAccF)
      (io (accFinal.bits ++ (arrayBits outFinal ++ s)) u) (6 * D_acc + 3) W := by
    have hre := restore_space accFinal (arrayBits outFinal ++ s) []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre u wAccF (by simp [wAccF])
    have hw_empty : Function.update wAccF 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wAccF, hi]
    rw [hw_empty, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append]; omega
  exact (seq_space_same hf1 (seq_space_same hf2 (seq_space_same hf3 hf4))).mono (by omega) le_rfl

private lemma arrayBits_drop_length_le' (ts : List Tree) (j : ℕ) :
    (arrayBits (ts.drop j)).length ≤ (arrayBits ts).length := by
  have h := congrArg List.length (arrayPrefix_append_arrayBits (ts.take j) (ts.drop j))
  rw [List.take_append_drop, List.length_append] at h
  omega

private lemma arrayBits_drop_succ_step' (ts : List Tree) {j : ℕ} (hj : j < ts.length) :
    2 * (ts[j]'hj).width + (arrayBits (ts.drop (j + 1))).length ≤ (arrayBits ts).length := by
  have h1 : arrayBits (ts.drop j) = true :: ((ts[j]'hj).bits ++ arrayBits (ts.drop (j + 1))) := by
    rw [List.drop_eq_getElem_cons hj, arrayBits_cons]
  have h2 := congrArg List.length h1
  simp only [List.length_cons, List.length_append, Tree.bits_length] at h2
  have h3 := arrayBits_drop_length_le' ts j
  omega

theorem arrayScan_space (stepOp : StackVM.Machine) (step : Tree × Tree → Tree × Tree)
    (acc : Tree) (rows : List Tree) (s u : Word) (D_acc D_row T_op W_op : ℕ)
    (hD_acc : ∀ j ≤ rows.length, (scanList step acc (rows.take j)).1.width ≤ D_acc)
    (hD_out : ∀ t ∈ (scanList step acc rows).2, t.width ≤ D_row)
    (hop : ∀ (j : ℕ) (hj : j < rows.length),
      let prev := scanList step acc (rows.take j)
      let next := step (prev.1, rows[j]'hj)
      SpaceRuns stepOp
        (io ((Tree.pair prev.1 (rows[j]'hj)).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits prev.2.reverse ++ u))
        (io ((Tree.pair next.1 next.2).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits prev.2.reverse ++ u))
        T_op W_op) :
    SpaceRuns (arrayScan stepOp) (io (acc.bits ++ (arrayBits rows ++ s)) u)
      (io ((scanList step acc rows).1.bits ++ (arrayBits (scanList step acc rows).2 ++ s)) u)
      (rows.length * (T_op + 24 * D_acc + 12 * D_row + 26) + 36 * D_acc + 24)
      (max W_op
        (max ((arrayBits rows).length + 2 * D_acc + s.length + 2)
          (max ((arrayBits (scanList step acc rows).2).length + 2 * D_acc + s.length + 2)
               ((arrayBits (scanList step acc rows).2).length + 2 * D_acc + u.length + 2)) +
          14 * max D_acc D_row + 10) + 1) := by
  let accAt : ℕ → Tree := fun j => (scanList step acc (rows.take j)).1
  let outAt : ℕ → List Tree := fun j => (scanList step acc (rows.take j)).2
  let outFinal := (scanList step acc rows).2
  let accFinal := (scanList step acc rows).1
  let W := max W_op
    (max ((arrayBits rows).length + 2 * D_acc + s.length + 2)
      (max ((arrayBits outFinal).length + 2 * D_acc + s.length + 2)
           ((arrayBits outFinal).length + 2 * D_acc + u.length + 2)) +
      14 * max D_acc D_row + 10)
  have hacc0 : accAt 0 = acc := rfl
  have hout0 : outAt 0 = [] := rfl
  have haccN : accAt rows.length = accFinal := by simp [accAt, accFinal]
  have houtN : outAt rows.length = outFinal := by simp [outAt, outFinal]
  have hD0 : acc.width ≤ D_acc := hD_acc 0 (Nat.zero_le _)
  have hDN : accFinal.width ≤ D_acc := by simpa [accFinal] using hD_acc rows.length le_rfl
  have hout_ge1 : 1 ≤ (arrayBits outFinal).length := by rw [arrayBits_length]; omega
  have hD_step_row : ∀ j (hj : j < rows.length),
      (step (accAt j, rows[j]'hj)).2.width ≤ D_row := by
    intro j hj
    have hsplit : rows = rows.take (j + 1) ++ rows.drop (j + 1) := (List.take_append_drop _ _).symm
    have happ := congrArg Prod.snd (scanList_append step acc (rows.take (j + 1)) (rows.drop (j + 1)))
    rw [← hsplit, scanList_take_succ step acc rows hj] at happ
    apply hD_out
    rw [happ]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  -- Phase 1: init
  have hinit : SpaceRuns arrayScanInit (io (acc.bits ++ (arrayBits rows ++ s)) u)
      (io (arrayBits rows ++ s) (acc.bits ++ (false :: u))) (18 * D_acc + 10) (W + 1) := by
    refine arrayScanInit_space acc (arrayBits rows ++ s) u D_acc (W + 1) hD0 ?_
    rw [List.length_append]; dsimp only [W]; omega
  -- Phase 2: iterLoop
  let b : ℕ → Bool := fun j => decide (j < rows.length)
  let w : ℕ → Word := fun j =>
    if hj : j < rows.length then (rows[j]'hj).bits ++ (arrayBits (rows.drop (j + 1)) ++ s) else s
  let auxSt : ℕ → Word := fun j => (accAt j).bits ++ (arrayBits (outAt j).reverse ++ u)
  have hbw : ∀ j ≤ rows.length, b j :: w j = arrayBits (rows.drop j) ++ s := by
    intro j hj
    by_cases hlt : j < rows.length
    · simp only [b, w, hlt, decide_true, dite_true]
      rw [List.drop_eq_getElem_cons hlt, arrayBits_cons]
      simp [List.append_assoc]
    · have heq : j = rows.length := by omega
      subst heq; simp [b, w]
  have hloop : SpaceRuns (iterLoop (arrayScanBody stepOp))
      (io (b 0 :: w 0) (auxSt 0)) (io (w rows.length) (auxSt rows.length))
      (rows.length * ((T_op + 24 * D_acc + 6 * D_row + 18) + 2) + 2) (W + 1) := by
    refine iterLoop_space _ b w auxSt rows.length
      (T_op + 24 * D_acc + 6 * D_row + 18) W (fun j hj => by simp [b, hj]) ?_ (by simp [b]) ?_
    · intro j hj
      have hDj : (accAt j).width ≤ D_acc := hD_acc j (Nat.le_of_lt hj)
      have hDsucc : (accAt (j + 1)).width ≤ D_acc := hD_acc (j + 1) hj
      have hstep_eq : scanList step acc (rows.take (j + 1)) =
          ((step (accAt j, rows[j]'hj)).1, outAt j ++ [(step (accAt j, rows[j]'hj)).2]) :=
        scanList_take_succ step acc rows hj
      have hacc_next : accAt (j + 1) = (step (accAt j, rows[j]'hj)).1 :=
        congrArg Prod.fst hstep_eq
      have hout_next : outAt (j + 1) = outAt j ++ [(step (accAt j, rows[j]'hj)).2] :=
        congrArg Prod.snd hstep_eq
      set rowOut := (step (accAt j, rows[j]'hj)).2
      have hDrow_j : rowOut.width ≤ D_row := hD_step_row j hj
      have hlen_outj : (arrayBits (outAt j).reverse).length ≤ (arrayBits outFinal).length :=
        scanList_prefix_length_le step acc rows j
      have hlen_outn : (arrayBits (outAt (j + 1)).reverse).length ≤ (arrayBits outFinal).length :=
        scanList_prefix_length_le step acc rows (j + 1)
      have hlen_step : 2 * (rows[j]'hj).width + (arrayBits (rows.drop (j + 1))).length ≤
          (arrayBits rows).length := arrayBits_drop_succ_step' rows hj
      have hlen_drop1 : (arrayBits (rows.drop (j + 1))).length ≤ (arrayBits rows).length :=
        arrayBits_drop_length_le' rows (j + 1)
      have hwj : w j = (rows[j]'hj).bits ++ (arrayBits (rows.drop (j + 1)) ++ s) := by simp [w, hj]
      rw [hwj]
      have hb1 : SpaceRuns restore
          (io ((rows[j]'hj).bits ++ (arrayBits (rows.drop (j + 1)) ++ s)) (auxSt j))
          (io ((accAt j).bits ++ ((rows[j]'hj).bits ++ (arrayBits (rows.drop (j + 1)) ++ s)))
            (arrayBits (outAt j).reverse ++ u)) (6 * D_acc + 3) W := by
        refine (restore_space (accAt j)
          ((rows[j]'hj).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
          (arrayBits (outAt j).reverse ++ u)).mono (by omega) ?_
        simp only [List.length_append, Tree.bits_length]; dsimp only [W]; omega
      have hb2 : SpaceRuns pairTag
          (io ((accAt j).bits ++ ((rows[j]'hj).bits ++ (arrayBits (rows.drop (j + 1)) ++ s)))
            (arrayBits (outAt j).reverse ++ u))
          (io ((Tree.pair (accAt j) (rows[j]'hj)).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt j).reverse ++ u)) 1 W := by
        refine (pairTag_space (accAt j) (rows[j]'hj) (arrayBits (rows.drop (j + 1)) ++ s)
          (arrayBits (outAt j).reverse ++ u)).mono le_rfl ?_
        simp only [List.length_append]; dsimp only [W]; omega
      have hb3 : SpaceRuns stepOp
          (io ((Tree.pair (accAt j) (rows[j]'hj)).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt j).reverse ++ u))
          (io ((Tree.pair (accAt (j + 1)) rowOut).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt j).reverse ++ u)) T_op W := by
        rw [hacc_next]
        exact (hop j hj).mono le_rfl (le_max_left _ _)
      have hb4 : SpaceRuns unpairTag
          (io ((Tree.pair (accAt (j + 1)) rowOut).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt j).reverse ++ u))
          (io ((accAt (j + 1)).bits ++ (rowOut.bits ++ (arrayBits (rows.drop (j + 1)) ++ s)))
            (arrayBits (outAt j).reverse ++ u)) 1 W := by
        refine (unpairTag_space (accAt (j + 1)) rowOut (arrayBits (rows.drop (j + 1)) ++ s)
          (arrayBits (outAt j).reverse ++ u)).mono le_rfl ?_
        simp only [List.length_append]; dsimp only [W]; omega
      let wAccN : Fin 64 → Word := Function.update (fun _ => []) 0 (accAt (j + 1)).bits
      have hwwAccN : workWidth wAccN ≤ 2 * D_acc := by
        rw [workWidth_le_iff]; intro i
        by_cases hi : i = 0
        · subst hi; simp [wAccN, Tree.bits_length]; omega
        · simp [wAccN, hi]
      have hb5 : SpaceRuns (swapAuxWorkMachine 0 stash)
          (io ((accAt (j + 1)).bits ++ (rowOut.bits ++ (arrayBits (rows.drop (j + 1)) ++ s)))
            (arrayBits (outAt j).reverse ++ u))
          (ioWork (rowOut.bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt j).reverse ++ u) wAccN) (6 * D_acc + 3) W := by
        have hst := stash_space (accAt (j + 1)) (rowOut.bits ++ (arrayBits (rows.drop (j + 1)) ++ s)) []
        rw [List.append_nil] at hst
        have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst
          (arrayBits (outAt j).reverse ++ u) (fun _ => []) rfl
        refine hs.mono (by omega) ?_
        simp only [List.length_nil, List.length_append, Tree.bits_length, workWidth_empty]
        dsimp only [W]; omega
      have hb6 : SpaceRuns stash
          (ioWork (rowOut.bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt j).reverse ++ u) wAccN)
          (ioWork (arrayBits (rows.drop (j + 1)) ++ s)
            (rowOut.bits ++ (arrayBits (outAt j).reverse ++ u)) wAccN) (6 * D_row + 3) W := by
        have hs := workFree_stash.spaceRuns
          (stash_space rowOut (arrayBits (rows.drop (j + 1)) ++ s)
            (arrayBits (outAt j).reverse ++ u)) wAccN
        refine hs.mono (by omega) ?_
        simp only [List.length_append]; dsimp only [W]; omega
      have haux_next : true :: (rowOut.bits ++ (arrayBits (outAt j).reverse ++ u)) =
          arrayBits (outAt (j + 1)).reverse ++ u := by
        rw [hout_next]; simp [List.reverse_append, List.append_assoc]
      have hb7 : SpaceRuns (pushAuxBit true)
          (ioWork (arrayBits (rows.drop (j + 1)) ++ s)
            (rowOut.bits ++ (arrayBits (outAt j).reverse ++ u)) wAccN)
          (ioWork (arrayBits (rows.drop (j + 1)) ++ s)
            (arrayBits (outAt (j + 1)).reverse ++ u) wAccN) 1 W := by
        have hp := (workFree_pushAuxBit true).spaceRuns
          (pushAuxBit_space true (arrayBits (rows.drop (j + 1)) ++ s)
            (rowOut.bits ++ (arrayBits (outAt j).reverse ++ u))) wAccN
        rw [haux_next] at hp
        refine hp.mono le_rfl ?_
        simp only [width_io_two, List.length_append]; dsimp only [W]; omega
      have hb8 : SpaceRuns (swapAuxWorkMachine 0 restore)
          (ioWork (arrayBits (rows.drop (j + 1)) ++ s)
            (arrayBits (outAt (j + 1)).reverse ++ u) wAccN)
          (io ((accAt (j + 1)).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt (j + 1)).reverse ++ u)) (6 * D_acc + 3) W := by
        have hre := restore_space (accAt (j + 1)) (arrayBits (rows.drop (j + 1)) ++ s) []
        rw [List.append_nil] at hre
        have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre
          (arrayBits (outAt (j + 1)).reverse ++ u) wAccN (by simp [wAccN])
        have hw_empty : Function.update wAccN 0 [] = fun _ => [] := by
          funext i; by_cases hi : i = 0 <;> simp [wAccN, hi]
        rw [hw_empty, ioWork_empty] at hs
        refine hs.mono (by omega) ?_
        simp only [List.length_nil, List.length_append]; dsimp only [W]; omega
      have hb9 : SpaceRuns stash
          (io ((accAt (j + 1)).bits ++ (arrayBits (rows.drop (j + 1)) ++ s))
            (arrayBits (outAt (j + 1)).reverse ++ u))
          (io (b (j + 1) :: w (j + 1)) (auxSt (j + 1))) (6 * D_acc + 3) W := by
        rw [hbw (j + 1) hj]
        refine (stash_space (accAt (j + 1)) (arrayBits (rows.drop (j + 1)) ++ s)
          (arrayBits (outAt (j + 1)).reverse ++ u)).mono (by omega) ?_
        simp only [List.length_append]; dsimp only [W]; omega
      have hbody := seq_space_same hb1 (seq_space_same hb2 (seq_space_same hb3 (seq_space_same hb4
        (seq_space_same hb5 (seq_space_same hb6 (seq_space_same hb7 (seq_space_same hb8 hb9)))))))
      exact hbody.mono (by omega) le_rfl
    · simp only [w, lt_irrefl, dite_false, auxSt, haccN, houtN, width_io_two,
        List.length_append, Tree.bits_length, arrayBits_reverse_length, W]
      omega
  -- Phase 3: finish
  have hfin : SpaceRuns arrayScanFinish
      (io s (accFinal.bits ++ (arrayBits outFinal.reverse ++ u)))
      (io (accFinal.bits ++ (arrayBits outFinal ++ s)) u)
      (rows.length * (6 * D_row + 6) + 18 * D_acc + 12) (W + 1) := by
    have h := arrayScanFinish_space accFinal outFinal s u D_acc D_row (W + 1) hDN hD_out (by
      dsimp only [W]; omega)
    have hlen_out : outFinal.length = rows.length := scanList_length step acc rows
    rwa [hlen_out] at h
  -- Stitch all three phases
  have hstart : b 0 :: w 0 = arrayBits rows ++ s := by simpa using hbw 0 (Nat.zero_le _)
  have hwend : w rows.length = s := by simp [w]
  rw [hstart, hwend] at hloop
  simp only [auxSt, hacc0, hout0, haccN, houtN, List.reverse_nil, arrayBits_nil,
    List.singleton_append] at hloop
  have hall := seq_space_same hinit (seq_space_same hloop hfin)
  refine hall.mono ?_ le_rfl
  have htime :
      (18 * D_acc + 10) +
      ((rows.length * (T_op + 24 * D_acc + 6 * D_row + 18 + 2) + 2) +
       (rows.length * (6 * D_row + 6) + 18 * D_acc + 12)) =
      rows.length * (T_op + 24 * D_acc + 12 * D_row + 26) + 36 * D_acc + 24 := by ring
  omega

/-- Convenient suffix-parametric corollary of `arrayScan_space` (for `P_spaceRuns_tight` steps). -/
theorem arrayScan_space_of_suffix (stepOp : StackVM.Machine) (step : Tree × Tree → Tree × Tree)
    (acc : Tree) (rows : List Tree) (s u : Word) (D_acc D_row T_op W_extra : ℕ)
    (hD_acc : ∀ j ≤ rows.length, (scanList step acc (rows.take j)).1.width ≤ D_acc)
    (hD_in : ∀ t ∈ rows, t.width ≤ D_row)
    (hD_out : ∀ t ∈ (scanList step acc rows).2, t.width ≤ D_row)
    (hop : ∀ (a t : Tree), a.width ≤ D_acc → t.width ≤ D_row → ∀ s' u' : Word,
      SpaceRuns stepOp (io ((Tree.pair a t).bits ++ s') u')
        (io ((Tree.pair (step (a, t)).1 (step (a, t)).2).bits ++ s') u')
        T_op (max (2 * (Tree.pair a t).width + s'.length) u'.length + W_extra)) :
    SpaceRuns (arrayScan stepOp) (io (acc.bits ++ (arrayBits rows ++ s)) u)
      (io ((scanList step acc rows).1.bits ++ (arrayBits (scanList step acc rows).2 ++ s)) u)
      (rows.length * (T_op + 24 * D_acc + 12 * D_row + 26) + 36 * D_acc + 24)
      (max ((arrayBits rows).length + 2 * D_acc + s.length + 2)
        (max ((arrayBits (scanList step acc rows).2).length + 2 * D_acc + s.length + 2)
             ((arrayBits (scanList step acc rows).2).length + 2 * D_acc + u.length + 2)) +
        max W_extra (14 * max D_acc D_row + 10) + 1) := by
  let W_op :=
    max ((arrayBits rows).length + 2 * D_acc + s.length + 2)
      ((arrayBits (scanList step acc rows).2).length + u.length) + W_extra
  have h := arrayScan_space stepOp step acc rows s u D_acc D_row T_op W_op hD_acc hD_out
    (fun j hj => ?_)
  · exact h.mono le_rfl (by dsimp only [W_op]; omega)
  · have hrun := hop (scanList step acc (rows.take j)).1 (rows[j]'hj)
      (hD_acc j (Nat.le_of_lt hj)) (hD_in _ (List.getElem_mem hj))
      (arrayBits (rows.drop (j + 1)) ++ s)
      (arrayBits (scanList step acc (rows.take j)).2.reverse ++ u)
    refine hrun.mono le_rfl ?_
    have hm : 2 * (Tree.pair (scanList step acc (rows.take j)).1 (rows[j]'hj)).width +
        (arrayBits (rows.drop (j + 1)) ++ s).length ≤
        (arrayBits rows).length + 2 * D_acc + s.length + 2 := by
      simp only [Tree.width, List.length_append]
      have hDj := hD_acc j (Nat.le_of_lt hj)
      have hst := arrayBits_drop_succ_step' rows hj
      omega
    have ha : (arrayBits (scanList step acc (rows.take j)).2.reverse ++ u).length ≤
        (arrayBits (scanList step acc rows).2).length + u.length := by
      rw [List.length_append]
      have hp := scanList_prefix_length_le step acc rows j
      omega
    dsimp only [W_op]; omega

/-! ### 2.3 In-Place Array Reversal (`arrayRevInPlace` and `arrayRevUnderAcc`) -/

/-- Reverse `arrayBits ts` in place on `main` using 3 reversals (`main → aux → work 0 → main`),
preserving suffix `s` and `aux` `u`. -/
def arrayRevInPlace : StackVM.Machine :=
  arrayRevToAux.seq
    (((swapAuxWorkMachine 0 arrayRevToAux).flip).seq
      (swapAuxWorkMachine 0 arrayRevFromAux))

/-- Reverse `arrayBits ts` on `main` underneath an accumulator tree `acc`. -/
def arrayRevUnderAcc : StackVM.Machine :=
  stash.seq (arrayRevInPlace.seq restore)

theorem arrayRevInPlace_space (ts : List Tree) (s u : Word) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns arrayRevInPlace (io (arrayBits ts ++ s) u) (io (arrayBits ts.reverse ++ s) u)
      (ts.length * (18 * D + 18) + 9)
      (max ((arrayBits ts).length + s.length) ((arrayBits ts).length + u.length) + 12 * D + 7) := by
  let W := max ((arrayBits ts).length + s.length) ((arrayBits ts).length + u.length) + 12 * D + 7
  have hDrev : ∀ t ∈ ts.reverse, t.width ≤ D := fun t ht => hD t (List.mem_reverse.mp ht)
  -- Step 1: main -> aux (reversed)
  have h1 : SpaceRuns arrayRevToAux (io (arrayBits ts ++ s) u)
      (io s (arrayBits ts.reverse ++ u)) (ts.length * (6 * D + 6) + 3) W :=
    (arrayRevToAux_space ts s u D hD).mono le_rfl le_rfl
  -- Step 2: aux -> work 0 (reversed back to ts)
  let wTs : Fin 64 → Word := Function.update (fun _ => []) 0 (arrayBits ts)
  have h2 : SpaceRuns (swapAuxWorkMachine 0 arrayRevToAux).flip
      (io s (arrayBits ts.reverse ++ u)) (ioWork s u wTs) (ts.length * (6 * D + 6) + 3) W := by
    have hr := arrayRevToAux_space ts.reverse u [] D hDrev
    simp only [List.reverse_reverse, List.length_reverse, List.append_nil,
      arrayBits_reverse_length] at hr
    have hs := workFree_arrayRevToAux.swapAuxWork_spaceRuns 0 hr s (fun _ => []) rfl
    have hf := flip_space hs
    have hf1 : (ioWork (arrayBits ts.reverse ++ u) s (fun _ => [])).flip =
        io s (arrayBits ts.reverse ++ u) := rfl
    have hf2 : (ioWork u s wTs).flip = ioWork s u wTs := rfl
    rw [hf1, hf2] at hf
    refine hf.mono le_rfl ?_
    simp only [List.length_nil, workWidth_empty]
    dsimp only [W]; omega
  -- Step 3: work 0 -> main (reversed to ts.reverse)
  have h3 : SpaceRuns (swapAuxWorkMachine 0 arrayRevFromAux)
      (ioWork s u wTs) (io (arrayBits ts.reverse ++ s) u) (ts.length * (6 * D + 6) + 3) W := by
    have hr := arrayRevFromAux_space ts s [] D hD
    rw [List.append_nil] at hr
    have hs := workFree_arrayRevFromAux.swapAuxWork_spaceRuns 0 hr u wTs (by simp [wTs])
    have hw_empty : Function.update wTs 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wTs, hi]
    rw [hw_empty, ioWork_empty] at hs
    refine hs.mono le_rfl ?_
    have hww : workWidth wTs ≤ (arrayBits ts).length := by
      rw [workWidth_le_iff]; intro i
      by_cases hi : i = 0
      · subst hi; simp [wTs]
      · simp [wTs, hi]
    simp only [List.length_nil]
    dsimp only [W]; omega
  have hall := seq_space h1 (seq_space h2 h3)
  refine hall.mono ?_ (by omega)
  have : ts.length * (6 * D + 6) + 3 + (ts.length * (6 * D + 6) + 3 +
      (ts.length * (6 * D + 6) + 3)) = ts.length * (18 * D + 18) + 9 := by ring
  omega

theorem arrayRevUnderAcc_space (acc : Tree) (ts : List Tree) (s u : Word) (D_acc D_row : ℕ)
    (hDa : acc.width ≤ D_acc) (hDr : ∀ t ∈ ts, t.width ≤ D_row) :
    SpaceRuns arrayRevUnderAcc (io (acc.bits ++ (arrayBits ts ++ s)) u)
      (io (acc.bits ++ (arrayBits ts.reverse ++ s)) u)
      (ts.length * (18 * D_row + 18) + 12 * D_acc + 15)
      (max ((arrayBits ts).length + 2 * D_acc + s.length)
           ((arrayBits ts).length + 2 * D_acc + u.length) + 12 * max D_acc D_row + 7) := by
  let W := max ((arrayBits ts).length + 2 * D_acc + s.length)
    ((arrayBits ts).length + 2 * D_acc + u.length) + 12 * max D_acc D_row + 7
  have h1 : SpaceRuns stash (io (acc.bits ++ (arrayBits ts ++ s)) u)
      (io (arrayBits ts ++ s) (acc.bits ++ u)) (6 * D_acc + 3) W := by
    refine (stash_space acc (arrayBits ts ++ s) u).mono (by omega) ?_
    rw [List.length_append]; dsimp only [W]; omega
  have h2 : SpaceRuns arrayRevInPlace (io (arrayBits ts ++ s) (acc.bits ++ u))
      (io (arrayBits ts.reverse ++ s) (acc.bits ++ u)) (ts.length * (18 * D_row + 18) + 9) W := by
    refine (arrayRevInPlace_space ts s (acc.bits ++ u) D_row hDr).mono le_rfl ?_
    simp only [List.length_append, Tree.bits_length]; dsimp only [W]; omega
  have h3 : SpaceRuns restore (io (arrayBits ts.reverse ++ s) (acc.bits ++ u))
      (io (acc.bits ++ (arrayBits ts.reverse ++ s)) u) (6 * D_acc + 3) W := by
    refine (restore_space acc (arrayBits ts.reverse ++ s) u).mono (by omega) ?_
    simp only [List.length_append, arrayBits_reverse_length]; dsimp only [W]; omega
  have hall := seq_space h1 (seq_space h2 h3)
  refine hall.mono ?_ (by omega)
  have : 6 * D_acc + 3 + (ts.length * (18 * D_row + 18) + 9 + (6 * D_acc + 3)) =
      ts.length * (18 * D_row + 18) + 12 * D_acc + 15 := by ring
  omega

/-! ### 2.4 Control-Guarded Loop (`ctrlWhile`) and Conditional (`ctrlIf`) -/

private lemma encode_true_bits : (encode true).bits = [true, true, false, false] := rfl
private lemma encode_false_bits : (encode false).bits = [false, false] := rfl

private def pop2 : StackVM.Machine := popMain.seq popMain
private def pop4 : StackVM.Machine := pop2.seq pop2

private theorem pop2_space (b₁ b₂ : Bool) (w u : Word) :
    SpaceRuns pop2 (io (b₁ :: b₂ :: w) u) (io w u) 2 (max (w.length + 2) u.length) := by
  have h1 := popMain_space b₁ (b₂ :: w) u
  have h2 := popMain_space b₂ w u
  refine (seq_space h1 h2).mono le_rfl ?_
  simp only [width_io_two, List.length_cons]; omega

private theorem pop4_space (b₁ b₂ b₃ b₄ : Bool) (w u : Word) :
    SpaceRuns pop4 (io (b₁ :: b₂ :: b₃ :: b₄ :: w) u) (io w u) 4 (max (w.length + 4) u.length) := by
  have h1 := pop2_space b₁ b₂ (b₃ :: b₄ :: w) u
  have h2 := pop2_space b₃ b₄ w u
  refine (seq_space h1 h2).mono le_rfl ?_
  simp only [List.length_cons]; omega

/-- Control-guarded while-loop: `condOp` maps `encode c ↦ encode (cond c, c)`.
While `cond c = true`, pops `(encode true).bits`, runs `body`, and re-evaluates `condOp`. -/
def ctrlWhile (condOp body : StackVM.Machine) : StackVM.Machine :=
  (condOp.seq unpairTag).seq
    ((Machine.loop headMainTrue (pop4.seq (body.seq (condOp.seq unpairTag)))).seq pop2)

/-- Control-guarded branch: `condOp` maps `encode c ↦ encode (cond c, c)`.
Runs `mT` if `cond c = true`, else `mF`. -/
def ctrlIf (condOp mT mF : StackVM.Machine) : StackVM.Machine :=
  (condOp.seq unpairTag).seq
    (Machine.branch headMainTrue (pop4.seq mT) (pop2.seq mF))

theorem ctrlWhile_space {C : Type} [Pack C] (condOp body : StackVM.Machine)
    (cond : C → Bool) (cs : ℕ → C) (rests : ℕ → Word) (u : Word)
    (N T_cond T_body W : ℕ)
    (hgo : ∀ j < N, cond (cs j) = true)
    (hend : cond (cs N) = false)
    (hcond : ∀ j ≤ N,
      SpaceRuns condOp (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cond (cs j), cs j)).bits ++ rests j) u) T_cond W)
    (hbody : ∀ j < N,
      SpaceRuns body (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u) T_body W) :
    SpaceRuns (ctrlWhile condOp body)
      (io ((encode (cs 0)).bits ++ rests 0) u)
      (io ((encode (cs N)).bits ++ rests N) u)
      (N * (T_body + T_cond + 6) + T_cond + 4) (W + 4) := by
  have hcond_unpair : ∀ j ≤ N,
      SpaceRuns (condOp.seq unpairTag)
        (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cond (cs j))).bits ++ ((encode (cs j)).bits ++ rests j)) u)
        (T_cond + 1) (W + 4) := by
    intro j hj
    have hc := hcond j hj
    have hwend := spaceRuns_width_end hc
    have hu := unpairTag_space (encode (cond (cs j))) (encode (cs j)) (rests j) u
    have hu' : SpaceRuns unpairTag
        (io ((encode (cond (cs j), cs j)).bits ++ rests j) u)
        (io ((encode (cond (cs j))).bits ++ ((encode (cs j)).bits ++ rests j)) u) 1 (W + 4) := by
      refine hu.mono le_rfl ?_
      simp only [width_io_two, List.length_append, Tree.bits_length, encode, Tree.width] at hwend ⊢
      omega
    exact (seq_space (hc.mono le_rfl (Nat.le_add_right W 4)) hu').mono le_rfl (by simp)
  let st : ℕ → Store := fun j =>
    io ((encode (cond (cs j))).bits ++ ((encode (cs j)).bits ++ rests j)) u
  have hloop : SpaceRuns
      (Machine.loop headMainTrue (pop4.seq (body.seq (condOp.seq unpairTag))))
      (st 0) (st N) (N * ((4 + (T_body + (T_cond + 1))) + 1) + 1) (W + 4) := by
    refine loop_series_space st N (4 + (T_body + (T_cond + 1))) (W + 4) ?_ ?_ ?_ ?_
    · intro j hj
      dsimp only [st]
      rw [hgo j hj, encode_true_bits]
      simp [headMainTrue, observe, io, peek]
    · intro j hj
      have hbj := hbody j hj
      have hws := spaceRuns_width_start hbj
      have hp4 : SpaceRuns pop4 (st j) (io ((encode (cs j)).bits ++ rests j) u) 4 (W + 4) := by
        dsimp only [st]
        rw [hgo j hj, encode_true_bits]
        refine (pop4_space true true false false ((encode (cs j)).bits ++ rests j) u).mono le_rfl ?_
        simp only [width_io_two] at hws
        omega
      have hstep := seq_space hp4
        (seq_space (hbj.mono le_rfl (Nat.le_add_right W 4)) (hcond_unpair (j + 1) hj))
      exact hstep.mono le_rfl (by simp)
    · dsimp only [st]
      rw [hend, encode_false_bits]
      simp [headMainTrue, observe, io, peek]
    · have hcN := hcond N le_rfl
      have hwend := spaceRuns_width_end hcN
      simp only [st, width_io_two, List.length_append, Tree.bits_length, encode, Tree.width] at hwend ⊢
      omega
  have hpop2 : SpaceRuns pop2 (st N) (io ((encode (cs N)).bits ++ rests N) u) 2 (W + 4) := by
    dsimp only [st]
    rw [hend, encode_false_bits]
    have hws := spaceRuns_width_start (hcond N le_rfl)
    refine (pop2_space false false ((encode (cs N)).bits ++ rests N) u).mono le_rfl ?_
    simp only [width_io_two] at hws
    omega
  have hall := seq_space (hcond_unpair 0 (Nat.zero_le N)) (seq_space hloop hpop2)
  refine hall.mono ?_ (by simp)
  have : T_cond + 1 + (N * (4 + (T_body + (T_cond + 1)) + 1) + 1 + 2) =
      N * (T_body + T_cond + 6) + T_cond + 4 := by ring
  omega

theorem ctrlIf_true_space {C : Type} [Pack C] (condOp mT mF : StackVM.Machine)
    (cond : C → Bool) (c : C) (rest u : Word) (t : Store) (T_cond T_T W : ℕ)
    (hc_true : cond c = true)
    (hcond : SpaceRuns condOp (io ((encode c).bits ++ rest) u)
      (io ((encode (cond c, c)).bits ++ rest) u) T_cond W)
    (hT : SpaceRuns mT (io ((encode c).bits ++ rest) u) t T_T W) :
    SpaceRuns (ctrlIf condOp mT mF) (io ((encode c).bits ++ rest) u) t
      (T_cond + T_T + 6) (W + 4) := by
  have hwend := spaceRuns_width_end hcond
  have hws := spaceRuns_width_start hT
  have hu : SpaceRuns unpairTag
      (io ((encode (cond c, c)).bits ++ rest) u)
      (io ((encode (cond c)).bits ++ ((encode c).bits ++ rest)) u) 1 (W + 4) := by
    refine (unpairTag_space (encode (cond c)) (encode c) rest u).mono le_rfl ?_
    simp only [width_io_two, List.length_append, Tree.bits_length, encode, Tree.width] at hwend ⊢
    omega
  have hp4 : SpaceRuns pop4
      (io ((encode (cond c)).bits ++ ((encode c).bits ++ rest)) u)
      (io ((encode c).bits ++ rest) u) 4 (W + 4) := by
    rw [hc_true, encode_true_bits]
    refine (pop4_space true true false false ((encode c).bits ++ rest) u).mono le_rfl ?_
    simp only [width_io_two] at hws; omega
  have hbr := branch_yes_space (m₂ := pop2.seq mF) (g := headMainTrue)
    (by rw [hc_true, encode_true_bits]; simp [headMainTrue, observe, io, peek])
    (seq_space_same hp4 (hT.mono le_rfl (Nat.le_add_right W 4)))
  exact (seq_space_same (seq_space_same (hcond.mono le_rfl (Nat.le_add_right W 4)) hu) hbr).mono
    (by omega) le_rfl

theorem ctrlIf_false_space {C : Type} [Pack C] (condOp mT mF : StackVM.Machine)
    (cond : C → Bool) (c : C) (rest u : Word) (t : Store) (T_cond T_F W : ℕ)
    (hc_false : cond c = false)
    (hcond : SpaceRuns condOp (io ((encode c).bits ++ rest) u)
      (io ((encode (cond c, c)).bits ++ rest) u) T_cond W)
    (hF : SpaceRuns mF (io ((encode c).bits ++ rest) u) t T_F W) :
    SpaceRuns (ctrlIf condOp mT mF) (io ((encode c).bits ++ rest) u) t
      (T_cond + T_F + 4) (W + 4) := by
  have hwend := spaceRuns_width_end hcond
  have hws := spaceRuns_width_start hF
  have hu : SpaceRuns unpairTag
      (io ((encode (cond c, c)).bits ++ rest) u)
      (io ((encode (cond c)).bits ++ ((encode c).bits ++ rest)) u) 1 (W + 4) := by
    refine (unpairTag_space (encode (cond c)) (encode c) rest u).mono le_rfl ?_
    simp only [width_io_two, List.length_append, Tree.bits_length, encode, Tree.width] at hwend ⊢
    omega
  have hp2 : SpaceRuns pop2
      (io ((encode (cond c)).bits ++ ((encode c).bits ++ rest)) u)
      (io ((encode c).bits ++ rest) u) 2 (W + 4) := by
    rw [hc_false, encode_false_bits]
    refine (pop2_space false false ((encode c).bits ++ rest) u).mono le_rfl ?_
    simp only [width_io_two] at hws; omega
  have hbr := branch_no_space (m₁ := pop4.seq mT) (g := headMainTrue)
    (by rw [hc_false, encode_false_bits]; simp [headMainTrue, observe, io, peek])
    (seq_space_same hp2 (hF.mono le_rfl (Nat.le_add_right W 4)))
  exact (seq_space_same (seq_space_same (hcond.mono le_rfl (Nat.le_add_right W 4)) hu) hbr).mono
    (by omega) le_rfl

end StackVMCombinators

/-! ## Section 3: Array-of-Structs (AoS) Register Bank, `AoSRuns`, and Compositional `Realizes` -/

section AoSFramework

/-- Fixed number of `RingElem` columns per row in the AoS array (`24` slots). -/
def numSlots : ℕ := 24
/-- Fixed number of small integer registers in `Ctrl`. -/
def numIRegs : ℕ := 10
/-- Fixed number of `RingElem` scalar registers in `Ctrl`. -/
def numSRegs : ℕ := 8

/-- One row of the AoS array (canonical length `numSlots = 24`). -/
abbrev Row := List RingElem

/-- Control record: `(ctx, (iregs, sregs))`. -/
abbrev Ctrl := RingCtx × (List ℕ × List RingElem)

/-- Valid AoS row: length `numSlots` and every entry `ValidElem ctx`. -/
def ValidRow (ctx : RingCtx) (r : Row) : Prop :=
  r.length = numSlots ∧ ∀ e ∈ r, ValidElem ctx e

/-- Valid AoS control record for array length `L` and integer bound `B`. -/
def ValidCtrl (ctx : RingCtx) (L B : ℕ) (c : Ctrl) : Prop :=
  c.1 = ctx ∧ ValidRingCtx ctx ∧ L ≤ B ∧
  c.2.1.length = numIRegs ∧ (∀ x ∈ c.2.1, x ≤ B) ∧ c.2.1.getD 4 0 = L ∧
  c.2.2.length = numSRegs ∧ (∀ e ∈ c.2.2, ValidElem ctx e)

/-- Full AoS state invariant. -/
def ValidState (ctx : RingCtx) (L B : ℕ) (c : Ctrl) (rs : List Row) : Prop :=
  ValidCtrl ctx L B c ∧ rs.length = L ∧ ∀ r ∈ rs, ValidRow ctx r

/-- Uniform tree-width bound for a valid `Row`. -/
def rowWidthBound (ctx : RingCtx) : ℕ :=
  numSlots * (elemWidthBound ctx + 1) + 1

/-- Uniform tree-width bound for a valid `RingCtx`. -/
def ctxWidthBound (ctx : RingCtx) : ℕ :=
  (ctx.1.size + 1) + elemWidthBound ctx + 1

/-- Uniform tree-width bound for a valid `Ctrl`. -/
def ctrlWidthBound (ctx : RingCtx) (B : ℕ) : ℕ :=
  ctxWidthBound ctx + (numIRegs * (B.size + 2) + 1) +
    (numSRegs * (elemWidthBound ctx + 1) + 1) + 2

/-- Uniform bit-length bound for `arrayBits (rs.map encode)` of length `L`. -/
def arrayWidthBound (ctx : RingCtx) (L : ℕ) : ℕ :=
  L * (2 * rowWidthBound ctx + 1) + 1

/-- Single polynomial scale unit `D_unit ctx B = O(D_R + log B)` (always `≥ 4`). -/
def D_unit (ctx : RingCtx) (B : ℕ) : ℕ :=
  ctrlWidthBound ctx B + rowWidthBound ctx + 4

lemma D_unit_ge_two (ctx : RingCtx) (B : ℕ) : 2 ≤ D_unit ctx B := by
  unfold D_unit; omega

lemma width_encode_row_le {ctx : RingCtx} {r : Row} (hr : ValidRow ctx r) :
    (encode r).width ≤ rowWidthBound ctx := by
  have h1 := width_encode_list_le r (w := elemWidthBound ctx)
    (fun e he => width_encode_ringElem_le (hr.2 e he))
  rw [hr.1] at h1
  exact h1

lemma width_encode_ctx_le {ctx : RingCtx} (hctx : ValidRingCtx ctx) :
    (encode ctx).width ≤ ctxWidthBound ctx := by
  have hrem : (encode ctx.2).width ≤ elemWidthBound ctx :=
    width_encode_ringElem_le ⟨rfl, hctx.2⟩
  change (encode ctx.1).width + (encode ctx.2).width + 1 ≤ ctxWidthBound ctx
  rw [width_encode_nat]
  unfold ctxWidthBound
  omega

lemma width_encode_ctrl_le {ctx : RingCtx} {L B : ℕ} {c : Ctrl} (hc : ValidCtrl ctx L B c) :
    (encode c).width ≤ ctrlWidthBound ctx B := by
  rcases hc with ⟨hctx_eq, hctx, _, hilen, hibnd, _, hslen, hsbnd⟩
  have h1 : (encode c.1).width ≤ ctxWidthBound ctx := by
    rw [hctx_eq]; exact width_encode_ctx_le hctx
  have h2 : (encode c.2.1).width ≤ numIRegs * (B.size + 2) + 1 := by
    have h := width_encode_list_le c.2.1 (w := B.size + 1) (fun x hx => by
      rw [width_encode_nat]
      exact Nat.succ_le_succ (Nat.size_le_size (hibnd x hx)))
    rw [hilen] at h; exact h
  have h3 : (encode c.2.2).width ≤ numSRegs * (elemWidthBound ctx + 1) + 1 := by
    have h := width_encode_list_le c.2.2 (w := elemWidthBound ctx) (fun e he =>
      width_encode_ringElem_le (hsbnd e he))
    rw [hslen] at h; exact h
  change (encode c.1).width + ((encode c.2.1).width + (encode c.2.2).width + 1) + 1 ≤
    ctrlWidthBound ctx B
  unfold ctrlWidthBound
  omega

lemma arrayBits_rows_length_le {ctx : RingCtx} {L : ℕ} {rs : List Row}
    (hlen : rs.length = L) (hvalid : ∀ r ∈ rs, ValidRow ctx r) :
    (arrayBits (rs.map encode)).length ≤ arrayWidthBound ctx L := by
  have h := arrayBits_length_le (ts := rs.map encode) (D := rowWidthBound ctx) (fun t ht => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact width_encode_row_le (hvalid r hr))
  simp only [List.length_map, hlen] at h
  exact h

/-! ### Accessors and Updaters for `Row` and `Ctrl` -/

/-- Total list update via `List.ofFn` (easy `BinaryPT.P` proof and length preservation). -/
def listSet {α : Type*} (xs : List α) (idx : ℕ) (v : α) : List α :=
  List.ofFn (fun i : Fin xs.length => if i.val = idx then v else xs.getD i.val v)

@[simp] lemma listSet_length {α : Type*} (xs : List α) (idx : ℕ) (v : α) :
    (listSet xs idx v).length = xs.length := by
  simp [listSet]

lemma listSet_getD {α : Type*} (xs : List α) (idx k : ℕ) (v d : α) (hk : k < xs.length) :
    (listSet xs idx v).getD k d = if k = idx then v else xs.getD k d := by
  have hk' : k < (listSet xs idx v).length := by rw [listSet_length]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  simp only [listSet, List.getElem_ofFn]
  split_ifs
  · rfl
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk]

lemma listSet_mem {α : Type*} {xs : List α} {idx : ℕ} {v x : α}
    (hx : x ∈ listSet xs idx v) : x = v ∨ x ∈ xs := by
  simp only [listSet, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  split_ifs
  · exact Or.inl rfl
  · right
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem i.isLt

theorem P_listSet {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {xs : ∀ i, List (A i)} {idx : I → ℕ} {v : ∀ i, A i}
    (hxs : P X xs) (hidx : P X idx) (hv : P X v) :
    P X (fun i => listSet (xs i) (idx i) (v i)) := by
  refine hxs.length.ofFn hxs.length_small ?_
  intro J Y σ hσ k hk
  exact (hk.finVal.eq (hidx.pull hσ)).ite (hv.pull hσ)
    ((hxs.pull hσ).listGetD hk.finVal (hv.pull hσ))

/-- Read integer register `k` of `Ctrl`. -/
def getIReg (c : Ctrl) (k : ℕ) : ℕ := c.2.1.getD k 0

/-- Write integer register `k` of `Ctrl`. -/
def setIReg (c : Ctrl) (k v : ℕ) : Ctrl := (c.1, (listSet c.2.1 k v, c.2.2))

/-- Read scalar `RingElem` register `k` of `Ctrl`. -/
def getSReg (c : Ctrl) (k : ℕ) : RingElem := c.2.2.getD k (rZero c.1.2.length)

/-- Write scalar `RingElem` register `k` of `Ctrl`. -/
def setSReg (c : Ctrl) (k : ℕ) (v : RingElem) : Ctrl := (c.1, (c.2.1, listSet c.2.2 k v))

/-- Read slot `k` of `Row`. -/
def getSlot (ctx : RingCtx) (r : Row) (k : ℕ) : RingElem := r.getD k (rZero ctx.2.length)

/-- Write slot `k` of `Row`. -/
def setSlot (r : Row) (k : ℕ) (v : RingElem) : Row := listSet r k v

lemma getIReg_setIReg_same {c : Ctrl} {k v : ℕ} (hk : k < c.2.1.length) :
    getIReg (setIReg c k v) k = v := by
  unfold getIReg setIReg
  rw [listSet_getD _ _ _ _ _ hk, if_pos rfl]

lemma getIReg_setIReg_ne {c : Ctrl} {k k' v : ℕ} (hk' : k' < c.2.1.length) (hne : k' ≠ k) :
    getIReg (setIReg c k v) k' = getIReg c k' := by
  unfold getIReg setIReg
  rw [listSet_getD _ _ _ _ _ hk', if_neg hne]

lemma getSReg_setSReg_same {c : Ctrl} {k : ℕ} {v : RingElem} (hk : k < c.2.2.length) :
    getSReg (setSReg c k v) k = v := by
  unfold getSReg setSReg
  rw [listSet_getD _ _ _ _ _ hk, if_pos rfl]

lemma getSReg_setSReg_ne {c : Ctrl} {k k' : ℕ} {v : RingElem} (hk' : k' < c.2.2.length)
    (hne : k' ≠ k) : getSReg (setSReg c k v) k' = getSReg c k' := by
  unfold getSReg setSReg
  rw [listSet_getD _ _ _ _ _ hk', if_neg hne]

lemma getSlot_setSlot_same {ctx : RingCtx} {r : Row} {k : ℕ} {v : RingElem} (hk : k < r.length) :
    getSlot ctx (setSlot r k v) k = v := by
  unfold getSlot setSlot
  rw [listSet_getD _ _ _ _ _ hk, if_pos rfl]

lemma getSlot_setSlot_ne {ctx : RingCtx} {r : Row} {k k' : ℕ} {v : RingElem}
    (hk' : k' < r.length) (hne : k' ≠ k) :
    getSlot ctx (setSlot r k v) k' = getSlot ctx r k' := by
  unfold getSlot setSlot
  rw [listSet_getD _ _ _ _ _ hk', if_neg hne]

lemma validCtrl_setIReg {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {k v : ℕ} (hk4 : k ≠ 4) (hv : v ≤ B) :
    ValidCtrl ctx L B (setIReg c k v) := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, by simp [setIReg, h4], ?_, ?_, h7, h8⟩
  · intro x hx
    rcases listSet_mem hx with rfl | hmem
    · exact hv
    · exact h5 x hmem
  · have h4lt : 4 < c.2.1.length := by rw [h4]; unfold numIRegs; omega
    simpa [getIReg] using (getIReg_setIReg_ne h4lt hk4.symm).trans h6

lemma validCtrl_setSReg {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {k : ℕ} {v : RingElem} (hv : ValidElem ctx v) :
    ValidCtrl ctx L B (setSReg c k v) := by
  rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, by simp [setSReg, h7], ?_⟩
  intro e he
  rcases listSet_mem he with rfl | hmem
  · exact hv
  · exact h8 e hmem

lemma validRow_setSlot {ctx : RingCtx} {r : Row} (hr : ValidRow ctx r)
    {k : ℕ} {v : RingElem} (hv : ValidElem ctx v) :
    ValidRow ctx (setSlot r k v) := by
  refine ⟨by simp [setSlot, hr.1], ?_⟩
  intro e he
  rcases listSet_mem he with rfl | hmem
  · exact hv
  · exact hr.2 e hmem

lemma getSReg_valid {ctx : RingCtx} {L B : ℕ} {c : Ctrl} (hc : ValidCtrl ctx L B c) (k : ℕ) :
    ValidElem ctx (getSReg c k) := by
  unfold getSReg
  rw [hc.1]
  by_cases hk : k < c.2.2.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hc.2.2.2.2.2.2.2 _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    exact rZero_valid hc.2.1.1

lemma getSlot_valid {ctx : RingCtx} (hM : 0 < ctx.1) {r : Row} (hr : ValidRow ctx r) (k : ℕ) :
    ValidElem ctx (getSlot ctx r k) := by
  unfold getSlot
  by_cases hk : k < r.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact hr.2 _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    exact rZero_valid hM

lemma P_getIReg {I : Type} {X : I → Tree} {c : I → Ctrl} (hc : P X c) (k : ℕ) :
    P X (fun i => getIReg (c i) k) :=
  hc.snd.fst.listGetD (P.const X k) (P.const X 0)

lemma P_setIReg {I : Type} {X : I → Tree} {c : I → Ctrl} {v : I → ℕ}
    (hc : P X c) (k : ℕ) (hv : P X v) :
    P X (fun i => setIReg (c i) k (v i)) :=
  hc.fst.pair ((P_listSet hc.snd.fst (P.const X k) hv).pair hc.snd.snd)

lemma P_getSReg {I : Type} {X : I → Tree} {c : I → Ctrl} (hc : P X c) (k : ℕ) :
    P X (fun i => getSReg (c i) k) :=
  hc.snd.snd.listGetD (P.const X k) (P_rZero hc.fst.snd.length hc.fst.snd.length_small)

lemma P_setSReg {I : Type} {X : I → Tree} {c : I → Ctrl} {v : I → RingElem}
    (hc : P X c) (k : ℕ) (hv : P X v) :
    P X (fun i => setSReg (c i) k (v i)) :=
  hc.fst.pair (hc.snd.fst.pair (P_listSet hc.snd.snd (P.const X k) hv))

lemma P_getSlot {I : Type} {X : I → Tree} {c : I → Ctrl} {r : I → Row}
    (hc : P X c) (hr : P X r) (k : ℕ) :
    P X (fun i => getSlot (c i).1 (r i) k) :=
  hr.listGetD (P.const X k) (P_rZero hc.fst.snd.length hc.fst.snd.length_small)

lemma P_setSlot {I : Type} {X : I → Tree} {r : I → Row} {v : I → RingElem}
    (hr : P X r) (k : ℕ) (hv : P X v) :
    P X (fun i => setSlot (r i) k (v i)) :=
  P_listSet hr (P.const X k) hv

/-! ### `AoSRuns` and Compositional `Realizes` Combinators -/

/-- Space-bounded execution specification for an AoS `StackVM.Machine` `M` realizing
pure state transformer `F` on all valid AoS states. -/
def AoSRuns (M : StackVM.Machine) (F : Ctrl × List Row → Ctrl × List Row)
    (T W_extra : RingCtx → ℕ → ℕ → ℕ) : Prop :=
  ∀ ctx L B c rs s u,
    ValidState ctx L B c rs →
    SpaceRuns M
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (io ((encode (F (c, rs)).1).bits ++ (arrayBits ((F (c, rs)).2.map encode) ++ s)) u)
      (T ctx L B)
      (arrayWidthBound ctx L + max s.length u.length + W_extra ctx L B)

/-- Pure state transformer `F` preserves `ValidState`. -/
def ValidPres (F : Ctrl × List Row → Ctrl × List Row) : Prop :=
  ∀ ctx L B c rs, ValidState ctx L B c rs → ValidState ctx L B (F (c, rs)).1 (F (c, rs)).2

/-- `Realizes F deg`: there exists a concrete `StackVM.Machine` realizing `F` on all valid
AoS states in `O((L + 1)^deg * poly(D_R + log B))` steps and
`O(L * D_R + max s.length u.length + poly(D_R + log B))` space. -/
def Realizes (F : Ctrl × List Row → Ctrl × List Row) (deg : ℕ) : Prop :=
  ∃ M : StackVM.Machine, ∃ C k : ℕ,
    AoSRuns M F
      (fun ctx L B => C * (L + 1) ^ deg * (D_unit ctx B) ^ k)
      (fun ctx _ B => C * (D_unit ctx B) ^ k)

theorem Realizes.mono_deg {F : Ctrl × List Row → Ctrl × List Row} {d₁ d₂ : ℕ}
    (h : Realizes F d₁) (hd : d₁ ≤ d₂) : Realizes F d₂ := by
  obtain ⟨M, C, k, hM⟩ := h
  refine ⟨M, C, k, fun ctx L B c rs s u hv => ?_⟩
  refine (hM ctx L B c rs s u hv).mono ?_ le_rfl
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos L) hd))

theorem Realizes.congr {F₁ F₂ : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (h : Realizes F₁ d)
    (heq : ∀ ctx L B c rs, ValidState ctx L B c rs → F₁ (c, rs) = F₂ (c, rs)) :
    Realizes F₂ d := by
  obtain ⟨M, C, k, hM⟩ := h
  refine ⟨M, C, k, fun ctx L B c rs s u hv => ?_⟩
  rw [← heq ctx L B c rs hv]
  exact hM ctx L B c rs s u hv

/-- Identity function on any packed type `A` is in `BinaryPT.P`. -/
theorem P_self {A : Type} [Pack A] : P (fun a : A => encode a) (fun a : A => a) :=
  P.input (fun a : A => encode a)

theorem Realizes.id : Realizes (fun st => st) 0 := by
  refine ⟨Machine.atom (fun _ => idle), 2, 1, fun ctx _ B c rs s u hv => ?_⟩
  have ha := atom_space (fun _ => idle) (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
  have hp : perform (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u) idle =
      io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u := rfl
  rw [hp, max_self] at ha
  have hc := width_encode_ctrl_le hv.1
  have hrs := arrayBits_rows_length_le hv.2.1 hv.2.2
  have hD := D_unit_ge_two ctx B
  refine ha.mono (by dsimp only; nlinarith) ?_
  dsimp only
  simp only [width_io_two, List.length_append, Tree.bits_length, pow_one, D_unit]
  omega

theorem ValidPres.id : ValidPres (fun st => st) := fun _ _ _ _ _ hv => hv

theorem ValidPres.comp {F₁ F₂ : Ctrl × List Row → Ctrl × List Row}
    (h₁ : ValidPres F₁) (h₂ : ValidPres F₂) : ValidPres (F₂ ∘ F₁) :=
  fun ctx L B c rs hv => h₂ ctx L B _ _ (h₁ ctx L B c rs hv)

/-- Right-associative composition helper matching Lean's `F₂ ∘ F₁`. -/
theorem ValidPres.compR {F₁ F₂ : Ctrl × List Row → Ctrl × List Row}
    (h₂ : ValidPres F₂) (h₁ : ValidPres F₁) : ValidPres (F₂ ∘ F₁) :=
  h₁.comp h₂

theorem Realizes.seq {F₁ F₂ : Ctrl × List Row → Ctrl × List Row} {d₁ d₂ : ℕ}
    (h₁ : Realizes F₁ d₁) (hp₁ : ValidPres F₁) (h₂ : Realizes F₂ d₂) :
    Realizes (F₂ ∘ F₁) (max d₁ d₂) := by
  obtain ⟨M₁, C₁, k₁, hM₁⟩ := h₁
  obtain ⟨M₂, C₂, k₂, hM₂⟩ := h₂
  refine ⟨M₁.seq M₂, C₁ + C₂, max k₁ k₂, fun ctx L B c rs s u hv => ?_⟩
  have hv₁ := hp₁ ctx L B c rs hv
  have hr₁ := hM₁ ctx L B c rs s u hv
  have hr₂ := hM₂ ctx L B _ _ s u hv₁
  have hD : 1 ≤ D_unit ctx B := (D_unit_ge_two ctx B).trans' (by decide)
  have hL : 1 ≤ L + 1 := Nat.succ_pos L
  have hd1 : (L + 1) ^ d₁ ≤ (L + 1) ^ max d₁ d₂ := Nat.pow_le_pow_right hL (le_max_left _ _)
  have hd2 : (L + 1) ^ d₂ ≤ (L + 1) ^ max d₁ d₂ := Nat.pow_le_pow_right hL (le_max_right _ _)
  have hk1 : (D_unit ctx B) ^ k₁ ≤ (D_unit ctx B) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hD (le_max_left _ _)
  have hk2 : (D_unit ctx B) ^ k₂ ≤ (D_unit ctx B) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hD (le_max_right _ _)
  refine (seq_space hr₁ hr₂).mono ?_ ?_
  · calc C₁ * (L + 1) ^ d₁ * D_unit ctx B ^ k₁ + C₂ * (L + 1) ^ d₂ * D_unit ctx B ^ k₂
        ≤ C₁ * (L + 1) ^ max d₁ d₂ * D_unit ctx B ^ max k₁ k₂ +
          C₂ * (L + 1) ^ max d₁ d₂ * D_unit ctx B ^ max k₁ k₂ :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd1) hk1)
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd2) hk2)
      _ = (C₁ + C₂) * (L + 1) ^ max d₁ d₂ * D_unit ctx B ^ max k₁ k₂ := by ring
  · dsimp only
    have h1 : C₁ * D_unit ctx B ^ k₁ ≤ (C₁ + C₂) * D_unit ctx B ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hk1
    have h2 : C₂ * D_unit ctx B ^ k₂ ≤ (C₁ + C₂) * D_unit ctx B ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_left _ _) hk2
    omega

/-- Compile any `BinaryPT.P` control-only update `g : Ctrl → Ctrl` to `Realizes ... 0`. -/
theorem Realizes.of_ctrl {g : Ctrl → Ctrl} (hg : P (fun c : Ctrl => encode c) g) :
    Realizes (fun st => (g st.1, st.2)) 0 := by
  obtain ⟨M, k, hM⟩ := P_spaceRuns_tight hg
  refine ⟨M, 4, k + 1, fun ctx L B c rs s u hv => ?_⟩
  have hr := hM c (arrayBits (rs.map encode) ++ s) u
  have hc := width_encode_ctrl_le hv.1
  have hrs := arrayBits_rows_length_le hv.2.1 hv.2.2
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hcw : (encode c).width + 2 ≤ D_unit ctx B := by unfold D_unit; omega
  have hpow : ((encode c).width + 2) ^ k ≤ D_unit ctx B ^ k := Nat.pow_le_pow_left hcw k
  have hpow1 : D_unit ctx B ^ k ≤ D_unit ctx B ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hDpow : D_unit ctx B ≤ D_unit ctx B ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) (D_unit ctx B)
  refine hr.mono ?_ ?_
  · simp only [pow_zero, mul_one]
    calc ((encode c).width + 2) ^ k ≤ D_unit ctx B ^ (k + 1) := hpow.trans hpow1
      _ ≤ 4 * D_unit ctx B ^ (k + 1) := Nat.le_mul_of_pos_left _ (by decide)
  · dsimp only
    rw [List.length_append]
    have h2c : 2 * (encode c).width ≤ 2 * D_unit ctx B := by unfold D_unit; omega
    have h2p : 2 * ((encode c).width + 2) ^ k ≤ 2 * D_unit ctx B ^ (k + 1) :=
      Nat.mul_le_mul_left 2 (hpow.trans hpow1)
    omega

private lemma scanList_map_encode (step : Ctrl × Row → Ctrl × Row) (c : Ctrl) (rs : List Row) :
    ∃ stepT : Tree × Tree → Tree × Tree,
      (∀ c' r', stepT (encode c', encode r') = (encode (step (c', r')).1, encode (step (c', r')).2)) ∧
      ∀ j ≤ rs.length,
        scanList stepT (encode c) ((rs.map encode).take j) =
          (encode (scanList step c (rs.take j)).1, (scanList step c (rs.take j)).2.map encode) := by
  classical
  -- Use `Function.invFun` only on `encode`? No, avoid even `invFun`: define `stepT` directly
  -- by checking if there exists a preimage via `Classical.propDecidable` or better yet,
  -- notice `encode` on `Ctrl` and `Row` is injective, or just use `Classical.choose`!
  let decC : Tree → Ctrl := fun t => if h : ∃ x : Ctrl, encode x = t then Classical.choose h else c
  let decR : Tree → Row := fun t => if h : ∃ y : Row, encode y = t then Classical.choose h else []
  have hdecC : ∀ x : Ctrl, decC (encode x) = x := by
    intro x
    have hex : ∃ x' : Ctrl, encode x' = encode x := ⟨x, rfl⟩
    simp only [decC, dif_pos hex]
    exact FaithfulPack.inj (Classical.choose_spec hex)
  have hdecR : ∀ y : Row, decR (encode y) = y := by
    intro y
    have hex : ∃ y' : Row, encode y' = encode y := ⟨y, rfl⟩
    simp only [decR, dif_pos hex]
    exact FaithfulPack.inj (Classical.choose_spec hex)
  let stepT : Tree × Tree → Tree × Tree := fun p =>
    let res := step (decC p.1, decR p.2)
    (encode res.1, encode res.2)
  have hstepT : ∀ c' r', stepT (encode c', encode r') =
      (encode (step (c', r')).1, encode (step (c', r')).2) := by
    intro c' r'; simp [stepT, hdecC, hdecR]
  refine ⟨stepT, hstepT, fun j _ => ?_⟩
  have haux : ∀ (c0 : Ctrl) (xs : List Row),
      scanList stepT (encode c0) (xs.map encode) =
        (encode (scanList step c0 xs).1, (scanList step c0 xs).2.map encode) := by
    intro c0 xs
    induction xs generalizing c0 with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, scanList_cons, hstepT, ih]
  rw [← List.map_take]
  exact haux c (rs.take j)

/-- Compile any `BinaryPT.P` scan step `step : Ctrl × Row → Ctrl × Row` preserving `ValidCtrl`
and `ValidRow` into `Realizes (fun (c, rs) => scanList step c rs) 1` via `arrayScan`! -/
theorem Realizes.of_scan {step : Ctrl × Row → Ctrl × Row}
    (hP : P (fun p : Ctrl × Row => encode p) step)
    (hpres : ∀ ctx L B c r, ValidCtrl ctx L B c → ValidRow ctx r →
      ValidCtrl ctx L B (step (c, r)).1 ∧ ValidRow ctx (step (c, r)).2) :
    Realizes (fun st => scanList step st.1 st.2) 1 := by
  obtain ⟨M, k, hM⟩ := P_spaceRuns_tight hP
  refine ⟨arrayScan M, 100, k + 1, fun ctx L B c rs s u hv => ?_⟩
  -- Prove scanList preserves ValidCtrl and ValidRow on every prefix
  have hinv : ∀ (xs : List Row), (∀ r ∈ xs, ValidRow ctx r) →
      ∀ c0, ValidCtrl ctx L B c0 →
        ValidCtrl ctx L B (scanList step c0 xs).1 ∧
          ∀ r ∈ (scanList step c0 xs).2, ValidRow ctx r := by
    intro xs
    induction xs with
    | nil => intro _ c0 hc0; exact ⟨hc0, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro hxs c0 hc0
      obtain ⟨hc1, hx1⟩ := hpres ctx L B c0 x hc0 (hxs x List.mem_cons_self)
      obtain ⟨hcf, hxsf⟩ := ih (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) _ hc1
      refine ⟨hcf, fun r hr => ?_⟩
      simp only [scanList_cons, List.mem_cons] at hr
      rcases hr with rfl | hmem
      · exact hx1
      · exact hxsf r hmem
  obtain ⟨stepT, hstepT, hscanT⟩ := scanList_map_encode step c rs
  have hscan_full := hscanT rs.length le_rfl
  rw [← List.map_take, List.take_length] at hscan_full
  have hD_acc : ∀ j ≤ (rs.map encode).length,
      (scanList stepT (encode c) ((rs.map encode).take j)).1.width ≤ ctrlWidthBound ctx B := by
    intro j hj
    rw [List.length_map] at hj
    rw [hscanT j hj]
    exact width_encode_ctrl_le
      (hinv (rs.take j) (fun r hr => hv.2.2 r (List.mem_of_mem_take hr)) c hv.1).1
  have hD_out : ∀ t ∈ (scanList stepT (encode c) (rs.map encode)).2, t.width ≤ rowWidthBound ctx := by
    intro t ht
    rw [hscan_full] at ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact width_encode_row_le ((hinv rs hv.2.2 c hv.1).2 r hr)
  have hD_ge2 : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hD_pow1 : D_unit ctx B ≤ D_unit ctx B ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) (D_unit ctx B)
  have hD_powk : D_unit ctx B ^ k ≤ D_unit ctx B ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  let T_op := D_unit ctx B ^ k
  let W_op := arrayWidthBound ctx L + max s.length u.length + 10 * D_unit ctx B ^ (k + 1)
  have hop : ∀ (j : ℕ) (hj : j < (rs.map encode).length),
      let prev := scanList stepT (encode c) ((rs.map encode).take j)
      let next := stepT (prev.1, (rs.map encode)[j]'hj)
      SpaceRuns M
        (io ((Tree.pair prev.1 ((rs.map encode)[j]'hj)).bits ++
              (arrayBits ((rs.map encode).drop (j + 1)) ++ s))
            (arrayBits prev.2.reverse ++ u))
        (io ((Tree.pair next.1 next.2).bits ++
              (arrayBits ((rs.map encode).drop (j + 1)) ++ s))
            (arrayBits prev.2.reverse ++ u))
        T_op W_op := by
    intro j hj
    have hjr : j < rs.length := by simpa using hj
    have hprev_eq := hscanT j (Nat.le_of_lt hjr)
    set c_j := (scanList step c (rs.take j)).1
    set r_j := rs[j]'hjr
    have hc_j : ValidCtrl ctx L B c_j :=
      (hinv (rs.take j) (fun r hr => hv.2.2 r (List.mem_of_mem_take hr)) c hv.1).1
    have hr_j : ValidRow ctx r_j := hv.2.2 r_j (List.getElem_mem hjr)
    have hget : (rs.map encode)[j]'hj = encode r_j := by simp [r_j]
    have hrun := hM (c_j, r_j)
      (arrayBits ((rs.map encode).drop (j + 1)) ++ s)
      (arrayBits ((scanList step c (rs.take j)).2.map encode).reverse ++ u)
    have hw_pair : (encode (c_j, r_j)).width + 2 ≤ D_unit ctx B := by
      change (encode c_j).width + (encode r_j).width + 1 + 2 ≤ D_unit ctx B
      have h1 := width_encode_ctrl_le hc_j
      have h2 := width_encode_row_le hr_j
      unfold D_unit; omega
    dsimp only
    rw [hprev_eq, hget, hstepT]
    refine hrun.mono (Nat.pow_le_pow_left hw_pair k) ?_
    have hdrop_len : (arrayBits ((rs.map encode).drop (j + 1))).length ≤ arrayWidthBound ctx L :=
      (arrayBits_drop_length_le' (rs.map encode) (j + 1)).trans
        (arrayBits_rows_length_le hv.2.1 hv.2.2)
    have hout_len : (arrayBits ((scanList step c (rs.take j)).2.map encode).reverse).length ≤
        arrayWidthBound ctx L := by
      have h1 := scanList_prefix_length_le stepT (encode c) (rs.map encode) j
      rw [hprev_eq, hscan_full] at h1
      have h2 : (arrayBits ((scanList step c rs).2.map encode)).length ≤ arrayWidthBound ctx L :=
        arrayBits_rows_length_le (by rw [scanList_length, hv.2.1]) (hinv rs hv.2.2 c hv.1).2
      exact h1.trans h2
    have hw_p : (encode (c_j, r_j)).width ≤ D_unit ctx B := by omega
    have hpow_le : ((encode (c_j, r_j)).width + 2) ^ k ≤ D_unit ctx B ^ (k + 1) :=
      (Nat.pow_le_pow_left hw_pair k).trans hD_powk
    rw [List.length_append, List.length_append]
    dsimp only [W_op]; omega
  have hscan := arrayScan_space M stepT (encode c) (rs.map encode) s u
    (ctrlWidthBound ctx B) (rowWidthBound ctx) T_op W_op hD_acc hD_out hop
  rw [hscan_full, List.length_map, hv.2.1] at hscan
  have hrs_in := arrayBits_rows_length_le hv.2.1 hv.2.2
  have hrs_out := arrayBits_rows_length_le (by rw [scanList_length, hv.2.1])
    (hinv rs hv.2.2 c hv.1).2
  refine hscan.mono ?_ ?_
  · dsimp only
    have h1 : T_op + 24 * ctrlWidthBound ctx B + 12 * rowWidthBound ctx + 26 ≤
        50 * D_unit ctx B ^ (k + 1) := by
      have hcw : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
      have hrw : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
      dsimp only [T_op]
      nlinarith
    have h2 : 36 * ctrlWidthBound ctx B + 24 ≤ 50 * D_unit ctx B ^ (k + 1) := by
      have hcw : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
      nlinarith
    have hL1 : L * (T_op + 24 * ctrlWidthBound ctx B + 12 * rowWidthBound ctx + 26) ≤
        L * (50 * D_unit ctx B ^ (k + 1)) := Nat.mul_le_mul_left L h1
    simp only [pow_one]
    nlinarith
  · dsimp only
    have hcw : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
    have hrw : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
    dsimp only [W_op]
    omega

/-- In-place reversal of the AoS array realizes `(c, rs) ↦ (c, rs.reverse)` in degree `1`. -/
theorem Realizes.rev : Realizes (fun st => (st.1, st.2.reverse)) 1 := by
  refine ⟨arrayRevUnderAcc, 40, 1, fun ctx L B c rs s u hv => ?_⟩
  have hr := arrayRevUnderAcc_space (encode c) (rs.map encode) s u
    (ctrlWidthBound ctx B) (rowWidthBound ctx) (width_encode_ctrl_le hv.1) (fun t ht => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      exact width_encode_row_le (hv.2.2 r hr))
  rw [← List.map_reverse, List.length_map, hv.2.1] at hr
  have hrs := arrayBits_rows_length_le hv.2.1 hv.2.2
  have hcw : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hrw : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  refine hr.mono ?_ ?_
  · simp only [pow_one]; nlinarith
  · simp only [pow_one]; omega

/-- Control-guarded conditional combinator at `Realizes` level. -/
theorem Realizes.ctrlIf {cond : Ctrl → Bool}
    (hcond : P (fun c : Ctrl => encode c) cond)
    {F_T F_F : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (hT : Realizes F_T d) (hF : Realizes F_F d) :
    Realizes (fun st => if cond st.1 then F_T st else F_F st) d := by
  have hpair : P (fun c : Ctrl => encode c) (fun c => (cond c, c)) := hcond.pair P_self
  obtain ⟨M_c, k_c, hM_c⟩ := P_spaceRuns_tight hpair
  obtain ⟨M_T, C_T, k_T, hM_T⟩ := hT
  obtain ⟨M_F, C_F, k_F, hM_F⟩ := hF
  let k := max (k_c + 1) (max k_T k_F)
  let C := C_T + C_F + 20
  refine ⟨ArrayScanVM.ctrlIf M_c M_T M_F, C, k, fun ctx L B c rs s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hL : 1 ≤ (L + 1) ^ d := Nat.one_le_pow d (L + 1) (Nat.succ_pos L)
  have hcw : (encode c).width + 2 ≤ D_unit ctx B := by
    have := width_encode_ctrl_le hv.1; unfold D_unit; omega
  have hrs := arrayBits_rows_length_le hv.2.1 hv.2.2
  have hkc : k_c ≤ k := (Nat.le_succ k_c).trans (le_max_left _ _)
  have hkT : k_T ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkF : k_F ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hD_k : D_unit ctx B ≤ D_unit ctx B ^ k := by
    have hk1 : 1 ≤ k := by omega
    exact Nat.le_self_pow (by omega) (D_unit ctx B)
  have hpow_c : ((encode c).width + 2) ^ k_c ≤ D_unit ctx B ^ k :=
    (Nat.pow_le_pow_left hcw k_c).trans (Nat.pow_le_pow_right (by omega) hkc)
  let W_base := arrayWidthBound ctx L + max s.length u.length + (C_T + C_F + 10) * D_unit ctx B ^ k
  have hrun_c : SpaceRuns M_c
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (io ((encode (cond c, c)).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (D_unit ctx B ^ k) W_base := by
    refine (hM_c c (arrayBits (rs.map encode) ++ s) u).mono hpow_c ?_
    rw [List.length_append]
    have h2c : 2 * (encode c).width ≤ 2 * D_unit ctx B := by omega
    have h10 : 4 * D_unit ctx B ^ k ≤ (C_T + C_F + 10) * D_unit ctx B ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W_base]; omega
  by_cases hct : cond c = true
  · simp only [hct, ↓reduceIte]
    have hrun_T : SpaceRuns M_T
        (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
        (io ((encode (F_T (c, rs)).1).bits ++ (arrayBits ((F_T (c, rs)).2.map encode) ++ s)) u)
        (C_T * (L + 1) ^ d * D_unit ctx B ^ k) W_base := by
      refine (hM_T ctx L B c rs s u hv).mono
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkT)) ?_
      have := Nat.mul_le_mul (show C_T ≤ C_T + C_F + 10 by omega)
        (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkT)
      dsimp only [W_base]; omega
    have h := ctrlIf_true_space M_c M_T M_F cond c (arrayBits (rs.map encode) ++ s) u _
      (D_unit ctx B ^ k) (C_T * (L + 1) ^ d * D_unit ctx B ^ k) W_base hct hrun_c hrun_T
    refine h.mono ?_ ?_
    · dsimp only [C]
      have h1 : 1 ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.mul_pos hL (by nlinarith)
      have h2 : D_unit ctx B ^ k ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.le_mul_of_pos_left _ hL
      nlinarith
    · dsimp only [W_base, C]; nlinarith
  · have hcf : cond c = false := Bool.eq_false_iff.mpr hct
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hrun_F : SpaceRuns M_F
        (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
        (io ((encode (F_F (c, rs)).1).bits ++ (arrayBits ((F_F (c, rs)).2.map encode) ++ s)) u)
        (C_F * (L + 1) ^ d * D_unit ctx B ^ k) W_base := by
      refine (hM_F ctx L B c rs s u hv).mono
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkF)) ?_
      have := Nat.mul_le_mul (show C_F ≤ C_T + C_F + 10 by omega)
        (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkF)
      dsimp only [W_base]; omega
    have h := ctrlIf_false_space M_c M_T M_F cond c (arrayBits (rs.map encode) ++ s) u _
      (D_unit ctx B ^ k) (C_F * (L + 1) ^ d * D_unit ctx B ^ k) W_base hcf hrun_c hrun_F
    refine h.mono ?_ ?_
    · dsimp only [C]
      have h1 : 1 ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.mul_pos hL (by nlinarith)
      have h2 : D_unit ctx B ^ k ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.le_mul_of_pos_left _ hL
      nlinarith
    · dsimp only [W_base, C]; nlinarith

/-- Control-guarded while-loop combinator at `Realizes` level: if `body` runs for `N(c, rs) ≤ L`
iterations before `cond` becomes `false`, then iterating `body` `N` times is in `Realizes ... (d + 1)`. -/
theorem Realizes.ctrlWhile {cond : Ctrl → Bool}
    (hcond : P (fun c : Ctrl => encode c) cond)
    {body : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (hbody : Realizes body d) (hpres : ValidPres body)
    (N : Ctrl × List Row → ℕ)
    (hN_le : ∀ ctx L B c rs, ValidState ctx L B c rs → N (c, rs) ≤ L)
    (hgo : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j < N (c, rs), cond (body^[j] (c, rs)).1 = true)
    (hend : ∀ ctx L B c rs, ValidState ctx L B c rs →
      cond (body^[N (c, rs)] (c, rs)).1 = false) :
    Realizes (fun st => body^[N st] st) (d + 1) := by
  have hpair : P (fun c : Ctrl => encode c) (fun c => (cond c, c)) := hcond.pair P_self
  obtain ⟨M_c, k_c, hM_c⟩ := P_spaceRuns_tight hpair
  obtain ⟨M_b, C_b, k_b, hM_b⟩ := hbody
  let k := max (k_c + 1) k_b
  let C := C_b + 20
  refine ⟨ArrayScanVM.ctrlWhile M_c M_b, C, k, fun ctx L B c rs s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hL : 1 ≤ (L + 1) ^ d := Nat.one_le_pow d (L + 1) (Nat.succ_pos L)
  have hkc : k_c ≤ k := (Nat.le_succ k_c).trans (le_max_left _ _)
  have hkb : k_b ≤ k := le_max_right _ _
  have hD_k : D_unit ctx B ≤ D_unit ctx B ^ k :=
    Nat.le_self_pow (by omega) (D_unit ctx B)
  have hiter_valid : ∀ j, ValidState ctx L B (body^[j] (c, rs)).1 (body^[j] (c, rs)).2 := by
    intro j
    induction j with
    | zero => exact hv
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hpres ctx L B _ _ ih
  let cs : ℕ → Ctrl := fun j => (body^[j] (c, rs)).1
  let rests : ℕ → Word := fun j => arrayBits ((body^[j] (c, rs)).2.map encode) ++ s
  let W_base := arrayWidthBound ctx L + max s.length u.length + (C_b + 10) * D_unit ctx B ^ k
  have hrun_c : ∀ j ≤ N (c, rs),
      SpaceRuns M_c (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cond (cs j), cs j)).bits ++ rests j) u)
        (D_unit ctx B ^ k) W_base := by
    intro j _
    have hvj := hiter_valid j
    have hcw : (encode (cs j)).width + 2 ≤ D_unit ctx B := by
      have h1 : (encode (cs j)).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hvj.1
      unfold D_unit; omega
    have hrs := arrayBits_rows_length_le hvj.2.1 hvj.2.2
    have hpow_c : ((encode (cs j)).width + 2) ^ k_c ≤ D_unit ctx B ^ k :=
      (Nat.pow_le_pow_left hcw k_c).trans (Nat.pow_le_pow_right (by omega) hkc)
    refine (hM_c (cs j) (rests j) u).mono hpow_c ?_
    dsimp only [rests]
    rw [List.length_append]
    have h2c : 2 * (encode (cs j)).width ≤ 2 * D_unit ctx B := by omega
    have h10 : 4 * D_unit ctx B ^ k ≤ (C_b + 10) * D_unit ctx B ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W_base]; omega
  have hrun_b : ∀ j < N (c, rs),
      SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
        (C_b * (L + 1) ^ d * D_unit ctx B ^ k) W_base := by
    intro j _
    have hvj := hiter_valid j
    have hstep := hM_b ctx L B (cs j) (body^[j] (c, rs)).2 s u hvj
    have hsucc : body (cs j, (body^[j] (c, rs)).2) = body^[j + 1] (c, rs) := by
      rw [Function.iterate_succ_apply']
    change SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (body^[j + 1] (c, rs)).1).bits ++
            (arrayBits ((body^[j + 1] (c, rs)).2.map encode) ++ s)) u) _ _
    rw [← hsucc]
    refine hstep.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkb)) ?_
    have := Nat.mul_le_mul (show C_b ≤ C_b + 10 by omega)
      (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkb)
    dsimp only [W_base]; omega
  have hw := ctrlWhile_space M_c M_b cond cs rests u (N (c, rs))
    (D_unit ctx B ^ k) (C_b * (L + 1) ^ d * D_unit ctx B ^ k) W_base
    (hgo ctx L B c rs hv) (hend ctx L B c rs hv) hrun_c hrun_b
  refine hw.mono ?_ ?_
  · dsimp only [C]
    have hN := hN_le ctx L B c rs hv
    have h1 : 1 ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.mul_pos hL (by nlinarith)
    have h2 : D_unit ctx B ^ k ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.le_mul_of_pos_left _ hL
    have hstep_le : C_b * (L + 1) ^ d * D_unit ctx B ^ k + D_unit ctx B ^ k + 6 ≤
        (C_b + 7) * (L + 1) ^ d * D_unit ctx B ^ k := by nlinarith
    have hmul : N (c, rs) * (C_b * (L + 1) ^ d * D_unit ctx B ^ k + D_unit ctx B ^ k + 6) ≤
        L * ((C_b + 7) * (L + 1) ^ d * D_unit ctx B ^ k) :=
      Nat.mul_le_mul hN hstep_le
    have hpow_succ : (L + 1) ^ (d + 1) = (L + 1) * (L + 1) ^ d := by
      rw [pow_succ, mul_comm]
    rw [hpow_succ]
    nlinarith
  · dsimp only [W_base, C]; nlinarith

/-! ### Standard Counted For-Loops on Integer Register `r` -/

/-- Pure bounded increment `if getIReg c r < getIReg c 4 then getIReg c r + 1 else getIReg c r`. -/
def incIRegFn (r : ℕ) (c : Ctrl) : Ctrl :=
  let v := getIReg c r
  let lim := getIReg c 4
  setIReg c r (if v < lim then v + 1 else v)

/-- Pure decrement `getIReg c r - 1`. -/
def decIRegFn (r : ℕ) (c : Ctrl) : Ctrl :=
  setIReg c r (getIReg c r - 1)

/-- Set `ireg r := 0`. -/
def zeroIRegFn (r : ℕ) (c : Ctrl) : Ctrl := setIReg c r 0

/-- Set `ireg r := min 1 L` (where `L = getIReg c 4`). -/
def oneIRegFn (r : ℕ) (c : Ctrl) : Ctrl :=
  let lim := getIReg c 4
  setIReg c r (if 0 < lim then 1 else 0)

/-- Set `ireg r := L - 1`. -/
def lastIRegFn (r : ℕ) (c : Ctrl) : Ctrl :=
  setIReg c r (getIReg c 4 - 1)

lemma validCtrl_incIRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {r : ℕ} (hr : r ≠ 4) :
    ValidCtrl ctx L B (incIRegFn r c) := by
  refine validCtrl_setIReg hc hr ?_
  have h4 : getIReg c 4 = L := hc.2.2.2.2.2.1
  have hLB : L ≤ B := hc.2.2.1
  split_ifs with hlt
  · omega
  · by_cases hr' : r < c.2.1.length
    · rw [getIReg, List.getD_eq_getElem _ _ hr']
      exact hc.2.2.2.2.1 _ (List.getElem_mem hr')
    · rw [getIReg, List.getD_eq_default _ _ (Nat.le_of_not_lt hr')]
      exact Nat.zero_le B

lemma validCtrl_decIRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {r : ℕ} (hr : r ≠ 4) :
    ValidCtrl ctx L B (decIRegFn r c) := by
  refine validCtrl_setIReg hc hr ?_
  by_cases hr' : r < c.2.1.length
  · rw [getIReg, List.getD_eq_getElem _ _ hr']
    exact (Nat.sub_le _ 1).trans (hc.2.2.2.2.1 _ (List.getElem_mem hr'))
  · rw [getIReg, List.getD_eq_default _ _ (Nat.le_of_not_lt hr')]
    exact Nat.zero_le B

lemma validCtrl_zeroIRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {r : ℕ} (hr : r ≠ 4) :
    ValidCtrl ctx L B (zeroIRegFn r c) :=
  validCtrl_setIReg hc hr (Nat.zero_le B)

lemma validCtrl_oneIRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {r : ℕ} (hr : r ≠ 4) :
    ValidCtrl ctx L B (oneIRegFn r c) := by
  refine validCtrl_setIReg hc hr ?_
  have h4 : getIReg c 4 = L := hc.2.2.2.2.2.1
  have hLB : L ≤ B := hc.2.2.1
  split_ifs <;> omega

lemma validCtrl_lastIRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {r : ℕ} (hr : r ≠ 4) :
    ValidCtrl ctx L B (lastIRegFn r c) := by
  refine validCtrl_setIReg hc hr ?_
  have h4 : getIReg c 4 = L := hc.2.2.2.2.2.1
  have hLB : L ≤ B := hc.2.2.1
  omega

/-- Pure counted loop `for r = 0, 1, ..., L - 1 do body`. -/
def forReg0UpFn (r : ℕ) (body : Ctrl × List Row → Ctrl × List Row)
    (st : Ctrl × List Row) : Ctrl × List Row :=
  let step := fun s : Ctrl × List Row =>
    let s' := body s
    (incIRegFn r s'.1, s'.2)
  step^[getIReg st.1 4] (zeroIRegFn r st.1, st.2)

/-- Pure counted loop `for r = 1, 2, ..., L - 1 do body`. -/
def forReg1UpFn (r : ℕ) (body : Ctrl × List Row → Ctrl × List Row)
    (st : Ctrl × List Row) : Ctrl × List Row :=
  let step := fun s : Ctrl × List Row =>
    let s' := body s
    (incIRegFn r s'.1, s'.2)
  step^[getIReg st.1 4 - 1] (oneIRegFn r st.1, st.2)

/-- Pure counted loop `for r = L - 2 down to 0 do body` (`L - 1` iterations). -/
def forRegDownFn (r : ℕ) (body : Ctrl × List Row → Ctrl × List Row)
    (st : Ctrl × List Row) : Ctrl × List Row :=
  let step := fun s : Ctrl × List Row => body (decIRegFn r s.1, s.2)
  step^[getIReg st.1 4 - 1] (lastIRegFn r st.1, st.2)

theorem ValidPres.forReg0Up {r : ℕ} (hr4 : r ≠ 4) {body : Ctrl × List Row → Ctrl × List Row}
    (hpres : ValidPres body) : ValidPres (forReg0UpFn r body) := by
  intro ctx L B c rs hv
  unfold forReg0UpFn
  have h0 : ValidState ctx L B (zeroIRegFn r c) rs :=
    ⟨validCtrl_zeroIRegFn hv.1 hr4, hv.2⟩
  have hstep : ValidPres (fun s => let s' := body s; (incIRegFn r s'.1, s'.2)) := by
    intro ctx' L' B' c' rs' hv'
    have h1 := hpres ctx' L' B' c' rs' hv'
    exact ⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩
  induction (getIReg c 4) with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hstep ctx L B _ _ ih

theorem ValidPres.forReg1Up {r : ℕ} (hr4 : r ≠ 4) {body : Ctrl × List Row → Ctrl × List Row}
    (hpres : ValidPres body) : ValidPres (forReg1UpFn r body) := by
  intro ctx L B c rs hv
  unfold forReg1UpFn
  have h0 : ValidState ctx L B (oneIRegFn r c) rs :=
    ⟨validCtrl_oneIRegFn hv.1 hr4, hv.2⟩
  have hstep : ValidPres (fun s => let s' := body s; (incIRegFn r s'.1, s'.2)) := by
    intro ctx' L' B' c' rs' hv'
    have h1 := hpres ctx' L' B' c' rs' hv'
    exact ⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩
  induction (getIReg c 4 - 1) with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hstep ctx L B _ _ ih

theorem ValidPres.forRegDown {r : ℕ} (hr4 : r ≠ 4) {body : Ctrl × List Row → Ctrl × List Row}
    (hpres : ValidPres body) : ValidPres (forRegDownFn r body) := by
  intro ctx L B c rs hv
  unfold forRegDownFn
  have h0 : ValidState ctx L B (lastIRegFn r c) rs :=
    ⟨validCtrl_lastIRegFn hv.1 hr4, hv.2⟩
  have hstep : ValidPres (fun s => body (decIRegFn r s.1, s.2)) := by
    intro ctx' L' B' c' rs' hv'
    exact hpres ctx' L' B' _ _ ⟨validCtrl_decIRegFn hv'.1 hr4, hv'.2⟩
  induction (getIReg c 4 - 1) with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hstep ctx L B _ _ ih

theorem Realizes.forReg0Up {r : ℕ} (hr : r < numIRegs) (hr4 : r ≠ 4)
    {body : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (hbody : Realizes body d) (hpres : ValidPres body)
    (hkeep : ∀ ctx L B c rs, ValidState ctx L B c rs → getIReg (body (c, rs)).1 r = getIReg c r) :
    Realizes (forReg0UpFn r body) (d + 1) := by
  have hzero : Realizes (fun st => (zeroIRegFn r st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self r (P.const _ 0))
  have hinc : Realizes (fun st => (incIRegFn r st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self r
      (((P_getIReg P_self r).nlt (P_getIReg P_self 4)).ite
        ((P_getIReg P_self r).nadd (P.const _ 1)) (P_getIReg P_self r)))
  let step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := body s; (incIRegFn r s'.1, s'.2)
  have hstep_real : Realizes step d := by
    simpa [step, Function.comp_def, max_eq_left (Nat.zero_le d)] using hbody.seq hpres hinc
  have hstep_pres : ValidPres step := fun ctx L B c rs hv =>
    let h1 := hpres ctx L B c rs hv
    ⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩
  let cond : Ctrl → Bool := fun c => decide (getIReg c r < getIReg c 4)
  have hcond : P (fun c : Ctrl => encode c) cond := (P_getIReg P_self r).nlt (P_getIReg P_self 4)
  have hiter_reg : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j ≤ getIReg c 4 - getIReg c r,
        ValidState ctx L B (step^[j] (c, rs)).1 (step^[j] (c, rs)).2 ∧
        getIReg (step^[j] (c, rs)).1 r = getIReg c r + j := by
    intro ctx L B c rs hv j hj
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, hregj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have h1 := hpres ctx L B _ _ hvj
      have hk := hkeep ctx L B _ _ hvj
      have hv1 : ValidState ctx L B (step (step^[j] (c, rs))).1 (step (step^[j] (c, rs))).2 :=
        ⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩
      refine ⟨hv1, ?_⟩
      have hlen : r < (body (step^[j] (c, rs))).1.2.1.length := by rw [h1.1.2.2.2.1]; exact hr
      have hlim : getIReg (body (step^[j] (c, rs))).1 4 = L := h1.1.2.2.2.2.2.1
      have hlim0 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      change getIReg (incIRegFn r (body (step^[j] (c, rs))).1) r = getIReg c r + (j + 1)
      unfold incIRegFn
      rw [getIReg_setIReg_same hlen, hk, hregj, hlim, if_pos (by omega)]
      omega
  have hwhile := Realizes.ctrlWhile hcond hstep_real hstep_pres
    (fun st => getIReg st.1 4 - getIReg st.1 r)
    (fun ctx L B c rs hv => by
      have h4 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only; omega)
    (fun ctx L B c rs hv j hj => by
      obtain ⟨hvj, hregj⟩ := hiter_reg ctx L B c rs hv j (Nat.le_of_lt hj)
      have h4 : getIReg (step^[j] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
      have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [cond] at hj ⊢
      rw [hregj, h4, decide_eq_true_eq]
      omega)
    (fun ctx L B c rs hv => by
      obtain ⟨hvj, hregj⟩ := hiter_reg ctx L B c rs hv _ le_rfl
      have h4 : getIReg (step^[getIReg c 4 - getIReg c r] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
      have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [cond]
      rw [hregj, h4, decide_eq_false_iff_not]
      omega)
  have hzero_pres : ValidPres (fun st => (zeroIRegFn r st.1, st.2)) :=
    fun ctx L B c rs hv => ⟨validCtrl_zeroIRegFn hv.1 hr4, hv.2⟩
  have hseq := hzero.seq hzero_pres hwhile
  rw [max_eq_right (Nat.zero_le _)] at hseq
  refine hseq.congr fun ctx L B c rs hv => ?_
  have hlen : r < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hr
  have h4len : 4 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have h0r : getIReg (zeroIRegFn r c) r = 0 := getIReg_setIReg_same hlen
  have h4eq : getIReg (zeroIRegFn r c) 4 = getIReg c 4 := getIReg_setIReg_ne h4len hr4.symm
  simp only [Function.comp_apply, forReg0UpFn, h0r, h4eq, Nat.sub_zero, step]

theorem Realizes.forReg1Up {r : ℕ} (hr : r < numIRegs) (hr4 : r ≠ 4)
    {body : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (hbody : Realizes body d) (hpres : ValidPres body)
    (hkeep : ∀ ctx L B c rs, ValidState ctx L B c rs → getIReg (body (c, rs)).1 r = getIReg c r) :
    Realizes (forReg1UpFn r body) (d + 1) := by
  have hone : Realizes (fun st => (oneIRegFn r st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self r
      (((P.const _ 0).nlt (P_getIReg P_self 4)).ite (P.const _ 1) (P.const _ 0)))
  have hinc : Realizes (fun st => (incIRegFn r st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self r
      (((P_getIReg P_self r).nlt (P_getIReg P_self 4)).ite
        ((P_getIReg P_self r).nadd (P.const _ 1)) (P_getIReg P_self r)))
  let step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := body s; (incIRegFn r s'.1, s'.2)
  have hstep_real : Realizes step d := by
    simpa [step, Function.comp_def, max_eq_left (Nat.zero_le d)] using hbody.seq hpres hinc
  have hstep_pres : ValidPres step := fun ctx L B c rs hv =>
    let h1 := hpres ctx L B c rs hv
    ⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩
  let cond : Ctrl → Bool := fun c => decide (getIReg c r < getIReg c 4)
  have hcond : P (fun c : Ctrl => encode c) cond := (P_getIReg P_self r).nlt (P_getIReg P_self 4)
  have hiter_reg : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j ≤ getIReg c 4 - getIReg c r,
        ValidState ctx L B (step^[j] (c, rs)).1 (step^[j] (c, rs)).2 ∧
        getIReg (step^[j] (c, rs)).1 r = getIReg c r + j := by
    intro ctx L B c rs hv j hj
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, hregj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have h1 := hpres ctx L B _ _ hvj
      have hk := hkeep ctx L B _ _ hvj
      refine ⟨⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩, ?_⟩
      have hlen : r < (body (step^[j] (c, rs))).1.2.1.length := by rw [h1.1.2.2.2.1]; exact hr
      have hlim : getIReg (body (step^[j] (c, rs))).1 4 = L := h1.1.2.2.2.2.2.1
      have hlim0 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      change getIReg (incIRegFn r (body (step^[j] (c, rs))).1) r = getIReg c r + (j + 1)
      unfold incIRegFn
      rw [getIReg_setIReg_same hlen, hk, hregj, hlim, if_pos (by omega)]
      omega
  have hwhile := Realizes.ctrlWhile hcond hstep_real hstep_pres
    (fun st => getIReg st.1 4 - getIReg st.1 r)
    (fun ctx L B c rs hv => by
      have h4 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only; omega)
    (fun ctx L B c rs hv j hj => by
      obtain ⟨hvj, hregj⟩ := hiter_reg ctx L B c rs hv j (Nat.le_of_lt hj)
      have h4 : getIReg (step^[j] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
      have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [cond] at hj ⊢
      rw [hregj, h4, decide_eq_true_eq]
      omega)
    (fun ctx L B c rs hv => by
      obtain ⟨hvj, hregj⟩ := hiter_reg ctx L B c rs hv _ le_rfl
      have h4 : getIReg (step^[getIReg c 4 - getIReg c r] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
      have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [cond]
      rw [hregj, h4, decide_eq_false_iff_not]
      omega)
  have hone_pres : ValidPres (fun st => (oneIRegFn r st.1, st.2)) :=
    fun ctx L B c rs hv => ⟨validCtrl_oneIRegFn hv.1 hr4, hv.2⟩
  have hseq := hone.seq hone_pres hwhile
  rw [max_eq_right (Nat.zero_le _)] at hseq
  refine hseq.congr fun ctx L B c rs hv => ?_
  have hlen : r < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hr
  have h4len : 4 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have h1r : getIReg (oneIRegFn r c) r = if 0 < getIReg c 4 then 1 else 0 :=
    getIReg_setIReg_same hlen
  have h4eq : getIReg (oneIRegFn r c) 4 = getIReg c 4 := getIReg_setIReg_ne h4len hr4.symm
  have hsub : getIReg c 4 - (if 0 < getIReg c 4 then 1 else 0) = getIReg c 4 - 1 := by
    split_ifs <;> omega
  simp only [Function.comp_apply, forReg1UpFn, h1r, h4eq, hsub, step]

theorem Realizes.forRegDown {r : ℕ} (hr : r < numIRegs) (hr4 : r ≠ 4)
    {body : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (hbody : Realizes body d) (hpres : ValidPres body)
    (hkeep : ∀ ctx L B c rs, ValidState ctx L B c rs → getIReg (body (c, rs)).1 r = getIReg c r) :
    Realizes (forRegDownFn r body) (d + 1) := by
  have hlast : Realizes (fun st => (lastIRegFn r st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self r ((P_getIReg P_self 4).nsub (P.const _ 1)))
  have hdec : Realizes (fun st => (decIRegFn r st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self r ((P_getIReg P_self r).nsub (P.const _ 1)))
  have hdec_pres : ValidPres (fun st => (decIRegFn r st.1, st.2)) :=
    fun ctx L B c rs hv => ⟨validCtrl_decIRegFn hv.1 hr4, hv.2⟩
  let step : Ctrl × List Row → Ctrl × List Row := fun s => body (decIRegFn r s.1, s.2)
  have hstep_real : Realizes step d := by
    simpa [step, Function.comp_def, max_eq_right (Nat.zero_le d)] using hdec.seq hdec_pres hbody
  have hstep_pres : ValidPres step := fun ctx L B c rs hv =>
    hpres ctx L B _ _ ⟨validCtrl_decIRegFn hv.1 hr4, hv.2⟩
  let cond : Ctrl → Bool := fun c => decide (0 < getIReg c r) && decide (getIReg c r ≤ getIReg c 4)
  have hcond : P (fun c : Ctrl => encode c) cond :=
    ((P.const _ 0).nlt (P_getIReg P_self r)).band ((P_getIReg P_self r).nle (P_getIReg P_self 4))
  have hiter_reg : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j ≤ getIReg c r,
        ValidState ctx L B (step^[j] (c, rs)).1 (step^[j] (c, rs)).2 ∧
        getIReg (step^[j] (c, rs)).1 r = getIReg c r - j := by
    intro ctx L B c rs hv j hj
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, hregj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hdj : ValidState ctx L B (decIRegFn r (step^[j] (c, rs)).1) (step^[j] (c, rs)).2 :=
        ⟨validCtrl_decIRegFn hvj.1 hr4, hvj.2⟩
      have hlen : r < (step^[j] (c, rs)).1.2.1.length := by rw [hvj.1.2.2.2.1]; exact hr
      have hk := hkeep ctx L B _ _ hdj
      refine ⟨hpres ctx L B _ _ hdj, ?_⟩
      change getIReg (body (decIRegFn r (step^[j] (c, rs)).1, (step^[j] (c, rs)).2)).1 r = _
      rw [hk]
      unfold decIRegFn
      rw [getIReg_setIReg_same hlen, hregj]
      omega
  have hwhile := Realizes.ctrlWhile hcond hstep_real hstep_pres
    (fun st => if getIReg st.1 r ≤ getIReg st.1 4 then getIReg st.1 r else 0)
    (fun ctx L B c rs hv => by
      have h4 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only
      split_ifs <;> omega)
    (fun ctx L B c rs hv j hj => by
      dsimp only at hj
      split_ifs at hj with hle
      · obtain ⟨hvj, hregj⟩ := hiter_reg ctx L B c rs hv j (Nat.le_of_lt hj)
        have h4 : getIReg (step^[j] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
        have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
        dsimp only [cond]
        rw [hregj, h4, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        omega
      · omega)
    (fun ctx L B c rs hv => by
      dsimp only
      split_ifs with hle
      · obtain ⟨_, hregj⟩ := hiter_reg ctx L B c rs hv (getIReg c r) le_rfl
        simp [cond, hregj]
      · simp [cond, hle])
  have hlast_pres : ValidPres (fun st => (lastIRegFn r st.1, st.2)) :=
    fun ctx L B c rs hv => ⟨validCtrl_lastIRegFn hv.1 hr4, hv.2⟩
  have hseq := hlast.seq hlast_pres hwhile
  rw [max_eq_right (Nat.zero_le _)] at hseq
  refine hseq.congr fun ctx L B c rs hv => ?_
  have hlen : r < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hr
  have h4len : 4 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have hlr : getIReg (lastIRegFn r c) r = getIReg c 4 - 1 := getIReg_setIReg_same hlen
  have h4eq : getIReg (lastIRegFn r c) 4 = getIReg c 4 := getIReg_setIReg_ne h4len hr4.symm
  simp only [Function.comp_apply, forRegDownFn, hlr, h4eq, Nat.sub_le, ↓reduceIte, step]

/-! ### Unified AoS Scan Step Dispatcher (`scanStepFn`) -/

/-- Advance the scan row counter `ireg 0` bounded by `ireg 4 = L`. -/
def bumpCur (c : Ctrl) : Ctrl := incIRegFn 0 c

lemma validCtrl_bumpCur {ctx : RingCtx} {L B : ℕ} {c : Ctrl} (hc : ValidCtrl ctx L B c) :
    ValidCtrl ctx L B (bumpCur c) :=
  validCtrl_incIRegFn hc (by decide)

/-- Unified AoS single-row scan step parameterized by opcode `(op, a, b, c)`:
- `0`: zero slot `a`
- `1`: copy slot `b` → slot `a`
- `2`: set slot `a` to `sreg[b]` at `cur = 0`, `0` elsewhere
- `3`: `slot[a] := slot[b] + slot[c]`
- `4`: `slot[a] := slot[b] - slot[c]`
- `5`: `slot[a] := sreg[c] * slot[b]`
- `6`: `slot[a] := slot[a] + sreg[b] * slot[c]`
- `7`: `slot[a] := b * slot[c]` (constant `ℕ` scalar `b`)
- `8`: `slot[a] := ireg[b] * slot[c]`
- `9`: shift-right `slot[a]` with carry `sreg[b]` (`slot[a] := sreg[b]`, `sreg[b] := old slot[a]`)
- `10`: if `cur = ireg[b]` then `sreg[c] := slot[a]`
- `11`: if `cur = ireg[b]` then `slot[a] := sreg[c]`
- `12`: if `cur = ireg[b]` then `slot[a] := slot[a] + sreg[c]`
- `13`: `sreg[c] := sreg[c] + slot[a] * slot[b]` (dot product)
- `14`: `mulXSubC` on `slot[a]` with `lam = sreg[b]` and carry `sreg[c]`
- `15`: Horner step on `slot[a]` with `lam = sreg[b]` and acc `sreg[c]`
- `16`: late exact division on `slot[a]` using `(p, pPowE, dInv) = (ireg 5, ireg 6, ireg 7)`
- `17`: Tate `A4`/`A6` divisor update on `(slot[a], slot[b])` for divisor `d = ireg[c]`
- `18`: set `slot[a]` to constant nat `b` at `cur = 0`, `0` elsewhere
- `19`: add `sreg[b]` to `slot[a]` at `cur = 0`. -/
def scanStepFn (op a b c : ℕ) (st : Ctrl × Row) : Ctrl × Row :=
  let ctrl := st.1
  let row := st.2
  let ctx := ctrl.1
  let M₀ := modSafe ctx.1
  let rem := ctx.2
  let m := rem.length
  let cur := getIReg ctrl 0
  let ctrl' := bumpCur ctrl
  match op with
  | 0 => (ctrl', setSlot row a (rZero m))
  | 1 => (ctrl', setSlot row a (getSlot ctx row b))
  | 2 => (ctrl', setSlot row a (if cur = 0 then getSReg ctrl b else rZero m))
  | 3 => (ctrl', setSlot row a (rAdd M₀ (getSlot ctx row b) (getSlot ctx row c)))
  | 4 => (ctrl', setSlot row a (rSub M₀ (getSlot ctx row b) (getSlot ctx row c)))
  | 5 => (ctrl', setSlot row a (rMulSafe M₀ rem (getSReg ctrl c) (getSlot ctx row b)))
  | 6 => (ctrl', setSlot row a
      (rAdd M₀ (getSlot ctx row a) (rMulSafe M₀ rem (getSReg ctrl b) (getSlot ctx row c))))
  | 7 => (ctrl', setSlot row a (rScalar M₀ b (getSlot ctx row c)))
  | 8 => (ctrl', setSlot row a (rScalar M₀ (getIReg ctrl b) (getSlot ctx row c)))
  | 9 =>
      let old := getSlot ctx row a
      (setSReg ctrl' b old, setSlot row a (getSReg ctrl b))
  | 10 =>
      if cur = getIReg ctrl b then (setSReg ctrl' c (getSlot ctx row a), row) else (ctrl', row)
  | 11 =>
      if cur = getIReg ctrl b then (ctrl', setSlot row a (getSReg ctrl c)) else (ctrl', row)
  | 12 =>
      if cur = getIReg ctrl b then
        (ctrl', setSlot row a (rAdd M₀ (getSlot ctx row a) (getSReg ctrl c)))
      else (ctrl', row)
  | 13 =>
      let prod := rMulSafe M₀ rem (getSlot ctx row a) (getSlot ctx row b)
      (setSReg ctrl' c (rAdd M₀ (getSReg ctrl c) prod), row)
  | 14 =>
      let old := getSlot ctx row a
      let prod := rMulSafe M₀ rem (getSReg ctrl b) old
      let newVal := rSub M₀ (getSReg ctrl c) prod
      (setSReg ctrl' c old, setSlot row a newVal)
  | 15 =>
      let prod := rMulSafe M₀ rem (getSReg ctrl c) (getSReg ctrl b)
      (setSReg ctrl' c (rAdd M₀ prod (getSlot ctx row a)), row)
  | 16 =>
      let p := modSafe (getIReg ctrl 5)
      let pPowE := getIReg ctrl 6
      let dInv := getIReg ctrl 7
      (ctrl', setSlot row a (rModP M₀ (rLateDiv p pPowE dInv (getSlot ctx row a))))
  | 17 =>
      let d := getIReg ctrl c
      if 0 < cur ∧ 0 < d ∧ cur % d = 0 then
        let t4 := rConst M₀ m (5 * (d * d * d))
        let t6 := rConst M₀ m ((d * d * d) * (5 + 7 * (d * d)) / 12)
        let row1 := setSlot row a (rSub M₀ (getSlot ctx row a) t4)
        let row2 := setSlot row1 b (rSub M₀ (getSlot ctx row1 b) t6)
        (ctrl', row2)
      else (ctrl', row)
  | 18 => (ctrl', setSlot row a (if cur = 0 then rConst M₀ m b else rZero m))
  | 19 => (ctrl', if cur = 0 then
      setSlot row a (rAdd M₀ (getSlot ctx row a) (getSReg ctrl b)) else row)
  | _ => (ctrl', row)

lemma scanStepFn_valid (op a b c : ℕ) :
    ∀ ctx L B ctrl row, ValidCtrl ctx L B ctrl → ValidRow ctx row →
      ValidCtrl ctx L B (scanStepFn op a b c (ctrl, row)).1 ∧
        ValidRow ctx (scanStepFn op a b c (ctrl, row)).2 := by
  intro ctx L B ctrl row hc hr
  have hctx_eq : ctrl.1 = ctx := hc.1
  have hM : 0 < ctx.1 := hc.2.1.1
  have hMs : modSafe ctrl.1.1 = ctx.1 := by rw [hctx_eq, modSafe_eq hM]
  have hc' : ValidCtrl ctx L B (bumpCur ctrl) := validCtrl_bumpCur hc
  have hslot : ∀ k, ValidElem ctx (getSlot ctrl.1 row k) := fun k => by
    rw [hctx_eq]; exact getSlot_valid hM hr k
  have hsreg : ∀ k, ValidElem ctx (getSReg ctrl k) := fun k => getSReg_valid hc k
  match op with
  | 0 =>
    simp only [scanStepFn]
    exact ⟨hc', validRow_setSlot hr (by rw [hctx_eq]; exact rZero_valid hM)⟩
  | 1 =>
    simp only [scanStepFn]
    exact ⟨hc', validRow_setSlot hr (hslot b)⟩
  | 2 =>
    simp only [scanStepFn]
    refine ⟨hc', validRow_setSlot hr ?_⟩
    split_ifs
    · exact hsreg b
    · rw [hctx_eq]; exact rZero_valid hM
  | 3 =>
    simp only [scanStepFn, hMs]
    exact ⟨hc', validRow_setSlot hr (rAdd_valid hM (hslot b).1)⟩
  | 4 =>
    simp only [scanStepFn, hMs]
    exact ⟨hc', validRow_setSlot hr (rSub_valid hM (hslot b).1)⟩
  | 5 =>
    simp only [scanStepFn, hMs]
    refine ⟨hc', validRow_setSlot hr ?_⟩
    rw [hctx_eq]; exact rMulSafe_valid hM _ _
  | 6 =>
    simp only [scanStepFn, hMs]
    exact ⟨hc', validRow_setSlot hr (rAdd_valid hM (hslot a).1)⟩
  | 7 =>
    simp only [scanStepFn, hMs]
    exact ⟨hc', validRow_setSlot hr (rScalar_valid hM b (hslot c).1)⟩
  | 8 =>
    simp only [scanStepFn, hMs]
    exact ⟨hc', validRow_setSlot hr (rScalar_valid hM _ (hslot c).1)⟩
  | 9 =>
    simp only [scanStepFn]
    exact ⟨validCtrl_setSReg hc' (hslot a), validRow_setSlot hr (hsreg b)⟩
  | 10 =>
    simp only [scanStepFn]
    split_ifs
    · exact ⟨validCtrl_setSReg hc' (hslot a), hr⟩
    · exact ⟨hc', hr⟩
  | 11 =>
    simp only [scanStepFn]
    split_ifs
    · exact ⟨hc', validRow_setSlot hr (hsreg c)⟩
    · exact ⟨hc', hr⟩
  | 12 =>
    simp only [scanStepFn, hMs]
    split_ifs
    · exact ⟨hc', validRow_setSlot hr (rAdd_valid hM (hslot a).1)⟩
    · exact ⟨hc', hr⟩
  | 13 =>
    simp only [scanStepFn, hMs]
    exact ⟨validCtrl_setSReg hc' (rAdd_valid hM (hsreg c).1), hr⟩
  | 14 =>
    simp only [scanStepFn, hMs]
    exact ⟨validCtrl_setSReg hc' (hslot a), validRow_setSlot hr (rSub_valid hM (hsreg c).1)⟩
  | 15 =>
    simp only [scanStepFn, hMs]
    refine ⟨validCtrl_setSReg hc' (rAdd_valid hM ?_), hr⟩
    rw [hctx_eq]; exact (rMulSafe_valid hM _ _).1
  | 16 =>
    simp only [scanStepFn, hMs]
    refine ⟨hc', validRow_setSlot hr ?_⟩
    refine ⟨by simp [rModP, rLateDiv_length, (hslot a).1], fun x hx => ?_⟩
    simp only [rModP, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ hM
  | 17 =>
    simp only [scanStepFn, hMs]
    split_ifs
    · set row1 := setSlot row a (rSub ctx.1 (getSlot ctrl.1 row a)
          (rConst ctx.1 ctrl.1.2.length (5 * (getIReg ctrl c * getIReg ctrl c * getIReg ctrl c))))
      have hr1 : ValidRow ctx row1 := validRow_setSlot hr (rSub_valid hM (hslot a).1)
      have hslot1 : ValidElem ctx (getSlot ctrl.1 row1 b) := by
        rw [hctx_eq]; exact getSlot_valid hM hr1 b
      exact ⟨hc', validRow_setSlot hr1 (rSub_valid hM hslot1.1)⟩
    · exact ⟨hc', hr⟩
  | 18 =>
    simp only [scanStepFn, hMs]
    refine ⟨hc', validRow_setSlot hr ?_⟩
    split_ifs
    · rw [hctx_eq]; exact rConst_valid hM b
    · rw [hctx_eq]; exact rZero_valid hM
  | 19 =>
    simp only [scanStepFn, hMs]
    split_ifs
    · exact ⟨hc', validRow_setSlot hr (rAdd_valid hM (hslot a).1)⟩
    · exact ⟨hc', hr⟩
  | n + 20 =>
    simp only [scanStepFn]
    exact ⟨hc', hr⟩

theorem P_scanStepFn (op a b c : ℕ) :
    P (fun p : Ctrl × Row => encode p) (scanStepFn op a b c) := by
  have hc : P (fun p : Ctrl × Row => encode p) (fun p => p.1) := P_self.fst
  have hr : P (fun p : Ctrl × Row => encode p) (fun p => p.2) := P_self.snd
  have hM : P (fun p : Ctrl × Row => encode p) (fun p => modSafe p.1.1.1) := P_modSafe hc.fst.fst
  have hrem : P (fun p : Ctrl × Row => encode p) (fun p => p.1.1.2) := hc.fst.snd
  have hm : P (fun p : Ctrl × Row => encode p) (fun p => p.1.1.2.length) := hrem.length
  have hms : BinaryPT.Small (fun p : Ctrl × Row => encode p) (fun p => p.1.1.2.length) :=
    hrem.length_small
  have hcur : P (fun p : Ctrl × Row => encode p) (fun p => getIReg p.1 0) := P_getIReg hc 0
  have hc' : P (fun p : Ctrl × Row => encode p) (fun p => bumpCur p.1) :=
    P_setIReg hc 0 ((hcur.nlt (P_getIReg hc 4)).ite (hcur.nadd (P.const _ 1)) hcur)
  match op with
  | 0 => exact hc'.pair (P_setSlot hr a (P_rZero hm hms))
  | 1 => exact hc'.pair (P_setSlot hr a (P_getSlot hc hr b))
  | 2 =>
    exact hc'.pair (P_setSlot hr a
      ((hcur.eq (P.const _ 0)).ite (P_getSReg hc b) (P_rZero hm hms)))
  | 3 =>
    exact hc'.pair (P_setSlot hr a (PTKit.P.rAdd hM (P_getSlot hc hr b) (P_getSlot hc hr c)))
  | 4 =>
    exact hc'.pair (P_setSlot hr a (PTKit.P.rSub hM (P_getSlot hc hr b) (P_getSlot hc hr c)))
  | 5 =>
    exact hc'.pair (P_setSlot hr a (P_rMulSafe hM hrem (P_getSReg hc c) (P_getSlot hc hr b)))
  | 6 =>
    exact hc'.pair (P_setSlot hr a
      (PTKit.P.rAdd hM (P_getSlot hc hr a)
        (P_rMulSafe hM hrem (P_getSReg hc b) (P_getSlot hc hr c))))
  | 7 =>
    exact hc'.pair (P_setSlot hr a (PTKit.P.rScalar hM (P.const _ b) (P_getSlot hc hr c)))
  | 8 =>
    exact hc'.pair (P_setSlot hr a (PTKit.P.rScalar hM (P_getIReg hc b) (P_getSlot hc hr c)))
  | 9 =>
    exact (P_setSReg hc' b (P_getSlot hc hr a)).pair (P_setSlot hr a (P_getSReg hc b))
  | 10 =>
    exact (hcur.eq (P_getIReg hc b)).ite
      ((P_setSReg hc' c (P_getSlot hc hr a)).pair hr) (hc'.pair hr)
  | 11 =>
    exact (hcur.eq (P_getIReg hc b)).ite
      (hc'.pair (P_setSlot hr a (P_getSReg hc c))) (hc'.pair hr)
  | 12 =>
    exact (hcur.eq (P_getIReg hc b)).ite
      (hc'.pair (P_setSlot hr a (PTKit.P.rAdd hM (P_getSlot hc hr a) (P_getSReg hc c))))
      (hc'.pair hr)
  | 13 =>
    exact (P_setSReg hc' c
      (PTKit.P.rAdd hM (P_getSReg hc c)
        (P_rMulSafe hM hrem (P_getSlot hc hr a) (P_getSlot hc hr b)))).pair hr
  | 14 =>
    have hold := P_getSlot hc hr a
    have hnew := PTKit.P.rSub hM (P_getSReg hc c) (P_rMulSafe hM hrem (P_getSReg hc b) hold)
    exact (P_setSReg hc' c hold).pair (P_setSlot hr a hnew)
  | 15 =>
    exact (P_setSReg hc' c
      (PTKit.P.rAdd hM (P_rMulSafe hM hrem (P_getSReg hc c) (P_getSReg hc b))
        (P_getSlot hc hr a))).pair hr
  | 16 =>
    have hp := P_modSafe (P_getIReg hc 5)
    have hpe := P_getIReg hc 6
    have hd := P_getIReg hc 7
    exact hc'.pair (P_setSlot hr a (PTKit.P.rModP hM (P_rLateDiv hp hpe hd (P_getSlot hc hr a))))
  | 17 =>
    have hd := P_getIReg hc c
    have hcond : P (fun p : Ctrl × Row => encode p)
        (fun p => decide (0 < getIReg p.1 0 ∧ 0 < getIReg p.1 c ∧
          getIReg p.1 0 % getIReg p.1 c = 0)) :=
      (((P.const _ 0).nlt hcur).band (((P.const _ 0).nlt hd).band
        ((hcur.nmod hd).eq (P.const _ 0)))).congr fun p => by
          by_cases h1 : 0 < getIReg p.1 0 <;> by_cases h2 : 0 < getIReg p.1 c <;>
            by_cases h3 : getIReg p.1 0 % getIReg p.1 c = 0 <;> simp [h1, h2, h3]
    have hd2 := hd.nmul hd
    have hd3 := hd2.nmul hd
    have ht4 := P_rConst hM hm hms ((P.const _ 5).nmul hd3)
    have ht6 := P_rConst hM hm hms
      ((hd3.nmul ((P.const _ 5).nadd ((P.const _ 7).nmul hd2))).ndiv (P.const _ 12))
    have hrow1 := P_setSlot hr a (PTKit.P.rSub hM (P_getSlot hc hr a) ht4)
    have hrow2 := P_setSlot hrow1 b (PTKit.P.rSub hM (P_getSlot hc hrow1 b) ht6)
    exact hcond.ite (hc'.pair hrow2) (hc'.pair hr)
  | 18 =>
    exact hc'.pair (P_setSlot hr a
      ((hcur.eq (P.const _ 0)).ite (P_rConst hM hm hms (P.const _ b)) (P_rZero hm hms)))
  | 19 =>
    exact hc'.pair ((hcur.eq (P.const _ 0)).ite
      (P_setSlot hr a (PTKit.P.rAdd hM (P_getSlot hc hr a) (P_getSReg hc b))) hr)
  | n + 20 => exact hc'.pair hr

/-- Full linear pass: reset `ireg 0 := 0` and scan all rows with `scanStepFn op a b c`. -/
def runScanFn (op a b c : ℕ) (st : Ctrl × List Row) : Ctrl × List Row :=
  scanList (scanStepFn op a b c) (zeroIRegFn 0 st.1) st.2

theorem ValidPres.runScan (op a b c : ℕ) : ValidPres (runScanFn op a b c) := by
  intro ctx L B ctrl rs hv
  have h0 : ValidCtrl ctx L B (zeroIRegFn 0 ctrl) := validCtrl_zeroIRegFn hv.1 (by decide)
  have haux : ∀ (xs : List Row), (∀ r ∈ xs, ValidRow ctx r) →
      ∀ c0, ValidCtrl ctx L B c0 →
        ValidCtrl ctx L B (scanList (scanStepFn op a b c) c0 xs).1 ∧
          ∀ r ∈ (scanList (scanStepFn op a b c) c0 xs).2, ValidRow ctx r := by
    intro xs
    induction xs with
    | nil => intro _ c0 hc0; exact ⟨hc0, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro hxs c0 hc0
      obtain ⟨hc1, hx1⟩ := scanStepFn_valid op a b c ctx L B c0 x hc0 (hxs x List.mem_cons_self)
      obtain ⟨hcf, hxsf⟩ := ih (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) _ hc1
      refine ⟨hcf, fun r hr => ?_⟩
      simp only [scanList_cons, List.mem_cons] at hr
      rcases hr with rfl | hmem
      · exact hx1
      · exact hxsf r hmem
  obtain ⟨hcf, hrf⟩ := haux rs hv.2.2 _ h0
  exact ⟨hcf, by rw [runScanFn, scanList_length, hv.2.1], hrf⟩

theorem Realizes.runScan (op a b c : ℕ) : Realizes (runScanFn op a b c) 1 := by
  have hz : Realizes (fun st => (zeroIRegFn 0 st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self 0 (P.const _ 0))
  have hzp : ValidPres (fun st => (zeroIRegFn 0 st.1, st.2)) :=
    fun ctx L B ctrl rs hv => ⟨validCtrl_zeroIRegFn hv.1 (by decide), hv.2⟩
  have hsc : Realizes (fun st => scanList (scanStepFn op a b c) st.1 st.2) 1 :=
    Realizes.of_scan (P_scanStepFn op a b c) (scanStepFn_valid op a b c)
  show Realizes (fun x => scanList (scanStepFn op a b c) (zeroIRegFn 0 x.1) x.2) 1
  simpa [Function.comp_def, max_eq_right (Nat.zero_le 1)] using hz.seq hzp hsc

/-- Helper: `scanStepFn` never modifies any integer register `k ≠ 0`. -/
lemma scanStepFn_getIReg_ne (op a b c : ℕ) {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {row : Row}
    (hc : ValidCtrl ctx L B ctrl) {k : ℕ} (hk : k < numIRegs) (hk0 : k ≠ 0) :
    getIReg (scanStepFn op a b c (ctrl, row)).1 k = getIReg ctrl k := by
  have hklen : k < ctrl.2.1.length := by rw [hc.2.2.2.1]; exact hk
  have hbump : getIReg (bumpCur ctrl) k = getIReg ctrl k :=
    getIReg_setIReg_ne hklen hk0
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 16 | 18 | 19 | _ + 20 =>
    simp only [scanStepFn]; exact hbump
  | 9 | 13 | 14 | 15 =>
    simp only [scanStepFn]; simpa [getIReg, setSReg] using hbump
  | 10 =>
    simp only [scanStepFn]; split_ifs <;> simpa [getIReg, setSReg] using hbump
  | 11 | 12 | 17 =>
    simp only [scanStepFn]; split_ifs <;> exact hbump

/-- `runScanFn` never modifies any integer register `k ≠ 0`! -/
lemma runScanFn_getIReg_ne (op a b c : ℕ) {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {k : ℕ} (hk : k < numIRegs) (hk0 : k ≠ 0) :
    getIReg (runScanFn op a b c (ctrl, rs)).1 k = getIReg ctrl k := by
  have hklen : k < ctrl.2.1.length := by rw [hv.1.2.2.2.1]; exact hk
  have h0 : getIReg (zeroIRegFn 0 ctrl) k = getIReg ctrl k := getIReg_setIReg_ne hklen hk0
  have haux : ∀ (xs : List Row), (∀ r ∈ xs, ValidRow ctx r) →
      ∀ c0, ValidCtrl ctx L B c0 →
        getIReg (scanList (scanStepFn op a b c) c0 xs).1 k = getIReg c0 k := by
    intro xs
    induction xs with
    | nil => intro _ c0 _; rfl
    | cons x xs ih =>
      intro hxs c0 hc0
      obtain ⟨hc1, _⟩ := scanStepFn_valid op a b c ctx L B c0 x hc0 (hxs x List.mem_cons_self)
      simp only [scanList_cons]
      rw [ih (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) _ hc1]
      exact scanStepFn_getIReg_ne op a b c hc0 hk hk0
  unfold runScanFn
  rw [haux rs hv.2.2 _ (validCtrl_zeroIRegFn hv.1 (by decide)), h0]

/-- `scanStepFn` advances `ireg 0` from `j` to `j + 1` whenever `j < L`. -/
lemma scanStepFn_getIReg_zero (op a b c : ℕ) {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {row : Row}
    (hc : ValidCtrl ctx L B ctrl) (hlt : getIReg ctrl 0 < L) :
    getIReg (scanStepFn op a b c (ctrl, row)).1 0 = getIReg ctrl 0 + 1 := by
  have h0len : 0 < ctrl.2.1.length := by rw [hc.2.2.2.1]; unfold numIRegs; omega
  have h4 : getIReg ctrl 4 = L := hc.2.2.2.2.2.1
  have hbump : getIReg (bumpCur ctrl) 0 = getIReg ctrl 0 + 1 := by
    simp [bumpCur, incIRegFn, getIReg_setIReg_same h0len, h4, hlt]
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 16 | 18 | 19 | _ + 20 =>
    simp only [scanStepFn]; exact hbump
  | 9 | 13 | 14 | 15 =>
    simp only [scanStepFn]; simpa [getIReg, setSReg] using hbump
  | 10 =>
    simp only [scanStepFn]; split_ifs <;> simpa [getIReg, setSReg] using hbump
  | 11 | 12 | 17 =>
    simp only [scanStepFn]; split_ifs <;> exact hbump

end AoSFramework

/-! ## Section 4: Scan Semantics & Core Series / Polynomial VM Algorithms -/

section CoreSeriesVM

/-! ### 4.1 Column Evaluators and General `runScanFn` Semantics -/

/-- Read `RingElem` at `(rowIdx, slot)` from an AoS row list `rs`. -/
def readEntry (ctx : RingCtx) (rs : List Row) (rowIdx slot : ℕ) : RingElem :=
  getSlot ctx (rs.getD rowIdx []) slot

/-- Interpret column `slot` of a length-`(K + 1)` AoS array as `TruncSeries (AdjoinRoot fLift) K`. -/
noncomputable def evalColSeries {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (ctx : RingCtx)
    (slot K : ℕ) (rs : List Row) : TruncSeries (AdjoinRoot fLift) K :=
  fun k => evalElem fLift (readEntry ctx rs k.val slot)

/-- Interpret column `slot` of a length-`N` AoS array as `Fin N → AdjoinRoot fLift`. -/
noncomputable def evalColVec {M₀ : ℕ} (fLift : (ZMod M₀)[X]) (ctx : RingCtx)
    (slot N : ℕ) (rs : List Row) : Fin N → AdjoinRoot fLift :=
  fun k => evalElem fLift (readEntry ctx rs k.val slot)

lemma readEntry_valid {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) {j : ℕ} (hj : j < L) (slot : ℕ) :
    ValidElem ctx (readEntry ctx rs j slot) := by
  unfold readEntry
  have hj' : j < rs.length := by rw [hv.2.1]; exact hj
  rw [List.getD_eq_getElem _ _ hj']
  exact getSlot_valid hv.1.2.1.1 (hv.2.2 _ (List.getElem_mem hj')) slot

lemma scanList_getElem {α β : Type*} (step : α × β → α × β) (acc : α) (rs : List β)
    {j : ℕ} (hj : j < rs.length)
    {hj' : j < (scanList step acc rs).2.length} :
    (scanList step acc rs).2[j]'hj' =
      (step ((scanList step acc (rs.take j)).1, rs[j]'hj)).2 := by
  induction rs generalizing acc j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [scanList_cons, List.getElem_cons_succ, List.take_succ_cons]
      exact ih (step (acc, r)).1 (Nat.lt_of_succ_lt_succ hj)

lemma scanList_runScan_prefix {op a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) :
    ∀ j ≤ L,
      let stj := scanList (scanStepFn op a b c) (zeroIRegFn 0 ctrl) (rs.take j)
      ValidCtrl ctx L B stj.1 ∧
      getIReg stj.1 0 = j ∧
      ∀ k < numIRegs, k ≠ 0 → getIReg stj.1 k = getIReg ctrl k := by
  intro j hj
  induction j with
  | zero =>
    have h0len : 0 < ctrl.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
    refine ⟨validCtrl_zeroIRegFn hv.1 (by decide),
      by simpa [zeroIRegFn] using getIReg_setIReg_same (v := 0) h0len, fun k hk hk0 => ?_⟩
    have hklen : k < ctrl.2.1.length := by rw [hv.1.2.2.2.1]; exact hk
    exact getIReg_setIReg_ne hklen hk0
  | succ j ih =>
    obtain ⟨hvc, hcur, hne⟩ := ih (Nat.le_of_succ_le hj)
    have hjr : j < rs.length := by rw [hv.2.1]; omega
    rw [scanList_take_succ _ _ rs hjr]
    dsimp only
    obtain ⟨hvc', _⟩ := scanStepFn_valid op a b c ctx L B _ (rs[j]'hjr) hvc
      (hv.2.2 _ (List.getElem_mem hjr))
    refine ⟨hvc', ?_, fun k hk hk0 => ?_⟩
    · rw [scanStepFn_getIReg_zero op a b c hvc (by omega), hcur]
    · rw [scanStepFn_getIReg_ne op a b c hvc hk hk0, hne k hk hk0]

/-- SReg preservation for `scanStepFn` when the opcode does not touch scalar register `sr`. -/
lemma scanStepFn_getSReg_of_pure {op a b c : ℕ}
    (hpure : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
             op = 8 ∨ op = 11 ∨ op = 12 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19)
    (ctrl : Ctrl) (row : Row) (sr : ℕ) :
    getSReg (scanStepFn op a b c (ctrl, row)).1 sr = getSReg ctrl sr := by
  have hbump : getSReg (bumpCur ctrl) sr = getSReg ctrl sr := rfl
  rcases hpure with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [scanStepFn]; first | exact hbump | (split_ifs <;> exact hbump))

lemma runScanFn_getSReg_of_pure {op a b c : ℕ}
    (hpure : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
             op = 8 ∨ op = 11 ∨ op = 12 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19)
    (ctrl : Ctrl) (rs : List Row) (sr : ℕ) :
    getSReg (runScanFn op a b c (ctrl, rs)).1 sr = getSReg ctrl sr := by
  have haux : ∀ (c0 : Ctrl) (xs : List Row),
      getSReg (scanList (scanStepFn op a b c) c0 xs).1 sr = getSReg c0 sr := by
    intro c0 xs
    induction xs generalizing c0 with
    | nil => rfl
    | cons x xs ih =>
      simp only [scanList_cons]
      rw [ih, scanStepFn_getSReg_of_pure hpure]
  exact haux (zeroIRegFn 0 ctrl) rs

lemma scanList_prefix_getSReg_of_pure {op a b c : ℕ}
    (hpure : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
             op = 8 ∨ op = 11 ∨ op = 12 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19)
    (ctrl : Ctrl) (rs : List Row) (j sr : ℕ) :
    getSReg (scanList (scanStepFn op a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1 sr =
      getSReg ctrl sr := by
  exact runScanFn_getSReg_of_pure hpure ctrl (rs.take j) sr

/-- General SReg preservation for stateful scan opcodes `9, 10, 13, 14, 15` on untouched `sr`. -/
lemma scanStepFn_getSReg_ne {op a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {row : Row}
    (hc : ValidCtrl ctx L B ctrl) {sr : ℕ} (hsr : sr < numSRegs)
    (hne : (op = 9 → sr ≠ b) ∧ (op = 10 → sr ≠ c) ∧ (op = 13 → sr ≠ c) ∧
           (op = 14 → sr ≠ c) ∧ (op = 15 → sr ≠ c)) :
    getSReg (scanStepFn op a b c (ctrl, row)).1 sr = getSReg ctrl sr := by
  have hlen : sr < (bumpCur ctrl).2.2.length := by
    change sr < ctrl.2.2.length; rw [hc.2.2.2.2.2.2.1]; exact hsr
  have hbump : getSReg (bumpCur ctrl) sr = getSReg ctrl sr := rfl
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 16 | 18 | 19 | _ + 20 =>
    simp only [scanStepFn]; exact hbump
  | 9 =>
    simp only [scanStepFn]; rw [getSReg_setSReg_ne hlen (hne.1 rfl)]; exact hbump
  | 10 =>
    simp only [scanStepFn]
    split_ifs
    · rw [getSReg_setSReg_ne hlen (hne.2.1 rfl)]; exact hbump
    · exact hbump
  | 11 | 12 | 17 =>
    simp only [scanStepFn]; split_ifs <;> exact hbump
  | 13 =>
    simp only [scanStepFn]; rw [getSReg_setSReg_ne hlen (hne.2.2.1 rfl)]; exact hbump
  | 14 =>
    simp only [scanStepFn]; rw [getSReg_setSReg_ne hlen (hne.2.2.2.1 rfl)]; exact hbump
  | 15 =>
    simp only [scanStepFn]; rw [getSReg_setSReg_ne hlen (hne.2.2.2.2 rfl)]; exact hbump

lemma runScanFn_getSReg_ne {op a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {sr : ℕ} (hsr : sr < numSRegs)
    (hne : (op = 9 → sr ≠ b) ∧ (op = 10 → sr ≠ c) ∧ (op = 13 → sr ≠ c) ∧
           (op = 14 → sr ≠ c) ∧ (op = 15 → sr ≠ c)) :
    getSReg (runScanFn op a b c (ctrl, rs)).1 sr = getSReg ctrl sr := by
  have haux : ∀ (xs : List Row), (∀ r ∈ xs, ValidRow ctx r) →
      ∀ c0, ValidCtrl ctx L B c0 →
        getSReg (scanList (scanStepFn op a b c) c0 xs).1 sr = getSReg c0 sr := by
    intro xs
    induction xs with
    | nil => intro _ c0 _; rfl
    | cons x xs ih =>
      intro hxs c0 hc0
      obtain ⟨hc1, _⟩ := scanStepFn_valid op a b c ctx L B c0 x hc0 (hxs x List.mem_cons_self)
      simp only [scanList_cons]
      rw [ih (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) _ hc1]
      exact scanStepFn_getSReg_ne hc0 hsr hne
  exact haux rs hv.2.2 (zeroIRegFn 0 ctrl) (validCtrl_zeroIRegFn hv.1 (by decide))

/-- Frame lemma: `runScanFn` leaves every slot `s ≠ a` (and `s ≠ b` for `op = 17`) untouched! -/
lemma runScanFn_readEntry_ne {op a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) {s : ℕ} (hs : s < numSlots)
    (hne : s ≠ a) (hne17 : op = 17 → s ≠ b) :
    readEntry ctx (runScanFn op a b c (ctrl, rs)).2 j s = readEntry ctx rs j s := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn op a b c (ctrl, rs)).2.length := by
    rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry
  rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]
  unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hrj : ValidRow ctx (rs[j]'hjr) := hv.2.2 _ (List.getElem_mem hjr)
  have hslen : s < (rs[j]'hjr).length := by rw [hrj.1]; exact hs
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 14 | 16 | 18 =>
    simp only [scanStepFn]; exact getSlot_setSlot_ne hslen hne
  | 10 | 13 | 15 | _ + 20 =>
    simp only [scanStepFn]; try split_ifs <;> rfl
  | 11 | 12 | 19 =>
    simp only [scanStepFn]; split_ifs
    · exact getSlot_setSlot_ne hslen hne
    · rfl
  | 17 =>
    simp only [scanStepFn]; split_ifs
    · rw [getSlot_setSlot_ne (by simp [setSlot, hslen]) (hne17 rfl)]
      exact getSlot_setSlot_ne hslen hne
    · rfl

/-- Helper: read-only scans (`op = 10, 13, 15`) leave the entire row list `rs` unchanged! -/
lemma runScanFn_rows_eq {op a b c : ℕ} (hro : op = 10 ∨ op = 13 ∨ op = 15)
    (ctrl : Ctrl) (rs : List Row) :
    (runScanFn op a b c (ctrl, rs)).2 = rs := by
  have haux : ∀ (c0 : Ctrl) (xs : List Row), (scanList (scanStepFn op a b c) c0 xs).2 = xs := by
    intro c0 xs
    induction xs generalizing c0 with
    | nil => rfl
    | cons x xs ih =>
      simp only [scanList_cons]
      have h2 : (scanStepFn op a b c (c0, x)).2 = x := by
        rcases hro with rfl | rfl | rfl
        · simp only [scanStepFn]; split_ifs <;> rfl
        · rfl
        · rfl
      rw [h2, ih]
  exact haux (zeroIRegFn 0 ctrl) rs

/-- Pointwise evaluation of `runScanFn` at `(j, a)` for each core opcode. -/
lemma runScanFn_readEntry_zero {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 0 a b c (ctrl, rs)).2 j a = rZero ctx.2.length := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 0 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 0) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1]

lemma runScanFn_readEntry_copy {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 1 a b c (ctrl, rs)).2 j a = readEntry ctx rs j b := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 1 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 1) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1]

lemma runScanFn_readEntry_constSReg {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 2 a b c (ctrl, rs)).2 j a =
      if j = 0 then getSReg ctrl b else rZero ctx.2.length := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 2 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 2) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have hsr := scanList_prefix_getSReg_of_pure (op := 2) (a := a) (b := b) (c := c)
    (by omega) ctrl rs j b
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.2.1, hsr, hpre.1.1]

lemma runScanFn_readEntry_add {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 3 a b c (ctrl, rs)).2 j a =
      rAdd ctx.1 (readEntry ctx rs j b) (readEntry ctx rs j c) := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 3 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 3) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1, modSafe_eq hv.1.2.1.1]

lemma runScanFn_readEntry_sub {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 4 a b c (ctrl, rs)).2 j a =
      rSub ctx.1 (readEntry ctx rs j b) (readEntry ctx rs j c) := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 4 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 4) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1, modSafe_eq hv.1.2.1.1]

lemma runScanFn_readEntry_axpy {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 6 a b c (ctrl, rs)).2 j a =
      rAdd ctx.1 (readEntry ctx rs j a)
        (rMul ctx.1 ctx.2 (getSReg ctrl b) (readEntry ctx rs j c)) := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 6 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 6) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have hsr := scanList_prefix_getSReg_of_pure (op := 6) (a := a) (b := b) (c := c)
    (by omega) ctrl rs j b
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1, hsr, modSafe_eq hv.1.2.1.1,
    rMulSafe_eq hv.1.2.1.1]

lemma runScanFn_readEntry_scaleNat {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 7 a b c (ctrl, rs)).2 j a =
      rScalar ctx.1 b (readEntry ctx rs j c) := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 7 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 7) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1, modSafe_eq hv.1.2.1.1]

lemma runScanFn_readEntry_scaleIReg {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots)
    (hb : b < numIRegs) (hb0 : b ≠ 0) :
    readEntry ctx (runScanFn 8 a b c (ctrl, rs)).2 j a =
      rScalar ctx.1 (getIReg ctrl b) (readEntry ctx rs j c) := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 8 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 8) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1, hpre.2.2 b hb hb0,
    modSafe_eq hv.1.2.1.1]

lemma runScanFn_readEntry_constNat {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 18 a b c (ctrl, rs)).2 j a =
      if j = 0 then rConst ctx.1 ctx.2.length b else rZero ctx.2.length := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 18 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 18) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.2.1, hpre.1.1, modSafe_eq hv.1.2.1.1]

lemma runScanFn_readEntry_addAt0 {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots) :
    readEntry ctx (runScanFn 19 a b c (ctrl, rs)).2 j a =
      if j = 0 then rAdd ctx.1 (readEntry ctx rs 0 a) (getSReg ctrl b)
      else readEntry ctx rs j a := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 19 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 19) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have hsr := scanList_prefix_getSReg_of_pure (op := 19) (a := a) (b := b) (c := c)
    (by omega) ctrl rs j b
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, hpre.2.1, hsr, hpre.1.1, modSafe_eq hv.1.2.1.1]
  split_ifs with h0
  · subst h0
    rw [getSlot_setSlot_same halen, List.getD_eq_getElem _ _ hjr]
  · rw [List.getD_eq_getElem _ _ hjr]

lemma runScanFn_readEntry_writeAt {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots)
    (hb : b < numIRegs) (hb0 : b ≠ 0) :
    readEntry ctx (runScanFn 11 a b c (ctrl, rs)).2 j a =
      if j = getIReg ctrl b then getSReg ctrl c else readEntry ctx rs j a := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 11 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 11) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have hsr := scanList_prefix_getSReg_of_pure (op := 11) (a := a) (b := b) (c := c)
    (by omega) ctrl rs j c
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, hpre.2.1, hpre.2.2 b hb hb0, hsr]
  split_ifs
  · exact getSlot_setSlot_same halen
  · rfl

lemma runScanFn_readEntry_writeAddAt {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) {j : ℕ} (hj : j < L) (ha : a < numSlots)
    (hb : b < numIRegs) (hb0 : b ≠ 0) :
    readEntry ctx (runScanFn 12 a b c (ctrl, rs)).2 j a =
      if j = getIReg ctrl b then rAdd ctx.1 (readEntry ctx rs j a) (getSReg ctrl c)
      else readEntry ctx rs j a := by
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 12 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 12) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have hsr := scanList_prefix_getSReg_of_pure (op := 12) (a := a) (b := b) (c := c)
    (by omega) ctrl rs j c
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, hpre.2.1, hpre.2.2 b hb hb0, hsr, hpre.1.1, modSafe_eq hv.1.2.1.1]
  split_ifs
  · exact getSlot_setSlot_same halen
  · rfl

lemma runScanFn_readAt {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) (hb : b < numIRegs) (hb0 : b ≠ 0) (hc : c < numSRegs)
    (hidx : getIReg ctrl b < L) :
    getSReg (runScanFn 10 a b c (ctrl, rs)).1 c = readEntry ctx rs (getIReg ctrl b) a := by
  set idx := getIReg ctrl b
  have hinv : ∀ j ≤ L,
      getSReg (scanList (scanStepFn 10 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1 c =
        if idx < j then readEntry ctx rs idx a else getSReg ctrl c := by
    intro j hj
    induction j with
    | zero => simp [zeroIRegFn, getSReg, setIReg]
    | succ j ih =>
      have hjr : j < rs.length := by rw [hv.2.1]; omega
      rw [scanList_take_succ _ _ rs hjr]
      have hpre := scanList_runScan_prefix (op := 10) (a := a) (b := b) (c := c) hv j (by omega)
      have hclen : c < (bumpCur (scanList (scanStepFn 10 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1).2.2.length := by
        change c < (scanList (scanStepFn 10 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hc
      simp only [scanStepFn]
      rw [hpre.2.1, hpre.2.2 b hb hb0, hpre.1.1]
      by_cases hjeq : j = idx
      · rw [if_pos hjeq, getSReg_setSReg_same hclen, if_pos (by omega)]
        unfold readEntry
        rw [List.getD_eq_getElem _ _ (by rw [hv.2.1]; exact hidx)]
        simp [hjeq]
      · rw [if_neg hjeq]
        change getSReg (scanList (scanStepFn 10 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1 c = _
        rw [ih (by omega)]
        by_cases hlt : idx < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  have h := hinv L le_rfl
  rw [show rs.take L = rs by rw [← hv.2.1, List.take_length]] at h
  simpa [runScanFn, idx, hidx] using h

lemma runScanFn_shiftRight {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) (ha : a < numSlots) (hb : b < numSRegs) :
    ∀ j < L,
      readEntry ctx (runScanFn 9 a b c (ctrl, rs)).2 j a =
        if j = 0 then getSReg ctrl b else readEntry ctx rs (j - 1) a := by
  have hcarry : ∀ j ≤ L,
      getSReg (scanList (scanStepFn 9 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1 b =
        if j = 0 then getSReg ctrl b else readEntry ctx rs (j - 1) a := by
    intro j hj
    induction j with
    | zero => simp [zeroIRegFn, getSReg, setIReg]
    | succ j _ =>
      have hjr : j < rs.length := by rw [hv.2.1]; omega
      rw [scanList_take_succ _ _ rs hjr]
      have hpre := scanList_runScan_prefix (op := 9) (a := a) (b := b) (c := c) hv j (by omega)
      have hblen : b < (bumpCur (scanList (scanStepFn 9 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1).2.2.length := by
        change b < (scanList (scanStepFn 9 a b c) (zeroIRegFn 0 ctrl) (rs.take j)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hb
      simp only [scanStepFn, getSReg_setSReg_same hblen, hpre.1.1, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, readEntry, List.getD_eq_getElem _ _ hjr]
  intro j hj
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 9 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hcarry j (Nat.le_of_lt hj)]
  rfl

lemma runScanFn_dot_eval {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) (hc : c < numSRegs) :
    evalElem (ctxPoly ctx.1 ctx.2) (getSReg (runScanFn 13 a b c (ctrl, rs)).1 c) =
      evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl c) +
        ∑ j ∈ Finset.range L,
          evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs j a) *
          evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs j b) := by
  have hinv : ∀ n ≤ L,
      evalElem (ctxPoly ctx.1 ctx.2)
        (getSReg (scanList (scanStepFn 13 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1 c) =
        evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl c) +
          ∑ j ∈ Finset.range n,
            evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs j a) *
            evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs j b) := by
    intro n hn
    induction n with
    | zero => simp [zeroIRegFn, getSReg, setIReg]
    | succ n ih =>
      have hnr : n < rs.length := by rw [hv.2.1]; omega
      rw [scanList_take_succ _ _ rs hnr]
      have hpre := scanList_runScan_prefix (op := 13) (a := a) (b := b) (c := c) hv n (by omega)
      have hclen : c < (bumpCur (scanList (scanStepFn 13 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1).2.2.length := by
        change c < (scanList (scanStepFn 13 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hc
      simp only [scanStepFn]
      rw [getSReg_setSReg_same hclen, hpre.1.1, modSafe_eq hv.1.2.1.1]
      have h1 : (getSReg (scanList (scanStepFn 13 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1 c).length =
          ctx.2.length := (getSReg_valid hpre.1 c).1
      have h2 : (rMulSafe ctx.1 ctx.2 (getSlot ctx (rs[n]'hnr) a) (getSlot ctx (rs[n]'hnr) b)).length =
          ctx.2.length := (rMulSafe_valid hv.1.2.1.1 _ _).1
      have hb_len : (getSlot ctx (rs[n]'hnr) b).length = ctx.2.length :=
        (getSlot_valid hv.1.2.1.1 (hv.2.2 _ (List.getElem_mem hnr)) b).1
      rw [evalElem_rAdd _ (by rw [h1, h2]), evalElem_rMulSafe hv.1.2.1.1 hb_len, ih (by omega),
        Finset.sum_range_succ, add_assoc]
      unfold readEntry; rw [List.getD_eq_getElem _ _ hnr]
  have h := hinv L le_rfl
  rw [show rs.take L = rs by rw [← hv.2.1, List.take_length]] at h
  exact h

lemma runScanFn_mulXSubC_eval {a b c : ℕ} {ctx : RingCtx} {L B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B ctrl rs) (ha : a < numSlots) (hb : b < numSRegs) (hc : c < numSRegs)
    (hbc : b ≠ c) (hcarry0 : evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl c) = 0) :
    ∀ j < L,
      evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx (runScanFn 14 a b c (ctrl, rs)).2 j a) =
        if j = 0 then -(evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl b) *
                        evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs 0 a))
        else evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs (j - 1) a) -
             evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl b) *
             evalElem (ctxPoly ctx.1 ctx.2) (readEntry ctx rs j a) := by
  have hcarry : ∀ n ≤ L,
      getSReg (scanList (scanStepFn 14 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1 c =
        (if n = 0 then getSReg ctrl c else readEntry ctx rs (n - 1) a) ∧
      getSReg (scanList (scanStepFn 14 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1 b =
        getSReg ctrl b := by
    intro n hn
    induction n with
    | zero => simp [zeroIRegFn, getSReg, setIReg]
    | succ n ih =>
      have hnr : n < rs.length := by rw [hv.2.1]; omega
      rw [scanList_take_succ _ _ rs hnr]
      have hpre := scanList_runScan_prefix (op := 14) (a := a) (b := b) (c := c) hv n (by omega)
      have hclen : c < (bumpCur (scanList (scanStepFn 14 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1).2.2.length := by
        change c < (scanList (scanStepFn 14 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hc
      have hblen : b < (bumpCur (scanList (scanStepFn 14 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1).2.2.length := by
        change b < (scanList (scanStepFn 14 a b c) (zeroIRegFn 0 ctrl) (rs.take n)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hb
      simp only [scanStepFn, getSReg_setSReg_same hclen, getSReg_setSReg_ne hblen hbc,
        hpre.1.1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, readEntry,
        List.getD_eq_getElem _ _ hnr, true_and]
      exact (ih (by omega)).2
  intro j hj
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 14 a b c (ctrl, rs)).2.length := by rw [runScanFn, scanList_length]; exact hjr
  unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]; unfold runScanFn at hjout ⊢; dsimp only
  rw [scanList_getElem _ _ rs hjr]
  have hpre := scanList_runScan_prefix (op := 14) (a := a) (b := b) (c := c) hv j (Nat.le_of_lt hj)
  have hcj := hcarry j (Nat.le_of_lt hj)
  have halen : a < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact ha
  simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1, modSafe_eq hv.1.2.1.1,
    hcj.1, hcj.2]
  have h1 : (if j = 0 then getSReg ctrl c else readEntry ctx rs (j - 1) a).length = ctx.2.length := by
    split_ifs
    · exact (getSReg_valid hv.1 c).1
    · exact (readEntry_valid hv (by omega) a).1
  have h2 : (rMulSafe ctx.1 ctx.2 (getSReg ctrl b) (getSlot ctx (rs[j]'hjr) a)).length = ctx.2.length :=
    (rMulSafe_valid hv.1.2.1.1 _ _).1
  have h3 : (getSlot ctx (rs[j]'hjr) a).length = ctx.2.length :=
    (getSlot_valid hv.1.2.1.1 (hv.2.2 _ (List.getElem_mem hjr)) a).1
  rw [evalElem_rSub hv.1.2.1.1 _ (by rw [h1, h2]), evalElem_rMulSafe hv.1.2.1.1 h3]
  split_ifs with h0
  · subst h0
    rw [hcarry0, zero_sub, List.getD_eq_getElem _ _ hjr]
  · rw [List.getD_eq_getElem _ _ hjr]; rfl

/-! ### 4.2 Control-Only Helpers (`sreg` Zero, One, NegMul, HenselInv) -/

/-- Set `sreg k := rZero m`. -/
def zeroSRegFn (k : ℕ) (c : Ctrl) : Ctrl := setSReg c k (rZero c.1.2.length)

/-- Set `sreg k := rOne M₀ m`. -/
def oneSRegFn (k : ℕ) (c : Ctrl) : Ctrl := setSReg c k (rOne (modSafe c.1.1) c.1.2.length)

/-- Set `sreg dst := rMul sreg[a] sreg[b]`. -/
def mulSRegFn (dst a b : ℕ) (c : Ctrl) : Ctrl :=
  setSReg c dst (rMulSafe c.1.1 c.1.2 (getSReg c a) (getSReg c b))

/-- Set `sreg dst := rMul sreg[a] (rNeg sreg[b])` (used in `seriesInv` and `pointBranch`). -/
def negMulSRegFn (dst a b : ℕ) (c : Ctrl) : Ctrl :=
  setSReg c dst (rMulSafe c.1.1 c.1.2 (getSReg c a) (rNeg (modSafe c.1.1) (getSReg c b)))

/-- Set `sreg dst := sreg[dst] * rHenselInv p M₀ rem (sreg[a] - sreg[b])` (used in `lagrangePoly`). -/
def mulHenselInvDiffFn (dst a b : ℕ) (c : Ctrl) : Ctrl :=
  let M₀ := modSafe c.1.1
  let diff := rSub M₀ (getSReg c a) (getSReg c b)
  let inv := rHenselInv (getIReg c 5) M₀ c.1.2 diff
  setSReg c dst (rMulSafe M₀ c.1.2 (getSReg c dst) inv)

lemma validPres_zeroSReg (k : ℕ) : ValidPres (fun st => (zeroSRegFn k st.1, st.2)) :=
  fun _ _ _ _ _ hv => ⟨validCtrl_setSReg hv.1 (by rw [hv.1.1]; exact rZero_valid hv.1.2.1.1), hv.2⟩

lemma validPres_oneSReg (k : ℕ) : ValidPres (fun st => (oneSRegFn k st.1, st.2)) :=
  fun _ _ _ _ _ hv =>
    ⟨validCtrl_setSReg hv.1 (by rw [hv.1.1, modSafe_eq hv.1.2.1.1]; exact rOne_valid hv.1.2.1.1), hv.2⟩

lemma validPres_mulSReg (dst a b : ℕ) : ValidPres (fun st => (mulSRegFn dst a b st.1, st.2)) :=
  fun _ _ _ _ _ hv =>
    ⟨validCtrl_setSReg hv.1 (by rw [hv.1.1]; exact rMulSafe_valid hv.1.2.1.1 _ _), hv.2⟩

lemma validPres_negMulSReg (dst a b : ℕ) :
    ValidPres (fun st => (negMulSRegFn dst a b st.1, st.2)) :=
  fun _ _ _ _ _ hv =>
    ⟨validCtrl_setSReg hv.1 (by rw [hv.1.1]; exact rMulSafe_valid hv.1.2.1.1 _ _), hv.2⟩

lemma validPres_mulHenselInvDiff (dst a b : ℕ) :
    ValidPres (fun st => (mulHenselInvDiffFn dst a b st.1, st.2)) :=
  fun _ _ _ _ _ hv =>
    ⟨validCtrl_setSReg hv.1 (by
      rw [hv.1.1, modSafe_eq hv.1.2.1.1]
      exact rMulSafe_valid hv.1.2.1.1 _ _), hv.2⟩

lemma realizes_zeroSReg (k : ℕ) : Realizes (fun st => (zeroSRegFn k st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self k (P_rZero P_self.fst.snd.length P_self.fst.snd.length_small))

lemma realizes_oneSReg (k : ℕ) : Realizes (fun st => (oneSRegFn k st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self k
    (P_rOne (P_modSafe P_self.fst.fst) P_self.fst.snd.length P_self.fst.snd.length_small))

lemma realizes_mulSReg (dst a b : ℕ) : Realizes (fun st => (mulSRegFn dst a b st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self dst
    (P_rMulSafe P_self.fst.fst P_self.fst.snd (P_getSReg P_self a) (P_getSReg P_self b)))

lemma realizes_negMulSReg (dst a b : ℕ) : Realizes (fun st => (negMulSRegFn dst a b st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self dst
    (P_rMulSafe P_self.fst.fst P_self.fst.snd (P_getSReg P_self a)
      (P_rNeg (P_modSafe P_self.fst.fst) (P_getSReg P_self b))))

lemma realizes_mulHenselInvDiff (dst a b : ℕ) :
    Realizes (fun st => (mulHenselInvDiffFn dst a b st.1, st.2)) 0 := by
  refine Realizes.of_ctrl ?_
  have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
  have hrem := (P_self (A := Ctrl)).fst.snd
  have hdiff := PTKit.P.rSub hM (P_getSReg P_self a) (P_getSReg P_self b)
  have hinv := P_rHenselInv (P_getIReg P_self 5) hM hrem hdiff
  exact P_setSReg P_self dst (P_rMulSafe hM hrem (P_getSReg P_self dst) hinv)

/-! ### 4.3 `seriesMulVM`: `O((K + 1)^2 * poly(D_R + log B))` Truncated Series Multiplication -/

/-- Pure AoS state transformer computing `slot[dst] := slot[a] * slot[b] mod X^L`
using scratch column `scratch`, loop register `ireg 1`, and scalar registers `sreg 0, 1`. -/
def seriesMulFn (dst a b scratch : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let body :=
    (runScanFn 9 scratch 1 0) ∘
    (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
    (runScanFn 6 dst 0 scratch) ∘
    (runScanFn 10 a 1 0)
  (forReg0UpFn 1 body) ∘ (runScanFn 1 scratch b 0) ∘ (runScanFn 0 dst 0 0)

theorem validPres_seriesMul (dst a b scratch : ℕ) : ValidPres (seriesMulFn dst a b scratch) := by
  unfold seriesMulFn
  exact (ValidPres.forReg0Up (by decide)
    ((ValidPres.runScan 9 scratch 1 0).compR
      ((validPres_zeroSReg 1).compR
        ((ValidPres.runScan 6 dst 0 scratch).compR (ValidPres.runScan 10 a 1 0))))).compR
    ((ValidPres.runScan 1 scratch b 0).compR (ValidPres.runScan 0 dst 0 0))

/-- `seriesMulVM` realizes `seriesMulFn` in `O((L + 1)^2 * poly(D_R + log B))` steps
and `O(L * D_R + max s.length u.length + poly(D_R + log B))` space! -/
theorem realizes_seriesMul (dst a b scratch : ℕ) : Realizes (seriesMulFn dst a b scratch) 2 := by
  unfold seriesMulFn
  have hb : Realizes
      ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) 1 := by
    have h1 := Realizes.runScan 10 a 1 0
    have h2 := h1.seq (ValidPres.runScan 10 a 1 0) (Realizes.runScan 6 dst 0 scratch)
    have h3 := h2.seq (ValidPres.comp (ValidPres.runScan 10 a 1 0) (ValidPres.runScan 6 dst 0 scratch))
      (realizes_zeroSReg 1)
    have h4 := h3.seq
      (ValidPres.comp (ValidPres.comp (ValidPres.runScan 10 a 1 0) (ValidPres.runScan 6 dst 0 scratch))
        (validPres_zeroSReg 1))
      (Realizes.runScan 9 scratch 1 0)
    simpa [Function.comp_assoc] using h4
  have hbp : ValidPres
      ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) :=
    (ValidPres.runScan 9 scratch 1 0).compR
      ((validPres_zeroSReg 1).compR
        ((ValidPres.runScan 6 dst 0 scratch).compR (ValidPres.runScan 10 a 1 0)))
  have hloop := Realizes.forReg0Up (r := 1) (by unfold numIRegs; omega) (by decide) hb hbp
    (fun ctx L B c rs hv => by
      dsimp only [Function.comp_apply]
      have h1 := ValidPres.runScan 10 a 1 0 ctx L B c rs hv
      have h2 := ValidPres.runScan 6 dst 0 scratch ctx L B _ _ h1
      have h3 := validPres_zeroSReg 1 ctx L B _ _ h2
      rw [runScanFn_getIReg_ne 9 scratch 1 0 h3 (by unfold numIRegs; omega) (by decide)]
      change getIReg (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 (c, rs))).1 1 = getIReg c 1
      rw [runScanFn_getIReg_ne 6 dst 0 scratch h1 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 10 a 1 0 hv (by unfold numIRegs; omega) (by decide)])
  have hinit1 := Realizes.runScan 0 dst 0 0
  have hinit2 := hinit1.seq (ValidPres.runScan 0 dst 0 0) (Realizes.runScan 1 scratch b 0)
  have hall := hinit2.seq
    (ValidPres.comp (ValidPres.runScan 0 dst 0 0) (ValidPres.runScan 1 scratch b 0)) hloop
  simpa [Function.comp_assoc] using hall

lemma seriesMulFn_getIReg_ne {dst a b scratch : ℕ} {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) {k : ℕ} (hk : k < numIRegs) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    getIReg (seriesMulFn dst a b scratch (c, rs)).1 k = getIReg c k := by
  unfold seriesMulFn forReg0UpFn
  dsimp only [Function.comp_apply]
  have hv0 := ValidPres.runScan 0 dst 0 0 ctx L B c rs hv
  have hv1 := ValidPres.runScan 1 scratch b 0 ctx L B _ _ hv0
  have hinit_k : getIReg (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1) k =
      getIReg c k := by
    have hklen : k < (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1.2.1.length := by
      rw [hv1.1.2.2.2.1]; exact hk
    rw [zeroIRegFn, getIReg_setIReg_ne hklen hk1,
      runScanFn_getIReg_ne 1 scratch b 0 hv0 hk hk0,
      runScanFn_getIReg_ne 0 dst 0 0 hv hk hk0]
  have hstep_pres : ValidPres (fun s =>
      let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
      (incIRegFn 1 s'.1, s'.2)) := by
    intro ctx' L' B' c' rs' hv'
    have h1 := ValidPres.runScan 10 a 1 0 ctx' L' B' c' rs' hv'
    have h2 := ValidPres.runScan 6 dst 0 scratch ctx' L' B' _ _ h1
    have h3 := validPres_zeroSReg 1 ctx' L' B' _ _ h2
    have h4 := ValidPres.runScan 9 scratch 1 0 ctx' L' B' _ _ h3
    exact ⟨validCtrl_incIRegFn h4.1 (by decide), h4.2⟩
  have haux : ∀ n, ValidState ctx L B
      ((fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)).1
      ((fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)).2 ∧
      getIReg ((fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)).1 k = getIReg c k := by
    intro n
    induction n with
    | zero => exact ⟨⟨validCtrl_zeroIRegFn hv1.1 (by decide), hv1.2⟩, hinit_k⟩
    | succ n ih =>
      obtain ⟨hvn, hkn⟩ := ih
      set sn := (fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)
      rw [Function.iterate_succ_apply']
      refine ⟨hstep_pres ctx L B _ _ hvn, ?_⟩
      have h1 := ValidPres.runScan 10 a 1 0 ctx L B sn.1 sn.2 hvn
      have h2 := ValidPres.runScan 6 dst 0 scratch ctx L B _ _ h1
      have h3 : ValidState ctx L B (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).1)
          (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).2 :=
        validPres_zeroSReg 1 ctx L B _ _ h2
      have h4 := ValidPres.runScan 9 scratch 1 0 ctx L B _ _ h3
      have hklen : k < (runScanFn 9 scratch 1 0
          (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).1,
            (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).2)).1.2.1.length := by
        rw [h4.1.2.2.2.1]; exact hk
      dsimp only [Function.comp_apply]
      change getIReg (incIRegFn 1 (runScanFn 9 scratch 1 0
          (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).1,
            (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).2)).1) k = getIReg c k
      rw [incIRegFn, getIReg_setIReg_ne hklen hk1,
        runScanFn_getIReg_ne 9 scratch 1 0 h3 hk hk0]
      change getIReg (runScanFn 6 dst 0 scratch _).1 k = getIReg c k
      rw [runScanFn_getIReg_ne 6 dst 0 scratch h1 hk hk0,
        runScanFn_getIReg_ne 10 a 1 0 hvn hk hk0, hkn]
  exact (haux _).2

lemma seriesMulFn_getSReg_ne {dst a b scratch : ℕ} {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) {sr : ℕ} (hsr : sr < numSRegs) (hsr0 : sr ≠ 0) (hsr1 : sr ≠ 1) :
    getSReg (seriesMulFn dst a b scratch (c, rs)).1 sr = getSReg c sr := by
  unfold seriesMulFn forReg0UpFn
  dsimp only [Function.comp_apply]
  have hv0 := ValidPres.runScan 0 dst 0 0 ctx L B c rs hv
  have hv1 := ValidPres.runScan 1 scratch b 0 ctx L B _ _ hv0
  have hinit_sr : getSReg (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1) sr =
      getSReg c sr := by
    change getSReg (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1 sr = getSReg c sr
    rw [runScanFn_getSReg_of_pure (by omega), runScanFn_getSReg_of_pure (by omega)]
  have hstep_pres : ValidPres (fun s =>
      let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
      (incIRegFn 1 s'.1, s'.2)) := by
    intro ctx' L' B' c' rs' hv'
    have h1 := ValidPres.runScan 10 a 1 0 ctx' L' B' c' rs' hv'
    have h2 := ValidPres.runScan 6 dst 0 scratch ctx' L' B' _ _ h1
    have h3 := validPres_zeroSReg 1 ctx' L' B' _ _ h2
    have h4 := ValidPres.runScan 9 scratch 1 0 ctx' L' B' _ _ h3
    exact ⟨validCtrl_incIRegFn h4.1 (by decide), h4.2⟩
  have haux : ∀ n, ValidState ctx L B
      ((fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)).1
      ((fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)).2 ∧
      getSReg ((fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)).1 sr = getSReg c sr := by
    intro n
    induction n with
    | zero => exact ⟨⟨validCtrl_zeroIRegFn hv1.1 (by decide), hv1.2⟩, hinit_sr⟩
    | succ n ih =>
      obtain ⟨hvn, hsn⟩ := ih
      set sn := (fun s =>
        let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
          (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
        (incIRegFn 1 s'.1, s'.2))^[n]
        (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
          (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)
      rw [Function.iterate_succ_apply']
      refine ⟨hstep_pres ctx L B _ _ hvn, ?_⟩
      have h1 := ValidPres.runScan 10 a 1 0 ctx L B sn.1 sn.2 hvn
      have h2 := ValidPres.runScan 6 dst 0 scratch ctx L B _ _ h1
      have h3 : ValidState ctx L B (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).1)
          (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).2 :=
        validPres_zeroSReg 1 ctx L B _ _ h2
      have hsrlen : sr < (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).1.2.2.length := by
        rw [h2.1.2.2.2.2.2.2.1]; exact hsr
      dsimp only [Function.comp_apply]
      change getSReg (runScanFn 9 scratch 1 0
        (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).1,
          (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 sn)).2)).1 sr = getSReg c sr
      rw [runScanFn_getSReg_ne h3 hsr ⟨fun _ => hsr1, fun h => by omega, fun h => by omega,
        fun h => by omega, fun h => by omega⟩]
      rw [zeroSRegFn, getSReg_setSReg_ne hsrlen hsr1,
        runScanFn_getSReg_of_pure (by omega),
        runScanFn_getSReg_ne hvn hsr ⟨fun h => by omega, fun _ => hsr0, fun h => by omega,
          fun h => by omega, fun h => by omega⟩, hsn]
  exact (haux _).2

/-- **Exact agreement of `seriesMulFn` with `SeriesOps.seriesMul`** (and frame preservation
for all slots `s ∉ {dst, scratch}`)! -/
theorem seriesMulFn_agrees {dst a b scratch K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (ha : a < numSlots) (hb : b < numSlots) (hscr : scratch < numSlots)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hds : dst ≠ scratch)
    (hsa : scratch ≠ a) (_hsb : scratch ≠ b) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K (seriesMulFn dst a b scratch (c, rs)).2 =
      seriesMul (evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K rs)
                (evalColSeries (ctxPoly ctx.1 ctx.2) ctx b K rs) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ scratch →
      ∀ j < K + 1, readEntry ctx (seriesMulFn dst a b scratch (c, rs)).2 j s =
        readEntry ctx rs j s) := by
  set fLift := ctxPoly ctx.1 ctx.2
  have hv0 := ValidPres.runScan 0 dst 0 0 ctx (K + 1) B c rs hv
  have hv1 := ValidPres.runScan 1 scratch b 0 ctx (K + 1) B _ _ hv0
  let step := fun s : Ctrl × List Row =>
    let s' := ((runScanFn 9 scratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
      (runScanFn 6 dst 0 scratch) ∘ (runScanFn 10 a 1 0)) s
    (incIRegFn 1 s'.1, s'.2)
  let initSt : Ctrl × List Row :=
    (zeroIRegFn 1 (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1,
     (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).2)
  have hL4 : getIReg (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1 4 = K + 1 :=
    hv1.1.2.2.2.2.2.1
  have hinv : ∀ n ≤ K + 1,
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 1 = n ∧
      (∀ s < numSlots, s ≠ dst → s ≠ scratch → ∀ j < K + 1,
        readEntry ctx st.2 j s = readEntry ctx rs j s) ∧
      (∀ j < K + 1, evalElem fLift (readEntry ctx st.2 j scratch) =
        if j < n then 0 else evalElem fLift (readEntry ctx rs (j - n) b)) ∧
      (∀ j < K + 1, evalElem fLift (readEntry ctx st.2 j dst) =
        ∑ i ∈ Finset.range (min n (j + 1)),
          evalElem fLift (readEntry ctx rs i a) *
          evalElem fLift (readEntry ctx rs (j - i) b)) := by
    intro n hn
    induction n with
    | zero =>
      have hv_init : ValidState ctx (K + 1) B initSt.1 initSt.2 :=
        ⟨validCtrl_zeroIRegFn hv1.1 (by decide), hv1.2⟩
      have h1len : 1 < (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1.2.1.length := by
        rw [hv1.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨hv_init, getIReg_setIReg_same h1len, ?_, ?_, ?_⟩
      · intro s hs hsd hss j hj
        dsimp only [Function.iterate_zero_apply, initSt]
        rw [runScanFn_readEntry_ne hv0 hj hs hss (by omega),
          runScanFn_readEntry_ne hv hj hs hsd (by omega)]
      · intro j hj
        dsimp only [Function.iterate_zero_apply, initSt]
        simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        rw [runScanFn_readEntry_copy hv0 hj hscr,
          runScanFn_readEntry_ne hv hj hb hdb.symm (by omega)]
      · intro j hj
        dsimp only [Function.iterate_zero_apply, initSt]
        simp only [Nat.zero_min, Finset.range_zero, Finset.sum_empty]
        rw [runScanFn_readEntry_ne hv0 hj hdst hds (by omega),
          runScanFn_readEntry_zero hv hj hdst, evalElem_rZero]
    | succ n ih =>
      obtain ⟨hvn, hregn, hfrn, hscrn, hdstn⟩ := ih (Nat.le_of_succ_le hn)
      set st := step^[n] initSt
      have hst_succ : step^[n + 1] initSt = step st := Function.iterate_succ_apply' step n initSt
      have hv_s1 := ValidPres.runScan 10 a 1 0 ctx (K + 1) B st.1 st.2 hvn
      have hv_s2 := ValidPres.runScan 6 dst 0 scratch ctx (K + 1) B _ _ hv_s1
      have hv_s3 : ValidState ctx (K + 1) B
          (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).1)
          (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).2 :=
        validPres_zeroSReg 1 ctx (K + 1) B _ _ hv_s2
      have hv_s4 := ValidPres.runScan 9 scratch 1 0 ctx (K + 1) B _ _ hv_s3
      have hvn' : ValidState ctx (K + 1) B (step st).1 (step st).2 :=
        ⟨validCtrl_incIRegFn hv_s4.1 (by decide), hv_s4.2⟩
      have hs1_rows : (runScanFn 10 a 1 0 st).2 = st.2 := runScanFn_rows_eq (Or.inl rfl) st.1 st.2
      have hs1_s0 : getSReg (runScanFn 10 a 1 0 st).1 0 = readEntry ctx st.2 n a := by
        have h := runScanFn_readAt (a := a) (b := 1) (c := 0) hvn (by unfold numIRegs; omega)
          (by decide) (by unfold numSRegs; omega) (by omega)
        rwa [hregn] at h
      have hs1_s0_rs : getSReg (runScanFn 10 a 1 0 st).1 0 = readEntry ctx rs n a := by
        rw [hs1_s0, hfrn a ha hda.symm hsa.symm n (by omega)]
      have h1len : 1 < (runScanFn 9 scratch 1 0
          (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).1,
            (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).2)).1.2.1.length := by
        rw [hv_s4.1.2.2.2.1]; unfold numIRegs; omega
      have hreg_next : getIReg (step st).1 1 = n + 1 := by
        dsimp only [step, Function.comp_apply]
        have h4_s4 : getIReg (runScanFn 9 scratch 1 0
            (zeroSRegFn 1 (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).1,
              (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).2)).1 4 = K + 1 :=
          hv_s4.1.2.2.2.2.2.1
        unfold incIRegFn
        rw [getIReg_setIReg_same h1len, h4_s4,
          runScanFn_getIReg_ne 9 scratch 1 0 hv_s3 (by unfold numIRegs; omega) (by decide)]
        change (if getIReg (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).1 1 < K + 1 then
          getIReg (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).1 1 + 1 else _) = n + 1
        rw [runScanFn_getIReg_ne 6 dst 0 scratch hv_s1 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 10 a 1 0 hvn (by unfold numIRegs; omega) (by decide), hregn,
          if_pos (by omega)]
      rw [hst_succ]
      refine ⟨hvn', hreg_next, ?_, ?_, ?_⟩
      · intro s hs hsd hss j hj
        dsimp only [step, Function.comp_apply]
        rw [runScanFn_readEntry_ne hv_s3 hj hs hss (by omega),
          runScanFn_readEntry_ne hv_s1 hj hs hsd (by omega), hs1_rows, hfrn s hs hsd hss j hj]
      · intro j hj
        dsimp only [step, Function.comp_apply]
        rw [runScanFn_shiftRight hv_s3 hscr (by unfold numSRegs; omega) j hj]
        have hs1len : 1 < (runScanFn 6 dst 0 scratch (runScanFn 10 a 1 0 st)).1.2.2.length := by
          rw [hv_s2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, Nat.zero_lt_succ]
          rw [zeroSRegFn, getSReg_setSReg_same hs1len, hv_s2.1.1, evalElem_rZero]
        · rw [if_neg hj0]
          rw [runScanFn_readEntry_ne hv_s1 (by omega) hscr hds.symm (by omega), hs1_rows,
            hscrn (j - 1) (by omega)]
          have hsub_eq : j - 1 - n = j - (n + 1) := by omega
          by_cases hlt : j < n + 1
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt, hsub_eq]
      · intro j hj
        dsimp only [step, Function.comp_apply]
        rw [runScanFn_readEntry_ne hv_s3 hj hdst hds (by omega)]
        rw [runScanFn_readEntry_axpy hv_s1 hj hdst, hs1_rows, hs1_s0_rs]
        have hlen_dst : (readEntry ctx st.2 j dst).length = ctx.2.length :=
          (readEntry_valid hvn hj dst).1
        have hlen_mul : (rMul ctx.1 ctx.2 (readEntry ctx rs n a) (readEntry ctx st.2 j scratch)).length =
            ctx.2.length := (rMul_valid hv.1.2.1.1 _ _).1
        have hlen_scr : (readEntry ctx st.2 j scratch).length = ctx.2.length :=
          (readEntry_valid hvn hj scratch).1
        rw [evalElem_rAdd _ (by rw [hlen_dst, hlen_mul]), evalElem_rMul hlen_scr,
          hdstn j hj, hscrn j hj]
        by_cases hnj : n ≤ j
        · have hmin1 : min n (j + 1) = n := by omega
          have hmin2 : min (n + 1) (j + 1) = n + 1 := by omega
          rw [if_neg (by omega), hmin1, hmin2, Finset.sum_range_succ]
        · have hmin1 : min n (j + 1) = j + 1 := by omega
          have hmin2 : min (n + 1) (j + 1) = j + 1 := by omega
          rw [if_pos (by omega), mul_zero, add_zero, hmin1, hmin2]
  have hfin := hinv (K + 1) le_rfl
  unfold seriesMulFn forReg0UpFn
  dsimp only [Function.comp_apply]
  change evalColSeries fLift ctx dst K (step^[getIReg (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1 4] initSt).2 = _ ∧
    (∀ s < numSlots, s ≠ dst → s ≠ scratch → ∀ j < K + 1,
      readEntry ctx (step^[getIReg (runScanFn 1 scratch b 0 (runScanFn 0 dst 0 0 (c, rs))).1 4] initSt).2 j s =
        readEntry ctx rs j s)
  rw [hL4]
  refine ⟨?_, hfin.2.2.1⟩
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesMul]
  rw [hfin.2.2.2.2 j hj]
  have hmin : min (K + 1) (j + 1) = j + 1 := by omega
  rw [hmin]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [coeffOrZero_of_lt _ (by omega), coeffOrZero_of_lt _ (by omega)]
  rfl

/-! ### 4.4 `seriesInvVM`: `O((K + 1)^2 * poly(D_R + log B))` Truncated Series Inversion -/

/-- Pure AoS state transformer computing `slot[dst] := seriesInv slot[src] sreg[inv0Reg] mod X^L`
using scratch column `revScratch`, loop register `ireg 1`, index register `ireg 8`,
and scalar registers `sreg 0, 1` (requiring `inv0Reg ≥ 2`). -/
def seriesInvFn (dst src revScratch inv0Reg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let init :=
    (runScanFn 9 revScratch 1 0) ∘
    (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
    (runScanFn 2 revScratch inv0Reg 0) ∘
    (runScanFn 2 dst inv0Reg 0)
  let body :=
    (runScanFn 9 revScratch 1 0) ∘
    (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
    (runScanFn 11 revScratch 8 1) ∘
    (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
    (runScanFn 11 dst 1 1) ∘
    (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
    (runScanFn 13 src revScratch 0) ∘
    (fun st => (zeroSRegFn 0 st.1, st.2))
  (forReg1UpFn 1 body) ∘ init

theorem validPres_seriesInv (dst src revScratch inv0Reg : ℕ) :
    ValidPres (seriesInvFn dst src revScratch inv0Reg) := by
  unfold seriesInvFn
  have hz8_p : ValidPres (fun st => (zeroIRegFn 8 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 (by decide), hv.2⟩
  exact (ValidPres.forReg1Up (by decide)
    ((ValidPres.runScan 9 revScratch 1 0).compR
      ((validPres_zeroSReg 1).compR
        ((ValidPres.runScan 11 revScratch 8 1).compR
          (hz8_p.compR
            ((ValidPres.runScan 11 dst 1 1).compR
              ((validPres_negMulSReg 1 inv0Reg 0).compR
                ((ValidPres.runScan 13 src revScratch 0).compR
                  (validPres_zeroSReg 0))))))))).compR
    ((ValidPres.runScan 9 revScratch 1 0).compR
      ((validPres_zeroSReg 1).compR
        ((ValidPres.runScan 2 revScratch inv0Reg 0).compR (ValidPres.runScan 2 dst inv0Reg 0))))

/-- `seriesInvVM` realizes `seriesInvFn` in `O((L + 1)^2 * poly(D_R + log B))` steps
and `O(L * D_R + max s.length u.length + poly(D_R + log B))` space! -/
theorem realizes_seriesInv (dst src revScratch inv0Reg : ℕ) :
    Realizes (seriesInvFn dst src revScratch inv0Reg) 2 := by
  unfold seriesInvFn
  have hinit : Realizes
      ((runScanFn 9 revScratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 2 revScratch inv0Reg 0) ∘ (runScanFn 2 dst inv0Reg 0)) 1 := by
    have h1 := Realizes.runScan 2 dst inv0Reg 0
    have h2 := h1.seq (ValidPres.runScan 2 dst inv0Reg 0) (Realizes.runScan 2 revScratch inv0Reg 0)
    have h3 := h2.seq
      (ValidPres.comp (ValidPres.runScan 2 dst inv0Reg 0) (ValidPres.runScan 2 revScratch inv0Reg 0))
      (realizes_zeroSReg 1)
    have h4 := h3.seq
      (ValidPres.comp (ValidPres.comp (ValidPres.runScan 2 dst inv0Reg 0)
        (ValidPres.runScan 2 revScratch inv0Reg 0)) (validPres_zeroSReg 1))
      (Realizes.runScan 9 revScratch 1 0)
    simpa [Function.comp_assoc] using h4
  have hinit_p : ValidPres
      ((runScanFn 9 revScratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 2 revScratch inv0Reg 0) ∘ (runScanFn 2 dst inv0Reg 0)) :=
    (ValidPres.runScan 9 revScratch 1 0).compR
      ((validPres_zeroSReg 1).compR
        ((ValidPres.runScan 2 revScratch inv0Reg 0).compR (ValidPres.runScan 2 dst inv0Reg 0)))
  have hz8 : Realizes (fun st => (zeroIRegFn 8 st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self 8 (P.const _ 0))
  have hz8_p : ValidPres (fun st => (zeroIRegFn 8 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 (by decide), hv.2⟩
  have hbody : Realizes
      ((runScanFn 9 revScratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 11 revScratch 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
        (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
        (runScanFn 13 src revScratch 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))) 1 := by
    have h1 := (realizes_zeroSReg 0).seq (validPres_zeroSReg 0) (Realizes.runScan 13 src revScratch 0)
    have hp1 := ValidPres.comp (validPres_zeroSReg 0) (ValidPres.runScan 13 src revScratch 0)
    have h2 := h1.seq hp1 (realizes_negMulSReg 1 inv0Reg 0)
    have hp2 := ValidPres.comp hp1 (validPres_negMulSReg 1 inv0Reg 0)
    have h3 := h2.seq hp2 (Realizes.runScan 11 dst 1 1)
    have hp3 := ValidPres.comp hp2 (ValidPres.runScan 11 dst 1 1)
    have h4 := h3.seq hp3 hz8
    have hp4 := ValidPres.comp hp3 hz8_p
    have h5 := h4.seq hp4 (Realizes.runScan 11 revScratch 8 1)
    have hp5 := ValidPres.comp hp4 (ValidPres.runScan 11 revScratch 8 1)
    have h6 := h5.seq hp5 (realizes_zeroSReg 1)
    have hp6 := ValidPres.comp hp5 (validPres_zeroSReg 1)
    have h7 := h6.seq hp6 (Realizes.runScan 9 revScratch 1 0)
    simpa [Function.comp_assoc] using h7
  have hbody_p : ValidPres
      ((runScanFn 9 revScratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 11 revScratch 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
        (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
        (runScanFn 13 src revScratch 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))) :=
    (ValidPres.runScan 9 revScratch 1 0).compR
      ((validPres_zeroSReg 1).compR
        ((ValidPres.runScan 11 revScratch 8 1).compR
          (hz8_p.compR
            ((ValidPres.runScan 11 dst 1 1).compR
              ((validPres_negMulSReg 1 inv0Reg 0).compR
                ((ValidPres.runScan 13 src revScratch 0).compR
                  (validPres_zeroSReg 0)))))))
  have hloop := Realizes.forReg1Up (r := 1) (by unfold numIRegs; omega) (by decide) hbody hbody_p
    (fun ctx L B c rs hv => by
      dsimp only [Function.comp_apply]
      have h1 := validPres_zeroSReg 0 ctx L B c rs hv
      have h2 := ValidPres.runScan 13 src revScratch 0 ctx L B _ _ h1
      have h3 := validPres_negMulSReg 1 inv0Reg 0 ctx L B _ _ h2
      have h4 := ValidPres.runScan 11 dst 1 1 ctx L B _ _ h3
      have h5 := hz8_p ctx L B _ _ h4
      have h6 := ValidPres.runScan 11 revScratch 8 1 ctx L B _ _ h5
      have h7 := validPres_zeroSReg 1 ctx L B _ _ h6
      have h1len : 1 < (runScanFn 11 dst 1 1
          (negMulSRegFn 1 inv0Reg 0 (runScanFn 13 src revScratch 0 (zeroSRegFn 0 c, rs)).1,
           (runScanFn 13 src revScratch 0 (zeroSRegFn 0 c, rs)).2)).1.2.1.length := by
        rw [h4.1.2.2.2.1]; unfold numIRegs; omega
      rw [runScanFn_getIReg_ne 9 revScratch 1 0 h7 (by unfold numIRegs; omega) (by decide)]
      change getIReg (runScanFn 11 revScratch 8 1 _).1 1 = getIReg c 1
      rw [runScanFn_getIReg_ne 11 revScratch 8 1 h5 (by unfold numIRegs; omega) (by decide)]
      dsimp only
      rw [zeroIRegFn, getIReg_setIReg_ne h1len (by decide),
        runScanFn_getIReg_ne 11 dst 1 1 h3 (by unfold numIRegs; omega) (by decide)]
      change getIReg (runScanFn 13 src revScratch 0 _).1 1 = getIReg c 1
      rw [runScanFn_getIReg_ne 13 src revScratch 0 h1 (by unfold numIRegs; omega) (by decide)]
      rfl)
  simpa [Function.comp_assoc] using hinit.seq hinit_p hloop

/-- **Exact agreement of `seriesInvFn` with `SeriesOps.seriesInv`** (and frame preservation
for all slots `s ∉ {dst, revScratch}`, `ireg k` for `k ∉ {0, 1, 8}`, `sreg sr` for `sr ∉ {0, 1}`)! -/
theorem seriesInvFn_agrees {dst src revScratch inv0Reg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (hsrc : src < numSlots) (hrev : revScratch < numSlots)
    (hds : dst ≠ src) (hdr : dst ≠ revScratch) (hsr : revScratch ≠ src)
    (hinv_lt : inv0Reg < numSRegs) (hinv0 : inv0Reg ≠ 0) (hinv1 : inv0Reg ≠ 1) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K (seriesInvFn dst src revScratch inv0Reg (c, rs)).2 =
      seriesInv (evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs)
                (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c inv0Reg)) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ revScratch →
      ∀ j < K + 1, readEntry ctx (seriesInvFn dst src revScratch inv0Reg (c, rs)).2 j s =
        readEntry ctx rs j s) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 →
      getIReg (seriesInvFn dst src revScratch inv0Reg (c, rs)).1 k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 →
      getSReg (seriesInvFn dst src revScratch inv0Reg (c, rs)).1 sr = getSReg c sr) := by
  set fLift := ctxPoly ctx.1 ctx.2
  set fSer : TruncSeries (AdjoinRoot fLift) K := evalColSeries fLift ctx src K rs
  set inv0 : AdjoinRoot fLift := evalElem fLift (getSReg c inv0Reg)
  let init : Ctrl × List Row → Ctrl × List Row :=
    (runScanFn 9 revScratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
      (runScanFn 2 revScratch inv0Reg 0) ∘ (runScanFn 2 dst inv0Reg 0)
  let body : Ctrl × List Row → Ctrl × List Row :=
    (runScanFn 9 revScratch 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
      (runScanFn 11 revScratch 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
      (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
      (runScanFn 13 src revScratch 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))
  let step := fun s : Ctrl × List Row => let s' := body s; (incIRegFn 1 s'.1, s'.2)
  have hv_i1 := ValidPres.runScan 2 dst inv0Reg 0 ctx (K + 1) B c rs hv
  have hv_i2 := ValidPres.runScan 2 revScratch inv0Reg 0 ctx (K + 1) B _ _ hv_i1
  have hv_i3 := validPres_zeroSReg 1 ctx (K + 1) B _ _ hv_i2
  have hv_i4 := ValidPres.runScan 9 revScratch 1 0 ctx (K + 1) B _ _ hv_i3
  let initSt : Ctrl × List Row := (oneIRegFn 1 (init (c, rs)).1, (init (c, rs)).2)
  have hL4 : getIReg (init (c, rs)).1 4 = K + 1 := hv_i4.1.2.2.2.2.2.1
  have hinv : ∀ n ≤ K,
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 1 = n + 1 ∧
      (∀ s < numSlots, s ≠ dst → s ≠ revScratch → ∀ j < K + 1,
        readEntry ctx st.2 j s = readEntry ctx rs j s) ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 → getIReg st.1 k = getIReg c k) ∧
      (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg st.1 sr = getSReg c sr) ∧
      (∀ j ≤ n, evalElem fLift (readEntry ctx st.2 j dst) = seriesInvCoeff fSer inv0 j) ∧
      (∀ j < K + 1, evalElem fLift (readEntry ctx st.2 j revScratch) =
        if 1 ≤ j ∧ j ≤ n + 1 then seriesInvCoeff fSer inv0 (n + 1 - j) else 0) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      have hv0 : ValidState ctx (K + 1) B initSt.1 initSt.2 :=
        ⟨validCtrl_oneIRegFn hv_i4.1 (by decide), hv_i4.2⟩
      have h1len : 1 < (init (c, rs)).1.2.1.length := by
        dsimp only [init, Function.comp_apply]; rw [hv_i4.1.2.2.2.1]; unfold numIRegs; omega
      have hreg1 : getIReg initSt.1 1 = 1 := by
        dsimp only [initSt, oneIRegFn]
        rw [getIReg_setIReg_same h1len, hL4, if_pos (Nat.succ_pos K)]
      refine ⟨hv0, hreg1, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs hsd hsr' j hj
        dsimp only [initSt, init, Function.comp_apply]
        rw [runScanFn_readEntry_ne hv_i3 hj hs hsr' (by omega)]
        change readEntry ctx (runScanFn 2 revScratch inv0Reg 0 (runScanFn 2 dst inv0Reg 0 (c, rs))).2 j s = _
        rw [runScanFn_readEntry_ne hv_i1 hj hs hsr' (by omega),
          runScanFn_readEntry_ne hv hj hs hsd (by omega)]
      · intro k hk hk0 hk1 _
        have hklen : k < (init (c, rs)).1.2.1.length := by
          dsimp only [init, Function.comp_apply]; rw [hv_i4.1.2.2.2.1]; exact hk
        dsimp only [initSt, oneIRegFn]
        rw [getIReg_setIReg_ne hklen hk1]
        dsimp only [init, Function.comp_apply]
        rw [runScanFn_getIReg_ne 9 revScratch 1 0 hv_i3 hk hk0]
        change getIReg (runScanFn 2 revScratch inv0Reg 0 (runScanFn 2 dst inv0Reg 0 (c, rs))).1 k = _
        rw [runScanFn_getIReg_ne 2 revScratch inv0Reg 0 hv_i1 hk hk0,
          runScanFn_getIReg_ne 2 dst inv0Reg 0 hv hk hk0]
      · intro sr hsr_lt _ hsr1
        have hsrlen : sr < (runScanFn 2 revScratch inv0Reg 0 (runScanFn 2 dst inv0Reg 0 (c, rs))).1.2.2.length := by
          rw [hv_i2.1.2.2.2.2.2.2.1]; exact hsr_lt
        change getSReg (init (c, rs)).1 sr = getSReg c sr
        dsimp only [init, Function.comp_apply]
        rw [runScanFn_getSReg_ne hv_i3 hsr_lt ⟨fun _ => hsr1, fun h => by omega, fun h => by omega,
          fun h => by omega, fun h => by omega⟩]
        dsimp only
        rw [zeroSRegFn, getSReg_setSReg_ne hsrlen hsr1,
          runScanFn_getSReg_of_pure (by omega), runScanFn_getSReg_of_pure (by omega)]
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [initSt, init, Function.comp_apply]
        rw [runScanFn_readEntry_ne hv_i3 (Nat.zero_lt_succ K) hdst hdr (by omega)]
        change evalElem fLift (readEntry ctx (runScanFn 2 revScratch inv0Reg 0
          (runScanFn 2 dst inv0Reg 0 (c, rs))).2 0 dst) = _
        rw [runScanFn_readEntry_ne hv_i1 (Nat.zero_lt_succ K) hdst hdr (by omega),
          runScanFn_readEntry_constSReg hv (Nat.zero_lt_succ K) hdst, if_pos rfl]
        simp [seriesInvCoeff, inv0]
      · intro j hj
        dsimp only [initSt, init, Function.comp_apply]
        rw [runScanFn_shiftRight hv_i3 hrev (by unfold numSRegs; omega) j hj]
        have hs1len : 1 < (runScanFn 2 revScratch inv0Reg 0 (runScanFn 2 dst inv0Reg 0 (c, rs))).1.2.2.length := by
          rw [hv_i2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        cases j with
        | zero =>
          simp only [↓reduceIte, Nat.not_le.mpr Nat.one_pos, false_and]
          change evalElem fLift (getSReg (zeroSRegFn 1 _) 1) = 0
          rw [zeroSRegFn, getSReg_setSReg_same hs1len, hv_i2.1.1, evalElem_rZero]
        | succ j =>
          rw [if_neg (Nat.succ_ne_zero j)]
          change evalElem fLift (readEntry ctx (runScanFn 2 revScratch inv0Reg 0
            (runScanFn 2 dst inv0Reg 0 (c, rs))).2 j revScratch) = _
          rw [runScanFn_readEntry_constSReg hv_i1 (by omega) hrev,
            runScanFn_getSReg_of_pure (by omega)]
          cases j with
          | zero => simp [seriesInvCoeff, inv0]
          | succ j => simp [evalElem_rZero]
    | succ n ih =>
      obtain ⟨hvn, hregn, hfrn, hiregn, hsregn, hdstn, hrevn⟩ := ih (Nat.le_of_succ_le hn)
      set st := step^[n] initSt
      have hst_succ : step^[n + 1] initSt = step st := Function.iterate_succ_apply' step n initSt
      set s1 : Ctrl × List Row := (zeroSRegFn 0 st.1, st.2)
      set s2 := runScanFn 13 src revScratch 0 s1
      set s3 : Ctrl × List Row := (negMulSRegFn 1 inv0Reg 0 s2.1, s2.2)
      set s4 := runScanFn 11 dst 1 1 s3
      set s5 : Ctrl × List Row := (zeroIRegFn 8 s4.1, s4.2)
      set s6 := runScanFn 11 revScratch 8 1 s5
      set s7 : Ctrl × List Row := (zeroSRegFn 1 s6.1, s6.2)
      set s8 := runScanFn 9 revScratch 1 0 s7
      have hv1 : ValidState ctx (K + 1) B s1.1 s1.2 := validPres_zeroSReg 0 ctx (K + 1) B st.1 st.2 hvn
      have hv2 : ValidState ctx (K + 1) B s2.1 s2.2 := ValidPres.runScan 13 src revScratch 0 ctx (K + 1) B s1.1 s1.2 hv1
      have hv3 : ValidState ctx (K + 1) B s3.1 s3.2 := validPres_negMulSReg 1 inv0Reg 0 ctx (K + 1) B s2.1 s2.2 hv2
      have hv4 : ValidState ctx (K + 1) B s4.1 s4.2 := ValidPres.runScan 11 dst 1 1 ctx (K + 1) B s3.1 s3.2 hv3
      have hv5 : ValidState ctx (K + 1) B s5.1 s5.2 := ⟨validCtrl_zeroIRegFn hv4.1 (by decide), hv4.2⟩
      have hv6 : ValidState ctx (K + 1) B s6.1 s6.2 := ValidPres.runScan 11 revScratch 8 1 ctx (K + 1) B s5.1 s5.2 hv5
      have hv7 : ValidState ctx (K + 1) B s7.1 s7.2 := validPres_zeroSReg 1 ctx (K + 1) B s6.1 s6.2 hv6
      have hv8 : ValidState ctx (K + 1) B s8.1 s8.2 := ValidPres.runScan 9 revScratch 1 0 ctx (K + 1) B s7.1 s7.2 hv7
      have hvn' : ValidState ctx (K + 1) B (step st).1 (step st).2 :=
        ⟨validCtrl_incIRegFn hv8.1 (by decide), hv8.2⟩
      -- Track sreg 0 after dot product (op 13)
      have hs0len : 0 < st.1.2.2.length := by rw [hvn.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
      have hdot_eval : evalElem fLift (getSReg s2.1 0) =
          ∑ j ∈ Finset.range (n + 1), coeffOrZero fSer (j + 1) * seriesInvCoeff fSer inv0 (n - j) := by
        rw [runScanFn_dot_eval hv1 (by unfold numSRegs; omega)]
        have hz0 : evalElem fLift (getSReg s1.1 0) = 0 := by
          dsimp only [s1]; rw [zeroSRegFn, getSReg_setSReg_same hs0len, hvn.1.1, evalElem_rZero]
        rw [hz0, zero_add, Finset.sum_range_succ']
        have h0_rev : evalElem fLift (readEntry ctx st.2 0 revScratch) = 0 := by
          rw [hrevn 0 (Nat.zero_lt_succ K)]; simp
        rw [h0_rev, mul_zero, add_zero]
        have hsplit : Finset.range K =
            Finset.range (n + 1) ∪ (Finset.Ico (n + 1) K) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) K) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have htail0 : ∑ x ∈ Finset.Ico (n + 1) K,
            evalElem fLift (readEntry ctx st.2 (x + 1) src) *
            evalElem fLift (readEntry ctx st.2 (x + 1) revScratch) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_Ico] at hx
          rw [hrevn (x + 1) (by omega), if_neg (by omega), mul_zero]
        rw [htail0, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [hfrn src hsrc hds.symm hsr.symm (j + 1) (by omega),
          hrevn (j + 1) (by omega), if_pos (by omega), coeffOrZero_of_lt _ (by omega)]
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hsub]; rfl
      -- Track sreg 1 after negMulSRegFn 1 inv0Reg 0
      have hs1_inv_eq : getSReg s2.1 inv0Reg = getSReg c inv0Reg := by
        rw [runScanFn_getSReg_ne hv1 hinv_lt ⟨fun h => by omega, fun h => by omega,
          fun _ => hinv0, fun h => by omega, fun h => by omega⟩]
        dsimp only [s1]
        have hil : inv0Reg < st.1.2.2.length := by rw [hvn.1.2.2.2.2.2.2.1]; exact hinv_lt
        rw [zeroSRegFn, getSReg_setSReg_ne hil hinv0, hsregn inv0Reg hinv_lt hinv0 hinv1]
      have hnew_eval : evalElem fLift (getSReg s3.1 1) = seriesInvCoeff fSer inv0 (n + 1) := by
        have h1l : 1 < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        dsimp only [s3]; unfold negMulSRegFn
        rw [getSReg_setSReg_same h1l, hv2.1.1, modSafe_eq hv.1.2.1.1]
        have hneg_len : (rNeg ctx.1 (getSReg s2.1 0)).length = ctx.2.length :=
          (rNeg_valid hv.1.2.1.1 (getSReg_valid hv2.1 0).1).1
        rw [evalElem_rMulSafe hv.1.2.1.1 hneg_len, evalElem_rNeg hv.1.2.1.1, hs1_inv_eq, hdot_eval]
        rw [seriesInvCoeff, dif_pos hn]
      -- Track ireg 1 at writeAt (op 11)
      have hireg1_v3 : getIReg s3.1 1 = n + 1 := by
        change getIReg s2.1 1 = n + 1
        rw [runScanFn_getIReg_ne 13 src revScratch 0 hv1 (by unfold numIRegs; omega) (by decide)]
        exact hregn
      have hs2_rows : s2.2 = st.2 := runScanFn_rows_eq (Or.inr (Or.inl rfl)) _ _
      -- Track ireg 8 at op 11 on revScratch
      have h8len : 8 < s4.1.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
      have hireg8_v5 : getIReg s5.1 8 = 0 := getIReg_setIReg_same h8len
      -- Track sreg 1 at op 11 on revScratch
      have hs1_v5 : getSReg s5.1 1 = getSReg s3.1 1 := by
        change getSReg s4.1 1 = getSReg s3.1 1
        rw [runScanFn_getSReg_of_pure (by omega)]
      -- Track ireg k preservation across step
      have hk_step : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 → getIReg (step st).1 k = getIReg st.1 k := by
        intro k hk hk0 hk1 hk8
        have hkl8 : k < s8.1.2.1.length := by rw [hv8.1.2.2.2.1]; exact hk
        have hkl4 : k < s4.1.2.1.length := by rw [hv4.1.2.2.2.1]; exact hk
        change getIReg (incIRegFn 1 s8.1) k = getIReg st.1 k
        rw [incIRegFn, getIReg_setIReg_ne hkl8 hk1, runScanFn_getIReg_ne 9 revScratch 1 0 hv7 hk hk0]
        change getIReg s6.1 k = getIReg st.1 k
        rw [runScanFn_getIReg_ne 11 revScratch 8 1 hv5 hk hk0]
        dsimp only [s5]
        rw [zeroIRegFn, getIReg_setIReg_ne hkl4 hk8,
          runScanFn_getIReg_ne 11 dst 1 1 hv3 hk hk0]
        change getIReg s2.1 k = getIReg st.1 k
        rw [runScanFn_getIReg_ne 13 src revScratch 0 hv1 hk hk0]
        rfl
      have hreg_next : getIReg (step st).1 1 = n + 2 := by
        have h1l8 : 1 < s8.1.2.1.length := by rw [hv8.1.2.2.2.1]; unfold numIRegs; omega
        have h1l4 : 1 < s4.1.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
        have h4s8 : getIReg s8.1 4 = K + 1 := hv8.1.2.2.2.2.2.1
        change getIReg (incIRegFn 1 s8.1) 1 = n + 2
        unfold incIRegFn
        rw [getIReg_setIReg_same h1l8, h4s8,
          runScanFn_getIReg_ne 9 revScratch 1 0 hv7 (by unfold numIRegs; omega) (by decide)]
        change (if getIReg s6.1 1 < K + 1 then getIReg s6.1 1 + 1 else getIReg s6.1 1) = n + 2
        dsimp only [s6]
        rw [runScanFn_getIReg_ne 11 revScratch 8 1 hv5 (by unfold numIRegs; omega) (by decide),
          show getIReg s5.1 1 = getIReg s4.1 1 from getIReg_setIReg_ne h1l4 (by decide),
          runScanFn_getIReg_ne 11 dst 1 1 hv3 (by unfold numIRegs; omega) (by decide),
          hireg1_v3, if_pos (by omega)]
      rw [hst_succ]
      refine ⟨hvn', hreg_next, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs hsd hsr' j hj
        change readEntry ctx s8.2 j s = readEntry ctx rs j s
        rw [runScanFn_readEntry_ne hv7 hj hs hsr' (by omega)]
        change readEntry ctx s6.2 j s = _
        rw [runScanFn_readEntry_ne hv5 hj hs hsr' (by omega)]
        change readEntry ctx s4.2 j s = _
        rw [runScanFn_readEntry_ne hv3 hj hs hsd (by omega), hs2_rows, hfrn s hs hsd hsr' j hj]
      · intro k hk hk0 hk1 hk8
        rw [hk_step k hk hk0 hk1 hk8, hiregn k hk hk0 hk1 hk8]
      · intro sr hsr_lt hsr0 hsr1
        have hsrlen6 : sr < s6.1.2.2.length := by rw [hv6.1.2.2.2.2.2.2.1]; exact hsr_lt
        have hsrlen2 : sr < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; exact hsr_lt
        have hsrlen0 : sr < st.1.2.2.length := by rw [hvn.1.2.2.2.2.2.2.1]; exact hsr_lt
        change getSReg s8.1 sr = getSReg c sr
        rw [runScanFn_getSReg_ne hv7 hsr_lt ⟨fun _ => hsr1, fun h => by omega, fun h => by omega,
          fun h => by omega, fun h => by omega⟩]
        dsimp only [s7]
        rw [zeroSRegFn, getSReg_setSReg_ne hsrlen6 hsr1,
          runScanFn_getSReg_of_pure (by omega)]
        change getSReg s4.1 sr = getSReg c sr
        dsimp only [s4]
        rw [runScanFn_getSReg_of_pure (by omega),
          show getSReg s3.1 sr = getSReg s2.1 sr from getSReg_setSReg_ne hsrlen2 hsr1,
          runScanFn_getSReg_ne hv1 hsr_lt ⟨fun h => by omega, fun h => by omega, fun _ => hsr0,
            fun h => by omega, fun h => by omega⟩]
        dsimp only [s1]
        rw [zeroSRegFn, getSReg_setSReg_ne hsrlen0 hsr0, hsregn sr hsr_lt hsr0 hsr1]
      · intro j hj
        change evalElem fLift (readEntry ctx s8.2 j dst) = _
        rw [runScanFn_readEntry_ne hv7 (by omega) hdst hdr (by omega)]
        change evalElem fLift (readEntry ctx s6.2 j dst) = _
        rw [runScanFn_readEntry_ne hv5 (by omega) hdst hdr (by omega)]
        change evalElem fLift (readEntry ctx s4.2 j dst) = _
        rw [runScanFn_readEntry_writeAt hv3 (by omega) hdst (by unfold numIRegs; omega) (by decide),
          hireg1_v3, hs2_rows]
        split_ifs with heq
        · subst heq; exact hnew_eval
        · exact hdstn j (by omega)
      · intro j hj
        change evalElem fLift (readEntry ctx s8.2 j revScratch) = _
        rw [runScanFn_shiftRight hv7 hrev (by unfold numSRegs; omega) j hj]
        have hs1l6 : 1 < s6.1.2.2.length := by rw [hv6.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        cases j with
        | zero =>
          simp only [↓reduceIte, Nat.not_le.mpr Nat.one_pos, false_and]
          dsimp only [s7]
          rw [zeroSRegFn, getSReg_setSReg_same hs1l6, hv6.1.1, evalElem_rZero]
        | succ j =>
          rw [if_neg (Nat.succ_ne_zero j)]
          change evalElem fLift (readEntry ctx s6.2 j revScratch) = _
          rw [runScanFn_readEntry_writeAt hv5 (by omega) hrev (by unfold numIRegs; omega) (by decide),
            hireg8_v5, hs1_v5]
          cases j with
          | zero =>
            simp only [↓reduceIte, le_refl, true_and, Nat.add_sub_cancel]
            exact hnew_eval
          | succ j =>
            rw [if_neg (Nat.succ_ne_zero j)]
            change evalElem fLift (readEntry ctx s4.2 (j + 1) revScratch) = _
            rw [runScanFn_readEntry_ne hv3 (by omega) hrev hdr.symm (by omega), hs2_rows,
              hrevn (j + 1) (by omega)]
            by_cases hle : j + 1 ≤ n + 1
            · rw [if_pos ⟨Nat.succ_pos j, hle⟩, if_pos ⟨Nat.succ_pos _, by omega⟩]
              have hsub : n + 1 + 1 - (j + 1 + 1) = n + 1 - (j + 1) := by omega
              rw [hsub]
            · rw [if_neg (by omega), if_neg (by omega)]
  have hfin := hinv K le_rfl
  unfold seriesInvFn forReg1UpFn
  dsimp only [Function.comp_apply]
  change evalColSeries fLift ctx dst K (step^[getIReg (init (c, rs)).1 4 - 1] initSt).2 = _ ∧
    (∀ s < numSlots, s ≠ dst → s ≠ revScratch → ∀ j < K + 1,
      readEntry ctx (step^[getIReg (init (c, rs)).1 4 - 1] initSt).2 j s = readEntry ctx rs j s) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 →
      getIReg (step^[getIReg (init (c, rs)).1 4 - 1] initSt).1 k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 →
      getSReg (step^[getIReg (init (c, rs)).1 4 - 1] initSt).1 sr = getSReg c sr)
  rw [hL4, Nat.add_sub_cancel]
  refine ⟨?_, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1⟩
  funext ⟨j, hj⟩
  exact hfin.2.2.2.2.2.1 j (Nat.le_of_lt_succ hj)

/-! ### 4.5 `seriesCompVM`: `O((K + 1)^3 * poly(D_R + log B))` Horner Series Composition -/

/-- Pure AoS state transformer computing `slot[dst] := seriesComp slot[f] slot[g] mod X^L`
using scratch columns `tmp`, `mulScratch`, loop registers `ireg 2` (outer) and `ireg 1` (mul),
index register `ireg 8`, and scalar registers `sreg 0, 1`. -/
def seriesCompFn (dst f g tmp mulScratch : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let init :=
    (runScanFn 2 dst 0 0) ∘
    (runScanFn 10 f 8 0) ∘
    (fun st => (lastIRegFn 8 st.1, st.2))
  let body :=
    (runScanFn 19 dst 0 0) ∘
    (runScanFn 10 f 2 0) ∘
    (runScanFn 1 dst tmp 0) ∘
    (seriesMulFn tmp dst g mulScratch)
  (forRegDownFn 2 body) ∘ init

theorem validPres_seriesComp (dst f g tmp mulScratch : ℕ) :
    ValidPres (seriesCompFn dst f g tmp mulScratch) := by
  unfold seriesCompFn
  exact (ValidPres.forRegDown (by decide)
    ((ValidPres.runScan 19 dst 0 0).compR
      ((ValidPres.runScan 10 f 2 0).compR
        ((ValidPres.runScan 1 dst tmp 0).compR
          (validPres_seriesMul tmp dst g mulScratch))))).compR
    ((ValidPres.runScan 2 dst 0 0).compR
      ((ValidPres.runScan 10 f 8 0).compR
        (fun _ _ _ _ _ hv => ⟨validCtrl_lastIRegFn hv.1 (by decide), hv.2⟩)))

/-- `seriesCompVM` realizes `seriesCompFn` in `O((L + 1)^3 * poly(D_R + log B))` steps
and `O(L * D_R + max s.length u.length + poly(D_R + log B))` space! -/
theorem realizes_seriesComp (dst f g tmp mulScratch : ℕ) :
    Realizes (seriesCompFn dst f g tmp mulScratch) 3 := by
  unfold seriesCompFn
  have hlast : Realizes (fun st => (lastIRegFn 8 st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self 8 ((P_getIReg P_self 4).nsub (P.const _ 1)))
  have hlast_p : ValidPres (fun st => (lastIRegFn 8 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_lastIRegFn hv.1 (by decide), hv.2⟩
  have hinit : Realizes
      ((runScanFn 2 dst 0 0) ∘ (runScanFn 10 f 8 0) ∘ (fun st => (lastIRegFn 8 st.1, st.2))) 1 := by
    have h1 := hlast.seq hlast_p (Realizes.runScan 10 f 8 0)
    have h2 := h1.seq (ValidPres.comp hlast_p (ValidPres.runScan 10 f 8 0)) (Realizes.runScan 2 dst 0 0)
    simpa [Function.comp_assoc] using h2
  have hinit_p : ValidPres
      ((runScanFn 2 dst 0 0) ∘ (runScanFn 10 f 8 0) ∘ (fun st => (lastIRegFn 8 st.1, st.2))) :=
    (ValidPres.runScan 2 dst 0 0).compR ((ValidPres.runScan 10 f 8 0).compR hlast_p)
  have hbody : Realizes
      ((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘ (runScanFn 1 dst tmp 0) ∘
        (seriesMulFn tmp dst g mulScratch)) 2 := by
    have h1 := (realizes_seriesMul tmp dst g mulScratch).seq
      (validPres_seriesMul tmp dst g mulScratch) (Realizes.runScan 1 dst tmp 0)
    have hp1 := ValidPres.comp (validPres_seriesMul tmp dst g mulScratch) (ValidPres.runScan 1 dst tmp 0)
    have h2 := h1.seq hp1 (Realizes.runScan 10 f 2 0)
    have hp2 := ValidPres.comp hp1 (ValidPres.runScan 10 f 2 0)
    have h3 := h2.seq hp2 (Realizes.runScan 19 dst 0 0)
    simpa [Function.comp_assoc] using h3
  have hbody_p : ValidPres
      ((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘ (runScanFn 1 dst tmp 0) ∘
        (seriesMulFn tmp dst g mulScratch)) :=
    (ValidPres.runScan 19 dst 0 0).compR
      ((ValidPres.runScan 10 f 2 0).compR
        ((ValidPres.runScan 1 dst tmp 0).compR
          (validPres_seriesMul tmp dst g mulScratch)))
  have hloop := Realizes.forRegDown (r := 2) (by unfold numIRegs; omega) (by decide) hbody hbody_p
    (fun ctx L B c rs hv => by
      dsimp only [Function.comp_apply]
      have h1 := validPres_seriesMul tmp dst g mulScratch ctx L B c rs hv
      have h2 := ValidPres.runScan 1 dst tmp 0 ctx L B _ _ h1
      have h3 := ValidPres.runScan 10 f 2 0 ctx L B _ _ h2
      rw [runScanFn_getIReg_ne 19 dst 0 0 h3 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 10 f 2 0 h2 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 1 dst tmp 0 h1 (by unfold numIRegs; omega) (by decide),
        seriesMulFn_getIReg_ne hv (by unfold numIRegs; omega) (by decide) (by decide)])
  simpa [Function.comp_assoc] using hinit.seq hinit_p hloop

/-- **Exact agreement of `seriesCompFn` with `SeriesOps.seriesComp`** (and frame preservation
for all slots `s ∉ {dst, tmp, mulScratch}`, `ireg k` for `k ∉ {0, 1, 2, 8}`, `sreg sr` for `sr ∉ {0, 1}`)! -/
theorem seriesCompFn_agrees {dst f g tmp mulScratch K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (hf : f < numSlots) (hg : g < numSlots)
    (htmp : tmp < numSlots) (hmul : mulScratch < numSlots)
    (hdf : dst ≠ f) (hdg : dst ≠ g) (hdt : dst ≠ tmp) (hdm : dst ≠ mulScratch)
    (htf : tmp ≠ f) (htg : tmp ≠ g) (htm : tmp ≠ mulScratch)
    (hmf : mulScratch ≠ f) (hmg : mulScratch ≠ g) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K (seriesCompFn dst f g tmp mulScratch (c, rs)).2 =
      seriesComp (evalColSeries (ctxPoly ctx.1 ctx.2) ctx f K rs)
                 (evalColSeries (ctxPoly ctx.1 ctx.2) ctx g K rs) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ tmp → s ≠ mulScratch →
      ∀ j < K + 1, readEntry ctx (seriesCompFn dst f g tmp mulScratch (c, rs)).2 j s =
        readEntry ctx rs j s) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 8 →
      getIReg (seriesCompFn dst f g tmp mulScratch (c, rs)).1 k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 →
      getSReg (seriesCompFn dst f g tmp mulScratch (c, rs)).1 sr = getSReg c sr) := by
  set fLift := ctxPoly ctx.1 ctx.2
  set fSer : TruncSeries (AdjoinRoot fLift) K := evalColSeries fLift ctx f K rs
  set gSer : TruncSeries (AdjoinRoot fLift) K := evalColSeries fLift ctx g K rs
  let init : Ctrl × List Row → Ctrl × List Row :=
    (runScanFn 2 dst 0 0) ∘ (runScanFn 10 f 8 0) ∘ (fun st => (lastIRegFn 8 st.1, st.2))
  let body : Ctrl × List Row → Ctrl × List Row :=
    (runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘ (runScanFn 1 dst tmp 0) ∘
      (seriesMulFn tmp dst g mulScratch)
  let step := fun s : Ctrl × List Row => body (decIRegFn 2 s.1, s.2)
  have hv_i1 : ValidState ctx (K + 1) B (lastIRegFn 8 c) rs :=
    ⟨validCtrl_lastIRegFn hv.1 (by decide), hv.2⟩
  have hv_i2 := ValidPres.runScan 10 f 8 0 ctx (K + 1) B _ _ hv_i1
  have hv_i3 := ValidPres.runScan 2 dst 0 0 ctx (K + 1) B _ _ hv_i2
  let initSt : Ctrl × List Row := (lastIRegFn 2 (init (c, rs)).1, (init (c, rs)).2)
  have hL4 : getIReg (init (c, rs)).1 4 = K + 1 := hv_i3.1.2.2.2.2.2.1
  -- Pure Horner accumulator matching `seriesCompLoop` from top down
  let hornerAcc : ∀ n, n ≤ K → TruncSeries (AdjoinRoot fLift) K := fun n hn =>
    Nat.rec (seriesConst (fSer ⟨K, Nat.lt_succ_self K⟩))
      (fun m acc => seriesAddConst (seriesMul acc gSer) (fSer ⟨K - 1 - m, by omega⟩)) n
  -- Prove `seriesCompLoop fSer gSer (K - n) _ (hornerAcc n hn) = seriesComp fSer gSer`
  have hcomp_congr : ∀ a b (ha : a ≤ K) (hb : b ≤ K) (_ : a = b) acc,
      (seriesCompLoop fSer gSer a ha acc).val = (seriesCompLoop fSer gSer b hb acc).val := by
    rintro a _ ha hb rfl acc; rfl
  have hcomp_loop : ∀ (n : ℕ) (hn : n ≤ K),
      (seriesCompLoop fSer gSer (K - n) (Nat.sub_le K n) (hornerAcc n hn)).val =
        seriesComp fSer gSer := by
    intro n hn
    induction n with
    | zero =>
      simp [hornerAcc, seriesComp, seriesCompCosted]
    | succ n ih =>
      have hprev := ih (Nat.le_of_succ_le hn)
      rw [← hprev, hcomp_congr (K - n) ((K - (n + 1)) + 1) (Nat.sub_le K n) (by omega) (by omega)]
      simp only [seriesCompLoop, seriesMulCosted_val, seriesAddConstCosted, hornerAcc]
      congr 2
      have hidx : K - (n + 1) = K - 1 - n := by omega
      simp [hidx]
  have hinv : ∀ n (hn : n ≤ K),
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 2 = K - n ∧
      evalColSeries fLift ctx dst K st.2 = hornerAcc n hn ∧
      (∀ s < numSlots, s ≠ dst → s ≠ tmp → s ≠ mulScratch → ∀ j < K + 1,
        readEntry ctx st.2 j s = readEntry ctx rs j s) ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 8 → getIReg st.1 k = getIReg c k) ∧
      (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg st.1 sr = getSReg c sr) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      have hv0 : ValidState ctx (K + 1) B initSt.1 initSt.2 :=
        ⟨validCtrl_lastIRegFn hv_i3.1 (by decide), hv_i3.2⟩
      have h2len : 2 < (init (c, rs)).1.2.1.length := by
        dsimp only [init, Function.comp_apply]; rw [hv_i3.1.2.2.2.1]; unfold numIRegs; omega
      have h8len : 8 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
      have hireg8 : getIReg (lastIRegFn 8 c) 8 = K := by
        have h4c : getIReg c 4 = K + 1 := hv.1.2.2.2.2.2.1
        rw [lastIRegFn, getIReg_setIReg_same h8len, h4c]; omega
      have hs0_fK : getSReg (runScanFn 10 f 8 0 (lastIRegFn 8 c, rs)).1 0 = readEntry ctx rs K f := by
        have h := runScanFn_readAt (a := f) (b := 8) (c := 0) hv_i1 (by unfold numIRegs; omega)
          (by decide) (by unfold numSRegs; omega) (by omega)
        rwa [hireg8] at h
      have hi2_rows : (runScanFn 10 f 8 0 (lastIRegFn 8 c, rs)).2 = rs :=
        runScanFn_rows_eq (Or.inl rfl) _ _
      refine ⟨hv0, by dsimp only [initSt]; rw [lastIRegFn, getIReg_setIReg_same h2len, hL4]; omega,
        ?_, ?_, ?_, ?_⟩
      · funext ⟨j, hj⟩
        dsimp only [evalColSeries, hornerAcc, initSt, init, Function.comp_apply]
        rw [runScanFn_readEntry_constSReg hv_i2 hj hdst, hs0_fK]
        change evalElem fLift (if j = 0 then readEntry ctx rs K f else rZero ctx.2.length) =
          seriesConst (fSer ⟨K, Nat.lt_succ_self K⟩) ⟨j, hj⟩
        unfold seriesConst
        split_ifs with hj0
        · rfl
        · exact evalElem_rZero fLift ctx.2.length
      · intro s hs hsd _ _ j hj
        dsimp only [initSt, init, Function.comp_apply]
        rw [runScanFn_readEntry_ne hv_i2 hj hs hsd (by omega), hi2_rows]
      · intro k hk hk0 _ hk2 hk8
        have hkl3 : k < (init (c, rs)).1.2.1.length := by
          dsimp only [init, Function.comp_apply]; rw [hv_i3.1.2.2.2.1]; exact hk
        have hkl0 : k < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hk
        dsimp only [initSt, lastIRegFn]
        rw [getIReg_setIReg_ne hkl3 hk2]
        dsimp only [init, Function.comp_apply]
        rw [runScanFn_getIReg_ne 2 dst 0 0 hv_i2 hk hk0,
          runScanFn_getIReg_ne 10 f 8 0 hv_i1 hk hk0,
          lastIRegFn, getIReg_setIReg_ne hkl0 hk8]
      · intro sr hsr_lt hsr0 _
        change getSReg (init (c, rs)).1 sr = getSReg c sr
        dsimp only [init, Function.comp_apply]
        rw [runScanFn_getSReg_of_pure (by omega),
          runScanFn_getSReg_ne hv_i1 hsr_lt ⟨fun h => by omega, fun _ => hsr0, fun h => by omega,
            fun h => by omega, fun h => by omega⟩]
        rfl
    | succ n ih =>
      obtain ⟨hvn, hregn, hdstn, hfrn, hiregn, hsregn⟩ := ih (Nat.le_of_succ_le hn)
      set st := step^[n] initSt
      have hst_succ : step^[n + 1] initSt = step st := Function.iterate_succ_apply' step n initSt
      have h2l : 2 < st.1.2.1.length := by rw [hvn.1.2.2.2.1]; unfold numIRegs; omega
      have hvd : ValidState ctx (K + 1) B (decIRegFn 2 st.1) st.2 :=
        ⟨validCtrl_decIRegFn hvn.1 (by decide), hvn.2⟩
      have hreg2_dec : getIReg (decIRegFn 2 st.1) 2 = K - 1 - n := by
        rw [decIRegFn, getIReg_setIReg_same h2l, hregn]; omega
      set s1 := seriesMulFn tmp dst g mulScratch (decIRegFn 2 st.1, st.2)
      set s2 := runScanFn 1 dst tmp 0 s1
      set s3 := runScanFn 10 f 2 0 s2
      set s4 := runScanFn 19 dst 0 0 s3
      have hv1 : ValidState ctx (K + 1) B s1.1 s1.2 := validPres_seriesMul tmp dst g mulScratch ctx (K + 1) B _ _ hvd
      have hv2 : ValidState ctx (K + 1) B s2.1 s2.2 := ValidPres.runScan 1 dst tmp 0 ctx (K + 1) B s1.1 s1.2 hv1
      have hv3 : ValidState ctx (K + 1) B s3.1 s3.2 := ValidPres.runScan 10 f 2 0 ctx (K + 1) B s2.1 s2.2 hv2
      have hv4 : ValidState ctx (K + 1) B s4.1 s4.2 := ValidPres.runScan 19 dst 0 0 ctx (K + 1) B s3.1 s3.2 hv3
      have hmul_spec := seriesMulFn_agrees hvd htmp hdst hg hmul hdt.symm htg htm hdm.symm hmg
      have hreg2_v2 : getIReg s2.1 2 = K - 1 - n := by
        rw [runScanFn_getIReg_ne 1 dst tmp 0 hv1 (by unfold numIRegs; omega) (by decide),
          seriesMulFn_getIReg_ne hvd (by unfold numIRegs; omega) (by decide) (by decide),
          hreg2_dec]
      have hs0_f : getSReg s3.1 0 = readEntry ctx rs (K - 1 - n) f := by
        have h := runScanFn_readAt (a := f) (b := 2) (c := 0) hv2 (by unfold numIRegs; omega)
          (by decide) (by unfold numSRegs; omega) (by omega)
        rw [hreg2_v2] at h
        rw [h, runScanFn_readEntry_ne hv1 (by omega) hf hdf.symm (by omega),
          hmul_spec.2 f hf htf.symm hmf.symm (K - 1 - n) (by omega),
          hfrn f hf hdf.symm htf.symm hmf.symm (K - 1 - n) (by omega)]
      have hv3_rows : s3.2 = s2.2 := runScanFn_rows_eq (Or.inl rfl) _ _
      rw [hst_succ]
      refine ⟨hv4, ?_, ?_, ?_, ?_, ?_⟩
      · change getIReg s4.1 2 = K - (n + 1)
        rw [runScanFn_getIReg_ne 19 dst 0 0 hv3 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 10 f 2 0 hv2 (by unfold numIRegs; omega) (by decide),
          hreg2_v2]; omega
      · funext ⟨j, hj⟩
        simp only [evalColSeries, hornerAcc, seriesAddConst, step, body, Function.comp_apply]
        change evalElem fLift (readEntry ctx s4.2 j dst) = _
        rw [runScanFn_readEntry_addAt0 hv3 hj hdst, hv3_rows, hs0_f]
        have hg_eq : evalColSeries fLift ctx g K st.2 = gSer := by
          funext ⟨i, hi⟩
          simp only [evalColSeries, gSer]
          rw [hfrn g hg hdg.symm htg.symm hmg.symm i hi]
        have htmp_eq : evalColSeries fLift ctx tmp K s1.2 =
            seriesMul (hornerAcc n (Nat.le_of_succ_le hn)) gSer := by
          rw [hmul_spec.1, hdstn, hg_eq]
        split_ifs with hj0
        · subst hj0
          have hlen1 : (readEntry ctx s2.2 0 dst).length = ctx.2.length :=
            (readEntry_valid hv2 (Nat.zero_lt_succ K) dst).1
          have hlen2 : (readEntry ctx rs (K - 1 - n) f).length = ctx.2.length :=
            (readEntry_valid hv (by omega) f).1
          rw [evalElem_rAdd _ (by rw [hlen1, hlen2]),
            runScanFn_readEntry_copy hv1 (Nat.zero_lt_succ K) hdst]
          exact congrArg (· + fSer ⟨K - 1 - n, by omega⟩)
            (congrFun htmp_eq ⟨0, Nat.zero_lt_succ K⟩)
        · rw [runScanFn_readEntry_copy hv1 hj hdst]
          exact congrFun htmp_eq ⟨j, hj⟩
      · intro s hs hsd hst' hsm j hj
        change readEntry ctx s4.2 j s = readEntry ctx rs j s
        rw [runScanFn_readEntry_ne hv3 hj hs hsd (by omega), hv3_rows,
          runScanFn_readEntry_ne hv1 hj hs hsd (by omega),
          hmul_spec.2 s hs hst' hsm j hj, hfrn s hs hsd hst' hsm j hj]
      · intro k hk hk0 hk1 hk2 hk8
        have hkl : k < st.1.2.1.length := by rw [hvn.1.2.2.2.1]; exact hk
        change getIReg s4.1 k = getIReg c k
        rw [runScanFn_getIReg_ne 19 dst 0 0 hv3 hk hk0,
          runScanFn_getIReg_ne 10 f 2 0 hv2 hk hk0,
          runScanFn_getIReg_ne 1 dst tmp 0 hv1 hk hk0,
          seriesMulFn_getIReg_ne hvd hk hk0 hk1,
          decIRegFn, getIReg_setIReg_ne hkl hk2, hiregn k hk hk0 hk1 hk2 hk8]
      · intro sr hsr_lt hsr0 hsr1
        change getSReg s4.1 sr = getSReg c sr
        rw [runScanFn_getSReg_of_pure (by omega),
          runScanFn_getSReg_ne hv2 hsr_lt ⟨fun h => by omega, fun _ => hsr0, fun h => by omega,
            fun h => by omega, fun h => by omega⟩,
          runScanFn_getSReg_of_pure (by omega),
          seriesMulFn_getSReg_ne hvd hsr_lt hsr0 hsr1]
        exact hsregn sr hsr_lt hsr0 hsr1
  have hfin := hinv K le_rfl
  unfold seriesCompFn forRegDownFn
  dsimp only [Function.comp_apply]
  change evalColSeries fLift ctx dst K (step^[getIReg (init (c, rs)).1 4 - 1] initSt).2 = _ ∧
    (∀ s < numSlots, s ≠ dst → s ≠ tmp → s ≠ mulScratch → ∀ j < K + 1,
      readEntry ctx (step^[getIReg (init (c, rs)).1 4 - 1] initSt).2 j s = readEntry ctx rs j s) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 8 →
      getIReg (step^[getIReg (init (c, rs)).1 4 - 1] initSt).1 k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 →
      getSReg (step^[getIReg (init (c, rs)).1 4 - 1] initSt).1 sr = getSReg c sr)
  rw [hL4, Nat.add_sub_cancel]
  refine ⟨?_, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2⟩
  rw [hfin.2.2.1]
  have hcl := hcomp_loop K le_rfl
  simpa [seriesCompLoop] using hcl

/-! ### 4.6 `hornerEvalVM`: `O((K + 1) * poly(D_R + log B))` Polynomial Evaluation -/

/-- Pure AoS state transformer evaluating `slot[src]` at `sreg[lamReg]` via Horner's rule
into `sreg[outReg]`, leaving the array `rs` completely unchanged! -/
def hornerEvalFn (src lamReg outReg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (fun st => (st.1, st.2.reverse)) ∘
  (runScanFn 15 src lamReg outReg) ∘
  (fun st => (st.1, st.2.reverse)) ∘
  (fun st => (zeroSRegFn outReg st.1, st.2))

theorem validPres_hornerEval (src lamReg outReg : ℕ) :
    ValidPres (hornerEvalFn src lamReg outReg) := by
  unfold hornerEvalFn
  have hrev_p : ValidPres (fun st => (st.1, st.2.reverse)) :=
    fun _ _ _ _ _ hv => ⟨hv.1, by simp [hv.2.1], fun r hr => hv.2.2 r (List.mem_reverse.mp hr)⟩
  exact hrev_p.compR ((ValidPres.runScan 15 src lamReg outReg).compR
    (hrev_p.compR (validPres_zeroSReg outReg)))

/-- `hornerEvalVM` realizes `hornerEvalFn` in `O((L + 1) * poly(D_R + log B))` steps
and `O(L * D_R + max s.length u.length + poly(D_R + log B))` space! -/
theorem realizes_hornerEval (src lamReg outReg : ℕ) :
    Realizes (hornerEvalFn src lamReg outReg) 1 := by
  unfold hornerEvalFn
  have hrev_p : ValidPres (fun st => (st.1, st.2.reverse)) :=
    fun _ _ _ _ _ hv => ⟨hv.1, by simp [hv.2.1], fun r hr => hv.2.2 r (List.mem_reverse.mp hr)⟩
  have h1 := (realizes_zeroSReg outReg).seq (validPres_zeroSReg outReg) Realizes.rev
  have hp1 := ValidPres.comp (validPres_zeroSReg outReg) hrev_p
  have h2 := h1.seq hp1 (Realizes.runScan 15 src lamReg outReg)
  have hp2 := ValidPres.comp hp1 (ValidPres.runScan 15 src lamReg outReg)
  have h3 := h2.seq hp2 Realizes.rev
  simpa [Function.comp_assoc] using h3

/-- **Exact agreement of `hornerEvalFn` with `SeriesOps.hornerEval`** (and `(toPoly p).eval lam`),
leaving the AoS array completely unchanged! -/
theorem hornerEvalFn_agrees {src lamReg outReg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hlam : lamReg < numSRegs) (hout : outReg < numSRegs) (hne : lamReg ≠ outReg) :
    evalElem (ctxPoly ctx.1 ctx.2) (getSReg (hornerEvalFn src lamReg outReg (c, rs)).1 outReg) =
      hornerEval (evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs)
                 (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c lamReg)) ∧
    (hornerEvalFn src lamReg outReg (c, rs)).2 = rs := by
  set fLift := ctxPoly ctx.1 ctx.2
  set pSer : TruncSeries (AdjoinRoot fLift) K := evalColSeries fLift ctx src K rs
  set lam : AdjoinRoot fLift := evalElem fLift (getSReg c lamReg)
  have hv0 := validPres_zeroSReg outReg ctx (K + 1) B c rs hv
  have hv_rev : ValidState ctx (K + 1) B (zeroSRegFn outReg c) rs.reverse :=
    ⟨hv0.1, by simp [hv.2.1], fun r hr => hv.2.2 r (List.mem_reverse.mp hr)⟩
  have hro : (runScanFn 15 src lamReg outReg (zeroSRegFn outReg c, rs.reverse)).2 = rs.reverse :=
    runScanFn_rows_eq (Or.inr (Or.inr rfl)) _ _
  have hlam_init : getSReg (zeroSRegFn outReg c) lamReg = getSReg c lamReg := by
    have hll : lamReg < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; exact hlam
    exact getSReg_setSReg_ne hll hne
  have hinv : ∀ n ≤ K + 1,
      let st := scanList (scanStepFn 15 src lamReg outReg)
        (zeroIRegFn 0 (zeroSRegFn outReg c)) (rs.reverse.take n)
      getSReg st.1 lamReg = getSReg c lamReg ∧
      evalElem fLift (getSReg st.1 outReg) =
        ∑ j ∈ Finset.range n,
          evalElem fLift (readEntry ctx rs (K - j) src) * lam ^ (n - 1 - j) := by
    intro n hn
    induction n with
    | zero =>
      have hol : outReg < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; exact hout
      refine ⟨hlam_init, ?_⟩
      simp only [List.take_zero, scanList_nil, Finset.range_zero, Finset.sum_empty]
      change evalElem fLift (getSReg (zeroSRegFn outReg c) outReg) = 0
      rw [zeroSRegFn, getSReg_setSReg_same hol, hv.1.1, evalElem_rZero]
    | succ n ih =>
      obtain ⟨hlam_n, hout_n⟩ := ih (Nat.le_of_succ_le hn)
      have hnr : n < rs.reverse.length := by simp [hv.2.1]; omega
      rw [scanList_take_succ _ _ rs.reverse hnr]
      have hpre := scanList_runScan_prefix (op := 15) (a := src) (b := lamReg) (c := outReg)
        hv_rev n (by omega)
      have hll : lamReg < (bumpCur (scanList (scanStepFn 15 src lamReg outReg)
          (zeroIRegFn 0 (zeroSRegFn outReg c)) (rs.reverse.take n)).1).2.2.length := by
        change lamReg < (scanList (scanStepFn 15 src lamReg outReg)
          (zeroIRegFn 0 (zeroSRegFn outReg c)) (rs.reverse.take n)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hlam
      have hol : outReg < (bumpCur (scanList (scanStepFn 15 src lamReg outReg)
          (zeroIRegFn 0 (zeroSRegFn outReg c)) (rs.reverse.take n)).1).2.2.length := by
        change outReg < (scanList (scanStepFn 15 src lamReg outReg)
          (zeroIRegFn 0 (zeroSRegFn outReg c)) (rs.reverse.take n)).1.2.2.length
        rw [hpre.1.2.2.2.2.2.2.1]; exact hout
      simp only [scanStepFn]
      refine ⟨by rw [getSReg_setSReg_ne hll hne]; exact hlam_n, ?_⟩
      rw [getSReg_setSReg_same hol, hpre.1.1, modSafe_eq hv.1.2.1.1, hlam_n]
      have hlen_mul : (rMulSafe ctx.1 ctx.2
          (getSReg (scanList (scanStepFn 15 src lamReg outReg)
            (zeroIRegFn 0 (zeroSRegFn outReg c)) (rs.reverse.take n)).1 outReg)
          (getSReg c lamReg)).length = ctx.2.length :=
        (rMulSafe_valid hv.1.2.1.1 _ _).1
      have hlen_lam : (getSReg c lamReg).length = ctx.2.length := (getSReg_valid hv.1 lamReg).1
      have hlen_row : (getSlot ctx (rs.reverse[n]'hnr) src).length = ctx.2.length :=
        (getSlot_valid hv.1.2.1.1 (hv_rev.2.2 _ (List.getElem_mem hnr)) src).1
      rw [evalElem_rAdd _ (by rw [hlen_mul, hlen_row]), evalElem_rMulSafe hv.1.2.1.1 hlen_lam, hout_n]
      have hrev_elem : rs.reverse[n]'hnr = rs[K - n]'(by rw [hv.2.1]; omega) := by
        rw [List.getElem_reverse]
        congr 1; rw [hv.2.1]; omega
      rw [hrev_elem]
      have hentry : getSlot ctx (rs[K - n]'(by rw [hv.2.1]; omega)) src = readEntry ctx rs (K - n) src := by
        unfold readEntry
        rw [List.getD_eq_getElem _ _ (by rw [hv.2.1]; omega)]
      rw [hentry, Finset.sum_mul, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : n - 1 - j + 1 = n - j := by omega
      rw [mul_assoc, ← pow_succ, hexp]
  have hfin := hinv (K + 1) le_rfl
  have htake_full : rs.reverse.take (K + 1) = rs.reverse := by
    rw [show K + 1 = rs.reverse.length by simp [hv.2.1], List.take_length]
  rw [htake_full] at hfin
  refine ⟨?_, by simp [hornerEvalFn, hro]⟩
  dsimp only [hornerEvalFn, runScanFn, Function.comp_apply]
  rw [hfin.2, hornerEval_eq_poly_eval]
  unfold toPoly toPolyN
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]
  have hsum_eq : (∑ x : Fin (K + 1), pSer x * lam ^ x.val) =
      ∑ x : Fin (K + 1), (if h : x.val < K + 1 then pSer ⟨x.val, h⟩ * lam ^ x.val else 0) :=
    Finset.sum_congr rfl fun x _ => by rw [dif_pos x.isLt]
  rw [hsum_eq, Fin.sum_univ_eq_sum_range
    (fun j => if h : j < K + 1 then pSer ⟨j, h⟩ * lam ^ j else 0) (K + 1)]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : K - (K + 1 - 1 - j) = j := by omega
  have h2 : K + 1 - 1 - (K + 1 - 1 - j) = j := by omega
  simp only [h1, h2, dif_pos hj, pSer, evalColSeries]

/-! ### 4.7 `lateDivVM`: `O((K + 1) * poly(D_R + log B))` Late Exact Division by `p^e` -/

/-- Pure AoS state transformer applying exact coordinatewise division by `p^e = ireg 6`,
reduction mod `p = ireg 5`, and scaling by `dInv = ireg 7` to `slot[src]`. -/
def lateDivFn (src : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  runScanFn 16 src 0 0

theorem validPres_lateDiv (src : ℕ) : ValidPres (lateDivFn src) :=
  ValidPres.runScan 16 src 0 0

/-- `lateDivVM` realizes `lateDivFn` in `O((L + 1) * poly(D_R + log B))` steps
and `O(L * D_R + max s.length u.length + poly(D_R + log B))` space! -/
theorem realizes_lateDiv (src : ℕ) : Realizes (lateDivFn src) 1 :=
  Realizes.runScan 16 src 0 0

/-- **Exact agreement of `lateDivFn` with `PadicLift.lateDivElem` and
`PadicLift.late_exact_division_poly`**! -/
theorem lateDivFn_agrees {p e D' dInv src K B : ℕ} [Fact p.Prime]
    {rem : RingElem} {c : Ctrl} {rs : List Row}
    (hv : ValidState (p ^ (e + 1), rem) (K + 1) B c rs)
    (hsrc : src < numSlots)
    (hp_reg : getIReg c 5 = p) (hpe_reg : getIReg c 6 = p ^ e) (hd_reg : getIReg c 7 = dInv)
    (hdInv : (D' : ZMod p) * (dInv : ZMod p) = 1) :
    ∀ j < K + 1,
      evalElem (ctxPoly p (rModP p rem)) (readEntry (p ^ (e + 1), rem) (lateDivFn src (c, rs)).2 j src) =
        lateDivElem (ctxPoly_monic (p ^ (e + 1)) rem) (ctxPoly_map_redCoeff p e rem)
          (by
            haveI : Nontrivial (ZMod p) := inferInstance
            simpa [rModP] using ctxPoly_natDegree (M₀ := p) (rModP p rem))
          D' (evalElem (ctxPoly (p ^ (e + 1)) rem) (readEntry (p ^ (e + 1), rem) rs j src)) := by
  intro j hj
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_le : p ≤ p ^ (e + 1) := le_self_pow₀ hp_pos (Nat.succ_ne_zero e)
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (lateDivFn src (c, rs)).2.length := by
    rw [lateDivFn, runScanFn, scanList_length]; exact hjr
  have hpre := scanList_runScan_prefix (op := 16) (a := src) (b := 0) (c := 0) hv j (Nat.le_of_lt hj)
  have halen : src < (rs[j]'hjr).length := by rw [(hv.2.2 _ (List.getElem_mem hjr)).1]; exact hsrc
  have hrow_eq : readEntry (p ^ (e + 1), rem) (lateDivFn src (c, rs)).2 j src =
      rLateDiv p (p ^ e) dInv (readEntry (p ^ (e + 1), rem) rs j src) := by
    unfold readEntry
    rw [List.getD_eq_getElem _ _ hjout, List.getD_eq_getElem _ _ hjr]
    unfold lateDivFn runScanFn at hjout ⊢; dsimp only
    rw [scanList_getElem _ _ rs hjr]
    simp only [scanStepFn, getSlot_setSlot_same halen, hpre.1.1,
      hpre.2.2 5 (by unfold numIRegs; omega) (by decide),
      hpre.2.2 6 (by unfold numIRegs; omega) (by decide),
      hpre.2.2 7 (by unfold numIRegs; omega) (by decide),
      hp_reg, hpe_reg, hd_reg, modSafe_eq hp_pos, modSafe_eq hv.1.2.1.1]
    have hval := rLateDiv_valid (ctx := (p ^ (e + 1), rem)) hp_pos hp_le (p ^ e) dInv
      (getSlot_valid hv.1.2.1.1 (hv.2.2 _ (List.getElem_mem hjr)) src).1
    refine List.ext_getElem (by simp [rModP]) fun k hk _ => ?_
    simp only [rModP, List.getElem_map]
    exact Nat.mod_eq_of_lt (hval.2 _ (List.getElem_mem (by simpa [rModP] using hk)))
  rw [hrow_eq]
  exact evalElem_rLateDiv (readEntry_valid hv hj src) hdInv

/-! ### 4.8 `lagrangePolyVM`: `O((N + 1)^3 * poly(D_R + log B))` Explicit Lagrange Interpolation -/

/-- Pure AoS state transformer computing explicit Lagrange interpolation from columns
`lamSlot` (`λ_0, ..., λ_{N-1}`) and `valSlot` (`v_0, ..., v_{N-1}`) into `dstSlot`
using scratch column `basisSlot`, loop registers `ireg 2` (outer `i`), `ireg 1` (inner `j`),
and scalar registers `sreg 0..5`. -/
def lagrangePolyFn (lamSlot valSlot dstSlot basisSlot : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let innerBody :=
    fun st : Ctrl × List Row =>
      if decide (getIReg st.1 1 ≠ getIReg st.1 2) then
        ((runScanFn 14 basisSlot 0 1) ∘
         (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
         (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘
         (runScanFn 10 lamSlot 1 0)) st
      else st
  let outerBody :=
    (runScanFn 6 dstSlot 5 basisSlot) ∘
    (fun st => (mulSRegFn 5 3 4 st.1, st.2)) ∘
    (forReg0UpFn 1 innerBody) ∘
    (fun st => (oneSRegFn 4 st.1, st.2)) ∘
    (runScanFn 18 basisSlot 1 0) ∘
    (runScanFn 10 valSlot 2 3) ∘
    (runScanFn 10 lamSlot 2 2)
  (forReg0UpFn 2 outerBody) ∘ (runScanFn 0 dstSlot 0 0)

theorem validPres_lagrangePoly (lamSlot valSlot dstSlot basisSlot : ℕ) :
    ValidPres (lagrangePolyFn lamSlot valSlot dstSlot basisSlot) := by
  unfold lagrangePolyFn
  have hinner_t : ValidPres
      ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
        (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) :=
    (ValidPres.runScan 14 basisSlot 0 1).compR
      ((validPres_zeroSReg 1).compR
        ((validPres_mulHenselInvDiff 4 2 0).compR (ValidPres.runScan 10 lamSlot 1 0)))
  have hinner : ValidPres (fun st : Ctrl × List Row =>
      if decide (getIReg st.1 1 ≠ getIReg st.1 2) then
        ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
          (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) st
      else st) := by
    intro ctx L B c rs hv
    dsimp only
    split_ifs
    · exact hinner_t ctx L B c rs hv
    · exact hv
  exact (ValidPres.forReg0Up (by decide)
    ((ValidPres.runScan 6 dstSlot 5 basisSlot).compR
      ((validPres_mulSReg 5 3 4).compR
        ((ValidPres.forReg0Up (by decide) hinner).compR
          ((validPres_oneSReg 4).compR
            ((ValidPres.runScan 18 basisSlot 1 0).compR
              ((ValidPres.runScan 10 valSlot 2 3).compR
                (ValidPres.runScan 10 lamSlot 2 2)))))))).compR
    (ValidPres.runScan 0 dstSlot 0 0)

/-- `lagrangePolyVM` realizes `lagrangePolyFn` in `O((N + 1)^3 * poly(D_R + log B))` steps
and `O(N * D_R + max s.length u.length + poly(D_R + log B))` space! -/
theorem realizes_lagrangePoly (lamSlot valSlot dstSlot basisSlot : ℕ) :
    Realizes (lagrangePolyFn lamSlot valSlot dstSlot basisSlot) 3 := by
  unfold lagrangePolyFn
  let innerBody : Ctrl × List Row → Ctrl × List Row := fun st =>
    if decide (getIReg st.1 1 ≠ getIReg st.1 2) then
      ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
        (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) st
    else st
  have hinner_t : Realizes
      ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
        (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) 1 := by
    have h1 := (Realizes.runScan 10 lamSlot 1 0).seq (ValidPres.runScan 10 lamSlot 1 0)
      (realizes_mulHenselInvDiff 4 2 0)
    have hp1 := ValidPres.comp (ValidPres.runScan 10 lamSlot 1 0) (validPres_mulHenselInvDiff 4 2 0)
    have h2 := h1.seq hp1 (realizes_zeroSReg 1)
    have hp2 := ValidPres.comp hp1 (validPres_zeroSReg 1)
    have h3 := h2.seq hp2 (Realizes.runScan 14 basisSlot 0 1)
    simpa [Function.comp_assoc] using h3
  have hcond_ne : P (fun c : Ctrl => encode c) (fun c => decide (getIReg c 1 ≠ getIReg c 2)) :=
    ((P_getIReg P_self 1).eq (P_getIReg P_self 2)).bnot.congr fun c => by
      by_cases h : getIReg c 1 = getIReg c 2 <;> simp [h]
  have hinner : Realizes innerBody 1 :=
    Realizes.ctrlIf hcond_ne hinner_t (Realizes.id.mono_deg (Nat.zero_le 1))
  have hinner_p : ValidPres innerBody := by
    intro ctx L B c rs hv
    dsimp only [innerBody]
    split_ifs
    · have h1 := ValidPres.runScan 10 lamSlot 1 0 ctx L B c rs hv
      have h2 := validPres_mulHenselInvDiff 4 2 0 ctx L B _ _ h1
      have h3 := validPres_zeroSReg 1 ctx L B _ _ h2
      exact ValidPres.runScan 14 basisSlot 0 1 ctx L B _ _ h3
    · exact hv
  have hinner_keep : ∀ k < numIRegs, k ≠ 0 →
      ∀ ctx L B c rs, ValidState ctx L B c rs →
        getIReg (innerBody (c, rs)).1 k = getIReg c k := by
    intro k hk hk0 ctx L B c rs hv
    dsimp only [innerBody]
    split_ifs
    · dsimp only [Function.comp_apply]
      have h1 := ValidPres.runScan 10 lamSlot 1 0 ctx L B c rs hv
      have h2 := validPres_mulHenselInvDiff 4 2 0 ctx L B _ _ h1
      have h3 := validPres_zeroSReg 1 ctx L B _ _ h2
      rw [runScanFn_getIReg_ne 14 basisSlot 0 1 h3 hk hk0]
      change getIReg (runScanFn 10 lamSlot 1 0 (c, rs)).1 k = getIReg c k
      rw [runScanFn_getIReg_ne 10 lamSlot 1 0 hv hk hk0]
    · rfl
  have hinner_loop := Realizes.forReg0Up (r := 1) (by unfold numIRegs; omega) (by decide)
    hinner hinner_p (hinner_keep 1 (by unfold numIRegs; omega) (by decide))
  have hinner_loop_p := ValidPres.forReg0Up (r := 1) (by decide) hinner_p
  have houter : Realizes
      ((runScanFn 6 dstSlot 5 basisSlot) ∘ (fun st => (mulSRegFn 5 3 4 st.1, st.2)) ∘
        (forReg0UpFn 1 innerBody) ∘ (fun st => (oneSRegFn 4 st.1, st.2)) ∘
        (runScanFn 18 basisSlot 1 0) ∘ (runScanFn 10 valSlot 2 3) ∘ (runScanFn 10 lamSlot 2 2)) 2 := by
    have h1 := (Realizes.runScan 10 lamSlot 2 2).seq (ValidPres.runScan 10 lamSlot 2 2)
      (Realizes.runScan 10 valSlot 2 3)
    have hp1 := ValidPres.comp (ValidPres.runScan 10 lamSlot 2 2) (ValidPres.runScan 10 valSlot 2 3)
    have h2 := h1.seq hp1 (Realizes.runScan 18 basisSlot 1 0)
    have hp2 := ValidPres.comp hp1 (ValidPres.runScan 18 basisSlot 1 0)
    have h3 := h2.seq hp2 (realizes_oneSReg 4)
    have hp3 := ValidPres.comp hp2 (validPres_oneSReg 4)
    have h4 := h3.seq hp3 hinner_loop
    have hp4 := ValidPres.comp hp3 hinner_loop_p
    have h5 := h4.seq hp4 (realizes_mulSReg 5 3 4)
    have hp5 := ValidPres.comp hp4 (validPres_mulSReg 5 3 4)
    have h6 := h5.seq hp5 (Realizes.runScan 6 dstSlot 5 basisSlot)
    simpa [Function.comp_assoc] using h6
  have houter_p : ValidPres
      ((runScanFn 6 dstSlot 5 basisSlot) ∘ (fun st => (mulSRegFn 5 3 4 st.1, st.2)) ∘
        (forReg0UpFn 1 innerBody) ∘ (fun st => (oneSRegFn 4 st.1, st.2)) ∘
        (runScanFn 18 basisSlot 1 0) ∘ (runScanFn 10 valSlot 2 3) ∘ (runScanFn 10 lamSlot 2 2)) :=
    (ValidPres.runScan 6 dstSlot 5 basisSlot).compR
      ((validPres_mulSReg 5 3 4).compR
        (hinner_loop_p.compR
          ((validPres_oneSReg 4).compR
            ((ValidPres.runScan 18 basisSlot 1 0).compR
              ((ValidPres.runScan 10 valSlot 2 3).compR
                (ValidPres.runScan 10 lamSlot 2 2))))))
  have houter_keep : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (((runScanFn 6 dstSlot 5 basisSlot) ∘ (fun st => (mulSRegFn 5 3 4 st.1, st.2)) ∘
        (forReg0UpFn 1 innerBody) ∘ (fun st => (oneSRegFn 4 st.1, st.2)) ∘
        (runScanFn 18 basisSlot 1 0) ∘ (runScanFn 10 valSlot 2 3) ∘ (runScanFn 10 lamSlot 2 2))
        (c, rs)).1 2 = getIReg c 2 := by
    intro ctx L B c rs hv
    dsimp only [Function.comp_apply]
    have h1 := ValidPres.runScan 10 lamSlot 2 2 ctx L B c rs hv
    have h2 := ValidPres.runScan 10 valSlot 2 3 ctx L B _ _ h1
    have h3 := ValidPres.runScan 18 basisSlot 1 0 ctx L B _ _ h2
    have h4 := validPres_oneSReg 4 ctx L B _ _ h3
    have h5 := hinner_loop_p ctx L B _ _ h4
    have h6 := validPres_mulSReg 5 3 4 ctx L B _ _ h5
    rw [runScanFn_getIReg_ne 6 dstSlot 5 basisSlot h6 (by unfold numIRegs; omega) (by decide)]
    change getIReg (forReg0UpFn 1 innerBody _).1 2 = getIReg c 2
    -- forReg0UpFn 1 preserves ireg 2
    have hfor_keep : ∀ st0, ValidState ctx L B st0.1 st0.2 →
        getIReg (forReg0UpFn 1 innerBody st0).1 2 = getIReg st0.1 2 := by
      intro st0 hv0
      unfold forReg0UpFn
      have h2l0 : 2 < st0.1.2.1.length := by rw [hv0.1.2.2.2.1]; unfold numIRegs; omega
      have hinit2 : getIReg (zeroIRegFn 1 st0.1) 2 = getIReg st0.1 2 :=
        getIReg_setIReg_ne h2l0 (by decide)
      have haux : ∀ n,
          let sn := (fun s : Ctrl × List Row =>
            let s' := innerBody s
            (incIRegFn 1 s'.1, s'.2))^[n] (zeroIRegFn 1 st0.1, st0.2)
          ValidState ctx L B sn.1 sn.2 ∧ getIReg sn.1 2 = getIReg st0.1 2 := by
        intro n
        induction n with
        | zero => exact ⟨⟨validCtrl_zeroIRegFn hv0.1 (by decide), hv0.2⟩, hinit2⟩
        | succ n ih =>
          obtain ⟨hvn, h2n⟩ := ih
          set sn := (fun s : Ctrl × List Row =>
            let s' := innerBody s
            (incIRegFn 1 s'.1, s'.2))^[n] (zeroIRegFn 1 st0.1, st0.2)
          rw [Function.iterate_succ_apply']
          have h1' := hinner_p ctx L B sn.1 sn.2 hvn
          have h2l' : 2 < (innerBody sn).1.2.1.length := by rw [h1'.1.2.2.2.1]; unfold numIRegs; omega
          refine ⟨⟨validCtrl_incIRegFn h1'.1 (by decide), h1'.2⟩, ?_⟩
          dsimp only
          rw [incIRegFn, getIReg_setIReg_ne h2l' (by decide),
            hinner_keep 2 (by unfold numIRegs; omega) (by decide) ctx L B sn.1 sn.2 hvn, h2n]
      exact (haux _).2
    rw [hfor_keep _ h4]
    change getIReg (runScanFn 18 basisSlot 1 0 _).1 2 = getIReg c 2
    rw [runScanFn_getIReg_ne 18 basisSlot 1 0 h2 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 10 valSlot 2 3 h1 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 10 lamSlot 2 2 hv (by unfold numIRegs; omega) (by decide)]
  have hloop := Realizes.forReg0Up (r := 2) (by unfold numIRegs; omega) (by decide)
    houter houter_p houter_keep
  simpa only [Function.comp_def, innerBody, show max 1 (2+1) = 3 from by norm_num] using (Realizes.runScan 0 dstSlot 0 0).seq
    (ValidPres.runScan 0 dstSlot 0 0) hloop

private lemma lagrangeInner_spec {p e N B lamSlot valSlot basisSlot : ℕ}
    [Fact p.Prime] {rem : RingElem} (hm : 0 < rem.length)
    [Fact (Irreducible (ctxPoly p (rModP p rem)))]
    {rs : List Row} (hlam_s : lamSlot < numSlots) (hbas_s : basisSlot < numSlots)
    (hbl : basisSlot ≠ lamSlot)
    (hrs_len : rs.length = N) (hrs_val : ∀ r ∈ rs, ValidRow (p ^ (e + 1), rem) r)
    (hinj : Function.Injective (fun i : Fin N =>
      reduce (ctxPoly_map_redCoeff p e rem)
        (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs i)))
    (i : Fin N) (st0 : Ctrl × List Row)
    (hv_st0 : ValidState (p ^ (e + 1), rem) N B st0.1 st0.2)
    (hi2 : getIReg st0.1 2 = i.val) (hp_st0 : getIReg st0.1 5 = p)
    (hlam_eq : ∀ j < N, readEntry (p ^ (e + 1), rem) st0.2 j lamSlot = readEntry (p ^ (e + 1), rem) rs j lamSlot)
    (hs2_eq : getSReg st0.1 2 = readEntry (p ^ (e + 1), rem) rs i.val lamSlot)
    (hs3_eq : getSReg st0.1 3 = readEntry (p ^ (e + 1), rem) rs i.val valSlot)
    (hs4_eq : evalElem (ctxPoly (p ^ (e + 1)) rem) (getSReg st0.1 4) = 1)
    (hbas_eq : ∀ k : Fin N, evalElem (ctxPoly (p ^ (e + 1)) rem)
      (readEntry (p ^ (e + 1), rem) st0.2 k.val basisSlot) = if k.val = 0 then 1 else 0) :
    let ctx : RingCtx := (p ^ (e + 1), rem)
    let fLift := ctxPoly (p ^ (e + 1)) rem
    let lamV : Fin N → AdjoinRoot fLift := evalColVec fLift ctx lamSlot N rs
    let invDiff : Fin N → Fin N → AdjoinRoot fLift := fun a b => Ring.inverse (lamV a - lamV b)
    let innerBody : Ctrl × List Row → Ctrl × List Row := fun st =>
      if decide (getIReg st.1 1 ≠ getIReg st.1 2) then
        ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
          (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) st
      else st
    let st1 := forReg0UpFn 1 innerBody st0
    ValidState ctx N B st1.1 st1.2 ∧
    getIReg st1.1 2 = i.val ∧ getIReg st1.1 5 = p ∧
    getSReg st1.1 3 = readEntry ctx rs i.val valSlot ∧
    (∀ s < numSlots, s ≠ basisSlot → ∀ j < N, readEntry ctx st1.2 j s = readEntry ctx st0.2 j s) ∧
    evalColVec fLift ctx basisSlot N st1.2 =
      (lagrangeBasisLoop lamV invDiff i N le_rfl (fun k => if k.val = 0 then 1 else 0) 1).val.1 ∧
    evalElem fLift (getSReg st1.1 4) =
      (lagrangeBasisLoop lamV invDiff i N le_rfl (fun k => if k.val = 0 then 1 else 0) 1).val.2 := by
  set ctx : RingCtx := (p ^ (e + 1), rem)
  set fLift := ctxPoly (p ^ (e + 1)) rem
  set lamV : Fin N → AdjoinRoot fLift := evalColVec fLift ctx lamSlot N rs
  set invDiff : Fin N → Fin N → AdjoinRoot fLift := fun a b => Ring.inverse (lamV a - lamV b)
  have hMpos : 0 < p ^ (e + 1) := hv_st0.1.2.1.1
  have hv_rs : ValidState ctx N B st0.1 rs := ⟨hv_st0.1, hrs_len, hrs_val⟩
  let innerBody : Ctrl × List Row → Ctrl × List Row := fun st =>
    if decide (getIReg st.1 1 ≠ getIReg st.1 2) then
      ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
        (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) st
    else st
  let innerStep : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := innerBody s; (incIRegFn 1 s'.1, s'.2)
  have hL_st0 : getIReg st0.1 4 = N := hv_st0.1.2.2.2.2.2.1
  have hloop_in : ∀ (m : ℕ) (hmN : m ≤ N),
      let sm := innerStep^[m] (zeroIRegFn 1 st0.1, st0.2)
      ValidState ctx N B sm.1 sm.2 ∧
      getIReg sm.1 1 = m ∧ getIReg sm.1 2 = i.val ∧ getIReg sm.1 5 = p ∧
      getSReg sm.1 2 = readEntry ctx rs i.val lamSlot ∧
      getSReg sm.1 3 = readEntry ctx rs i.val valSlot ∧
      (∀ s < numSlots, s ≠ basisSlot → ∀ j < N, readEntry ctx sm.2 j s = readEntry ctx st0.2 j s) ∧
      evalColVec fLift ctx basisSlot N sm.2 =
        (lagrangeBasisLoop lamV invDiff i m hmN (fun k => if k.val = 0 then 1 else 0) 1).val.1 ∧
      evalElem fLift (getSReg sm.1 4) =
        (lagrangeBasisLoop lamV invDiff i m hmN (fun k => if k.val = 0 then 1 else 0) 1).val.2 := by
    intro m hmN
    induction m with
    | zero =>
      have h1l : 1 < st0.1.2.1.length := by rw [hv_st0.1.2.2.2.1]; unfold numIRegs; omega
      have h2l : 2 < st0.1.2.1.length := by rw [hv_st0.1.2.2.2.1]; unfold numIRegs; omega
      have h5l : 5 < st0.1.2.1.length := by rw [hv_st0.1.2.2.2.1]; unfold numIRegs; omega
      dsimp only [Function.iterate_zero_apply]
      refine ⟨⟨validCtrl_zeroIRegFn hv_st0.1 (by decide), hv_st0.2⟩,
        getIReg_setIReg_same h1l, by rw [zeroIRegFn, getIReg_setIReg_ne h2l (by decide), hi2],
        by rw [zeroIRegFn, getIReg_setIReg_ne h5l (by decide), hp_st0],
        hs2_eq, hs3_eq, fun _ _ _ _ _ => rfl, ?_, hs4_eq⟩
      funext k; exact hbas_eq k
    | succ m ih =>
      obtain ⟨hvm, hr1, hr2, hr5, hs2, hs3, hfrm, hbm, hsc⟩ := ih (Nat.le_of_succ_le hmN)
      set sm := innerStep^[m] (zeroIRegFn 1 st0.1, st0.2)
      have hsucc : innerStep^[m + 1] (zeroIRegFn 1 st0.1, st0.2) = innerStep sm :=
        Function.iterate_succ_apply' innerStep m _
      rw [hsucc]
      dsimp only [innerStep, innerBody]
      rw [hr1, hr2]
      by_cases hmi : m = i.val
      · have hji : (⟨m, hmN⟩ : Fin N) = i := Fin.ext hmi
        have hdec_f : decide (m ≠ i.val) = false := by simp [hmi]
        have h4sm : getIReg sm.1 4 = N := hvm.1.2.2.2.2.2.1
        simp only [hdec_f, Bool.false_eq_true, ↓reduceIte, lagrangeBasisLoop, hji]
        have h1l : 1 < sm.1.2.1.length := by rw [hvm.1.2.2.2.1]; unfold numIRegs; omega
        have h2l : 2 < sm.1.2.1.length := by rw [hvm.1.2.2.2.1]; unfold numIRegs; omega
        have h5l : 5 < sm.1.2.1.length := by rw [hvm.1.2.2.2.1]; unfold numIRegs; omega
        refine ⟨⟨validCtrl_incIRegFn hvm.1 (by decide), hvm.2⟩,
          by rw [incIRegFn, getIReg_setIReg_same h1l, hr1, h4sm, if_pos (by omega)],
          by rw [incIRegFn, getIReg_setIReg_ne h2l (by decide), hr2],
          by rw [incIRegFn, getIReg_setIReg_ne h5l (by decide), hr5],
          hs2, hs3, hfrm, hbm, hsc⟩
      · have hji : (⟨m, hmN⟩ : Fin N) ≠ i := fun h => hmi (congrArg Fin.val h)
        simp only [ne_eq, hmi, not_false_eq_true, decide_true, ↓reduceIte, Function.comp_apply,
          lagrangeBasisLoop, hji]
        set s1 := runScanFn 10 lamSlot 1 0 sm
        set s2 : Ctrl × List Row := (mulHenselInvDiffFn 4 2 0 s1.1, s1.2)
        set s3 : Ctrl × List Row := (zeroSRegFn 1 s2.1, s2.2)
        set s4 := runScanFn 14 basisSlot 0 1 s3
        have hv1 : ValidState ctx N B s1.1 s1.2 := ValidPres.runScan 10 lamSlot 1 0 ctx N B sm.1 sm.2 hvm
        have hv2 : ValidState ctx N B s2.1 s2.2 := validPres_mulHenselInvDiff 4 2 0 ctx N B s1.1 s1.2 hv1
        have hv3 : ValidState ctx N B s3.1 s3.2 := validPres_zeroSReg 1 ctx N B s2.1 s2.2 hv2
        have hv4 : ValidState ctx N B s4.1 s4.2 := ValidPres.runScan 14 basisSlot 0 1 ctx N B s3.1 s3.2 hv3
        have h1l : 1 < s4.1.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
        have h2l : 2 < s4.1.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
        have h5l : 5 < s4.1.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
        have hkeep_reg : ∀ k < numIRegs, k ≠ 0 → getIReg s4.1 k = getIReg sm.1 k := by
          intro k hk hk0
          rw [runScanFn_getIReg_ne 14 basisSlot 0 1 hv3 hk hk0]
          exact runScanFn_getIReg_ne 10 lamSlot 1 0 hvm hk hk0
        have hs0_v1 : getSReg s1.1 0 = readEntry ctx rs m lamSlot := by
          have h := runScanFn_readAt (a := lamSlot) (b := 1) (c := 0) hvm
            (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by omega)
          rw [hr1, hfrm lamSlot hlam_s hbl.symm m hmN, hlam_eq m hmN] at h
          exact h
        have hs2_v1 : getSReg s1.1 2 = readEntry ctx rs i.val lamSlot := by
          rw [runScanFn_getSReg_ne hvm (by unfold numSRegs; omega)
            ⟨fun h => by omega, fun _ => by decide, fun h => by omega,
             fun h => by omega, fun h => by omega⟩, hs2]
        have hs4_v1 : getSReg s1.1 4 = getSReg sm.1 4 :=
          runScanFn_getSReg_ne hvm (by unfold numSRegs; omega)
            ⟨fun h => by omega, fun _ => by decide, fun h => by omega,
             fun h => by omega, fun h => by omega⟩
        have hp_v1 : getIReg s1.1 5 = p := by
          rw [runScanFn_getIReg_ne 10 lamSlot 1 0 hvm (by unfold numIRegs; omega) (by decide), hr5]
        have hv1_rows : s1.2 = sm.2 := runScanFn_rows_eq (Or.inl rfl) _ _
        have hs0_v3 : getSReg s3.1 0 = readEntry ctx rs m lamSlot := by
          have h0l2 : 0 < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          have h0l1 : 0 < s1.1.2.2.length := by rw [hv1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          dsimp only [s3]
          rw [zeroSRegFn, getSReg_setSReg_ne h0l2 (by decide)]
          dsimp only [s2]
          rw [mulHenselInvDiffFn, getSReg_setSReg_ne h0l1 (by decide), hs0_v1]
        have hs1_v3_zero : evalElem fLift (getSReg s3.1 1) = 0 := by
          have h1l2 : 1 < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          dsimp only [s3]
          rw [zeroSRegFn, getSReg_setSReg_same h1l2, hv2.1.1, evalElem_rZero]
        have h4s4 : getIReg s4.1 4 = N := hv4.1.2.2.2.2.2.1
        change ValidState ctx N B (incIRegFn 1 s4.1) s4.2 ∧
          getIReg (incIRegFn 1 s4.1) 1 = m + 1 ∧ getIReg (incIRegFn 1 s4.1) 2 = i.val ∧
          getIReg (incIRegFn 1 s4.1) 5 = p ∧
          getSReg (incIRegFn 1 s4.1) 2 = readEntry ctx rs i.val lamSlot ∧
          getSReg (incIRegFn 1 s4.1) 3 = readEntry ctx rs i.val valSlot ∧
          (∀ s < numSlots, s ≠ basisSlot → ∀ j < N, readEntry ctx s4.2 j s = readEntry ctx st0.2 j s) ∧
          evalColVec fLift ctx basisSlot N s4.2 = _ ∧
          evalElem fLift (getSReg (incIRegFn 1 s4.1) 4) = _
        refine ⟨⟨validCtrl_incIRegFn hv4.1 (by decide), hv4.2⟩,
          by rw [incIRegFn, getIReg_setIReg_same h1l, hkeep_reg 1 (by unfold numIRegs; omega) (by decide),
            hr1, h4s4, if_pos (by omega)],
          by rw [incIRegFn, getIReg_setIReg_ne h2l (by decide),
            hkeep_reg 2 (by unfold numIRegs; omega) (by decide), hr2],
          by rw [incIRegFn, getIReg_setIReg_ne h5l (by decide),
            hkeep_reg 5 (by unfold numIRegs; omega) (by decide), hr5],
          ?_, ?_, ?_, ?_, ?_⟩
        · have h2l2 : 2 < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          have h2l1 : 2 < s1.1.2.2.length := by rw [hv1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          change getSReg s4.1 2 = _
          rw [runScanFn_getSReg_ne hv3 (by unfold numSRegs; omega)
            ⟨fun h => by omega, fun h => by omega, fun h => by omega,
             fun _ => by decide, fun h => by omega⟩]
          dsimp only [s3]
          rw [zeroSRegFn, getSReg_setSReg_ne h2l2 (by decide)]
          dsimp only [s2]
          rw [mulHenselInvDiffFn, getSReg_setSReg_ne h2l1 (by decide), hs2_v1]
        · have h3l2 : 3 < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          have h3l1 : 3 < s1.1.2.2.length := by rw [hv1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          change getSReg s4.1 3 = _
          rw [runScanFn_getSReg_ne hv3 (by unfold numSRegs; omega)
            ⟨fun h => by omega, fun h => by omega, fun h => by omega,
             fun _ => by decide, fun h => by omega⟩]
          dsimp only [s3]
          rw [zeroSRegFn, getSReg_setSReg_ne h3l2 (by decide)]
          dsimp only [s2]
          rw [mulHenselInvDiffFn, getSReg_setSReg_ne h3l1 (by decide),
            runScanFn_getSReg_ne hvm (by unfold numSRegs; omega)
              ⟨fun h => by omega, fun _ => by decide, fun h => by omega,
               fun h => by omega, fun h => by omega⟩, hs3]
        · intro s hs hsb j hj
          rw [runScanFn_readEntry_ne hv3 hj hs hsb (by omega), hv1_rows, hfrm s hs hsb j hj]
        · funext ⟨k, hk⟩
          simp only [evalColVec, mulXSubCCosted, mulXSubC]
          rw [runScanFn_mulXSubC_eval hv3 hbas_s (by unfold numSRegs; omega)
            (by unfold numSRegs; omega) (by decide) hs1_v3_zero k hk, hs0_v3, hv1_rows]
          split_ifs with hk0
          · subst hk0
            have hb0 := congrFun hbm ⟨0, hk⟩
            simp only [evalColVec] at hb0
            rw [hb0]; rfl
          · have hbk := congrFun hbm ⟨k, hk⟩
            have hbk1 := congrFun hbm ⟨k - 1, by omega⟩
            simp only [evalColVec] at hbk hbk1
            rw [hbk, hbk1]; rfl
        · have h4l2 : 4 < s2.1.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          have h4l1 : 4 < s1.1.2.2.length := by rw [hv1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
          change evalElem fLift (getSReg s4.1 4) = _
          rw [runScanFn_getSReg_ne hv3 (by unfold numSRegs; omega)
            ⟨fun h => by omega, fun h => by omega, fun h => by omega,
             fun _ => by decide, fun h => by omega⟩]
          dsimp only [s3]
          rw [zeroSRegFn, getSReg_setSReg_ne h4l2 (by decide)]
          dsimp only [s2]
          unfold mulHenselInvDiffFn
          rw [getSReg_setSReg_same h4l1, hv1.1.1, modSafe_eq hMpos, hp_v1, hs4_v1, hs2_v1, hs0_v1]
          set diff := rSub (p ^ (e + 1)) (readEntry ctx rs i.val lamSlot)
            (readEntry ctx rs m lamSlot)
          have hdiff_len : diff.length = rem.length :=
            (rSub_valid (ctx := ctx) hMpos (readEntry_valid hv_rs i.isLt lamSlot).1).1
          have hinv_len : (rHenselInv p (p ^ (e + 1)) rem diff).length = rem.length :=
            (rHenselInv_valid (ctx := ctx) hMpos p diff).1
          rw [evalElem_rMulSafe hMpos hinv_len, hsc]
          congr 1
          have hdiff_eval : evalElem fLift diff = lamV i - lamV ⟨m, hmN⟩ := by
            rw [evalElem_rSub hMpos fLift
              (by rw [(readEntry_valid hv_rs i.isLt lamSlot).1, (readEntry_valid hv_rs hmN lamSlot).1])]
            rfl
          have hred_ne : reduce (ctxPoly_map_redCoeff p e rem) (evalElem fLift diff) ≠ 0 := by
            rw [hdiff_eval, map_sub]
            exact sub_ne_zero.mpr (hinj.ne hji.symm)
          rw [evalElem_rHenselInv hm hdiff_len hred_ne, hdiff_eval]
  have hN := hloop_in N le_rfl
  unfold forReg0UpFn
  rw [hL_st0]
  exact ⟨hN.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2.2.1, hN.2.2.2.2.2.2.1,
    hN.2.2.2.2.2.2.2.1, hN.2.2.2.2.2.2.2.2⟩

/-- **Exact agreement of `lagrangePolyFn` with `SeriesOps.lagrangePoly`** (and hence
`PadicLift.lagrangeInterpolate` via `SeriesOps.toPolyN_lagrangePoly_eq_padicLift`)! -/
theorem lagrangePolyFn_agrees {p e N B lamSlot valSlot dstSlot basisSlot : ℕ}
    [Fact p.Prime] {rem : RingElem} (hm : 0 < rem.length)
    [Fact (Irreducible (ctxPoly p (rModP p rem)))]
    {c : Ctrl} {rs : List Row}
    (hv : ValidState (p ^ (e + 1), rem) N B c rs)
    (hp_reg : getIReg c 5 = p)
    (hlam_s : lamSlot < numSlots) (hval_s : valSlot < numSlots)
    (hdst_s : dstSlot < numSlots) (hbas_s : basisSlot < numSlots)
    (hdl : dstSlot ≠ lamSlot) (hdv : dstSlot ≠ valSlot) (hdb : dstSlot ≠ basisSlot)
    (hbl : basisSlot ≠ lamSlot) (hbv : basisSlot ≠ valSlot)
    (hinj : Function.Injective (fun i : Fin N =>
      reduce (ctxPoly_map_redCoeff p e rem)
        (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs i))) :
    evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) dstSlot N
        (lagrangePolyFn lamSlot valSlot dstSlot basisSlot (c, rs)).2 =
      lagrangePoly
        (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs)
        (fun i j => Ring.inverse
          (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs i -
           evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs j))
        (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) valSlot N rs) := by
  set ctx : RingCtx := (p ^ (e + 1), rem)
  set fLift := ctxPoly (p ^ (e + 1)) rem
  set lamV : Fin N → AdjoinRoot fLift := evalColVec fLift ctx lamSlot N rs
  set valV : Fin N → AdjoinRoot fLift := evalColVec fLift ctx valSlot N rs
  set invDiff : Fin N → Fin N → AdjoinRoot fLift := fun i j => Ring.inverse (lamV i - lamV j)
  have hMpos : 0 < p ^ (e + 1) := hv.1.2.1.1
  let innerBody : Ctrl × List Row → Ctrl × List Row := fun st =>
    if decide (getIReg st.1 1 ≠ getIReg st.1 2) then
      ((runScanFn 14 basisSlot 0 1) ∘ (fun s => (zeroSRegFn 1 s.1, s.2)) ∘
        (fun s => (mulHenselInvDiffFn 4 2 0 s.1, s.2)) ∘ (runScanFn 10 lamSlot 1 0)) st
    else st
  let outerBody : Ctrl × List Row → Ctrl × List Row :=
    (runScanFn 6 dstSlot 5 basisSlot) ∘ (fun st => (mulSRegFn 5 3 4 st.1, st.2)) ∘
      (forReg0UpFn 1 innerBody) ∘ (fun st => (oneSRegFn 4 st.1, st.2)) ∘
      (runScanFn 18 basisSlot 1 0) ∘ (runScanFn 10 valSlot 2 3) ∘ (runScanFn 10 lamSlot 2 2)
  let outerStep : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := outerBody s; (incIRegFn 2 s'.1, s'.2)
  have hv0 := ValidPres.runScan 0 dstSlot 0 0 ctx N B c rs hv
  let initSt : Ctrl × List Row := (zeroIRegFn 2 (runScanFn 0 dstSlot 0 0 (c, rs)).1,
    (runScanFn 0 dstSlot 0 0 (c, rs)).2)
  have hL4 : getIReg (runScanFn 0 dstSlot 0 0 (c, rs)).1 4 = N := hv0.1.2.2.2.2.2.1
  have hp0 : getIReg initSt.1 5 = p := by
    have h5l : 5 < (runScanFn 0 dstSlot 0 0 (c, rs)).1.2.1.length := by
      rw [hv0.1.2.2.2.1]; unfold numIRegs; omega
    dsimp only [initSt]
    rw [zeroIRegFn, getIReg_setIReg_ne h5l (by decide),
      runScanFn_getIReg_ne 0 dstSlot 0 0 hv (by unfold numIRegs; omega) (by decide), hp_reg]
  -- Outer loop induction over m = 0 .. N
  have houter : ∀ (m : ℕ) (hmN : m ≤ N),
      let st := outerStep^[m] initSt
      ValidState ctx N B st.1 st.2 ∧
      getIReg st.1 2 = m ∧ getIReg st.1 5 = p ∧
      (∀ j < N, readEntry ctx st.2 j lamSlot = readEntry ctx rs j lamSlot) ∧
      (∀ j < N, readEntry ctx st.2 j valSlot = readEntry ctx rs j valSlot) ∧
      evalColVec fLift ctx dstSlot N st.2 =
        (lagrangePolyLoop lamV invDiff valV m hmN (fun _ => 0)).val := by
    intro m hmN
    induction m with
    | zero =>
      have hv_init : ValidState ctx N B initSt.1 initSt.2 :=
        ⟨validCtrl_zeroIRegFn hv0.1 (by decide), hv0.2⟩
      have h2l : 2 < (runScanFn 0 dstSlot 0 0 (c, rs)).1.2.1.length := by
        rw [hv0.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨hv_init, getIReg_setIReg_same h2l, hp0,
        fun j hj => runScanFn_readEntry_ne hv hj hlam_s hdl.symm (by omega),
        fun j hj => runScanFn_readEntry_ne hv hj hval_s hdv.symm (by omega), ?_⟩
      funext ⟨k, hk⟩
      simp only [evalColVec, lagrangePolyLoop, Function.iterate_zero_apply, initSt]
      rw [runScanFn_readEntry_zero hv hk hdst_s, evalElem_rZero]
    | succ m ih =>
      obtain ⟨hvm, hr2, hr5, hlam_m, hval_m, hdst_m⟩ := ih (Nat.le_of_succ_le hmN)
      set sm := outerStep^[m] initSt
      have hsucc : outerStep^[m + 1] initSt = outerStep sm := Function.iterate_succ_apply' outerStep m _
      set s1 := runScanFn 10 lamSlot 2 2 sm
      set s2 := runScanFn 10 valSlot 2 3 s1
      set s3 := runScanFn 18 basisSlot 1 0 s2
      set s4 : Ctrl × List Row := (oneSRegFn 4 s3.1, s3.2)
      set s5 := forReg0UpFn 1 innerBody s4
      set s6 : Ctrl × List Row := (mulSRegFn 5 3 4 s5.1, s5.2)
      set s7 := runScanFn 6 dstSlot 5 basisSlot s6
      have hv1 : ValidState ctx N B s1.1 s1.2 := ValidPres.runScan 10 lamSlot 2 2 ctx N B sm.1 sm.2 hvm
      have hv2 : ValidState ctx N B s2.1 s2.2 := ValidPres.runScan 10 valSlot 2 3 ctx N B s1.1 s1.2 hv1
      have hv3 : ValidState ctx N B s3.1 s3.2 := ValidPres.runScan 18 basisSlot 1 0 ctx N B s2.1 s2.2 hv2
      have hv4 : ValidState ctx N B s4.1 s4.2 := validPres_oneSReg 4 ctx N B s3.1 s3.2 hv3
      have hr1_rows : s1.2 = sm.2 := runScanFn_rows_eq (Or.inl rfl) _ _
      have hr2_rows : s2.2 = sm.2 := by rw [runScanFn_rows_eq (Or.inl rfl), hr1_rows]
      have hs2_v1 : getSReg s1.1 2 = readEntry ctx rs m lamSlot := by
        have h := runScanFn_readAt (a := lamSlot) (b := 2) (c := 2) hvm
          (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by omega)
        rw [hr2, hlam_m m hmN] at h; exact h
      have hs3_v2 : getSReg s2.1 3 = readEntry ctx rs m valSlot := by
        have hr2_v1 : getIReg s1.1 2 = m := by
          rw [runScanFn_getIReg_ne 10 lamSlot 2 2 hvm (by unfold numIRegs; omega) (by decide), hr2]
        have h := runScanFn_readAt (a := valSlot) (b := 2) (c := 3) hv1
          (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by omega)
        rw [hr2_v1] at h
        rw [h, hr1_rows, hval_m m hmN]
      have h2_v4 : getIReg s4.1 2 = m := by
        change getIReg s3.1 2 = m
        rw [runScanFn_getIReg_ne 18 basisSlot 1 0 hv2 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 10 valSlot 2 3 hv1 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 10 lamSlot 2 2 hvm (by unfold numIRegs; omega) (by decide), hr2]
      have hp_v4 : getIReg s4.1 5 = p := by
        change getIReg s3.1 5 = p
        rw [runScanFn_getIReg_ne 18 basisSlot 1 0 hv2 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 10 valSlot 2 3 hv1 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 10 lamSlot 2 2 hvm (by unfold numIRegs; omega) (by decide), hr5]
      have hs2_v4 : getSReg s4.1 2 = readEntry ctx rs m lamSlot := by
        have h2l : 2 < s3.1.2.2.length := by rw [hv3.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        dsimp only [s4]
        rw [oneSRegFn, getSReg_setSReg_ne h2l (by decide),
          runScanFn_getSReg_of_pure (by omega),
          runScanFn_getSReg_ne hv1 (by unfold numSRegs; omega)
            ⟨fun h => by omega, fun _ => by decide, fun h => by omega,
             fun h => by omega, fun h => by omega⟩, hs2_v1]
      have hs3_v4 : getSReg s4.1 3 = readEntry ctx rs m valSlot := by
        have h3l : 3 < s3.1.2.2.length := by rw [hv3.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        dsimp only [s4]
        rw [oneSRegFn, getSReg_setSReg_ne h3l (by decide),
          runScanFn_getSReg_of_pure (by omega), hs3_v2]
      have hs4_v4 : evalElem fLift (getSReg s4.1 4) = 1 := by
        have h4l : 4 < s3.1.2.2.length := by rw [hv3.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        dsimp only [s4]
        rw [oneSRegFn, getSReg_setSReg_same h4l, hv3.1.1, modSafe_eq hMpos, evalElem_rOne fLift hm]
      have hbas_v4 : ∀ k : Fin N, evalElem fLift (readEntry ctx s4.2 k.val basisSlot) =
          if k.val = 0 then 1 else 0 := by
        intro k
        dsimp only [s4]
        rw [runScanFn_readEntry_constNat hv2 k.isLt hbas_s]
        split_ifs
        · simpa using evalElem_rConst fLift hm 1
        · exact evalElem_rZero fLift rem.length
      have hin := lagrangeInner_spec (B := B) (valSlot := valSlot) hm hlam_s hbas_s hbl
        hv.2.1 hv.2.2 hinj ⟨m, hmN⟩ s4 hv4 h2_v4 hp_v4
        (fun j hj => by
          dsimp only [s4]
          rw [runScanFn_readEntry_ne hv2 hj hlam_s hbl.symm (by omega), hr2_rows, hlam_m j hj])
        hs2_v4 hs3_v4 hs4_v4 hbas_v4
      have hv5 : ValidState ctx N B s5.1 s5.2 := hin.1
      have hv6 : ValidState ctx N B s6.1 s6.2 := validPres_mulSReg 5 3 4 ctx N B s5.1 s5.2 hv5
      have hv7 : ValidState ctx N B s7.1 s7.2 := ValidPres.runScan 6 dstSlot 5 basisSlot ctx N B s6.1 s6.2 hv6
      have h2l7 : 2 < s7.1.2.1.length := by rw [hv7.1.2.2.2.1]; unfold numIRegs; omega
      have h5l7 : 5 < s7.1.2.1.length := by rw [hv7.1.2.2.2.1]; unfold numIRegs; omega
      have h4s7 : getIReg s7.1 4 = N := hv7.1.2.2.2.2.2.1
      rw [hsucc]
      change ValidState ctx N B (incIRegFn 2 s7.1) s7.2 ∧
        getIReg (incIRegFn 2 s7.1) 2 = m + 1 ∧ getIReg (incIRegFn 2 s7.1) 5 = p ∧
        (∀ j < N, readEntry ctx s7.2 j lamSlot = readEntry ctx rs j lamSlot) ∧
        (∀ j < N, readEntry ctx s7.2 j valSlot = readEntry ctx rs j valSlot) ∧
        evalColVec fLift ctx dstSlot N s7.2 = _
      refine ⟨⟨validCtrl_incIRegFn hv7.1 (by decide), hv7.2⟩,
        by
          rw [incIRegFn, getIReg_setIReg_same h2l7, h4s7,
            runScanFn_getIReg_ne 6 dstSlot 5 basisSlot hv6 (by unfold numIRegs; omega) (by decide)]
          change (if getIReg s5.1 2 < N then getIReg s5.1 2 + 1 else getIReg s5.1 2) = m + 1
          rw [hin.2.1, if_pos (by omega)],
        by
          rw [incIRegFn, getIReg_setIReg_ne h5l7 (by decide),
            runScanFn_getIReg_ne 6 dstSlot 5 basisSlot hv6 (by unfold numIRegs; omega) (by decide)]
          exact hin.2.2.1,
        fun j hj => by
          rw [runScanFn_readEntry_ne hv6 hj hlam_s hdl.symm (by omega)]
          change readEntry ctx s5.2 j lamSlot = _
          rw [hin.2.2.2.2.1 lamSlot hlam_s hbl.symm j hj]
          dsimp only [s4]
          rw [runScanFn_readEntry_ne hv2 hj hlam_s hbl.symm (by omega), hr2_rows, hlam_m j hj],
        fun j hj => by
          rw [runScanFn_readEntry_ne hv6 hj hval_s hdv.symm (by omega)]
          change readEntry ctx s5.2 j valSlot = _
          rw [hin.2.2.2.2.1 valSlot hval_s hbv.symm j hj]
          dsimp only [s4]
          rw [runScanFn_readEntry_ne hv2 hj hval_s hbv.symm (by omega), hr2_rows, hval_m j hj],
        ?_⟩
      funext ⟨k, hk⟩
      simp only [evalColVec, lagrangePolyLoop, lagrangeBasisCosted]
      rw [runScanFn_readEntry_axpy hv6 hk hdst_s]
      have hlen_dst : (readEntry ctx s5.2 k dstSlot).length = rem.length :=
        (readEntry_valid hv5 hk dstSlot).1
      have hlen_bas : (readEntry ctx s5.2 k basisSlot).length = rem.length :=
        (readEntry_valid hv5 hk basisSlot).1
      have hlen_mul : (rMul (p ^ (e + 1)) rem (getSReg s6.1 5)
          (readEntry ctx s5.2 k basisSlot)).length = rem.length :=
        (rMul_valid (ctx := ctx) hMpos (getSReg s6.1 5) (readEntry ctx s5.2 k basisSlot)).1
      rw [evalElem_rAdd _ (by rw [hlen_dst, hlen_mul]), evalElem_rMul hlen_bas]
      have hdst_prev : evalElem fLift (readEntry ctx s5.2 k dstSlot) =
          (lagrangePolyLoop lamV invDiff valV m (Nat.le_of_succ_le hmN) (fun _ => 0)).val ⟨k, hk⟩ := by
        rw [hin.2.2.2.2.1 dstSlot hdst_s hdb k hk]
        dsimp only [s4]
        rw [runScanFn_readEntry_ne hv2 hk hdst_s hdb (by omega), hr2_rows]
        exact congrFun hdst_m ⟨k, hk⟩
      have hs5_eval : evalElem fLift (getSReg s6.1 5) =
          valV ⟨m, hmN⟩ *
            (lagrangeBasisLoop lamV invDiff ⟨m, hmN⟩ N le_rfl (fun k => if k.val = 0 then 1 else 0) 1).val.2 := by
        have h5l : 5 < s5.1.2.2.length := by rw [hv5.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        dsimp only [s6]
        rw [mulSRegFn, getSReg_setSReg_same h5l, hv5.1.1,
          evalElem_rMulSafe hMpos (getSReg_valid hv5.1 4).1, hin.2.2.2.1, hin.2.2.2.2.2.2]
        rfl
      have hbas_k : evalElem fLift (readEntry ctx s5.2 k basisSlot) =
          (lagrangeBasisLoop lamV invDiff ⟨m, hmN⟩ N le_rfl (fun k => if k.val = 0 then 1 else 0) 1).val.1 ⟨k, hk⟩ :=
        congrFun hin.2.2.2.2.2.1 ⟨k, hk⟩
      rw [hdst_prev, hs5_eval, hbas_k, mul_assoc]
  have hfin := houter N le_rfl
  unfold lagrangePolyFn forReg0UpFn lagrangePoly lagrangePolyCosted
  dsimp only [Function.comp_apply]
  change evalColVec fLift ctx dstSlot N
      (outerStep^[getIReg (runScanFn 0 dstSlot 0 0 (c, rs)).1 4] initSt).2 = _
  rw [hL4]
  exact hfin.2.2.2.2.2

end CoreSeriesVM

end Sqrt12.ArrayScanVM

#print axioms Sqrt12.ArrayScanVM.evalElem_rMul
#print axioms Sqrt12.ArrayScanVM.evalElem_rHenselInv
#print axioms Sqrt12.ArrayScanVM.evalElem_rLateDiv
#print axioms Sqrt12.ArrayScanVM.arrayScan_space
#print axioms Sqrt12.ArrayScanVM.realizes_seriesMul
#print axioms Sqrt12.ArrayScanVM.seriesMulFn_agrees
#print axioms Sqrt12.ArrayScanVM.realizes_seriesInv
#print axioms Sqrt12.ArrayScanVM.seriesInvFn_agrees
#print axioms Sqrt12.ArrayScanVM.realizes_seriesComp
#print axioms Sqrt12.ArrayScanVM.seriesCompFn_agrees
#print axioms Sqrt12.ArrayScanVM.realizes_hornerEval
#print axioms Sqrt12.ArrayScanVM.hornerEvalFn_agrees
#print axioms Sqrt12.ArrayScanVM.realizes_lateDiv
#print axioms Sqrt12.ArrayScanVM.lateDivFn_agrees
#print axioms Sqrt12.ArrayScanVM.realizes_lagrangePoly
#print axioms Sqrt12.ArrayScanVM.lagrangePolyFn_agrees



