/-
Adapted from the following BinaryPT modules in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
Semantics, SemanticsP, SemanticsBits, SemanticsVM, SemanticsStack, SemanticsTransfer, SemanticsCompiled, SemanticsPrim, SemanticsEq, SemanticsFrame, SemanticsLoop, SemanticsMachine.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import ECSolve.TraceCRTProgram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

namespace ECSolve.TraceCRT

/- BinaryPT.Semantics -/

/-!
# Deterministic execution and bit charges

Execution is a total function of the syntax and input. A trace supplies
bounds and certifies the shapes of guards. It plays no part in choosing a
branch, the loop length, or the next state.

The machine charges a fourth power of the combined input and output widths
for a primitive, including arithmetic. In particular a power with a large
output incurs a large charge. Control pays a linear allowance for scanning,
copying, joining and discarding trees and handling counters. These are
charges of this machine model. The arithmetic tariff itself is a definition.
-/

namespace BinaryPT

structure Result where
  out : Tree
  cost : ℕ
  deriving Repr

namespace Prog

/-- A primitive reads the input and writes the result. -/
def primCost (x y : Tree) : ℕ := (x.width + y.width + 2) ^ 4

/-- The charge for handling three trees, including their tags. At a pair
node the last tree contains both children. At a loop step the first tree
contains the original input, counter and old state, the second is the
loop limit and the last is the new state. -/
def controlCost (x y z : Tree) : ℕ := 16 * (x.width + y.width + z.width + 1)

/-- The body is called once per step. The previous output and accumulated
charge are carried forward together. No prefix of the loop is rerun. -/
def iterate (body : Tree → Result) (x limit : Tree) : ℕ → ℕ → Result → Result
  | 0, _, r => r
  | k + 1, j, r =>
    let u := Tree.pair x (.pair (.num j) r.out)
    let v := body u
    iterate body x limit k (j+1)
      ⟨v.out, r.cost + v.cost + controlCost u limit v.out⟩

/-- Guards on certified runs are binary booleans for branches and binary
naturals for loops. On other inputs, a non-numeric guard has value zero. -/
def eval : Prog → Tree → Result
  | .prim p, x =>
    let y := p.act x
    ⟨y, primCost x y⟩
  | .pair a b, x =>
    let u := eval a x
    let v := eval b x
    let y := Tree.pair u.out v.out
    ⟨y, u.cost + v.cost + controlCost x u.out y⟩
  | .seq a b, x =>
    let u := eval a x
    let v := eval b u.out
    ⟨v.out, u.cost + v.cost + controlCost x u.out v.out⟩
  | .branch c a b, x =>
    let u := eval c x
    let v := if u.out.val = 1 then eval a x else eval b x
    ⟨v.out, u.cost + v.cost + controlCost x u.out v.out⟩
  | .loop c a b, x =>
    let u := eval c x
    let v := eval a x
    iterate (eval b) x u.out u.out.val 0
      ⟨v.out, u.cost + v.cost + controlCost x u.out v.out⟩

/-- An exponent obtained entirely from the finite program. -/
def degree : Prog → ℕ
  | .prim _ => 8
  | .pair a b | .seq a b => max a.degree b.degree + 2
  | .branch c a b | .loop c a b => max c.degree (max a.degree b.degree) + 2

theorem degree_ge (p : Prog) : 8 ≤ p.degree := by
  induction p <;> simp only [degree] <;> omega

private theorem primCost_le {B : ℕ} {x y : Tree} (hx : x.width ≤ B) (hy : y.width ≤ B) :
    primCost x y ≤ (B + 2) ^ 8 := by
  have h : x.width + y.width + 2 ≤ (B + 2) ^ 2 := calc
    _ ≤ 2 * (B + 2) := by omega
    _ ≤ (B + 2) * (B + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = (B + 2) ^ 2 := (sq _).symm
  exact (Nat.pow_le_pow_left h 4).trans_eq (Nat.pow_mul _ 2 4).symm

private theorem controlCost_le {B d : ℕ} {x y z : Tree}
    (hx : x.width ≤ B) (hy : y.width ≤ B) (hz : z.width ≤ B) (hd : 8 ≤ d) :
    controlCost x y z ≤ (B + 2) ^ d := calc
  _ ≤ 2 ^ 7 * (B + 2) := by unfold controlCost; omega
  _ ≤ (B + 2) ^ 7 * (B + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  _ = (B + 2) ^ 8 := (Nat.pow_succ _ _).symm
  _ ≤ _ := Nat.pow_le_pow_right (by omega) hd

private theorem combine_le {B d : ℕ} {x y z : Tree} {p q : Prog} {u v : ℕ}
    (hx : x.width ≤ B) (hy : y.width ≤ B) (hz : z.width ≤ B)
    (hu : u ≤ (B + 2) ^ p.degree) (hv : v ≤ (B + 2) ^ q.degree)
    (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    u + v + controlCost x y z ≤ (B + 2) ^ d * 3 := by
  have hu' := hu.trans (Nat.pow_le_pow_right (by omega) hp)
  have hv' := hv.trans (Nat.pow_le_pow_right (by omega) hq)
  have hc := controlCost_le hx hy hz (p.degree_ge.trans hp)
  omega

private theorem budget_le (B d : ℕ) :
    (B + 2) ^ d * 3 + (B + 2) ^ d * (2 * B) ≤ (B + 2) ^ (d + 2) := by
  rw [← Nat.mul_add, Nat.pow_add, sq]
  apply Nat.mul_le_mul_left
  exact (show 3 + 2 * B ≤ 2 * (B + 2) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

private theorem base_le (B d : ℕ) : (B + 2) ^ d * 3 ≤ (B + 2) ^ (d + 2) :=
  (Nat.le_add_right _ _).trans (budget_le B d)

private theorem iterate_spec {B d n : ℕ} {x : Tree} {body : Prog} {st : ℕ → Tree}
    (hd : body.degree ≤ d) (hn : (Tree.num n).width ≤ B)
    (hi : ∀ j < n, (Tree.pair x (.pair (.num j) (st j))).width ≤ B)
    (ho : ∀ j < n, (st (j+1)).width ≤ B)
    (hb : ∀ j < n, let t := body.eval (.pair x (.pair (.num j) (st j)))
      t.out = st (j+1) ∧ t.cost ≤ (B + 2) ^ body.degree)
    (k j : ℕ) (hjk : j + k = n) (r : Result) (hr : r.out = st j) :
    let t := iterate body.eval x (.num n) k j r
    t.out = st n ∧ t.cost ≤ r.cost + (B + 2) ^ d * (2 * k) := by
  induction k generalizing j r with
  | zero =>
    simp only [Nat.add_zero] at hjk
    subst j
    simp [iterate, hr]
  | succ k ih =>
    have hj : j < n := by omega
    let u := Tree.pair x (.pair (.num j) r.out)
    let v := body.eval u
    have hvo : v.out = st (j+1) := by simpa only [v, u, hr] using (hb j hj).1
    have hvc : v.cost ≤ (B + 2) ^ d := by
      simpa only [v, u, hr] using
        ((hb j hj).2.trans (Nat.pow_le_pow_right (by omega) hd))
    have hu : u.width ≤ B := by simpa only [u, hr] using hi j hj
    have hv : v.out.width ≤ B := by rw [hvo]; exact ho j hj
    have hc := controlCost_le hu hn hv (body.degree_ge.trans hd)
    let r' : Result := ⟨v.out, r.cost + v.cost + controlCost u (.num n) v.out⟩
    have hnext := ih (j+1) (by omega) r' hvo
    refine ⟨hnext.1, hnext.2.trans ?_⟩
    change r.cost + v.cost + controlCost u (.num n) v.out + _ ≤ _
    rw [Nat.mul_succ 2 k, Nat.mul_add]
    omega

end Prog

namespace Run
open Prog

variable {B B' : ℕ} {p : Prog} {x y y' : Tree}

theorem inputWidth (h : Run B p x y) : x.width ≤ B := by
  induction h with
  | prim _ hx _ => exact hx
  | pair _ _ _ ih _ | seq _ _ ih _ | yes _ _ ih _ | no _ _ ih _ => exact ih
  | loop _ _ _ _ _ ih _ _ => exact ih

/-- The operational value and charge are certified together by induction
on the trace, including all nested body runs. -/
theorem eval_spec (h : Run B p x y) :
    (p.eval x).out = y ∧ (p.eval x).cost ≤ (B + 2) ^ p.degree := by
  induction h with
  | prim _ hx hy => exact ⟨rfl, primCost_le hx hy⟩
  | @pair x y z a b ha _ hy ia ib =>
    let d := max a.degree b.degree
    have hc := combine_le ha.inputWidth ha.out hy ia.2 ib.2 (d := d)
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simp only [eval, degree, ia.1, ib.1, true_and]
    exact hc.trans (base_le B d)
  | @seq x y z a b ha hb ia ib =>
    let d := max a.degree b.degree
    have hc := combine_le ha.inputWidth ha.out hb.out ia.2 ib.2 (d := d)
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simp only [eval, degree, ia.1, ib.1, true_and]
    exact hc.trans (base_le B d)
  | @yes x y c a b hc ha ic ia =>
    let d := max c.degree (max a.degree b.degree)
    have hfee := combine_le hc.inputWidth hc.out ha.out ic.2 ia.2 (d := d)
      (by unfold d; omega) (by unfold d; omega)
    simp only [eval, degree, ic.1, Tree.val, if_true, ia.1, true_and]
    exact hfee.trans (base_le B d)
  | @no x y c a b hc hb ic ib =>
    let d := max c.degree (max a.degree b.degree)
    have hfee := combine_le hc.inputWidth hc.out hb.out ic.2 ib.2 (d := d)
      (by unfold d; omega) (by unfold d; omega)
    simp only [eval, degree, ic.1, Tree.val, Nat.zero_ne_one, if_false, ib.1, true_and]
    exact hfee.trans (base_le B d)
  | @loop x c a b n st hc hn ha hb ic ia ib =>
    let d := max c.degree (max a.degree b.degree)
    have hfee := combine_le hc.inputWidth hc.out ha.out ic.2 ia.2 (d := d)
      (by unfold d; omega) (by unfold d; omega)
    let r : Result := ⟨st 0, (eval c x).cost + (eval a x).cost + controlCost x (.num n) (st 0)⟩
    have ht := iterate_spec (x := x) (st := st) (body := b) (d := d)
      (by unfold d; omega) hc.out (fun j hj => (hb j hj).inputWidth)
      (fun j hj => (hb j hj).out) ib n 0 (Nat.zero_add n) r rfl
    have hstep := Nat.mul_le_mul_left ((B + 2)^d) (Nat.mul_le_mul_left 2 hn)
    simp only [eval, degree, ic.1, Tree.val, ia.1]
    exact ⟨ht.1, ht.2.trans ((Nat.add_le_add hfee hstep).trans (budget_le B d))⟩

theorem eval_out (h : Run B p x y) : (p.eval x).out = y := h.eval_spec.1

theorem eval_cost (h : Run B p x y) : (p.eval x).cost ≤ (B + 2) ^ p.degree :=
  h.eval_spec.2

/-- Even distinct certificates, with different caps, force the same output. -/
theorem deterministic (h : Run B p x y) (h' : Run B' p x y') : y = y' :=
  h.eval_out.symm.trans h'.eval_out

end Run
end BinaryPT

/- BinaryPT.SemanticsP -/

/-!
# From bounded traces to one polynomially charged deterministic program

The exponent is fixed before seeing an index. The evaluator receives only
the input tree, without the family index, a resource cap, or a trace.
-/

namespace BinaryPT

namespace Run

/-- Substituting the trace bound into the machine estimate gives an
explicit exponent, also when the original cap exponent is zero. -/
theorem polynomial_cost {x y : Tree} {k : ℕ} {p : Prog}
    (h : Run ((x.width + 2)^k) p x y) :
    (p.eval x).cost ≤ (x.width + 2)^((k + 2) * p.degree) := by
  have h₁ : 1 ≤ (x.width + 2)^k := Nat.one_le_pow _ _ (by omega)
  have h₂ : 3 ≤ (x.width + 2)^2 :=
    (show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  apply h.eval_cost.trans
  rw [Nat.pow_mul, Nat.pow_add]
  apply Nat.pow_le_pow_left
  exact (show (x.width + 2)^k + 2 ≤ (x.width + 2)^k * 3 by omega).trans
    (Nat.mul_le_mul_left _ h₂)

end Run

namespace P

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- A single deterministic program computes every requested encoding,
with polynomial charge in the binary tree width. -/
theorem machine (h : P X v) :
    ∃ p : Prog, ∃ k : ℕ, ∀ i, (p.eval (X i)).out = encode (v i) ∧
      (p.eval (X i)).cost ≤ ((X i).width + 2)^k := by
  obtain ⟨p, k, hp⟩ := h
  exact ⟨p, (k + 2) * p.degree, fun i => ⟨(hp i).eval_out, (hp i).polynomial_cost⟩⟩

/-- Data hidden in the family index cannot affect the output encoding
when the entire observable input is unchanged. -/
theorem same_input (h : P X v) {i j : I} (hij : X i = X j) :
    encode (v i) = encode (v j) := by
  obtain ⟨p, k, hp⟩ := h
  exact (hp i).eval_out.symm.trans
    ((congrArg (fun x => (p.eval x).out) hij).trans (hp j).eval_out)

end P
end BinaryPT

/- BinaryPT.SemanticsBits -/

/-!
# Self-delimiting tree code

Each width unit is represented by two bits. A pair begins with 01.
Each digit of a number, least significant first, is encoded by 10 or 11.
The token 00 ends the number, including the empty digit string for zero.
The code of a tree can be removed from a binary stack without being given
its length. A third binary stack tracks unfinished subtrees.
-/

namespace BinaryPT

namespace Tree

def digits : List Bool → List Bool
  | [] => [false, false]
  | b :: bs => true :: b :: digits bs

def bits : Tree → List Bool
  | .num n => digits n.bits
  | .pair a b => false :: true :: (a.bits ++ b.bits)

private theorem digits_length (xs : List Bool) : (digits xs).length = 2 * (xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [digits, List.length_cons, ih]; omega

theorem bits_length (x : Tree) : x.bits.length = 2 * x.width := by
  induction x with
  | num n => simp only [bits, digits_length, Nat.size_eq_bits_len, width]
  | pair a b ha hb =>
    simp only [bits, List.length_cons, List.length_append, ha, hb, width]
    omega

/-- Read two-bit tokens from right to left, using a stack of decoded trees. -/
def readBits : List Bool → List Tree
  | false :: false :: bs => .num 0 :: readBits bs
  | false :: true :: bs =>
    match readBits bs with
    | a :: b :: tail => .pair a b :: tail
    | _ => []
  | true :: bit :: bs =>
    match readBits bs with
    | .num n :: tail => .num (Nat.bit bit n) :: tail
    | _ => []
  | _ => []

private theorem readBits_digits (n : ℕ) (s : List Bool) :
    readBits (digits n.bits ++ s) = .num n :: readBits s := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    simp only [Nat.bits_append_bit n b h, digits, List.cons_append, readBits, ih]

theorem readBits_append (x : Tree) (s : List Bool) :
    readBits (x.bits ++ s) = x :: readBits s := by
  induction x generalizing s with
  | num n => exact readBits_digits n s
  | pair a b ha hb =>
    simp only [bits, List.cons_append, List.append_assoc, readBits, ha, hb]

theorem readBits_single (x : Tree) : readBits x.bits = [x] := by
  simpa only [List.append_nil, readBits] using readBits_append x []

/-- The first tree and the residual bits are both determined uniquely.
No validity requirement is imposed on the suffix. -/
theorem bits_unique {x y : Tree} {s t : List Bool} (h : x.bits ++ s = y.bits ++ t) :
    x = y ∧ s = t := by
  have he := congrArg readBits h
  rw [readBits_append, readBits_append] at he
  obtain rfl := (List.cons.inj he).1
  exact ⟨rfl, List.append_cancel_left h⟩

theorem bits_injective : Function.Injective bits := by
  intro x y h
  exact (bits_unique (congrArg (· ++ []) h)).1

end Tree

/-- Three stacks of bits. The head of a list is the top of a stack.
Each outstanding subtree is represented on the third stack by one bit. -/
structure Scan where
  input : List Bool
  output : List Bool
  pending : List Bool
  deriving Repr, DecidableEq

namespace Scan

/-- One local transition examines at most two input symbols and the
presence of a pending symbol. It sends the token to the output stack.
A pair splits one obligation into two, a digit keeps one outstanding,
and a terminator discharges one. -/
def step : Scan → Scan
  | ⟨false :: false :: bs, acc, _ :: d⟩ => ⟨bs, false :: false :: acc, d⟩
  | ⟨false :: true :: bs, acc, c :: d⟩ => ⟨bs, true :: false :: acc, true :: c :: d⟩
  | ⟨true :: b :: bs, acc, c :: d⟩ => ⟨bs, b :: true :: acc, c :: d⟩
  | cfg => cfg

private theorem step_digits (bs s acc d : List Bool) :
    step^[bs.length + 1] ⟨Tree.digits bs ++ s, acc, true :: d⟩ =
      ⟨s, (Tree.digits bs).reverse ++ acc, d⟩ := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [Tree.digits, List.cons_append, step, ih, List.reverse_cons, List.append_assoc,
      List.nil_append]

/-- Exact number of local transitions needed to pop the first complete
tree, even in the presence of arbitrary data below it and on the two
other stacks. -/
theorem step_bits (x : Tree) (s acc d : List Bool) :
    step^[x.width] ⟨x.bits ++ s, acc, true :: d⟩ = ⟨s, x.bits.reverse ++ acc, d⟩ := by
  induction x generalizing s acc d with
  | num n =>
    simpa only [Nat.size_eq_bits_len, Tree.bits, Tree.width] using step_digits n.bits s acc d
  | pair a b ha hb =>
    rw [Tree.width, Function.iterate_succ_apply, Nat.add_comm a.width b.width,
      Function.iterate_add_apply]
    simp only [Tree.bits, List.cons_append, step, List.append_assoc, ha, hb, List.reverse_cons,
      List.reverse_append, List.nil_append]

theorem complete (x : Tree) (s : List Bool) :
    step^[x.width] ⟨x.bits ++ s, [], [true]⟩ = ⟨s, x.bits.reverse, []⟩ := by
  simpa only [List.append_nil] using step_bits x s [] []

end Scan

/-- The input to the interpreter can be supplied as a self-delimiting
binary word, with no family-specific decoder. -/
def Prog.onBits (p : Prog) (bs : List Bool) : List Bool :=
  match Tree.readBits bs with
  | [x] => (p.eval x).out.bits
  | _ => []

theorem P.binary {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {v : ∀ i, A i} (h : P X v) :
    ∃ p : Prog, ∃ k : ℕ, ∀ i, p.onBits (X i).bits = (encode (v i)).bits ∧
      (p.eval (X i)).cost ≤ ((X i).bits.length + 2)^k := by
  obtain ⟨p, k, hp⟩ := h.machine
  refine ⟨p, k, fun i => ⟨?_, ?_⟩⟩
  · simp only [Prog.onBits, Tree.readBits_single, (hp i).1]
  · rw [Tree.bits_length]
    exact (hp i).2.trans (Nat.pow_le_pow_left (by omega) k)

end BinaryPT

/- BinaryPT.SemanticsVM -/

/-!
# A deterministic finite-control machine with binary stacks

The alphabet consists of two bits and the empty-stack observation.
A transition can inspect the top two positions of each of a fixed number
of stacks. It changes the finite control and issues one elementary edit
per stack. It cannot inspect a tail or perform a numerical operation.
The transition table has finite domain and finite codomain.

The main and auxiliary stacks have caller-supplied suffixes. A subroutine
returns with both suffixes intact and with all private stacks empty.
-/

namespace BinaryPT.StackVM

abbrev Word := List Bool

/-- A fixed number of registers, independent of the program and input. -/
structure Bank (α : Type) where
  main : α
  aux : α
  buffer : α
  marks : α
  work : Fin 64 → α
  deriving Fintype

abbrev Store := Bank Word
abbrev Peek := Option Bool × Option Bool
abbrev View := Bank Peek

/-- The leftmost element of a word is the top of the stack. -/
def peek (s : Word) : Peek := (s.head?, s.tail.head?)

def observe (s : Store) : View :=
  ⟨peek s.main, peek s.aux, peek s.buffer, peek s.marks, fun i => peek (s.work i)⟩

def io (s a : Word) : Store := ⟨s, a, [], [], fun _ => []⟩

inductive Edit where
  | keep
  | pop
  | pop₂
  | push (b : Bool)
  | push₂ (b c : Bool)
  | replace (b : Bool)
  deriving Fintype, DecidableEq, Repr

def Edit.apply : Edit → Word → Word
  | .keep, s => s
  | .pop, s => s.tail
  | .pop₂, s => s.tail.tail
  | .push b, s => b :: s
  | .push₂ b c, s => b :: c :: s
  | .replace b, s => b :: s.tail

abbrev Action := Bank Edit

def idle : Action := ⟨.keep, .keep, .keep, .keep, fun _ => .keep⟩

def perform (s : Store) (a : Action) : Store :=
  ⟨a.main.apply s.main, a.aux.apply s.aux, a.buffer.apply s.buffer, a.marks.apply s.marks,
    fun i => (a.work i).apply (s.work i)⟩

@[simp] theorem perform_idle (s : Store) : perform s idle = s := rfl

/-- Control symbols need only form a finite type. No unbounded data is
available to the transition function. Returning none halts the machine. -/
structure Machine where
  Q : Type
  [finite : Finite Q]
  start : Q
  trans : Q → View → Option Q × Action

attribute [instance] Machine.finite

namespace Machine

/-- The whole lookup table, including possible actions, ranges over a
finite space once the control alphabet is fixed. -/
theorem finite_tables (m : Machine) : Finite (m.Q → View → Option m.Q × Action) :=
  inferInstance

abbrev State (m : Machine) := Option m.Q × Store

def step (m : Machine) : m.State → m.State
  | (none, s) => (none, s)
  | (some q, s) =>
    let v := m.trans q (observe s)
    (v.1, perform s v.2)

/-- A stopped machine may have unused time. Every nonterminal transition
consumes exactly one unit. -/
inductive Executes (m : Machine) : m.State → Store → ℕ → Prop
  | done (s : Store) (n : ℕ) : Executes m (none, s) s n
  | next {q : m.Q} {s t : Store} {n : ℕ} (h : Executes m (m.step (some q, s)) t n) :
      Executes m (some q, s) t (n+1)

def Runs (m : Machine) (s t : Store) (n : ℕ) : Prop :=
  m.Executes (some m.start, s) t n

variable {m : Machine} {c : m.State} {s t u : Store} {i j : ℕ}

theorem Executes.mono (h : m.Executes c t i) (hij : i ≤ j) : m.Executes c t j := by
  induction h generalizing j with
  | done => exact .done _ _
  | next _ ih =>
    cases j with
    | zero => omega
    | succ j => exact .next (ih (by omega))

theorem Runs.mono (h : m.Runs s t i) (hij : i ≤ j) : m.Runs s t j :=
  Executes.mono h hij

theorem Executes.iterate (h : m.Executes c t i) : m.step^[i] c = (none, t) := by
  induction h with
  | done => exact Function.iterate_fixed (by rfl) _
  | next _ ih => rw [Function.iterate_succ_apply]; exact ih

theorem Runs.iterate (h : m.Runs s t i) :
    m.step^[i] (some m.start, s) = (none, t) := Executes.iterate h

theorem Runs.unique (h : m.Runs s t i) (h' : m.Runs s u j) : t = u := by
  have h₁ := (h.mono (Nat.le_max_left i j)).iterate
  have h₂ := (h'.mono (Nat.le_max_right i j)).iterate
  exact (Prod.mk.inj (h₁.symm.trans h₂)).2

/-- Change the control alphabet. A former halt continues at k. -/
def redirect {A B X : Type} (f : A → B) (k : Option B) (c : Option A × X) :
    Option B × X :=
  (match c.1 with | some q => some (f q) | none => k, c.2)

theorem Executes.redirect_to {m' : Machine} (h : m.Executes c t i)
    (f : m.Q → m'.Q) (k : Option m'.Q)
    (sim : ∀ q v, m'.trans (f q) v = redirect f k (m.trans q v))
    (tail : m'.Executes (k, t) u j) :
    m'.Executes (redirect f k c) u (i + j) := by
  induction h with
  | done => exact tail.mono (Nat.le_add_left _ _)
  | @next q s t n h ih =>
    rw [Nat.succ_add]
    apply Executes.next
    rw [step, sim]
    exact ih tail

/-- One transition, with a finite table of actions. -/
def atom (a : View → Action) : Machine where
  Q := Unit
  start := ()
  trans := fun _ v => (none, a v)

theorem atom_runs (a : View → Action) (s : Store) :
    (atom a).Runs s (perform s (a (observe s))) 1 :=
  .next (.done _ 0)

def seq (a b : Machine) : Machine where
  Q := a.Q ⊕ b.Q
  start := .inl a.start
  trans
    | .inl q, v => redirect Sum.inl (some (.inr b.start)) (a.trans q v)
    | .inr q, v => redirect Sum.inr none (b.trans q v)

def branch (g : View → Bool) (a b : Machine) : Machine where
  Q := Option (a.Q ⊕ b.Q)
  start := none
  trans
    | none, v => (some (some (if g v then .inl a.start else .inr b.start)), idle)
    | some (.inl q), v => redirect (fun p => some (.inl p)) none (a.trans q v)
    | some (.inr q), v => redirect (fun p => some (.inr p)) none (b.trans q v)

def loop (g : View → Bool) (a : Machine) : Machine where
  Q := Option a.Q
  start := none
  trans
    | none, v => (if g v then some (some a.start) else none, idle)
    | some q, v => redirect some (some none) (a.trans q v)

variable {a b : Machine} {g : View → Bool}

theorem Runs.seq (ha : a.Runs s t i) (hb : b.Runs t u j) : (a.seq b).Runs s u (i+j) := by
  have hb' := Executes.redirect_to (m' := a.seq b) hb Sum.inr none
    (fun _ _ => rfl) (.done u 0)
  rw [Nat.add_zero] at hb'
  exact Executes.redirect_to (m' := a.seq b) ha Sum.inl (some (.inr b.start))
    (fun _ _ => rfl) hb'

theorem Runs.yes (hg : g (observe s) = true) (ha : a.Runs s t i) :
    (branch g a b).Runs s t (i+1) := by
  have ha' := Executes.redirect_to (m' := branch g a b) ha (fun p => some (.inl p)) none
    (fun _ _ => rfl) (.done t 0)
  rw [Nat.add_zero] at ha'
  apply Executes.next
  simp only [step, branch, hg, if_true, perform_idle]
  exact ha'

theorem Runs.no (hg : g (observe s) = false) (hb : b.Runs s t i) :
    (branch g a b).Runs s t (i+1) := by
  have hb' := Executes.redirect_to (m' := branch g a b) hb (fun p => some (.inr p)) none
    (fun _ _ => rfl) (.done t 0)
  rw [Nat.add_zero] at hb'
  apply Executes.next
  simp only [step, branch, hg, Bool.false_eq_true, if_false, perform_idle]
  exact hb'

theorem loop_stop (hg : g (observe s) = false) (a : Machine) :
    (loop g a).Runs s s 1 := by
  apply Executes.next
  simp only [step, loop, hg, Bool.false_eq_true, if_false, perform_idle]
  exact .done _ _

theorem Runs.loop_go (hg : g (observe s) = true) (ha : a.Runs s t i)
    (hl : (loop g a).Runs t u j) : (loop g a).Runs s u (i+j+1) := by
  have ha' := Executes.redirect_to (m' := loop g a) ha some (some none)
    (fun _ _ => rfl) hl
  apply Executes.next
  simp only [step, loop, hg, if_true, perform_idle]
  exact ha'

end Machine

/-- A primitive implementation must preserve arbitrary suffixes and clean
up its temporary stacks. The exponent may depend on the instruction. -/
def Implements (p : Prim) : Prop :=
  ∃ m : Machine, ∃ d : ℕ, ∀ (x : Tree) (s a : Word),
    m.Runs (io (x.bits ++ s) a) (io ((p.act x).bits ++ s) a)
      ((x.width + (p.act x).width + 2)^d)

/-- The arithmetic tasks isolated from the compiler. -/
def Arithmetic : Prop := Implements .width ∧ ∀ op : Op, Implements (.op op)

end BinaryPT.StackVM

/- BinaryPT.SemanticsStack -/

/-!
# Copying and discarding self-delimiting binary words

The machine uses five binary stacks. Input and two destinations may
already have arbitrary contents. Scratch space consists of the remaining
subtree markers and a reversed buffer. A control state distinguishes
scanning from emitting. Neither transition uses a length or a tree oracle.
-/

namespace BinaryPT

namespace Scan

private theorem input_step (q : Scan) : q.input.length ≤ (step q).input.length + 2 := by
  rcases q with ⟨s, a, d⟩
  cases d with
  | nil => simp [step]
  | cons c d =>
    cases s with
    | nil => simp [step]
    | cons b s =>
      cases s with
      | nil => cases b <;> simp [step]
      | cons e s => cases b <;> cases e <;> simp [step]

private theorem input_bound (q : Scan) (j : ℕ) :
    q.input.length ≤ (step^[j] q).input.length + 2 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := input_step (step^[j] q)
    omega

private theorem stopped {q : Scan} (h : q.pending = []) : step q = q := by
  rcases q with ⟨s, a, d⟩
  change d = [] at h
  subst d
  simp [step]

/-- Testing the marker stack suffices for termination. It first empties
at exactly the width of the tree, independently of the unconsumed bits. -/
theorem pending_before (x : Tree) (s a : List Bool) {j : ℕ} (hj : j < x.width) :
    (step^[j] ⟨x.bits ++ s, a, [true]⟩).pending ≠ [] := by
  intro h
  let q : Scan := ⟨x.bits ++ s, a, [true]⟩
  have hs : step^[x.width] q = step^[j] q := by
    rw [← Nat.sub_add_cancel hj.le, Function.iterate_add_apply]
    exact Function.iterate_fixed (stopped h) _
  have hi := input_bound q j
  rw [← hs] at hi
  simp only [q, step_bits, Tree.bits_length, List.length_append] at hi
  omega

end Scan

inductive Transfer where
  | scan (q : Scan) (left right : List Bool)
  | emit (s buffer left right : List Bool)
  deriving Repr, DecidableEq

namespace Transfer

/-- The two fixed flags independently select the destination stacks.
Disabling both discards the tree. Empty emission buffers are absorbing. -/
def step (l r : Bool) : Transfer → Transfer
  | .scan q a b =>
    match q.pending with
    | [] => .emit q.input q.output a b
    | _ :: _ => .scan q.step a b
  | .emit s (x :: xs) a b =>
    .emit s xs (if l then x :: a else a) (if r then x :: b else b)
  | .emit s [] a b => .emit s [] a b

def start (s a b : List Bool) : Transfer := .scan ⟨s, [], [true]⟩ a b

private theorem scan_sim (l r : Bool) (x : Tree) (s a b : List Bool)
    {j : ℕ} (hj : j ≤ x.width) :
    (step l r)^[j] (start (x.bits ++ s) a b) =
      .scan (Scan.step^[j] ⟨x.bits ++ s, [], [true]⟩) a b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), Function.iterate_succ_apply']
    have h := Scan.pending_before x s [] hj
    rw [step]
    split
    · contradiction
    · rfl

private theorem emit_sim (l r : Bool) (s buffer a b : List Bool) :
    (step l r)^[buffer.length] (.emit s buffer a b) =
      .emit s [] (if l then buffer.reverse ++ a else a)
        (if r then buffer.reverse ++ b else b) := by
  induction buffer generalizing a b with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step, ih]
    cases l <;> cases r <;> simp

/-- After a scan, a single change of state and a reverse copy, the two
auxiliary stacks are empty. This estimate counts elementary transitions. -/
theorem run (l r : Bool) (x : Tree) (s a b : List Bool) :
    (step l r)^[3 * x.width + 1] (start (x.bits ++ s) a b) =
      .emit s [] (if l then x.bits ++ a else a) (if r then x.bits ++ b else b) := by
  have hn : 3 * x.width + 1 = (x.bits.reverse.length + 1) + x.width := by
    rw [List.length_reverse, Tree.bits_length]
    omega
  rw [hn, Function.iterate_add_apply, scan_sim l r x s a b (Nat.le_refl _),
    Scan.complete, Function.iterate_succ_apply, step, emit_sim, List.reverse_reverse]

theorem copy (x : Tree) (s a b : List Bool) :
    (step true true)^[3 * x.width + 1] (start (x.bits ++ s) a b) =
      .emit s [] (x.bits ++ a) (x.bits ++ b) :=
  run true true x s a b

theorem drop (x : Tree) (s a b : List Bool) :
    (step false false)^[3 * x.width + 1] (start (x.bits ++ s) a b) =
      .emit s [] a b :=
  run false false x s a b

/-- Pushing a fixed pair tag after a single transfer builds a new pair. -/
def joinStep : Transfer → Transfer
  | .emit s [] a b => .emit s [] (false :: true :: a) b
  | cfg => cfg

theorem join (x y : Tree) (s a b : List Bool) :
    joinStep ((step true false)^[3 * x.width + 1] (start (x.bits ++ s) (y.bits ++ a) b)) =
      .emit s [] ((Tree.pair x y).bits ++ a) b := by
  rw [run]
  simp only [joinStep, Tree.bits, if_true, Bool.false_eq_true, if_false, List.cons_append,
    List.append_assoc]

theorem control_budget (x y z : Tree) :
    (3 * x.width + 1) + (3 * y.width + 1) + (3 * z.width + 1) + 1 ≤
      Prog.controlCost x y z := by
  unfold Prog.controlCost
  omega

end Transfer
end BinaryPT

/- BinaryPT.SemanticsTransfer -/

/-!
# Tree operations implemented by the finite-control machine

The scanner and the reverse copy use one test and one local edit per
iteration. All routines below count both. The pending stack supplies the
stopping condition, independently of the data underneath the tree.
-/

namespace BinaryPT.StackVM

def Bank.flip {α : Type} (s : Bank α) : Bank α :=
  ⟨s.aux, s.main, s.buffer, s.marks, s.work⟩

namespace Machine

/-- Execute a routine with the two caller stacks interchanged. -/
def flip (m : Machine) : Machine where
  Q := m.Q
  start := m.start
  trans q v :=
    let p := m.trans q v.flip
    (p.1, p.2.flip)

variable {m : Machine} {g : View → Bool} {s t : Store} {i : ℕ}

theorem Executes.flip {c : m.State} (h : m.Executes c t i) :
    m.flip.Executes (c.1, c.2.flip) t.flip i := by
  induction h with
  | done => exact .done _ _
  | next _ ih => exact .next ih

theorem Runs.flip (h : m.Runs s t i) : m.flip.Runs s.flip t.flip i := Executes.flip h

/-- A loop invariant with a uniform per-body time bound. -/
theorem loop_series (xs : ℕ → Store) (n : ℕ)
    (hg : ∀ j < n, g (observe (xs j)) = true)
    (hb : ∀ j < n, m.Runs (xs j) (xs (j+1)) i)
    (he : g (observe (xs n)) = false) :
    (loop g m).Runs (xs 0) (xs n) (n * (i + 1) + 1) := by
  induction n generalizing xs with
  | zero =>
    rw [Nat.zero_mul]
    exact loop_stop he _
  | succ n ih =>
    have h := ih (fun j => xs (j+1)) (fun j hj => hg (j+1) (by omega))
      (fun j hj => hb (j+1) (by omega)) he
    have r := Runs.loop_go (hg 0 (Nat.succ_pos _)) (hb 0 (Nat.succ_pos _)) h
    rw [Nat.succ_mul]
    exact r.mono (by omega)

end Machine

open Machine

def scanStore (q : Scan) (a : Word) : Store := ⟨q.input, a, q.output, q.pending, fun _ => []⟩

def scanEdit (v : View) : Action :=
  match v.main with
  | (some false, some false) =>
    { idle with main := .pop₂, buffer := .push₂ false false, marks := .pop }
  | (some false, some true) =>
    { idle with main := .pop₂, buffer := .push₂ true false, marks := .push true }
  | (some true, some b) =>
    { idle with main := .pop₂, buffer := .push₂ b true }
  | _ => idle

def scanning (v : View) : Bool := v.marks.1.isSome

def scanLoop : Machine := loop scanning (atom scanEdit)

theorem scan_atom (q : Scan) (a : Word) (h : q.pending ≠ []) :
    (atom scanEdit).Runs (scanStore q a) (scanStore q.step a) 1 := by
  suffices perform (scanStore q a) (scanEdit (observe (scanStore q a))) = scanStore q.step a by
    rw [← this]
    exact atom_runs _ _
  rcases q with ⟨s, acc, d⟩
  cases d with
  | nil => exact (h rfl).elim
  | cons c d =>
    cases s with
    | nil => rfl
    | cons b s =>
      cases s with
      | nil => cases b <;> rfl
      | cons e s => cases b <;> cases e <;> rfl

theorem scan_loop (x : Tree) (s a : Word) :
    scanLoop.Runs (scanStore ⟨x.bits ++ s, [], [true]⟩ a)
      (scanStore ⟨s, x.bits.reverse, []⟩ a) (x.width * 2 + 1) := by
  let q : Scan := ⟨x.bits ++ s, [], [true]⟩
  let qs := fun j => Scan.step^[j] q
  have hlast : qs x.width = ⟨s, x.bits.reverse, []⟩ := Scan.complete x s
  have hg (j : ℕ) (hj : j < x.width) : scanning (observe (scanStore (qs j) a)) = true := by
    have hm : (qs j).pending ≠ [] := Scan.pending_before x s [] hj
    change (qs j).pending.head?.isSome = true
    cases he : (qs j).pending with
    | nil => exact (hm he).elim
    | cons => rfl
  have hb (j : ℕ) (hj : j < x.width) :
      (atom scanEdit).Runs (scanStore (qs j) a) (scanStore (qs (j+1)) a) 1 := by
    rw [show qs (j+1) = Scan.step (qs j) from Function.iterate_succ_apply' _ _ _]
    exact scan_atom _ _ (Scan.pending_before x s [] hj)
  have he : scanning (observe (scanStore (qs x.width) a)) = false := by rw [hlast]; rfl
  have hr := loop_series (fun j => scanStore (qs j) a) x.width hg hb he
  rw [hlast] at hr
  exact hr

def emitEdit (l r : Bool) (v : View) : Action :=
  match v.buffer.1 with
  | some b => { idle with main := if l then .push b else .keep,
                           aux := if r then .push b else .keep, buffer := .pop }
  | none => idle

def emitting (v : View) : Bool := v.buffer.1.isSome

def emitLoop (l r : Bool) : Machine := loop emitting (atom (emitEdit l r))

theorem emit_loop (l r : Bool) (buf s a : Word) :
    (emitLoop l r).Runs (scanStore ⟨s, buf, []⟩ a)
      (io (if l then buf.reverse ++ s else s) (if r then buf.reverse ++ a else a))
      (buf.length * 2 + 1) := by
  induction buf generalizing s a with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, ite_self, List.length_nil]
    exact loop_stop (g := emitting) rfl _
  | cons b buf ih =>
    let u := if l then b :: s else s
    let v := if r then b :: a else a
    have hstep : (atom (emitEdit l r)).Runs (scanStore ⟨s, b :: buf, []⟩ a)
        (scanStore ⟨u, buf, []⟩ v) 1 := by
      cases l <;> cases r <;> exact atom_runs _ _
    have h := Runs.loop_go (g := emitting) rfl hstep (ih u v)
    have ht : (1 + (buf.length * 2 + 1)) + 1 = (b :: buf).length * 2 + 1 := by
      rw [List.length_cons]
      omega
    rw [ht] at h
    cases l <;> cases r <;> simpa [u, v, emitLoop] using h

def primeScan : Machine := atom (fun _ => { idle with marks := .push true })

/-- Move the first tree on the main stack to the selected destinations. -/
def transfer (l r : Bool) : Machine := primeScan.seq (scanLoop.seq (emitLoop l r))

def moveCost (x : Tree) : ℕ := 6 * x.width + 3

theorem transfer_runs (l r : Bool) (x : Tree) (s a : Word) :
    (transfer l r).Runs (io (x.bits ++ s) a)
      (io (if l then x.bits ++ s else s) (if r then x.bits ++ a else a)) (moveCost x) := by
  have hstart : primeScan.Runs (io (x.bits ++ s) a)
      (scanStore ⟨x.bits ++ s, [], [true]⟩ a) 1 :=
    atom_runs (fun _ => { idle with marks := .push true }) _
  have hem := emit_loop l r x.bits.reverse s a
  rw [List.reverse_reverse, List.length_reverse, Tree.bits_length] at hem
  exact (hstart.seq ((scan_loop x s a).seq hem)).mono (by unfold moveCost; omega)

def duplicate : Machine := transfer true true
def discard : Machine := transfer false false
def stash : Machine := transfer false true
def restore : Machine := stash.flip

theorem duplicate_runs (x : Tree) (s a : Word) :
    duplicate.Runs (io (x.bits ++ s) a) (io (x.bits ++ s) (x.bits ++ a)) (moveCost x) :=
  transfer_runs true true x s a

theorem discard_runs (x : Tree) (s a : Word) :
    discard.Runs (io (x.bits ++ s) a) (io s a) (moveCost x) :=
  transfer_runs false false x s a

theorem stash_runs (x : Tree) (s a : Word) :
    stash.Runs (io (x.bits ++ s) a) (io s (x.bits ++ a)) (moveCost x) :=
  transfer_runs false true x s a

theorem restore_runs (x : Tree) (s a : Word) :
    restore.Runs (io s (x.bits ++ a)) (io (x.bits ++ s) a) (moveCost x) :=
  (stash_runs x a s).flip

def pairTag : Machine := atom (fun _ => { idle with main := .push₂ false true })
def unpairTag : Machine := atom (fun _ => { idle with main := .pop₂ })

theorem pairTag_runs (x y : Tree) (s a : Word) :
    pairTag.Runs (io (x.bits ++ (y.bits ++ s)) a) (io ((Tree.pair x y).bits ++ s) a) 1 := by
  simp only [Tree.bits, List.cons_append, List.append_assoc]
  exact atom_runs (fun _ => { idle with main := .push₂ false true }) _

theorem unpairTag_runs (x y : Tree) (s a : Word) :
    unpairTag.Runs (io ((Tree.pair x y).bits ++ s) a) (io (x.bits ++ (y.bits ++ s)) a) 1 := by
  simp only [Tree.bits, List.cons_append, List.append_assoc]
  exact atom_runs (fun _ => { idle with main := .pop₂ }) _

def pushWord : Word → Machine
  | [] => atom (fun _ => idle)
  | b :: bs => (pushWord bs).seq (atom (fun _ => { idle with main := .push b }))

theorem pushWord_runs (w s a : Word) :
    (pushWord w).Runs (io s a) (io (w ++ s) a) (w.length + 1) := by
  induction w with
  | nil => exact atom_runs (fun _ => idle) _
  | cons b bs ih =>
    exact ih.seq (atom_runs (fun _ => { idle with main := .push b }) _)

end BinaryPT.StackVM

/- BinaryPT.SemanticsCompiled -/

/-!
# Compiling tree programs into finite-control stack machines

Compilation preserves all stack suffixes. Bounds concern the number of
local machine transitions. The compiled machine is fixed for all inputs
and all certificates, including those with distinct resource caps.
-/

namespace BinaryPT.StackVM

/-- An ordinary polynomial upper bound in the common trace cap. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ n, f n ≤ (n + 2)^d

namespace PolyBound

variable {f g : ℕ → ℕ}

theorem cap (d : ℕ) : PolyBound (fun n => (n+2)^d) := ⟨d, fun _ => le_rfl⟩

theorem const (k : ℕ) : PolyBound (fun _ => k) :=
  ⟨k.size, fun n => (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem id : PolyBound (fun n => n) :=
  ⟨1, fun n => by rw [pow_one]; exact Nat.le_add_right _ 2⟩

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun n => ?_⟩
  have h₁ := (ha n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left a b))
  have h₂ := (hb n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right a b))
  rw [Nat.pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans
    ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun n => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (ha n) (hb n)

theorem pow (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * k, fun n => ?_⟩
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (ha n) _

theorem move : PolyBound (fun n => 6 * n + 3) := ((const 6).mul id).add (const 3)

end PolyBound

/-- The machine works on a complete tree at the head of the main stack.
No timing information is given to it. -/
def Compiled (p : Prog) : Prop :=
  ∃ m : Machine, ∃ d : ℕ, ∀ {B : ℕ} {x y : Tree}, Run B p x y → ∀ s a : Word,
    m.Runs (io (x.bits ++ s) a) (io (y.bits ++ s) a) ((B + 2)^d)

def truth (v : View) : Bool := v.main.1 == some true

theorem truth_one (s a : Word) : truth (observe (io ((Tree.num 1).bits ++ s) a)) = true :=
  rfl

theorem truth_zero (s a : Word) : truth (observe (io ((Tree.num 0).bits ++ s) a)) = false :=
  rfl

/-- Preserve the original argument during a guard computation. -/
def test (c : Machine) : Machine := duplicate.seq c

def reset : Machine := discard.seq restore

theorem reset_runs (x y : Tree) (s a : Word) :
    reset.Runs (io (y.bits ++ s) (x.bits ++ a)) (io (x.bits ++ s) a)
      (moveCost y + moveCost x) :=
  (discard_runs y s (x.bits ++ a)).seq (restore_runs x s a)

namespace Compiled

variable {a b c : Prog}

theorem build {m : Machine} {f : ℕ → ℕ} (hf : PolyBound f)
    (hr : ∀ {B : ℕ} {x y : Tree}, Run B a x y → ∀ s u : Word,
      m.Runs (io (x.bits ++ s) u) (io (y.bits ++ s) u) (f B)) : Compiled a := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨m, d, fun h s u => (hr h s u).mono (hd _)⟩

theorem prim {p : Prim} (h : Implements p) : Compiled (.prim p) := by
  obtain ⟨m, d, hm⟩ := h
  refine build (m := m) (((PolyBound.id.add .id).add (.const 2)).pow d) ?_
  intro B x y h s u
  cases h with
  | prim _ hx hy =>
    exact (hm x s u).mono (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add hx hy) 2) _)

theorem seq (ha : Compiled a) (hb : Compiled b) : Compiled (.seq a b) := by
  obtain ⟨ma, da, ha⟩ := ha
  obtain ⟨mb, db, hb⟩ := hb
  refine build (m := ma.seq mb) ((PolyBound.cap da).add (.cap db)) ?_
  intro B x y h s u
  cases h with
  | seq h₁ h₂ => exact (ha h₁ s u).seq (hb h₂ s u)

/-- The second component is computed first. Restoring the input above it
allows the first component to be computed in its final stack position. -/
theorem pair (ha : Compiled a) (hb : Compiled b) : Compiled (.pair a b) := by
  obtain ⟨ma, da, ha⟩ := ha
  obtain ⟨mb, db, hb⟩ := hb
  refine build (m := duplicate.seq (mb.seq (restore.seq (ma.seq pairTag))))
    (PolyBound.move.add ((PolyBound.cap db).add
      (PolyBound.move.add ((PolyBound.cap da).add (.const 1))))) ?_
  intro B x y h s u
  cases h with
  | @pair _ y z _ _ h₁ h₂ _ =>
    have hx := h₁.inputWidth
    have hr := (duplicate_runs x s u).seq ((hb h₂ s (x.bits ++ u)).seq
      ((restore_runs x (z.bits ++ s) u).seq
        ((ha h₁ (z.bits ++ s) u).seq (pairTag_runs y z s u))))
    exact hr.mono (by unfold moveCost; omega)

theorem branch (hc : Compiled c) (ha : Compiled a) (hb : Compiled b) :
    Compiled (.branch c a b) := by
  obtain ⟨mc, dc, hc⟩ := hc
  obtain ⟨ma, da, ha⟩ := ha
  obtain ⟨mb, db, hb⟩ := hb
  refine build (m := (test mc).seq (Machine.branch truth (reset.seq ma) (reset.seq mb)))
    ((PolyBound.move.add (.cap dc)).add
      (((PolyBound.move.add .move).add ((PolyBound.cap da).add (.cap db))).add (.const 1))) ?_
  intro B x y h s u
  cases h with
  | yes h₁ h₂ =>
    have hx := h₁.inputWidth
    have hg := h₁.out
    have hr := ((duplicate_runs x s u).seq (hc h₁ s (x.bits ++ u))).seq
      (Machine.Runs.yes (b := reset.seq mb) (truth_one s (x.bits ++ u))
        ((reset_runs x (.num 1) s u).seq (ha h₂ s u)))
    exact hr.mono (by unfold moveCost; omega)
  | no h₁ h₂ =>
    have hx := h₁.inputWidth
    have hg := h₁.out
    have hr := ((duplicate_runs x s u).seq (hc h₁ s (x.bits ++ u))).seq
      (Machine.Runs.no (a := reset.seq ma) (truth_zero s (x.bits ++ u))
        ((reset_runs x (.num 0) s u).seq (hb h₂ s u)))
    exact hr.mono (by unfold moveCost; omega)

end Compiled
end BinaryPT.StackVM

/- BinaryPT.SemanticsPrim -/

/-!
# Structural primitive instructions on binary stacks

A projection on a leaf returns the encoding of zero. The projection
routines handle this case explicitly. Literal bits are part of the
program's finite control.
-/

namespace BinaryPT.StackVM

open Machine

def pairHead (v : View) : Bool := v.main == (some false, some true)

theorem pairHead_pair (x y : Tree) (s a : Word) :
    pairHead (observe (io ((Tree.pair x y).bits ++ s) a)) = true := rfl

theorem pairHead_num (n : ℕ) (s a : Word) :
    pairHead (observe (io ((Tree.num n).bits ++ s) a)) = false := by
  rw [Tree.bits]
  cases n.bits <;> rfl

def replaceTree (y : Tree) : Machine := discard.seq (pushWord y.bits)

theorem replaceTree_runs (x y : Tree) (s a : Word) :
    (replaceTree y).Runs (io (x.bits ++ s) a) (io (y.bits ++ s) a)
      (moveCost x + (2 * y.width + 1)) := by
  rw [← Tree.bits_length]
  exact (discard_runs x s a).seq (pushWord_runs _ _ _)

def projectLeft : Machine :=
  branch pairHead (unpairTag.seq (stash.seq (discard.seq restore))) (replaceTree (.num 0))

def projectRight : Machine :=
  branch pairHead (unpairTag.seq discard) (replaceTree (.num 0))

def pairCheck : Machine :=
  branch pairHead (replaceTree (.num 1)) (replaceTree (.num 0))

namespace Implements

/-- Linear primitive implementations fit the input-output convention even
at the smallest encodings. -/
theorem linear {p : Prim} {m : Machine} (h : ∀ (x : Tree) (s a : Word),
    m.Runs (io (x.bits ++ s) a) (io ((p.act x).bits ++ s) a)
      (64 * (x.width + (p.act x).width + 2))) : Implements p := by
  refine ⟨m, 7, fun x s a => (h x s a).mono ?_⟩
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (show 2^6 ≤ _ from Nat.pow_le_pow_left (by omega) _)

theorem copy : Implements .copy := by
  refine linear (m := atom (fun _ => idle)) ?_
  intro x s a
  exact (atom_runs (fun _ => idle) _).mono (by omega)

theorem lit (y : Tree) : Implements (.lit y) := by
  refine linear (m := replaceTree y) ?_
  intro x s a
  exact (replaceTree_runs x y s a).mono (by simp only [Prim.act, moveCost]; omega)

theorem left : Implements .left := by
  refine linear (m := projectLeft) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := unpairTag.seq (stash.seq (discard.seq restore)))
      (pairHead_num n s a) (replaceTree_runs (.num n) (.num 0) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_zero]; omega)
  · have h := Runs.yes (b := replaceTree (.num 0)) (pairHead_pair x y s a)
      ((unpairTag_runs x y s a).seq ((stash_runs x (y.bits ++ s) a).seq
        ((discard_runs y s (x.bits ++ a)).seq (restore_runs x s a))))
    exact h.mono (by simp only [moveCost, Tree.width]; omega)

theorem right : Implements .right := by
  refine linear (m := projectRight) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := unpairTag.seq discard) (pairHead_num n s a)
      (replaceTree_runs (.num n) (.num 0) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_zero]; omega)
  · have h := Runs.yes (b := replaceTree (.num 0)) (pairHead_pair x y s a)
      ((unpairTag_runs x y s a).seq (discard_runs x (y.bits ++ s) a))
    exact h.mono (by simp only [moveCost, Tree.width]; omega)

theorem isPair : Implements .isPair := by
  refine linear (m := pairCheck) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := replaceTree (.num 1)) (pairHead_num n s a)
      (replaceTree_runs (.num n) (.num 0) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_zero]; omega)
  · have h := Runs.yes (b := replaceTree (.num 0)) (pairHead_pair x y s a)
      (replaceTree_runs (.pair x y) (.num 1) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_one]; omega)

end Implements
end BinaryPT.StackVM

/- BinaryPT.SemanticsEq -/

/-!
# Equality by simultaneous binary-stack pops

The two subtrees are isolated in reverse order on two private stacks.
The finite control remembers whether the portions already popped agree.
A missing bit opposite a present bit counts as a mismatch. Reaching the
ends of both stacks triggers emission of the resulting boolean.
-/

namespace BinaryPT.StackVM.Equality

open Machine

def slot (w : Word) (i : Fin 64) : Word := if i = 0 then w else []
def write (e : Edit) (i : Fin 64) : Edit := if i = 0 then e else .keep

theorem slot_nil : slot [] = fun _ => [] := by funext i; simp [slot]

theorem write_slot (e : Edit) (w : Word) :
    (fun i => (write e i).apply (slot w i)) = slot (e.apply w) := by
  funext i
  by_cases h : i = 0 <;> simp [write, slot, h, Edit.apply]

def bank (s a u v : Word) : Store := ⟨s, a, u, [], slot v⟩

theorem bank_empty (s a : Word) : bank s a [] [] = io s a := by rw [bank, slot_nil]; rfl

def layout (first : Bool) (q : Scan) (a w : Word) : Store :=
  ⟨q.input, a, if first then q.output else w, q.pending, slot (if first then w else q.output)⟩

def scan (first : Bool) (v : View) : Action :=
  let e := scanEdit v
  if first then e else { e with buffer := .keep, work := write e.buffer }

def extract (first : Bool) : Machine := primeScan.seq (loop scanning (atom (scan first)))

theorem scan_step (first : Bool) (q : Scan) (a w : Word) (h : q.pending ≠ []) :
    (atom (scan first)).Runs (layout first q a w) (layout first q.step a w) 1 := by
  suffices perform (layout first q a w) (scan first (observe (layout first q a w))) =
      layout first q.step a w by
    rw [← this]
    exact atom_runs _ _
  cases first
  · simp only [scan, Bool.false_eq_true, if_false, perform, layout, write_slot]
    rcases q with ⟨s, acc, d⟩
    cases d with
    | nil => exact (h rfl).elim
    | cons c d =>
      cases s with
      | nil => rfl
      | cons b s =>
        cases s with
        | nil => cases b <;> rfl
        | cons e s => cases b <;> cases e <;> rfl
  · rcases q with ⟨s, acc, d⟩
    cases d with
    | nil => exact (h rfl).elim
    | cons c d =>
      cases s with
      | nil => rfl
      | cons b s =>
        cases s with
        | nil => cases b <;> rfl
        | cons e s => cases b <;> cases e <;> rfl

theorem extract_runs (first : Bool) (x : Tree) (s a w : Word) :
    (extract first).Runs (layout first ⟨x.bits ++ s, [], []⟩ a w)
      (layout first ⟨s, x.bits.reverse, []⟩ a w) (1 + (x.width * 2 + 1)) := by
  let q : Scan := ⟨x.bits ++ s, [], [true]⟩
  let qs := fun j => Scan.step^[j] q
  have hstart : primeScan.Runs (layout first ⟨x.bits ++ s, [], []⟩ a w)
      (layout first (qs 0) a w) 1 :=
    atom_runs (fun _ => { idle with marks := .push true }) _
  have hlast : qs x.width = ⟨s, x.bits.reverse, []⟩ := Scan.complete x s
  have hg (j : ℕ) (hj : j < x.width) :
      scanning (observe (layout first (qs j) a w)) = true := by
    have hm : (qs j).pending ≠ [] := Scan.pending_before x s [] hj
    change (qs j).pending.head?.isSome = true
    cases he : (qs j).pending with
    | nil => exact (hm he).elim
    | cons => rfl
  have hb (j : ℕ) (hj : j < x.width) :
      (atom (scan first)).Runs (layout first (qs j) a w) (layout first (qs (j+1)) a w) 1 := by
    rw [show qs (j+1) = Scan.step (qs j) from Function.iterate_succ_apply' _ _ _]
    exact scan_step _ _ _ _ (Scan.pending_before x s [] hj)
  have he : scanning (observe (layout first (qs x.width) a w)) = false := by rw [hlast]; rfl
  have hr := loop_series (fun j => layout first (qs j) a w) x.width hg hb he
  rw [hlast] at hr
  exact hstart.seq hr

def popBoth : Action := { idle with buffer := .pop, work := write .pop }

/-- The optional inner state is an equality flag. A final additional
transition prefixes the digit token of one to its number terminator. -/
def compareBits : Machine where
  Q := Option Bool
  start := some true
  trans
    | none, _ => (none, { idle with main := .push₂ true true })
    | some b, v =>
      if v.buffer.1.isSome || (v.work 0).1.isSome then
        (some (some (b && decide (v.buffer.1 = (v.work 0).1))), popBoth)
      else (if b then some none else none, { idle with main := .push₂ false false })

theorem popBoth_step (s a u v : Word) (b : Bool)
    (h : u.head?.isSome || v.head?.isSome) :
    compareBits.step (some (some b), bank s a u v) =
      (some (some (b && decide (u.head? = v.head?))), bank s a u.tail v.tail) := by
  have e : perform (bank s a u v) popBoth = bank s a u.tail v.tail := by
    simp only [perform, bank, popBoth, write_slot]
    rfl
  change ((if u.head?.isSome || v.head?.isSome then
      (some (some (b && decide (u.head? = v.head?))), popBoth)
    else (if b then some none else none, { idle with main := .push₂ false false })).1,
    perform (bank s a u v) (if u.head?.isSome || v.head?.isSome then
      (some (some (b && decide (u.head? = v.head?))), popBoth)
    else (if b then some none else none, { idle with main := .push₂ false false })).2) = _
  rw [if_pos h, e]

theorem compare_empty (s a : Word) (b : Bool) :
    compareBits.Executes (some (some b), bank s a [] [])
      (io ((Tree.num b.toNat).bits ++ s) a) 2 := by
  rw [bank_empty]
  cases b
  · exact .next (.done _ _)
  · exact .next (.next (.done _ _))

theorem compare_bound (n : ℕ) (s a u v : Word) (b : Bool) (h : u.length + v.length ≤ n) :
    compareBits.Executes (some (some b), bank s a u v)
      (io ((Tree.num (b && decide (u = v)).toNat).bits ++ s) a) (n+2) := by
  induction n generalizing u v b with
  | zero =>
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst u v
    simpa using compare_empty s a b
  | succ n ih =>
    by_cases hn : u.head?.isSome || v.head?.isSome
    · apply Executes.next
      rw [popBoth_step s a u v b hn]
      have ht : u.tail.length + v.tail.length ≤ n := by
        cases u <;> cases v <;> simp_all only [List.head?_nil, Option.isSome_none,
          Bool.or_self, Bool.false_eq_true, List.tail_nil, List.tail_cons, List.length_nil,
          List.length_cons] <;> omega
      have he : (b && decide (u = v)) =
          ((b && decide (u.head? = v.head?)) && decide (u.tail = v.tail)) := by
        cases u <;> cases v <;> simp [Bool.and_assoc]
        rfl
      rw [he]
      exact ih _ _ _ ht
    · have hu : u = [] := by cases u <;> simp_all
      have hv : v = [] := by cases v <;> simp_all
      subst u v
      simpa using (compare_empty s a b).mono (show 2 ≤ n + 1 + 2 by omega)

theorem compare_runs (x y : Tree) (s a : Word) :
    compareBits.Runs (bank s a x.bits.reverse y.bits.reverse)
      (io ((Tree.num (decide (x = y)).toNat).bits ++ s) a) (2*x.width + 2*y.width + 2) := by
  have h := compare_bound (2*x.width + 2*y.width) s a x.bits.reverse y.bits.reverse true
    (by rw [List.length_reverse, List.length_reverse, Tree.bits_length, Tree.bits_length])
  have he : x.bits.reverse = y.bits.reverse ↔ x = y := by
    constructor
    · intro h
      apply Tree.bits_injective
      simpa using congrArg List.reverse h
    · rintro rfl; rfl
  simp only [he, Bool.true_and] at h
  exact h

def onPairs : Machine :=
  unpairTag.seq ((extract true).seq ((extract false).seq compareBits))

theorem onPairs_runs (x y : Tree) (s a : Word) :
    onPairs.Runs (io ((Tree.pair x y).bits ++ s) a)
      (io ((Tree.num (decide (x = y)).toNat).bits ++ s) a)
      (1 + ((1 + (x.width * 2 + 1)) + ((1 + (y.width * 2 + 1)) +
        (2*x.width + 2*y.width + 2)))) := by
  have h₁ := extract_runs true x (y.bits ++ s) a []
  have h₂ := extract_runs false y s a x.bits.reverse
  have h₀ := unpairTag_runs x y s a
  rw [← bank_empty (x.bits ++ (y.bits ++ s)) a] at h₀
  exact h₀.seq (h₁.seq (h₂.seq (compare_runs x y s a)))

end BinaryPT.StackVM.Equality

namespace BinaryPT.StackVM

open Machine

theorem Implements.eq : Implements .eq := by
  refine Implements.linear (m := branch pairHead Equality.onPairs (replaceTree (.num 1))) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := Equality.onPairs) (pairHead_num n s a)
      (replaceTree_runs (.num n) (.num 1) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_one]; omega)
  · have h := Runs.yes (b := replaceTree (.num 1)) (pairHead_pair x y s a)
      (Equality.onPairs_runs x y s a)
    exact h.mono (by simp only [Tree.width]; omega)

end BinaryPT.StackVM

/- BinaryPT.SemanticsFrame -/

/-!
# Fixed tree programs for a loop iteration

The frame contains the permanent pair of input and limit and the
changing pair of index and state. The tests and updates reuse compiled
tree programs. The only arithmetic needed here is addition and strict
comparison. No transition looks up a previously computed state.
-/

namespace BinaryPT.StackVM.Frame

def data (x : Tree) (n j : ℕ) (s : Tree) : Tree :=
  .pair (.pair x (.num n)) (.pair (.num j) s)

def start (c a : Prog) : Prog :=
  .pair (.pair (.prim .copy) c) (.pair (.prim (.lit (.num 0))) a)

def index : Prog := .seq (.prim .right) (.prim .left)
def limit : Prog := .seq (.prim .left) (.prim .right)
def arg : Prog := .pair (.seq (.prim .left) (.prim .left)) (.prim .right)

def check : Prog := .seq (.pair index limit) (.prim (.op .lt))

def increment : Prog := .seq (.pair index (.prim (.lit (.num 1)))) (.prim (.op .add))

def update (b : Prog) : Prog :=
  .pair (.prim .left) (.pair increment (.seq arg b))

def finish : Prog := .seq (.prim .right) (.prim .right)

theorem compiled_start {c a : Prog} (hc : Compiled c) (ha : Compiled a) :
    Compiled (start c a) :=
  .pair (.pair (.prim .copy) hc) (.pair (.prim (.lit _)) ha)

theorem compiled_index : Compiled index := .seq (.prim .right) (.prim .left)

theorem compiled_check (hlt : Implements (.op .lt)) : Compiled check :=
  .seq (.pair compiled_index (.seq (.prim .left) (.prim .right))) (.prim hlt)

theorem compiled_update {b : Prog} (hb : Compiled b) (hadd : Implements (.op .add)) :
    Compiled (update b) :=
  .pair (.prim .left) (.pair
    (.seq (.pair compiled_index (.prim (.lit _))) (.prim hadd))
    (.seq (.pair (.seq (.prim .left) (.prim .left)) (.prim .right)) hb))

theorem compiled_finish : Compiled finish := .seq (.prim .right) (.prim .right)

/-- The original cap covers the two invariant fields and the state.
The index has at most as many digits as the loop limit. -/
def cap (B : ℕ) : ℕ := 8 * B + 8

theorem poly_cap : PolyBound cap :=
  ((PolyBound.const 8).mul .id).add (.const 8)

variable {B n j : ℕ} {x s t : Tree} {c a b : Prog}

theorem le_cap (B : ℕ) : B ≤ cap B := by unfold cap; omega

theorem data_width (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hj : j ≤ n) (hs : s.width ≤ B) : (data x n j s).width ≤ cap B := by
  have hj' := Nat.size_le_size hj
  simp only [data, Tree.width, cap] at hn ⊢
  omega

private theorem left_run {C : ℕ} {y z : Tree} (h : (Tree.pair y z).width ≤ C) :
    Run C (.prim .left) (.pair y z) y := by
  refine .prim .left h ?_
  change y.width ≤ C
  rw [Tree.width] at h
  omega

private theorem right_run {C : ℕ} {y z : Tree} (h : (Tree.pair y z).width ≤ C) :
    Run C (.prim .right) (.pair y z) z := by
  refine .prim .right h ?_
  change z.width ≤ C
  rw [Tree.width] at h
  omega

theorem start_run (hc : Run B c x (.num n)) (ha : Run B a x s) :
    Run (cap B) (start c a) x (data x n 0 s) := by
  have h := data_width hc.inputWidth hc.out (Nat.zero_le n) ha.out
  have hx := hc.inputWidth.trans (le_cap B)
  exact .pair (.pair (.prim .copy hx hx) (hc.mono (le_cap B)) (left_run h).out)
    (.pair (.prim (.lit (.num 0)) hx (left_run (right_run h).out).out)
      (ha.mono (le_cap B)) (right_run h).out) h

theorem check_run (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hj : j ≤ n) (hs : s.width ≤ B) :
    Run (cap B) check (data x n j s) (.num (decide (j < n)).toNat) := by
  have h := data_width hx hn hj hs
  have hpair : (Tree.pair (.num j) (.num n)).width ≤ cap B := by
    have := Nat.size_le_size hj
    simp only [Tree.width, cap] at hn ⊢
    omega
  have hbool : (Tree.num (decide (j < n)).toNat).width ≤ cap B := by
    cases decide (j < n) <;> simp [Tree.width, cap]
  exact .seq (.pair (.seq (right_run h) (left_run (right_run h).out))
      (.seq (left_run h) (right_run (left_run h).out)) hpair)
    (.prim (.op .lt) hpair hbool)

theorem update_run (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hj : j < n) (hs : s.width ≤ B)
    (hb : Run B b (.pair x (.pair (.num j) s)) t) :
    Run (cap B) (update b) (data x n j s) (data x n (j+1) t) := by
  have h := data_width hx hn hj.le hs
  have h' := data_width hx hn hj hb.out
  have hi : (Tree.pair (.num j) (.num 1)).width ≤ cap B := by
    have := Nat.size_le_size hj.le
    simp only [Tree.width, cap, Nat.size_one] at hn ⊢
    omega
  have hinc : Run (cap B) increment (data x n j s) (.num (j+1)) :=
    .seq (.pair (.seq (right_run h) (left_run (right_run h).out))
        (.prim (.lit (.num 1)) h (right_run hi).out) hi)
      (.prim (.op .add) hi (left_run (right_run h').out).out)
  have harg : Run (cap B) arg (data x n j s) (.pair x (.pair (.num j) s)) :=
    .pair (.seq (left_run h) (left_run (left_run h).out)) (right_run h)
      (hb.inputWidth.trans (le_cap B))
  exact .pair (left_run h)
    (.pair hinc (.seq harg (hb.mono (le_cap B))) (right_run h').out) h'

theorem finish_run (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hs : s.width ≤ B) : Run (cap B) finish (data x n n s) s := by
  have h := data_width hx hn (le_refl n) hs
  exact .seq (right_run h) (right_run (right_run h).out)

end BinaryPT.StackVM.Frame

/- BinaryPT.SemanticsLoop -/

/-!
# Compiling bounded loops

The compiled guard puts a boolean on the main stack and keeps the
current frame on the auxiliary stack. A successful guard restores that
frame, updates it once, and computes the next guard. A failing guard
restores the final frame and extracts its state. The control loop reads
the actual guard bit. The length of the trace is used only in the proof.
-/

namespace BinaryPT.StackVM

namespace Frame

def cost (d B : ℕ) : ℕ := (cap B + 2)^d

def move (B : ℕ) : ℕ := 6 * cap B + 3

theorem poly_cost (d : ℕ) : PolyBound (cost d) :=
  (poly_cap.add (.const 2)).pow d

theorem poly_move : PolyBound move :=
  ((PolyBound.const 6).mul poly_cap).add (.const 3)

theorem move_le {x : Tree} {B : ℕ} (hx : x.width ≤ cap B) : moveCost x ≤ move B :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _

def body (mu mg : Machine) : Machine := reset.seq (mu.seq (test mg))

def compile (ms mg mu mf : Machine) : Machine :=
  (ms.seq (test mg)).seq ((Machine.loop truth (body mu mg)).seq (reset.seq mf))

end Frame

open Frame

/-- The only additional primitive implementations used for compiling a
loop are binary addition and comparison. -/
theorem Compiled.loop {c a b : Prog} (hc : Compiled c) (ha : Compiled a) (hb : Compiled b)
    (hadd : Implements (.op .add)) (hlt : Implements (.op .lt)) :
    Compiled (.loop c a b) := by
  obtain ⟨ms, ds, hs⟩ := compiled_start hc ha
  obtain ⟨mg, dg, hg⟩ := compiled_check hlt
  obtain ⟨mu, du, hu⟩ := compiled_update hb hadd
  obtain ⟨mf, df, hf⟩ := compiled_finish
  have ptest := poly_move.add (poly_cost dg)
  have preset := poly_move.add poly_move
  have pbody := preset.add ((poly_cost du).add ptest)
  have ploop := (PolyBound.id.mul (pbody.add (.const 1))).add (.const 1)
  refine build (m := compile ms mg mu mf)
    (((poly_cost ds).add ptest).add (ploop.add (preset.add (poly_cost df)))) ?_
  intro B x y h s a'
  cases h with
  | @loop _ _ _ _ n st hcount hn hinit hbody =>
    let fr := fun j => data x n j (st j)
    let flag := fun j => Tree.num (decide (j < n)).toNat
    let states := fun j => io ((flag j).bits ++ s) ((fr j).bits ++ a')
    have hw (j : ℕ) (hj : j ≤ n) : (st j).width ≤ B := by
      cases j with
      | zero => exact hinit.out
      | succ k => exact (hbody k hj).out
    have hcheck (j : ℕ) (hj : j ≤ n) : Run (cap B) check (fr j) (flag j) :=
      check_run hcount.inputWidth hcount.out hj (hw j hj)
    have htest (j : ℕ) (hj : j ≤ n) :
        (test mg).Runs (io ((fr j).bits ++ s) a') (states j) (move B + cost dg B) := by
      have ht := hcheck j hj
      exact ((duplicate_runs (fr j) s a').mono (move_le ht.inputWidth)).seq
        (hg ht s ((fr j).bits ++ a'))
    have hreset (j : ℕ) (hj : j ≤ n) :
        reset.Runs (states j) (io ((fr j).bits ++ s) a') (move B + move B) :=
      (reset_runs (fr j) (flag j) s a').mono
        (Nat.add_le_add (move_le (hcheck j hj).out) (move_le (hcheck j hj).inputWidth))
    have hstep (j : ℕ) (hj : j < n) :
        (body mu mg).Runs (states j) (states (j+1))
          ((move B + move B) + (cost du B + (move B + cost dg B))) := by
      have hupdate := update_run hcount.inputWidth hcount.out hj (hw j hj.le) (hbody j hj)
      exact (hreset j hj.le).seq ((hu hupdate s a').seq (htest (j+1) hj))
    have hgo (j : ℕ) (hj : j < n) : truth (observe (states j)) = true := by
      simp only [states, flag, decide_eq_true hj, Bool.toNat_true]
      exact truth_one _ _
    have hend : truth (observe (states n)) = false := by
      simp only [states, flag, decide_eq_false (Nat.lt_irrefl n), Bool.toNat_false]
      exact truth_zero _ _
    have hwhile := Machine.loop_series states n hgo hstep hend
    have hwhile' := hwhile.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
    have hstart := (hs (start_run hcount hinit) s a').seq (htest 0 (Nat.zero_le n))
    have hout := finish_run hcount.inputWidth hcount.out (hw n le_rfl)
    exact hstart.seq (hwhile'.seq ((hreset n le_rfl).seq (hf hout s a')))

end BinaryPT.StackVM

/- BinaryPT.SemanticsMachine -/

/-!
# From bounded programs to bounded binary-stack executions

The compiler consumes implementations of the arithmetic primitives.
Its conclusion counts single local steps. It does not rely on the
fourth-power charging convention of the high-level interpreter.
-/

namespace BinaryPT

namespace StackVM

theorem Arithmetic.prim (h : Arithmetic) (p : Prim) : Implements p := by
  cases p with
  | copy => exact .copy
  | lit t => exact .lit t
  | left => exact .left
  | right => exact .right
  | isPair => exact .isPair
  | width => exact h.1
  | eq => exact .eq
  | op o => exact h.2 o

/-- Every program has a fixed finite controller once arithmetic has been
implemented on binary stacks. -/
theorem Compiled.all (h : Arithmetic) (p : Prog) : Compiled p := by
  induction p with
  | prim p => exact .prim (h.prim p)
  | pair _ _ ha hb => exact .pair ha hb
  | seq _ _ ha hb => exact .seq ha hb
  | branch _ _ _ hc ha hb => exact .branch hc ha hb
  | loop _ _ _ hc ha hb => exact .loop hc ha hb (h.2 .add) (h.2 .lt)

/-- The compiled controller agrees with the deterministic tree evaluator
on every certified input. The cap is used only to specify a time bound. -/
theorem Compiled.agrees {p : Prog} (h : Compiled p) :
    ∃ m : Machine, ∃ k : ℕ, ∀ {B : ℕ} {x y : Tree}, Run B p x y → ∀ s a : Word,
      m.step^[((B+2)^k)] (some m.start, io (x.bits ++ s) a) =
        (none, io ((p.eval x).out.bits ++ s) a) := by
  obtain ⟨m, k, hm⟩ := h
  refine ⟨m, k, fun hrun s a => ?_⟩
  rw [hrun.eval_out]
  exact (hm hrun s a).iterate

end StackVM

namespace P

open StackVM

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- Uniform compilation with preserved caller suffixes. -/
theorem stackMachineSuffix (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i, ∀ s a : Word,
      m.Runs (io ((X i).bits ++ s) a) (io ((encode (v i)).bits ++ s) a)
        (((X i).width + 2)^k) := by
  obtain ⟨p, k, hp⟩ := h
  obtain ⟨m, d, hm⟩ := Compiled.all har p
  obtain ⟨e, he⟩ := ((PolyBound.cap k).add (.const 2)).pow d
  exact ⟨m, e, fun i s a => (hm (hp i) s a).mono (he _)⟩

/-- Uniform compilation with initially and finally empty auxiliary stacks. -/
theorem stackMachine (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i,
      m.Runs (io (X i).bits []) (io (encode (v i)).bits []) (((X i).width + 2)^k) := by
  obtain ⟨m, k, hm⟩ := h.stackMachineSuffix har
  refine ⟨m, k, fun i => ?_⟩
  simpa only [List.append_nil] using hm i [] []

/-- A literal iterate of the deterministic local transition function
reaches the halted output within a polynomial of the input bit length.
Halting is absorbing, so excess steps leave the output unchanged. -/
theorem stackSteps (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i,
      m.step^[(((X i).bits.length + 2)^k)] (some m.start, io (X i).bits []) =
        (none, io (encode (v i)).bits []) := by
  obtain ⟨m, k, hm⟩ := h.stackMachine har
  refine ⟨m, k, fun i => ?_⟩
  have hlen : (X i).width + 2 ≤ (X i).bits.length + 2 := by rw [Tree.bits_length]; omega
  exact ((hm i).mono (Nat.pow_le_pow_left hlen k)).iterate

end P
end BinaryPT

end ECSolve.TraceCRT
