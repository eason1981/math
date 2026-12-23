/-
Adapted from the following BinaryPT modules in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BitRippleDef, BitNormalize, BitOrder, BitCarryCore, BitRippleStages, BitCarry, BitRipple, BitCompare, BitWidth, BitBasic, BitLoop, BitDivision, BitIndex, BitBezoutState, BitMultiply, BitSigned, BitBezout, BitOps, Arithmetic.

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

import ECSolve.TraceCRTMachine
import ECSolve.TraceCRTProgram

namespace ECSolve.TraceCRT

/- BinaryPT.BitRippleDef -/

/-! The binary arithmetic interface on a pair of natural-number leaves. -/

namespace BinaryPT.StackVM

/-- A bit-level arithmetic routine may use the private stacks and must
preserve both caller suffixes. Its time bound depends on the input bit
lengths alone. -/
def Ripple (op : Op) : Prop :=
  ∃ m : Machine, ∃ d : ℕ, ∀ (x y : ℕ) (s a : Word),
    m.Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (io ((Tree.num (op.act x y)).bits ++ s) a) ((x.size + y.size + 2)^d)

end BinaryPT.StackVM

/- BinaryPT.BitNormalize -/

/-!
# Normalizing operands for binary arithmetic

A numerical instruction accepts any tree. Projection on a leaf and taking
the numerical value of a pair both return zero. This module implements
these conventions before running arithmetic on a pair of numerical leaves.
-/

namespace BinaryPT.StackVM

/-- A compiled program can implement a primitive if its traces are bounded
in terms of the combined input and output widths. -/
theorem Compiled.implementsOfRun {p : Prog} {t : Prim} (hp : Compiled p)
    {f : ℕ → ℕ} (hf : PolyBound f)
    (h : ∀ x, Run (f (x.width + (t.act x).width)) p x (t.act x)) : Implements t := by
  obtain ⟨m, d, hm⟩ := hp
  obtain ⟨k, hk⟩ := (hf.add (.const 2)).pow d
  exact ⟨m, k, fun x s a => (hm (h x) s a).mono (hk _)⟩

namespace Operands

def asNum : Prog := .branch (.prim .isPair) (.prim (.lit (.num 0))) (.prim .copy)

def normalize : Prog := .pair (.seq (.prim .left) asNum) (.seq (.prim .right) asNum)

theorem compiled_asNum : Compiled asNum :=
  .branch (.prim .isPair) (.prim (.lit _)) (.prim .copy)

theorem compiled_normalize : Compiled normalize :=
  .pair (.seq (.prim .left) compiled_asNum) (.seq (.prim .right) compiled_asNum)

theorem run_asNum {B : ℕ} {x : Tree} (hx : x.width ≤ B) (hb : 2 ≤ B) :
    Run B asNum x (.num x.val) := by
  cases x with
  | num n =>
    exact .no (.prim .isPair hx ((show 1 ≤ 2 by decide).trans hb)) (.prim .copy hx hx)
  | pair a b =>
    exact .yes (.prim .isPair hx (by simpa [Prim.act, Tree.isPair, Tree.width] using hb))
      (.prim (.lit (.num 0)) hx ((show 1 ≤ 2 by decide).trans hb))

theorem projections_width (x : Tree) :
    x.left.width + x.right.width + 1 ≤ x.width + 2 := by
  cases x <;> simp [Tree.width, Tree.left, Tree.right]

theorem asNum_width (x : Tree) : (Tree.num x.val).width ≤ x.width := by
  cases x <;> simp [Tree.width, Tree.val]

theorem sizes (x : Tree) : x.left.val.size + x.right.val.size ≤ x.width := by
  have h := projections_width x
  have hl := asNum_width x.left
  have hr := asNum_width x.right
  rw [Tree.width] at hl hr
  omega

/-- The extra two nodes are needed when the input is the leaf zero. -/
theorem run_normalize (x : Tree) :
    Run (x.width + 2) normalize x (.pair (.num x.left.val) (.num x.right.val)) := by
  have h := projections_width x
  have hl : x.left.width ≤ x.width + 2 := by omega
  have hr : x.right.width ≤ x.width + 2 := by omega
  exact .pair (.seq (.prim .left (by omega) hl) (run_asNum hl (by omega)))
    (.seq (.prim .right (by omega) hr) (run_asNum hr (by omega)))
    ((Nat.succ_le_succ (Nat.add_le_add (asNum_width x.left) (asNum_width x.right))).trans h)

end Operands

/-- Lifting a bit routine to arbitrary input trees preserves both suffixes.
The normalization pass and the arithmetic pass share one polynomial bound. -/
theorem Ripple.implements {op : Op} (h : Ripple op) : Implements (.op op) := by
  obtain ⟨r, d, hr⟩ := h
  obtain ⟨m, k, hm⟩ := Operands.compiled_normalize
  obtain ⟨e, he⟩ := (((PolyBound.id.add (.const 4)).pow k).add (.cap d))
  refine ⟨m.seq r, e, fun x s a => ?_⟩
  have run := (hm (Operands.run_normalize x) s a).seq (hr x.left.val x.right.val s a)
  apply run.mono
  have hb := Nat.pow_le_pow_left (Nat.add_le_add_right (Operands.sizes x) 2) d
  exact ((Nat.add_le_add le_rfl hb).trans (he x.width)).trans
    (Nat.pow_le_pow_left (by omega) _)

end BinaryPT.StackVM

/- BinaryPT.BitOrder -/

/-!
# Comparing binary naturals by truncated subtraction

The difference vanishes precisely for the non-strict order. Testing
the reverse order and interchanging its two answers yields strict order.
-/

namespace BinaryPT.StackVM

namespace Operands

def leTest : Prog :=
  .seq (.pair (.prim (.op .sub)) (.prim (.lit (.num 0)))) (.prim .eq)

def ltTest : Prog :=
  .branch (.seq (.pair (.prim .right) (.prim .left)) (.prim (.op .le)))
    (.prim (.lit (.num 0))) (.prim (.lit (.num 1)))

private theorem le_width (x : Tree) : ((Prim.op .le).act x).width ≤ 2 :=
  Nat.succ_le_succ (size_toNat_le _)

private theorem difference_eq (x : Tree) :
    Prim.eq.act (.pair ((Prim.op .sub).act x) (.num 0)) = (Prim.op .le).act x := by
  change Tree.num (decide (Tree.num (x.left.val - x.right.val) = Tree.num 0)).toNat =
    Tree.num (decide (x.left.val ≤ x.right.val)).toNat
  exact congrArg (fun b : Bool => Tree.num b.toNat)
    (decide_eq_decide.mpr (Tree.num.injEq _ _ |>.to_iff |>.trans Nat.sub_eq_zero_iff_le))

theorem run_leTest (x : Tree) :
    Run (x.width + 3) leTest x ((Prim.op .le).act x) := by
  have hs := (Nat.size_le_size (Nat.sub_le x.left.val x.right.val)).trans
    ((Nat.le_add_right _ _).trans (sizes x))
  have hw : ((Prim.op .sub).act x).width ≤ x.width + 1 := Nat.succ_le_succ hs
  have hp : (Tree.pair ((Prim.op .sub).act x) (.num 0)).width ≤ x.width + 3 := by
    change ((Prim.op .sub).act x).width + 1 + 1 ≤ _
    omega
  have hq : (Prim.eq.act (.pair ((Prim.op .sub).act x) (.num 0))).width ≤ x.width + 3 := by
    rw [difference_eq]
    exact (le_width x).trans (by omega)
  rw [← difference_eq]
  exact .seq (.pair (.prim (.op .sub) (by omega) (by omega))
    (.prim (.lit (.num 0)) (by omega) (show 1 ≤ _ by omega)) hp)
    (.prim .eq hp hq)

theorem run_ltTest (x : Tree) :
    Run (x.width + 2) ltTest x ((Prim.op .lt).act x) := by
  have hw := projections_width x
  have hs : (Tree.pair x.right x.left).width ≤ x.width + 2 := by
    rw [Tree.width]
    omega
  have hg : Run (x.width + 2)
      (.seq (.pair (.prim .right) (.prim .left)) (.prim (.op .le))) x
      ((Prim.op .le).act (.pair x.right x.left)) :=
    .seq (.pair (.prim .right (by omega) (show x.right.width ≤ _ by omega))
      (.prim .left (by omega) (show x.left.width ≤ _ by omega)) hs)
      (.prim (.op .le) hs ((le_width _).trans (by omega)))
  change Run _ _ _ (.num (decide (x.right.val ≤ x.left.val)).toNat) at hg
  change Run _ _ _ (.num (decide (x.left.val < x.right.val)).toNat)
  by_cases h : x.right.val ≤ x.left.val
  · rw [decide_eq_true h] at hg
    rw [decide_eq_false (not_lt.mpr h)]
    exact .yes hg (.prim (.lit (.num 0)) (by omega) (show 1 ≤ _ by omega))
  · rw [decide_eq_false h] at hg
    rw [decide_eq_true (lt_of_not_ge h)]
    exact .no hg (.prim (.lit (.num 1)) (by omega)
      (by simp only [Prim.act, Tree.width, Nat.size_one]; omega))

end Operands

theorem Implements.le_of_sub_eq (hs : Implements (.op .sub)) (he : Implements .eq) :
    Implements (.op .le) := by
  have hc : Compiled Operands.leTest := .seq (.pair (.prim hs) (.prim (.lit _))) (.prim he)
  exact hc.implementsOfRun (PolyBound.id.add (.const 3)) fun x =>
    (Operands.run_leTest x).mono (by omega)

theorem Implements.lt_of_le (hl : Implements (.op .le)) : Implements (.op .lt) := by
  have hc : Compiled Operands.ltTest :=
    .branch (.seq (.pair (.prim .right) (.prim .left)) (.prim hl))
      (.prim (.lit _)) (.prim (.lit _))
  exact hc.implementsOfRun (PolyBound.id.add (.const 2)) fun x =>
    (Operands.run_ltTest x).mono (by omega)

end BinaryPT.StackVM

/- BinaryPT.BitCarryCore -/

/-!
# Ripple-carry arithmetic on binary stacks

The first bit of a word is the least significant. A missing input bit
is zero. The same parity bit works for addition and subtraction, with
the carry wire interpreted as a borrow for subtraction.
-/

namespace BinaryPT.StackVM.BitCarry

def digit (_sub x y c : Bool) : Bool := x ^^ y ^^ c

def carry (sub x y c : Bool) : Bool :=
  let a := if sub then !x else x
  (a && y) || (a && c) || (y && c)

/-- Compute all columns up to the end of the longer input word. -/
def raw (sub : Bool) : Word → Word → Bool → Word × Bool
  | [], [], c => ([], c)
  | x :: xs, [], c =>
    let r := raw sub xs [] (carry sub x false c)
    (digit sub x false c :: r.1, r.2)
  | [], y :: ys, c =>
    let r := raw sub [] ys (carry sub false y c)
    (digit sub false y c :: r.1, r.2)
  | x :: xs, y :: ys, c =>
    let r := raw sub xs ys (carry sub x y c)
    (digit sub x y c :: r.1, r.2)

/-- The result stack is now most significant bit first. A final borrow
truncates the difference to zero. A final carry adds a new high bit. -/
def finish (sub c : Bool) (rev : Word) : Word :=
  if c then (if sub then [] else true :: rev) else rev.dropWhile (!·)

theorem raw_length (sub : Bool) (xs ys : Word) (c : Bool) :
    (raw sub xs ys c).1.length ≤ xs.length + ys.length := by
  induction xs, ys, c using raw.induct sub <;>
    simp only [raw, List.length_cons, List.length_nil] at * <;> omega

end BinaryPT.StackVM.BitCarry

/- BinaryPT.BitRippleStages -/

/-!
# Local stack operations for binary addition and subtraction

The left operand is copied twice to expose the low bits of both inputs.
The second operand keeps its terminator, which will also terminate the
answer. The carry or borrow sits just above the caller's auxiliary word.
-/

namespace BinaryPT.StackVM.RippleVM

open Machine BitCarry

def frame (s a buf marks : Word) : Store := ⟨s, a, buf, marks, fun _ => []⟩

def reading (v : View) : Bool := v.main.1.getD false

def readEdit (v : View) : Action :=
  { idle with main := .pop₂, buffer := .push (v.main.2.getD false) }

def capture : Machine := loop reading (atom readEdit)

theorem capture_runs (xs s a buf : Word) :
    capture.Runs (frame (Tree.digits xs ++ s) a buf [])
      (frame (false :: false :: s) a (xs.reverse ++ buf) []) (xs.length * 2 + 1) := by
  induction xs generalizing buf with
  | nil => exact loop_stop (g := reading) rfl _
  | cons x xs ih =>
    have step : (atom readEdit).Runs (frame (Tree.digits (x :: xs) ++ s) a buf [])
        (frame (Tree.digits xs ++ s) a (x :: buf) []) 1 := atom_runs _ _
    have run := Runs.loop_go (g := reading) rfl step (ih (x :: buf))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def setup : Machine :=
  atom (fun _ => { idle with main := .pop₂, aux := .push false })

def rewindEdit (v : View) : Action :=
  { idle with buffer := .pop, marks := .push (v.buffer.1.getD false) }

def rewind : Machine := loop emitting (atom rewindEdit)

theorem rewind_runs (buf s a marks : Word) :
    rewind.Runs (frame s a buf marks)
      (frame s a [] (buf.reverse ++ marks)) (buf.length * 2 + 1) := by
  induction buf generalizing marks with
  | nil => exact loop_stop (g := emitting) rfl _
  | cons x buf ih =>
    have step : (atom rewindEdit).Runs (frame s a (x :: buf) marks)
        (frame s a buf (x :: marks)) 1 := atom_runs _ _
    have run := Runs.loop_go (g := emitting) rfl step (ih (x :: marks))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def prepare : Machine := unpairTag.seq (capture.seq (setup.seq rewind))

theorem prepare_runs (x y : ℕ) (s a : Word) :
    prepare.Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (frame (Tree.digits y.bits ++ s) (false :: a) [] x.bits) (x.size * 4 + 4) := by
  let t := Tree.digits y.bits ++ s
  have h₁ := unpairTag_runs (.num x) (.num y) s a
  have h₂ := capture_runs x.bits t a []
  rw [List.append_nil] at h₂
  have h₃ : setup.Runs (frame (false :: false :: t) a x.bits.reverse [])
      (frame t (false :: a) x.bits.reverse []) 1 :=
    atom_runs (fun _ => { idle with main := .pop₂, aux := .push false }) _
  have h₄ := rewind_runs x.bits.reverse t (false :: a) []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h₄
  exact (h₁.seq (h₂.seq (h₃.seq h₄))).mono (by rw [Nat.size_eq_bits_len]; omega)

def walking (v : View) : Bool := v.marks.1.isSome || reading v

/-- A missing first operand has an empty marks stack. A missing second
operand exposes the two zero bits of its terminator. -/
def column (sub : Bool) (v : View) : Action :=
  let x := v.marks.1.getD false
  let y := v.main.2.getD false
  let c := v.aux.1.getD false
  { idle with main := if reading v then .pop₂ else .keep,
              aux := .replace (carry sub x y c),
              buffer := .push (digit sub x y c), marks := .pop }

def walk (sub : Bool) : Machine := loop walking (atom (column sub))

def stage (xs ys : Word) (c : Bool) (buf s a : Word) : Store :=
  frame (Tree.digits ys ++ s) (c :: a) buf xs

/-- Move both operands one column to the right and write a low bit.
The buffer holds completed columns in reverse order. -/
theorem walk_runs (sub : Bool) (xs ys : Word) (c : Bool) (buf s a : Word) :
    (walk sub).Runs (stage xs ys c buf s a)
      (stage [] [] (raw sub xs ys c).2 ((raw sub xs ys c).1.reverse ++ buf) s a)
      ((xs.length + ys.length) * 2 + 1) := by
  induction xs, ys, c using raw.induct sub generalizing buf with
  | case1 c =>
    rw [raw]
    exact loop_stop (g := walking) (s := stage [] [] c buf s a) rfl _
  | case2 x xs c ih =>
    have step : (atom (column sub)).Runs (stage (x :: xs) [] c buf s a)
        (stage xs [] (carry sub x false c) (digit sub x false c :: buf) s a) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := walking) rfl step (ih _)
    simp only [raw, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact run.mono (by omega)
  | case3 y ys c ih =>
    have step : (atom (column sub)).Runs (stage [] (y :: ys) c buf s a)
        (stage [] ys (carry sub false y c) (digit sub false y c :: buf) s a) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := walking) rfl step (ih _)
    simp only [raw, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact run.mono (by omega)
  | case4 x xs y ys c ih =>
    have step : (atom (column sub)).Runs (stage (x :: xs) (y :: ys) c buf s a)
        (stage xs ys (carry sub x y c) (digit sub x y c :: buf) s a) 1 :=
      atom_runs _ _
    have run := Runs.loop_go (g := walking) rfl step (ih _)
    simp only [raw, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons]
    exact run.mono (by omega)

def dropping (p : Bool → Bool) (v : View) : Bool := v.buffer.1.any p

def popBuffer : Machine := atom (fun _ => { idle with buffer := .pop })

def consume (p : Bool → Bool) : Machine := loop (dropping p) popBuffer

/-- With the constant true predicate this erases an underflowed difference.
With Boolean negation it removes the high zero digits. -/
theorem consume_runs (p : Bool → Bool) (buf s a : Word) :
    (consume p).Runs (frame s a buf []) (frame s a (buf.dropWhile p) [])
      (buf.length * 2 + 1) := by
  induction buf with
  | nil => exact loop_stop (g := dropping p) rfl _
  | cons b buf ih =>
    cases h : p b with
    | false =>
      rw [List.dropWhile_cons_of_neg (by simp [h])]
      have stop : dropping p (observe (frame s a (b :: buf) [])) = false := h
      exact (loop_stop stop popBuffer).mono (by omega)
    | true =>
      rw [List.dropWhile_cons_of_pos h, List.length_cons]
      have go : dropping p (observe (frame s a (b :: buf) [])) = true := h
      have step : popBuffer.Runs (frame s a (b :: buf) []) (frame s a buf []) 1 :=
        atom_runs (fun _ => { idle with buffer := .pop }) _
      exact (Runs.loop_go go step ih).mono (by omega)

def flag (v : View) : Bool := v.aux.1.getD false

def highOne : Machine := atom (fun _ => { idle with buffer := .push true })

def boundary (sub : Bool) : Machine :=
  branch flag (if sub then consume (fun _ => true) else highOne) (consume (!·))

private theorem erase_all (buf : Word) : buf.dropWhile (fun _ => true) = [] := by
  induction buf with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem boundary_runs (sub c : Bool) (buf s a : Word) :
    (boundary sub).Runs (frame s (c :: a) buf [])
      (frame s (c :: a) (finish sub c buf) []) (buf.length * 2 + 2) := by
  cases c with
  | false => exact Runs.no (g := flag) rfl (consume_runs (!·) buf s (false :: a))
  | true =>
    cases sub with
    | false =>
      have step : highOne.Runs (frame s (true :: a) buf [])
          (frame s (true :: a) (true :: buf) []) 1 :=
        atom_runs (fun _ => { idle with buffer := .push true }) _
      exact (Runs.yes (g := flag) (b := consume (!·)) rfl step).mono (by omega)
    | true =>
      have clear := consume_runs (fun _ => true) buf s (true :: a)
      rw [erase_all] at clear
      exact Runs.yes (g := flag) rfl clear

theorem finish_length (sub c : Bool) (buf : Word) :
    (finish sub c buf).length ≤ buf.length + 1 := by
  cases c with
  | false => exact (List.dropWhile_suffix (!·)).length_le.trans (Nat.le_succ _)
  | true => cases sub <;> simp [finish]

def popFlag : Machine := atom (fun _ => { idle with aux := .pop })

def writeEdit (v : View) : Action :=
  { idle with main := .push₂ true (v.buffer.1.getD false), buffer := .pop }

def write : Machine := loop emitting (atom writeEdit)

/-- Reuse the second operand's 00 terminator and prepend one tagged
digit for each bit in the buffer. -/
theorem write_runs (buf ds s a : Word) :
    write.Runs (frame (Tree.digits ds ++ s) a buf [])
      (io (Tree.digits (buf.reverse ++ ds) ++ s) a) (buf.length * 2 + 1) := by
  induction buf generalizing ds with
  | nil => exact loop_stop (g := emitting) (s := frame (Tree.digits ds ++ s) a [] []) rfl _
  | cons b buf ih =>
    have step : (atom writeEdit).Runs (frame (Tree.digits ds ++ s) a (b :: buf) [])
        (frame (Tree.digits (b :: ds) ++ s) a buf []) 1 := atom_runs _ _
    have run := Runs.loop_go (g := emitting) rfl step (ih (b :: ds))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact run.mono (by omega)

def complete (sub : Bool) : Machine := (boundary sub).seq (popFlag.seq write)

theorem complete_runs (sub c : Bool) (buf s a : Word) :
    (complete sub).Runs (stage [] [] c buf s a)
      (io (Tree.digits (finish sub c buf).reverse ++ s) a) (buf.length * 4 + 6) := by
  let t := Tree.digits [] ++ s
  have h₁ := boundary_runs sub c buf t a
  have h₂ : popFlag.Runs (frame t (c :: a) (finish sub c buf) [])
      (frame t a (finish sub c buf) []) 1 :=
    atom_runs (fun _ => { idle with aux := .pop }) _
  have h₃ := write_runs (finish sub c buf) [] s a
  rw [List.append_nil] at h₃
  have := finish_length sub c buf
  exact (h₁.seq (h₂.seq h₃)).mono (by omega)

end BinaryPT.StackVM.RippleVM

/- BinaryPT.BitCarry -/

/-!
# Correctness of binary stack addition and truncated subtraction

The inputs may contain high zero digits. The column invariant tracks the
final borrow even for a negative difference, when the low result bits
will be discarded. Normalization removes all high zeros in one pass
over the reversed word.
-/

namespace BinaryPT.StackVM.BitCarry

/-- Numerical interpretation of a little-endian word, including padding. -/
def value : Word → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (value bs)

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, value, ih]

/-- Removing high zeros and reversing back produces the canonical word. -/
theorem normalize (xs : Word) :
    (xs.reverse.dropWhile (!·)).reverse = (value xs).bits := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.dropWhile_append, value]
    split
    next h =>
      have he := congrArg List.length ih
      rw [List.isEmpty_iff.mp h, List.reverse_nil, List.length_nil, Nat.size_eq_bits_len] at he
      rw [Nat.size_eq_zero.mp he.symm]
      cases x <;> rfl
    next h =>
      have hn : value xs ≠ 0 := by
        intro hzero
        apply h
        rw [hzero, Nat.zero_bits] at ih
        exact List.isEmpty_iff.mpr (List.reverse_eq_nil_iff.mp ih)
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ih,
        Nat.bits_append_bit _ _ fun hz => (hn hz).elim]

private theorem add_column (x y c : Bool) :
    x.toNat + y.toNat + c.toNat =
      (digit false x y c).toNat + 2 * (carry false x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

private theorem sub_column (x y c : Bool) :
    x.toNat + 2 * (carry true x y c).toNat =
      y.toNat + c.toNat + (digit true x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- For a negative difference only the outgoing borrow matters. -/
private def Spec (sub : Bool) (a b : ℕ) (c : Bool) (r : Word × Bool) : Prop :=
  if sub then
    if r.2 then a < b + c.toNat else a = b + c.toNat + value r.1
  else a + b + c.toNat = value (r.1 ++ [r.2])

private theorem column (sub x y c : Bool) (a b : ℕ) (r : Word × Bool)
    (ih : Spec sub a b (carry sub x y c) r) :
    Spec sub (Nat.bit x a) (Nat.bit y b) c (digit sub x y c :: r.1, r.2) := by
  cases sub with
  | false =>
    have h := add_column x y c
    simp only [Spec, Bool.false_eq_true, if_false, List.cons_append, value, Nat.bit_val] at ih ⊢
    omega
  | true =>
    have h := sub_column x y c
    have hd := Bool.toNat_le (digit true x y c)
    cases he : r.2 <;>
      simp only [Spec, he, Bool.false_eq_true, if_false, if_true, value, Nat.bit_val] at ih ⊢ <;>
      omega

private theorem raw_spec (sub : Bool) (xs ys : Word) (c : Bool) :
    Spec sub (value xs) (value ys) c (raw sub xs ys c) := by
  induction xs, ys, c using raw.induct sub with
  | case1 c =>
    rw [raw]
    cases sub <;> cases c <;>
      simp only [Spec, Bool.false_eq_true, if_false, if_true] <;> decide
  | case2 x xs c ih =>
    rw [raw]
    exact column sub x false c (value xs) 0 _ ih
  | case3 y ys c ih =>
    rw [raw]
    exact column sub false y c 0 (value ys) _ ih
  | case4 x xs y ys c ih =>
    rw [raw]
    exact column sub x y c (value xs) (value ys) _ ih

theorem borrow (x y : ℕ) :
    (raw true x.bits y.bits false).2 = decide (x < y) := by
  have h := raw_spec true x.bits y.bits false
  simp only [Spec, value_bits, if_true, Bool.toNat_false, Nat.add_zero] at h
  split at h
  next he => rw [he, decide_eq_true h]
  next he => rw [Bool.eq_false_iff.mpr he, decide_eq_false (by omega)]

theorem correct_words (sub : Bool) (xs ys : Word) :
    let r := raw sub xs ys false
    (finish sub r.2 r.1.reverse).reverse =
      (if sub then value xs - value ys else value xs + value ys).bits := by
  have h := raw_spec sub xs ys false
  dsimp only
  cases sub with
  | false =>
    simp only [Spec, Bool.false_eq_true, if_false, Bool.toNat_false, Nat.add_zero] at h ⊢
    rw [h, ← normalize, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases (raw false xs ys false).2 <;> rfl
  | true =>
    simp only [Spec, if_true, Bool.toNat_false, Nat.add_zero] at h ⊢
    split at h
    next he =>
      rw [he, Nat.sub_eq_zero_of_le h.le]
      rfl
    next he =>
      rw [Bool.eq_false_iff.mpr he, h, Nat.add_sub_cancel_left]
      exact normalize _

theorem correct (sub : Bool) (x y : ℕ) :
    let r := raw sub x.bits y.bits false
    (finish sub r.2 r.1.reverse).reverse = (if sub then x - y else x + y).bits := by
  simpa only [value_bits] using correct_words sub x.bits y.bits

end BinaryPT.StackVM.BitCarry

/- BinaryPT.BitRipple -/

/-!
# Binary addition and truncated subtraction on the stack machine

The per-column loop consumes at least one input digit on each pass. The
linear bound includes the two reversals of the first operand, handling the
last carry or borrow, and writing the self-delimiting result.
-/

namespace BinaryPT.StackVM

namespace RippleVM

open BitCarry

def circuit (sub : Bool) : Machine := prepare.seq ((walk sub).seq (complete sub))

theorem run_linear (sub : Bool) (x y : ℕ) (s a : Word) :
    (circuit sub).Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (io ((Tree.num (if sub then x - y else x + y)).bits ++ s) a)
      (10 * x.size + 6 * y.size + 11) := by
  have h₁ := prepare_runs x y s a
  have h₂ := walk_runs sub x.bits y.bits false [] s a
  rw [List.append_nil] at h₂
  have h₃ := complete_runs sub (raw sub x.bits y.bits false).2
    (raw sub x.bits y.bits false).1.reverse s a
  rw [correct, List.length_reverse] at h₃
  have len := raw_length sub x.bits y.bits false
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len] at len h₂
  exact (h₁.seq (h₂.seq h₃)).mono (by omega)

theorem time_bound (u v : ℕ) : 10 * u + 6 * v + 11 ≤ (u + v + 2)^4 := by
  by_cases h : u + v = 0
  · rw [h]
    omega
  · have hp := Nat.pow_le_pow_left (show 3 ≤ u + v + 2 by omega) 3
    rw [Nat.pow_succ]
    exact (show 10 * u + 6 * v + 11 ≤ 3^3 * (u + v + 2) by omega).trans
      (Nat.mul_le_mul_right _ hp)

theorem run (sub : Bool) (x y : ℕ) (s a : Word) :
    (circuit sub).Runs (io ((Tree.pair (.num x) (.num y)).bits ++ s) a)
      (io ((Tree.num (if sub then x - y else x + y)).bits ++ s) a)
      ((x.size + y.size + 2)^4) :=
  (run_linear sub x y s a).mono (time_bound _ _)

end RippleVM

theorem ripple_add : Ripple .add :=
  ⟨RippleVM.circuit false, 4, RippleVM.run false⟩

theorem ripple_sub : Ripple .sub :=
  ⟨RippleVM.circuit true, 4, RippleVM.run true⟩

end BinaryPT.StackVM

/- BinaryPT.BitCompare -/

/-! Stack-machine implementations of binary addition, truncated
subtraction, and the two order tests on arbitrary tree arguments. -/

namespace BinaryPT.StackVM.Implements

theorem add : Implements (.op .add) := ripple_add.implements

theorem sub : Implements (.op .sub) := ripple_sub.implements

theorem le : Implements (.op .le) := le_of_sub_eq sub eq

theorem lt : Implements (.op .lt) := lt_of_le le

end BinaryPT.StackVM.Implements

/- BinaryPT.BitWidth -/

/-!
# Computing the width of a self-delimiting tree

A scan consumes one two-bit token per pending-stack update. Each token
deposits one bit above a delimiter on the auxiliary stack. The second
loop consumes these bits and increments a binary counter using the given
addition routine. Both loop guards are independent of the caller suffixes.
-/

namespace BinaryPT.StackVM

open Machine

namespace BitWidth

private def ticks : ℕ → Word → Word
  | 0, a => a
  | n + 1, a => true :: ticks n a

private theorem ticks_add (n m : ℕ) (a : Word) :
    ticks (n + m) a = ticks n (ticks m a) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add, ticks, ih, ticks]

private def marked (s a d : Word) : Store := ⟨s, a, [], d, fun _ => []⟩

private def pending (v : View) := v.marks.1.isSome

private def token (v : View) : Action :=
  let e : Edit := match v.main with
    | (some false, some false) => .pop
    | (some false, some true) => .push true
    | _ => .keep
  { idle with main := .pop₂, aux := .push true, marks := e }

private def scan := loop pending (atom token)

private theorem scan_digits (bs s a d : Word) {u : Store} {i : ℕ}
    (h : scan.Runs (marked s (ticks (bs.length + 1) a) d) u i) :
    scan.Runs (marked (Tree.digits bs ++ s) a (true :: d)) u (2 * (bs.length + 1) + i) := by
  induction bs generalizing a with
  | nil =>
    have r := Runs.loop_go (g := pending) (s := marked (false :: false :: s) a (true :: d))
      rfl (atom_runs token _) h
    exact r.mono (by simp only [List.length_nil]; omega)
  | cons b bs ih =>
    rw [List.length_cons, ticks_add _ 1] at h
    have r := Runs.loop_go (g := pending)
      (s := marked (true :: b :: (Tree.digits bs ++ s)) a (true :: d))
      rfl (atom_runs token _) (ih (true :: a) h)
    exact r.mono (by simp only [List.length_cons]; omega)

/-- A continuation at the residual input lets the same loop process a
whole subtree while other roots remain pending. -/
private theorem scan_bits (x : Tree) (s a d : Word) {u : Store} {i : ℕ}
    (h : scan.Runs (marked s (ticks x.width a) d) u i) :
    scan.Runs (marked (x.bits ++ s) a (true :: d)) u (2 * x.width + i) := by
  induction x generalizing s a d i with
  | num n =>
    rw [Tree.width, ← Nat.size_eq_bits_len] at h ⊢
    exact scan_digits n.bits s a d h
  | pair x y hx hy =>
    rw [Tree.width, Nat.add_comm x.width y.width, ticks_add _ 1, ticks_add] at h
    have ry := hy s (ticks x.width (true :: a)) d h
    have rx := hx (y.bits ++ s) (true :: a) (true :: d) ry
    have r := Runs.loop_go (g := pending)
      (s := marked (false :: true :: (x.bits ++ (y.bits ++ s))) a (true :: d))
      rfl (atom_runs token _) rx
    simp only [Tree.width, Tree.bits, List.cons_append, List.append_assoc]
    exact r.mono (by omega)

private def start : Machine :=
  atom fun _ => { idle with aux := .push false, marks := .push true }

private theorem read_runs (x : Tree) (s a : Word) :
    (start.seq scan).Runs (io (x.bits ++ s) a)
      (io s (ticks x.width (false :: a))) (1 + (2 * x.width + 1)) := by
  have hstop : scan.Runs (marked s (ticks x.width (false :: a)) [])
      (io s (ticks x.width (false :: a))) 1 :=
    loop_stop (g := pending) rfl _
  have hstart : start.Runs (io (x.bits ++ s) a)
      (marked (x.bits ++ s) (false :: a) [true]) 1 :=
    atom_runs (fun _ => { idle with aux := .push false, marks := .push true }) _
  exact hstart.seq (scan_bits x s _ [] hstop)

private def putZero := atom fun _ => { idle with main := .push₂ false false }

private def dropDelimiter := atom fun _ => { idle with aux := .pop }

private def prefixOne : Machine :=
  let endOne := atom fun _ => { idle with main := .push₂ false false, aux := .pop }
  let digit := atom fun _ => { idle with main := .push₂ true true }
  let tag := atom fun _ => { idle with main := .push₂ false true }
  (endOne.seq digit).seq tag

private theorem prefixOne_runs (j : ℕ) (s a : Word) :
    prefixOne.Runs (io ((Tree.num j).bits ++ s) (true :: a))
      (io ((Tree.pair (.num 1) (.num j)).bits ++ s) a) 3 := by
  have h₁ := atom_runs (fun _ => { idle with main := .push₂ false false, aux := .pop })
    (io ((Tree.num j).bits ++ s) (true :: a))
  have h₂ := h₁.seq (atom_runs (fun _ => { idle with main := .push₂ true true }) _)
  exact h₂.seq (atom_runs (fun _ => { idle with main := .push₂ false true }) _)

private def more (v : View) : Bool := v.aux.1 == some true

private def count (m : Machine) := loop more (prefixOne.seq m)

/-- The remaining unary count plus the current binary counter is constant. -/
private theorem count_runs (m : Machine) (n D : ℕ)
    (hm : ∀ j < n, ∀ s a : Word,
      m.Runs (io ((Tree.pair (.num 1) (.num j)).bits ++ s) a)
        (io ((Tree.num (j+1)).bits ++ s) a) D)
    (s a : Word) (j k : ℕ) (hk : j + k = n) :
    (count m).Runs (io ((Tree.num j).bits ++ s) (ticks k (false :: a)))
      (io ((Tree.num n).bits ++ s) (false :: a)) (k * (D + 4) + 1) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [Nat.zero_mul, hk]
    exact loop_stop (g := more) rfl _
  | succ k ih =>
    let tail := ticks k (false :: a)
    have inc := (prefixOne_runs j s tail).seq (hm j (by omega) s tail)
    have r := Runs.loop_go (g := more) rfl inc (ih (j+1) (by omega))
    rw [Nat.succ_mul]
    exact r.mono (by omega)

private def compute (m : Machine) :=
  (((start.seq scan).seq putZero).seq (count m)).seq dropDelimiter

private theorem compute_runs (m : Machine) (d : ℕ)
    (hm : ∀ (x : Tree) (s a : Word),
      m.Runs (io (x.bits ++ s) a) (io (((Prim.op .add).act x).bits ++ s) a)
        ((x.width + ((Prim.op .add).act x).width + 2)^d))
    (x : Tree) (s a : Word) :
    (compute m).Runs (io (x.bits ++ s) a) (io ((Tree.num x.width).bits ++ s) a)
      (1 + (2 * x.width + 1) + 1 + (x.width * ((2 * x.width + 7)^d + 4) + 1) + 1) := by
  let D := (2 * x.width + 7)^d
  have inc (j : ℕ) (hj : j < x.width) (s a : Word) :
      m.Runs (io ((Tree.pair (.num 1) (.num j)).bits ++ s) a)
        (io ((Tree.num (j+1)).bits ++ s) a) D := by
    have h := hm (.pair (.num 1) (.num j)) s a
    simp only [Prim.act, Tree.left, Tree.right, Tree.val, Op.act, Nat.add_comm 1 j,
      Tree.width, Nat.size_one] at h
    apply h.mono
    apply Nat.pow_le_pow_left
    have hj₁ : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    have hj₂ : (j+1).size ≤ j+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have init : putZero.Runs (io s (ticks x.width (false :: a)))
      (io ((Tree.num 0).bits ++ s) (ticks x.width (false :: a))) 1 :=
    atom_runs (fun _ => { idle with main := .push₂ false false }) _
  have counter := count_runs m x.width D inc s a 0 x.width (Nat.zero_add _)
  have finish : dropDelimiter.Runs (io ((Tree.num x.width).bits ++ s) (false :: a))
      (io ((Tree.num x.width).bits ++ s) a) 1 :=
    atom_runs (fun _ => { idle with aux := .pop }) _
  exact (((read_runs x s a).seq init).seq counter).seq finish

private theorem cost {n B : ℕ} (h : n + 3 ≤ B) (d : ℕ) :
    1 + (2 * n + 1) + 1 + (n * ((2 * n + 7)^d + 4) + 1) + 1 ≤ B^(2*d+3) := by
  have hbase : 2 * n + 7 ≤ B^2 := by
    rw [pow_two]
    exact (show 2 * n + 7 ≤ 3 * B by omega).trans (Nat.mul_le_mul_right _ (by omega))
  let D := (2 * n + 7)^d
  have hD : D ≤ B^(2*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase _
  have hpos : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hinc : D + 6 ≤ B^(2*d) * B^2 :=
    (show D + 6 ≤ D * 7 by omega).trans (Nat.mul_le_mul hD (by omega))
  calc
    _ ≤ (n + 1) * (D + 6) := by
      rw [Nat.succ_mul n (D + 6)]
      simp only [D, Nat.mul_add]
      omega
    _ ≤ B * (B^(2*d) * B^2) := Nat.mul_le_mul (by omega) hinc
    _ = B^(2*d+3) := by rw [← pow_add, ← pow_succ']

end BitWidth

/-- Binary addition suffices to compute tree width. An addition exponent
of `d` yields a width exponent of `2*d + 3`, uniformly over all suffixes. -/
theorem width_of_add (ha : Implements (.op .add)) : Implements .width := by
  obtain ⟨m, d, hm⟩ := ha
  refine ⟨BitWidth.compute m, 2*d + 3, fun x s a => ?_⟩
  apply (BitWidth.compute_runs m d hm x s a).mono
  apply BitWidth.cost
  simp only [Prim.act, Tree.width]
  omega

end BinaryPT.StackVM

/- BinaryPT.BitBasic -/

/-!
# Lowering arithmetic to a fixed set of operations

These programs are only allowed the four elementary operations on
binary words, along with the structural operations on trees. The
budget parameter is external to the program. It allows the cost of a
large power to be estimated relative to its output as well as its input.
-/

namespace BinaryPT

inductive Wire : Prim → Prop where
  | copy : Wire .copy
  | lit (t : Tree) : Wire (.lit t)
  | left : Wire .left
  | right : Wire .right
  | isPair : Wire .isPair
  | eq : Wire .eq
  | width : Wire .width
  | add : Wire (.op .add)
  | sub : Wire (.op .sub)
  | lt : Wire (.op .lt)
  | le : Wire (.op .le)

inductive Verified : Prog → Prop where
  | prim {p : Prim} : Wire p → Verified (.prim p)
  | pair {p q : Prog} : Verified p → Verified q → Verified (.pair p q)
  | seq {p q : Prog} : Verified p → Verified q → Verified (.seq p q)
  | branch {c p q : Prog} : Verified c → Verified p → Verified q → Verified (.branch c p q)
  | loop {c p q : Prog} : Verified c → Verified p → Verified q → Verified (.loop c p q)

variable {I J : Type}

def BP (B X : I → Tree) {A : I → Type} [∀ i, Pack (A i)] (x : ∀ i, A i) : Prop :=
  ∃ p : Prog, ∃ k : ℕ, Verified p ∧
    ∀ i, Run (((B i).width + 2)^k) p (X i) (encode (x i))

def BSub (B X : I → Tree) (Y : J → Tree) (σ : J → I) :=
  BP (fun j => B (σ j)) Y (fun j => X (σ j))

variable {B X : I → Tree} {Y : J → Tree} {σ : J → I}
  {A D : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (D i)]
  {x : ∀ i, A i} {y : ∀ i, D i}

theorem Run.in_width {b : ℕ} {p : Prog} {u v : Tree} (h : Run b p u v) : u.width ≤ b := by
  induction h with
  | prim _ hu _ => exact hu
  | pair _ _ _ hu _ => exact hu
  | seq _ _ hu _ => exact hu
  | yes _ _ hu _ => exact hu
  | no _ _ hu _ => exact hu
  | loop _ _ _ _ _ hu _ _ => exact hu

theorem Small.reindex {t : I → ℕ} (h : Small B t) (σ : J → I) :
    Small (fun j => B (σ j)) (fun j => t (σ j)) := h.pull (.reindex B σ)

theorem BP.base (h : BP B X x) : Small B (fun i => (X i).width) := by
  obtain ⟨p,k,_,hp⟩ := h
  exact ⟨k,fun i => (hp i).in_width⟩

theorem BP.width (h : BP B X x) : Small B (fun i => (encode (x i)).width) := by
  obtain ⟨p,k,_,hp⟩ := h
  exact ⟨k,fun i => (hp i).out⟩

theorem BP.bitSize {n : I → ℕ} (h : BP B X n) : Small B (fun i => (n i).size) :=
  h.width.mono fun _ => Nat.le_add_right _ _

theorem BP.raw (h : BP B X x) : BP B X (fun i => encode (x i)) := h

theorem BP.of_raw (h : BP B X (fun i => encode (x i))) : BP B X x := h

theorem BP.of_encode (h : BP B X x) (he : ∀ i, encode (x i) = encode (y i)) : BP B X y := by
  obtain ⟨p,k,v,hp⟩ := h
  exact ⟨p,k,v,fun i => by rw [← he i]; exact hp i⟩

theorem BP.congr {z : ∀ i, A i} (h : BP B X x) (he : ∀ i, x i = z i) : BP B X z :=
  (funext he : x = z) ▸ h

theorem BP.input (hX : Small B (fun i => (X i).width)) : BP B X X := by
  obtain ⟨k,hk⟩ := hX
  exact ⟨.prim .copy,k,.prim .copy,fun i => .prim _ (hk i) (hk i)⟩

theorem BP.const {α : Type} [Pack α] (hX : Small B (fun i => (X i).width)) (a : α) :
    BP B X (fun _ => a) := by
  obtain ⟨k,hk⟩ := hX.max (Small.const B (encode a).width)
  exact ⟨.prim (.lit (encode a)), k, .prim (.lit _), fun i =>
    .prim _ ((le_max_left _ _).trans (hk i)) ((le_max_right _ _).trans (hk i))⟩

theorem BSub.data (h : BSub B X Y σ) : BP (fun j => B (σ j)) Y (fun j => X (σ j)) := h

theorem BP.pull (hx : BP B X x) (h : BSub B X Y σ) :
    BP (fun j => B (σ j)) Y (fun j => x (σ j)) := by
  obtain ⟨p,k,v,hp⟩ := hx
  obtain ⟨a,b,w,ha⟩ := h
  exact ⟨.seq a p, max b k, .seq w v, fun j =>
    .seq ((ha j).mono (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      ((hp (σ j)).mono (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))⟩

theorem BP.reindex (h : BP B X x) (σ : J → I) :
    BP (fun j => B (σ j)) (fun j => X (σ j)) (fun j => x (σ j)) := by
  obtain ⟨p,k,v,hp⟩ := h
  exact ⟨p,k,v,fun j => hp (σ j)⟩

theorem BP.restrict (hx : BP B X x) (p : I → Prop) :
    BP (fun i : Subtype p => B i.1) (fun i => X i.1) (fun i => x i.1) := hx.reindex Subtype.val

theorem BP.prim (h : BP B X x) {p : Prim} (hw : Wire p)
    (hb : Small B (fun i => (p.act (encode (x i))).width)) :
    BP B X (fun i => p.act (encode (x i))) := by
  obtain ⟨q,k,v,hq⟩ := h
  obtain ⟨d,hd⟩ := ((Small.width B).cap k).max hb
  refine ⟨.seq q (.prim p), d, .seq v (.prim hw), fun i => ?_⟩
  have hl := (le_max_left _ _).trans (hd i)
  exact .seq ((hq i).mono hl) (.prim p ((hq i).out.trans hl)
    ((le_max_right _ _).trans (hd i)))

theorem BP.treePair {u v : I → Tree} (h : BP B X u) (g : BP B X v) :
    BP B X (fun i => Tree.pair (u i) (v i)) := by
  obtain ⟨p,a,vp,hp⟩ := h
  obtain ⟨q,b,vq,hq⟩ := g
  obtain ⟨k,hk⟩ := ((((Small.width B).cap a).add ((Small.width B).cap b)).add (Small.const B 1))
  refine ⟨.pair p q, k, .pair vp vq, fun i => ?_⟩
  have hl := hk i
  dsimp only at hl
  have h1 := (hp i).out
  have h2 := (hq i).out
  simp only [encode_tree] at h1 h2
  exact .pair ((hp i).mono (by omega)) ((hq i).mono (by omega))
    (by simp only [Tree.width]; omega)

theorem BP.pair (h : BP B X x) (g : BP B X y) :
    BP B X (fun i => (x i,y i)) := h.raw.treePair g.raw


theorem BP.left {u : I → Tree} (h : BP B X u) : BP B X (fun i => (u i).left) := by
  apply h.prim .left
  apply (h.width.add (Small.const B 1)).mono
  intro i
  cases he : u i <;> simp [Tree.left, Tree.width, Prim.act]
  omega

theorem BP.right {u : I → Tree} (h : BP B X u) : BP B X (fun i => (u i).right) := by
  apply h.prim .right
  apply (h.width.add (Small.const B 1)).mono
  intro i
  cases he : u i <;> simp [Tree.right, Tree.width, Prim.act]
  omega

theorem BP.fst {v : ∀ i, A i × D i} (h : BP B X v) : BP B X (fun i => (v i).1) :=
  h.raw.left

theorem BP.snd {v : ∀ i, A i × D i} (h : BP B X v) : BP B X (fun i => (v i).2) :=
  h.raw.right

theorem BP.isPair {v : I → Tree} (h : BP B X v) : BP B X (fun i => (v i).isPair) := by
  apply BP.of_raw
  apply h.prim .isPair
  apply (Small.const B 2).mono
  intro i
  change ((v i).isPair.toNat.size + 1) ≤ 2
  cases (v i).isPair <;> decide

theorem BP.widthCode (h : BP B X x) : BP B X (fun i => (encode (x i)).width) := by
  apply BP.of_raw
  apply h.prim .width
  apply (h.width.add (Small.const B 1)).mono
  intro i
  exact Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self) le_rfl


theorem BP.branch {b : I → Bool} (hb : BP B X b)
    (ht : BP (fun i : {i // b i = true} => B i.1) (fun i => X i.1) (fun i => x i.1))
    (hf : BP (fun i : {i // b i = false} => B i.1) (fun i => X i.1) (fun i => x i.1)) :
    BP B X x := by
  obtain ⟨p, a, vp, hp⟩ := hb
  obtain ⟨q, c, vq, hq⟩ := ht
  obtain ⟨r, d, vr, hr⟩ := hf
  refine ⟨.branch p q r,a+c+d,.branch vp vq vr,fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ a+c+d) : ((B i).width + 2)^e ≤ ((B i).width + 2)^(a+c+d) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  have h := (hp i).mono (lift (by omega))
  cases hi : b i with
  | false =>
    rw [hi] at h
    exact .no h ((hr ⟨i,hi⟩).mono (lift (by omega)))
  | true =>
    rw [hi] at h
    exact .yes h ((hq ⟨i,hi⟩).mono (lift (by omega)))

variable {b c : I → Bool} {z : ∀ i, A i}

theorem BP.bite (hb : BP B X b) (hx : BP B X x) (hz : BP B X z) :
    BP B X (fun i => if b i then x i else z i) := by
  apply hb.branch
  · exact (hx.restrict _).congr fun i => (if_pos i.2).symm
  · exact (hz.restrict _).congr fun i => (if_neg (by simp [i.2])).symm

theorem BP.ite {p : I → Prop} [∀ i, Decidable (p i)]
    (hp : BP B X (fun i => decide (p i))) (hx : BP B X x) (hz : BP B X z) :
    BP B X (fun i => if p i then x i else z i) :=
  (hp.bite hx hz).congr fun i => by simp

theorem BP.eq [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]
    (hx : BP B X x) (hz : BP B X z) : BP B X (fun i => decide (x i = z i)) := by
  have hh : BP B X (fun i => decide (encode (x i) = encode (z i))) := by
    apply BP.of_raw
    apply (hx.pair hz).prim .eq
    apply (Small.const B 2).mono
    intro i
    change (decide (encode (x i) = encode (z i))).toNat.size + 1 ≤ 2
    cases decide (encode (x i) = encode (z i)) <;> decide
  exact hh.congr fun i => by simp [FaithfulPack.inj.eq_iff]

theorem BP.bnot (hb : BP B X b) : BP B X (fun i => !(b i)) :=
  (hb.bite (BP.const hb.base false) (BP.const hb.base true)).congr fun i => by cases b i <;> rfl

theorem BP.band (hb : BP B X b) (hc : BP B X c) : BP B X (fun i => b i && c i) :=
  (hb.bite hc (BP.const hb.base false)).congr fun i => by cases b i <;> rfl

theorem BP.bor (hb : BP B X b) (hc : BP B X c) : BP B X (fun i => b i || c i) :=
  (hb.bite (BP.const hb.base true) hc).congr fun i => by cases b i <;> rfl


variable {u v : I → ℕ}

theorem BP.nwire {op : Op} (hw : Wire (.op op)) (hu : BP B X u) (hv : BP B X v)
    (hn : op ≠ .pow) : BP B X (fun i => op.act (u i) (v i)) :=
  (hu.pair hv).prim hw ((op.small_size hu.bitSize hv.bitSize (fun h =>
    (hn h).elim)).add (Small.const B 1))

theorem BP.nadd (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => u i + v i) :=
  nwire .add hu hv (by intro h; cases h)

theorem BP.nsub (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => u i - v i) :=
  nwire .sub hu hv (by intro h; cases h)

theorem BP.nlt (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => decide (u i < v i)) :=
  nwire .lt hu hv (by intro h; cases h)

theorem BP.nle (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => decide (u i ≤ v i)) :=
  nwire .le hu hv (by intro h; cases h)

theorem BP.size (hu : BP B X u) : BP B X (fun i => (u i).size) :=
  (hu.widthCode.nsub (BP.const hu.base 1)).congr fun _ => Nat.add_sub_cancel _ _

theorem BP.log2 (hu : BP B X u) : BP B X (fun i => (u i).log2) := by
  apply (hu.size.nsub (BP.const hu.base 1)).congr
  intro i
  by_cases he : u i = 0
  · rw [he]; rfl
  have h₁ := Nat.lt_size.mpr (Nat.log2_self_le he)
  have h₂ := Nat.size_le.mpr (Nat.lt_log2_self (n := u i))
  omega

end BinaryPT

/- BinaryPT.BitLoop -/

/-!
# Iteration and left shifts for verified programs

Every call of a loop body inherits the original resource budget. The
counter and the current state's code are paired with the actual input.
The budget tree itself is never passed to the program.
-/

namespace BinaryPT

variable {I : Type} {B X : I → Tree}

/-- Compile an iteration whose step is verified on all reachable calls.
The state type can depend on both the input and the iteration number. -/
theorem BP.loop {n : I → ℕ} {A : I → ℕ → Type} [∀ i j, Pack (A i j)]
    (hn : BP B X n) (hs : Small B n) (st : ∀ i j, A i j)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ n i → (encode (st i j)).width ≤ ((B i).width + 2)^k)
    (h0 : BP B X (fun i => st i 0))
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, BSub B X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → BP (fun t => B (σ t)) Y j →
        BP (fun t => B (σ t)) Y (fun t => st (σ t) (j t)) →
        BP (fun t => B (σ t)) Y (fun t => st (σ t) (j t + 1))) :
    BP B X (fun i => st i (n i)) := by
  let J := Σ i, Fin (n i)
  let Z : J → Tree := fun t => B t.1
  let j : J → ℕ := fun t => t.2.val
  let s : J → Tree := fun t => encode (st t.1 (j t))
  let Y : J → Tree := fun t => .pair (X t.1) (.pair (.num (j t)) (s t))
  obtain ⟨kw, hkw⟩ := hw
  obtain ⟨kn, hkn⟩ := hs
  have sx := hn.base.reindex (fun t : J => t.1)
  have sj : Small Z j := ⟨kn, fun t => t.2.isLt.le.trans (hkn t.1)⟩
  have ss : Small Z (fun t => (s t).width) := ⟨kw, fun t => hkw _ _ t.2.isLt.le⟩
  have sy : Small Z (fun t => (Y t).width) := (sx.add (sj.size.succ.add ss).succ).succ
  have hY : BP Z Y Y := BP.input sy
  have hsub : BSub B X Y (fun t => t.1) := hY.left
  have hj : BP Z Y j := BP.of_raw hY.right.left
  have hst : BP Z Y (fun t => st t.1 (j t)) := BP.of_raw hY.right.right
  obtain ⟨b, kb, vb, hb⟩ := hstep hsub (j := j) (fun t => t.2.isLt) hj hst
  obtain ⟨c, kc, vc, hc⟩ := hn
  obtain ⟨a, ka, va, ha⟩ := h0
  let K := max (max kc kn) (max ka kb)
  refine ⟨.loop c a b, K, .loop vc va vb, fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ K) : ((B i).width + 2)^e ≤ ((B i).width + 2)^K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  refine Run.loop (fun u => encode (st i u)) ((hc i).mono (lift (by omega)))
    ((hkn i).trans (lift (by omega))) ((ha i).mono (lift (by omega))) ?_
  intro u hu
  exact (hb ⟨i, u, hu⟩).mono (lift (by omega))

theorem size_mul_two_pow_le (a b : ℕ) : (a * 2 ^ b).size ≤ a.size + b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.pow_pos (by decide))

/-- Shift by repeated doubling, using only addition in the loop body. -/
theorem BP.shift {x y : I → ℕ} (hx : BP B X x) (hy : BP B X y) (hs : Small B y) :
    BP B X (fun i => x i * 2 ^ y i) := by
  refine hy.loop hs (fun i j => x i * 2 ^ j) ?_ ?_ ?_
  · obtain ⟨k, hk⟩ := (hx.bitSize.add hs).succ
    refine ⟨k, fun i j hj => ?_⟩
    have h := (size_mul_two_pow_le (x i) j).trans (Nat.add_le_add le_rfl hj)
    exact (Nat.succ_le_succ h).trans (hk i)
  · exact hx.congr fun _ => by simp
  · intro J Y σ _ j _ _ h
    exact (h.nadd h).congr fun _ => by rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]

end BinaryPT

/- BinaryPT.BitDivision -/

/-!
# Division by descending binary shifts

A single scan computes both the quotient and remainder. With `j` bits
left to process, the state is the quotient and remainder for divisor
`y * 2^j`. Both components are bounded by the dividend. A zero divisor
always leaves the state at `(0,x)`.
-/

namespace BinaryPT.BP

private theorem div_start (x y : ℕ) :
    (0, x) = (x / (y * 2 ^ x.size), x % (y * 2 ^ x.size)) := by
  rcases Nat.eq_zero_or_pos y with rfl | h
  · simp
  · have hlt := (Nat.lt_size_self x).trans_le (Nat.le_mul_of_pos_left _ h)
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private def divStep (d : ℕ) (qr : ℕ × ℕ) : ℕ × ℕ :=
  if decide (0 < d) && decide (d ≤ qr.2) then (qr.1 + qr.1 + 1, qr.2 - d)
  else (qr.1 + qr.1, qr.2)

private theorem div_step (x d : ℕ) :
    divStep d (x / (d * 2), x % (d * 2)) = (x / d, x % d) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp [divStep]
  have hr := Nat.mod_lt x (Nat.mul_pos h (show 0 < 2 by decide))
  have he := Nat.mod_add_div x (d * 2)
  simp only [divStep, decide_eq_true h, Bool.true_and, decide_eq_true_eq]
  split
  · symm
    rw [Prod.mk.injEq, Nat.div_mod_unique h, Nat.mul_add, Nat.mul_one, ← Nat.two_mul,
      ← Nat.mul_assoc]
    omega
  · symm
    rw [Prod.mk.injEq, Nat.div_mod_unique h, ← Nat.two_mul, ← Nat.mul_assoc]
    omega

private theorem div_width (x d : ℕ) :
    (encode (x / d, x % d)).width ≤ (encode x).width + (encode x).width + 1 :=
  Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_self x d)))
    (Nat.succ_le_succ (Nat.size_le_size (Nat.mod_le x d))))

private def divState (x y j : ℕ) : ℕ × ℕ :=
  let d := y * 2 ^ (x.size - j)
  (x / d, x % d)

private theorem divState_step (x y j : ℕ) (hj : j < x.size) :
    divStep (y * 2 ^ (x.size - (j + 1))) (divState x y j) = divState x y (j + 1) := by
  have hs : x.size - j = x.size - (j + 1) + 1 := by omega
  unfold divState
  rw [hs, pow_succ, ← Nat.mul_assoc]
  exact div_step _ _

private theorem divState_end (x y : ℕ) : divState x y x.size = (x / y, x % y) := by
  simp [divState]

variable {I : Type} {B X : I → Tree} {x y : I → ℕ}

/-- The operations used to produce the next digit are comparisons, additions
and one truncated subtraction. -/
private theorem divStep_verified {d : I → ℕ} {qr : I → ℕ × ℕ}
    (hd : BP B X d) (hs : BP B X qr) : BP B X (fun i => divStep (d i) (qr i)) := by
  have hb := ((BP.const hd.base (0 : ℕ)).nlt hd).band (hd.nle hs.snd)
  have hq := hs.fst.nadd hs.fst
  exact hb.bite ((hq.nadd (BP.const hd.base (1 : ℕ))).pair (hs.snd.nsub hd))
    (hq.pair hs.snd)

/-- One long division gives both results. No numerical bound on the values
of either operand is needed, only a polynomial bound on the binary widths. -/
theorem ndivMod (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i / y i, x i % y i)) := by
  let st := fun i => divState (x i) (y i)
  obtain ⟨k, hk⟩ := (hx.width.add hx.width).succ
  have h0 : BP B X (fun i => st i 0) :=
    ((BP.const hx.base (0 : ℕ)).pair hx).congr fun i => div_start (x i) (y i)
  refine (hx.size.loop (A := fun _ _ => ℕ × ℕ) hx.bitSize st
    ⟨k, fun i j _ => (div_width (x i) (y i * 2 ^ ((x i).size - j))).trans (hk i)⟩
    h0 ?_).congr fun i => divState_end (x i) (y i)
  intro J Y σ hs j hj hjp hst
  have he := (hx.size.pull hs).nsub (hjp.nadd (BP.const hjp.base (1 : ℕ)))
  have hb := (hx.bitSize.reindex σ).sub (fun t => j t + 1)
  have hd := (hy.pull hs).shift he hb
  exact (divStep_verified hd hst).congr fun t =>
    divState_step (x (σ t)) (y (σ t)) (j t) (hj t)

theorem ndiv (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i / y i) :=
  (hx.ndivMod hy).fst

theorem nmod (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i % y i) :=
  (hx.ndivMod hy).snd

end BinaryPT.BP

/- BinaryPT.BitIndex -/

/-! The index of a bit may be exponentially larger than the input width. -/
namespace BinaryPT

theorem BP.testBit {I : Type} {B X : I → Tree} {u v : I → ℕ}
    (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => (u i).testBit (v i)) := by
  have hk := (hv.nle hu.size).ite hv hu.size
  have hs := hu.bitSize.mono (g := fun i => if v i ≤ (u i).size then v i else (u i).size)
    fun i => by split <;> omega
  have h1 := BP.const hu.base (1 : ℕ)
  have hd := h1.shift hk hs
  apply (((hu.ndiv hd).nmod (BP.const hu.base 2)).eq h1).congr
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, one_mul]
  split
  · rfl
  next h =>
    have h₁ := Nat.lt_size_self (u i)
    have h₂ : u i < 2 ^ v i := Nat.size_le.mp (by omega)
    rw [Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂]

theorem BP.treeVal {I : Type} {B X u : I → Tree} (hu : BP B X u) :
    BP B X (fun i => (u i).val) := by
  apply (hu.isPair.bite (BP.const hu.base (Tree.num 0)) hu).of_encode
  intro i
  cases u i <;> rfl

end BinaryPT

/- BinaryPT.BitBezoutState -/

/-!
# A fixed-length trace for the extended Euclidean algorithm

The state contains two rows. A zero first remainder freezes the state.
Two transitions decrease the bit length of a positive first remainder,
so twice its original bit length suffices for the whole computation.
-/

namespace BinaryPT.BitBezout

abbrev Row := ℕ × ℤ × ℤ
abbrev State := Row × Row

def start (x y : ℕ) : State := ((x, 1, 0), (y, 0, 1))

def step (u : State) : State :=
  if u.1.1 = 0 then u else
    let q := (u.2.1 : ℤ) / u.1.1
    ((u.2.1 % u.1.1, u.2.2.1 - q * u.1.2.1, u.2.2.2 - q * u.1.2.2), u.1)

def trace (x y j : ℕ) : State := step^[j] (start x y)

theorem trace_succ (x y j : ℕ) : trace x y (j + 1) = step (trace x y j) :=
  Function.iterate_succ_apply' _ _ _

private def result (u : State) : Row :=
  Nat.xgcdAux u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2.1 u.2.2.2

private theorem result_step (u : State) : result (step u) = result u := by
  rcases Nat.eq_zero_or_pos u.1.1 with h | h
  · rw [step, if_pos h]
  rw [step, if_neg h.ne']
  exact (Nat.xgcdAux_rec h).symm

private theorem remainder_step (u : State) :
    (step u).1.1 = if u.1.1 = 0 then 0 else u.2.1 % u.1.1 := by
  unfold step
  split <;> simp_all

private theorem half {x r : ℕ} (hr : 0 < r) (hx : r < x) : 2 * (x % r) < x := by
  have hmod := Nat.mod_lt x hr
  have hmul := Nat.le_mul_of_pos_right r (Nat.div_pos hx.le hr)
  have hdiv := Nat.mod_add_div x r
  omega

private theorem two_steps {k : ℕ} {u : State} (h : u.1.1 < 2 ^ (k + 1)) :
    (step (step u)).1.1 < 2 ^ k := by
  rw [remainder_step, remainder_step]
  rcases Nat.eq_zero_or_pos u.1.1 with hx | hx
  · simp [hx]
  rw [if_neg hx.ne']
  rcases Nat.eq_zero_or_pos (u.2.1 % u.1.1) with hr | hr
  · simp [hr]
  rw [if_neg hr.ne', step, if_neg hx.ne']
  have hh := half hr (Nat.mod_lt _ hx)
  rw [pow_succ] at h
  change u.1.1 % (u.2.1 % u.1.1) < 2 ^ k
  omega

private theorem finish (u : State) (k : ℕ) (h : u.1.1 < 2 ^ k) :
    (step^[2 * k] u).2 = result u := by
  induction k generalizing u with
  | zero =>
    have h0 : u.1.1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    simp only [Nat.mul_zero, Function.iterate_zero_apply, result, h0, Nat.xgcd_zero_left]
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih _ (two_steps h), result_step, result_step]

theorem correct (x y : ℕ) :
    (trace x y (2 * x.size)).2 = (x.gcd y, x.gcdA y, x.gcdB y) := by
  rw [trace, finish _ _ (Nat.lt_size_self x)]
  exact (Nat.xgcdAux_val x y).trans (congrArg (Prod.mk (x.gcd y)) (Nat.xgcd_val x y))

private def Inv (m : ℕ) (u : State) : Prop :=
  u.1.1 ≤ m ∧ u.2.1 ≤ m ∧
  BezoutColumn m u.1.1 u.2.1 u.1.2.1 u.2.2.1 ∧
  BezoutColumn m u.1.1 u.2.1 u.1.2.2 u.2.2.2

private theorem Inv.step {m : ℕ} {u : State} (h : Inv m u) :
    Inv m (BitBezout.step u) := by
  rcases Nat.eq_zero_or_pos u.1.1 with hx | hx
  · rwa [BitBezout.step, if_pos hx]
  rw [BitBezout.step, if_neg hx.ne']
  exact ⟨(Nat.mod_lt _ hx).le.trans h.1, h.1, h.2.2.1.step hx, h.2.2.2.step hx⟩

private theorem initial {x y m : ℕ} (hm : 1 ≤ m) (hx : x ≤ m) (hy : y ≤ m) :
    Inv m (start x y) := by
  simp [Inv, start, BezoutColumn, hm, hx, hy]

private theorem row_width {u : Row} {m : ℕ}
    (hr : u.1 ≤ m) (hs : u.2.1.natAbs ≤ m) (ht : u.2.2.natAbs ≤ m) :
    (encode u).width ≤ 3 * m.size + 11 := by
  simp only [width_encode_prod, width_encode_nat, width_encode_int]
  have h₁ := Nat.size_le_size hr
  have h₂ := Nat.size_le_size hs
  have h₃ := Nat.size_le_size ht
  have h₄ := Bool.toNat_le (decide (u.2.1 < 0))
  have h₅ := Bool.toNat_le (decide (u.2.2 < 0))
  omega

private theorem Inv.width {m : ℕ} {u : State} (h : Inv m u) :
    (encode u).width ≤ 6 * m.size + 23 := by
  obtain ⟨hx, hy, ha, hb⟩ := h
  have h₁ := row_width (u := u.1) hx ha.1 hb.1
  have h₂ := row_width (u := u.2) hy ha.2.1 hb.2.1
  rw [width_encode_prod]
  omega

/-- The state width bound holds at every iteration, including after termination. -/
theorem trace_width (x y j : ℕ) :
    (encode (trace x y j)).width ≤ 6 * (x.size + y.size) + 29 := by
  have h : Inv (2 ^ (x.size + y.size)) (trace x y j) := by
    induction j with
    | zero =>
      exact initial Nat.one_le_two_pow (Nat.size_le.mp (Nat.le_add_right _ _)).le
        (Nat.size_le.mp (Nat.le_add_left _ _)).le
    | succ j ih => rw [trace_succ]; exact ih.step
  have hw := h.width
  rw [Nat.size_pow] at hw
  omega

end BinaryPT.BitBezout

/- BinaryPT.BitMultiply -/

/-!
# Multiplication and exponentiation using verified arithmetic

Read the multiplier from the most significant bit down. With k bits
remaining, the second component is the contribution of all higher bits.
The remainder in the invariant is a mathematical description of the
state. Each transition uses only shifts, comparison, subtraction and
addition.
-/

namespace BinaryPT.BP

private def mulState (x y k : ℕ) : ℕ × ℕ :=
  let r := y % 2^k
  (r, x * (y - r))

private theorem mulState_init (x y : ℕ) : mulState x y y.size = (y, 0) := by
  simp only [mulState, Nat.mod_eq_of_lt (Nat.lt_size_self _), Nat.sub_self, Nat.mul_zero]

private theorem mulState_end (x y : ℕ) : (mulState x y 0).2 = x * y := by
  simp only [mulState, pow_zero, Nat.mod_one, Nat.sub_zero]

private theorem mulState_width (x y k : ℕ) :
    (encode (mulState x y k)).width ≤ x.size + y.size + y.size + 3 := by
  simp only [mulState, width_encode_prod, width_encode_nat]
  have h := size_mul_le x (y - y % 2^k)
  have hr := size_mod_le y (2^k)
  have hp := size_sub_le y (y % 2^k)
  omega

private theorem mulState_step (x y k : ℕ) :
    let s := mulState x y (k+1)
    (if 2^k ≤ s.1 then (s.1 - 2^k, s.2 + x * 2^k) else s) = mulState x y k := by
  let r := y % 2^(k+1)
  have hr : r < 2^k + 2^k := by
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have he : r % 2^k = y % 2^k := by
    apply Nat.mod_mod_of_dvd
    rw [pow_succ]
    exact dvd_mul_right _ _
  change (if 2^k ≤ r then (r - 2^k, x * (y-r) + x * 2^k) else (r, x * (y-r))) =
    (y % 2^k, x * (y - y % 2^k))
  rw [← he]
  split
  next h =>
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show r - 2^k < 2^k by omega), ← Nat.mul_add]
    have hy : r ≤ y := Nat.mod_le _ _
    rw [show y-r+2^k = y-(r-2^k) by omega]
  next h => rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]

variable {I : Type} {B X : I → Tree} {x y : I → ℕ}

theorem nmul (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => x i * y i) := by
  let st := fun i (j : ℕ) => mulState (x i) (y i) ((y i).size - j)
  obtain ⟨k, hk⟩ := ((hx.bitSize.add hy.bitSize).add hy.bitSize).add (Small.const B 3)
  have h0 : BP B X (fun i => st i 0) := by
    apply (hy.pair (BP.const hx.base (0 : ℕ))).congr
    intro i
    unfold st
    rw [Nat.sub_zero, mulState_init]
  have hfinal : BP B X (fun i => st i (y i).size) := by
    refine hy.size.loop (A := fun _ _ => ℕ × ℕ) hy.bitSize st
      ⟨k, fun i _ _ => (mulState_width _ _ _).trans (hk i)⟩ h0 ?_
    intro J Y σ hs j hj hjp hu
    have h1 := BP.const hjp.base (1 : ℕ)
    have he := (hy.size.pull hs).nsub (hjp.nadd h1)
    have hsmall := (hy.bitSize.reindex σ).sub (fun t => j t + 1)
    have hp := (h1.shift he hsmall).congr
      (z := fun t => 2 ^ ((y (σ t)).size - (j t + 1))) (fun _ => one_mul _)
    have hq := (hx.pull hs).shift he hsmall
    have ht := (hu.fst.nsub hp).pair (hu.snd.nadd hq)
    apply ((hp.nle hu.fst).ite ht hu).congr
    intro t
    have h : (y (σ t)).size - j t = (y (σ t)).size - (j t + 1) + 1 := by
      have := hj t
      omega
    unfold st
    rw [h]
    exact mulState_step _ _ _
  apply hfinal.snd.congr
  intro i
  unfold st
  rw [Nat.sub_self, mulState_end]

/-- With base zero or one, only the distinction between zero and
positive exponents matters. -/
private def rounds (x y : ℕ) :=
  if x ≤ 1 then (if y = 0 then 0 else 1) else y

private theorem rounds_le (x y : ℕ) : rounds x y ≤ (x^y).size + 1 := by
  unfold rounds
  split
  next _ => split <;> omega
  next h =>
    have hl := Nat.size_le_size (Nat.pow_le_pow_left (show 2 ≤ x by omega) y)
    rw [Nat.size_pow] at hl
    omega

private theorem rounds_pow (x y : ℕ) : x ^ rounds x y = x^y := by
  unfold rounds
  split
  next h =>
    split
    next hy => rw [hy]
    next hy =>
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · rw [pow_one, zero_pow hy]
      · rw [one_pow, one_pow]
  next _ => rfl

private theorem rounds_width (x y j : ℕ) (hj : j ≤ rounds x y) :
    (encode (x ^ j)).width ≤ (x ^ y).size + 2 := by
  rw [width_encode_nat]
  by_cases h : x ≤ 1
  · have hl := Nat.size_le_size (Nat.pow_le_pow_left h j)
    rw [one_pow, Nat.size_one] at hl
    omega
  · rw [rounds, if_neg h] at hj
    have hl := Nat.size_le_size (Nat.pow_le_pow_right (show 0 < x by omega) hj)
    omega

/-- The size of the result controls all powers along the run as well
as the number of multiplications. The bound is never supplied as data. -/
theorem npow (hx : BP B X x) (hy : BP B X y)
    (hs : Small B (fun i => (x i ^ y i).size)) : BP B X (fun i => x i ^ y i) := by
  have h1 := BP.const hx.base (1 : ℕ)
  have h0 := BP.const hx.base (0 : ℕ)
  have hn : BP B X (fun i => rounds (x i) (y i)) :=
    (hx.nle h1).ite ((hy.eq h0).ite h0 h1) hy
  have hs' : Small B (fun i => rounds (x i) (y i)) := hs.succ.mono fun _ => rounds_le _ _
  obtain ⟨k,hk⟩ := hs.add (Small.const B 2)
  refine (hn.loop (A := fun _ _ => ℕ) hs' (fun i j => x i ^ j)
    ⟨k, fun i j hj => (rounds_width _ _ j hj).trans (hk i)⟩ ?_ ?_).congr
      (fun _ => rounds_pow _ _)
  · exact h1.congr fun _ => (pow_zero _).symm
  · intro J Y σ h j _ _ hu
    exact (hu.nmul (hx.pull h)).congr fun _ => (pow_succ _ _).symm

end BinaryPT.BP

/- BinaryPT.BitSigned -/

/-! Signed arithmetic, now proved using only the four elementary operations. -/
namespace BinaryPT.BP

variable {I : Type} {B X : I → Tree} {a b : I → ℕ} {x y : I → ℤ}

theorem inatAbs (hx : BP B X x) : BP B X (fun i => (x i).natAbs) := hx.raw.right

theorem isNeg (hx : BP B X x) : BP B X (fun i => decide (x i < 0)) := hx.raw.left

theorem icast (ha : BP B X a) : BP B X (fun i => (a i : ℤ)) := by
  apply ((BP.const ha.base false).pair ha).of_encode
  intro i
  simp [show ¬(a i : ℤ) < 0 by omega]

/-- Signed difference of natural numbers. -/
theorem idiff (ha : BP B X a) (hb : BP B X b) : BP B X (fun i => (a i : ℤ) - b i) := by
  apply ((ha.nlt hb).pair ((ha.nsub hb).nadd (hb.nsub ha))).of_encode
  intro i
  have hs : decide (a i < b i) = decide ((a i : ℤ) - b i < 0) :=
    decide_eq_decide.mpr (by omega)
  have hv : a i - b i + (b i - a i) = ((a i : ℤ) - b i).natAbs := by omega
  rw [encode_prod, encode_bool, encode_nat, encode_int, hs, hv]

theorem itoNat (hx : BP B X x) : BP B X (fun i => (x i).toNat) := by
  apply (hx.isNeg.ite (BP.const hx.base (0 : ℕ)) hx.inatAbs).congr
  intro i
  split <;> omega

theorem inegToNat (hx : BP B X x) : BP B X (fun i => (-x i).toNat) := by
  apply (hx.isNeg.ite hx.inatAbs (BP.const hx.base (0 : ℕ))).congr
  intro i
  split <;> omega

theorem ineg (hx : BP B X x) : BP B X (fun i => -x i) :=
  (hx.inegToNat.idiff hx.itoNat).congr fun _ => by omega

theorem iadd (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i + y i) :=
  ((hx.itoNat.nadd hy.itoNat).idiff (hx.inegToNat.nadd hy.inegToNat)).congr
    fun _ => by omega

theorem isub (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i - y i) :=
  (hx.iadd hy.ineg).congr fun _ => (sub_eq_add_neg _ _).symm

private theorem mul_parts (x y : ℤ) :
    ((x.toNat * y.toNat + (-x).toNat * (-y).toNat : ℕ) : ℤ) -
      ((x.toNat * (-y).toNat + (-x).toNat * y.toNat : ℕ) : ℤ) = x * y := by
  simp only [Int.natCast_add, Int.natCast_mul]
  calc
    _ = (↑x.toNat - ↑(-x).toNat : ℤ) * (↑y.toNat - ↑(-y).toNat : ℤ) := by
      rw [sub_mul, mul_sub, mul_sub]
      omega
    _ = _ := by rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

theorem imul (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i * y i) := by
  have hp := (hx.itoNat.nmul hy.itoNat).nadd (hx.inegToNat.nmul hy.inegToNat)
  have hn := (hx.itoNat.nmul hy.inegToNat).nadd (hx.inegToNat.nmul hy.itoNat)
  exact (hp.idiff hn).congr fun _ => mul_parts _ _

end BinaryPT.BP

/- BinaryPT.BitBezout -/

/-!
# Verified extended Euclidean division

One bounded loop computes the gcd and both coefficients chosen by
`Nat.xgcdAux`. A division in the loop body produces a quotient shared by
both signed updates together with the new remainder.
-/

namespace BinaryPT.BP

open BitBezout

variable {I : Type} {B X : I → Tree} {x y : I → ℕ}

private theorem bezout_step {u : I → State} (h : BP B X u) :
    BP B X (fun i => step (u i)) := by
  let v := fun i => (u i, (u i).2.1 / (u i).1.1, (u i).2.1 % (u i).1.1)
  have hp : BP B X v := h.pair (h.snd.fst.ndivMod h.fst.fst)
  let Y := fun i => encode (v i)
  have hv : BP B Y v := BP.of_raw (BP.input hp.width)
  have hu : BP B Y u := hv.fst
  have hq : BP B Y (fun i => ((u i).2.1 : ℤ) / (u i).1.1) :=
    hv.snd.fst.icast.congr fun _ => Int.natCast_ediv _ _
  have ha := hu.snd.snd.fst.isub (hq.imul hu.fst.snd.fst)
  have hb := hu.snd.snd.snd.isub (hq.imul hu.fst.snd.snd)
  have hr := hv.snd.snd.pair (ha.pair hb)
  have hz := h.fst.fst.eq (BP.const h.base (0 : ℕ))
  exact hz.ite h ((hr.pair hu.fst).pull (σ := id) hp.raw)

/-- A single verified program computes the complete Bézout triple. -/
theorem bezout (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => ((x i).gcd (y i), (x i).gcdA (y i), (x i).gcdB (y i))) := by
  let st := fun i j => trace (x i) (y i) j
  have hn : BP B X (fun i => 2 * (x i).size) :=
    (hx.size.nadd hx.size).congr fun _ => (Nat.two_mul _).symm
  have hs := (Small.const B 2).mul hx.bitSize
  have h0 : BP B X (fun i => st i 0) :=
    (hx.pair (BP.const hx.base ((1, 0) : ℤ × ℤ))).pair
      (hy.pair (BP.const hx.base ((0, 1) : ℤ × ℤ)))
  obtain ⟨k, hk⟩ := ((Small.const B 6).mul (hx.bitSize.add hy.bitSize)).add (Small.const B 29)
  have hf : BP B X (fun i => st i (2 * (x i).size)) := by
    refine hn.loop (A := fun _ _ => State) hs st
      ⟨k, fun i j _ => (trace_width (x i) (y i) j).trans (hk i)⟩ h0 ?_
    intro J Y σ _ j _ _ hu
    exact (bezout_step hu).congr fun _ => (trace_succ _ _ _).symm
  exact hf.snd.congr fun _ => correct _ _

theorem gcd (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i).gcd (y i)) :=
  (hx.bezout hy).fst

theorem gcdA (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i).gcdA (y i)) :=
  (hx.bezout hy).snd.fst

theorem gcdB (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i).gcdB (y i)) :=
  (hx.bezout hy).snd.snd

end BinaryPT.BP

/- BinaryPT.BitOps -/

/-! Every numerical instruction has a program over the elementary operations.
Its resource budget can depend on the output width, even though the only
input supplied to the program is the initial tree. -/
namespace BinaryPT

theorem BP.operation {I : Type} {B X : I → Tree} {x y : I → ℕ}
    (op : Op) (hx : BP B X x) (hy : BP B X y)
    (hs : Small B (fun i => (op.act (x i) (y i)).size)) :
    BP B X (fun i => op.act (x i) (y i)) := by
  cases op with
  | add => exact hx.nadd hy
  | sub => exact hx.nsub hy
  | mul => exact hx.nmul hy
  | div => exact hx.ndiv hy
  | mod => exact hx.nmod hy
  | pow => exact hx.npow hy hs
  | lt => exact hx.nlt hy
  | le => exact hx.nle hy
  | size => exact hx.size
  | log2 => exact hx.log2
  | bit => exact hx.testBit hy
  | gcd => exact hx.gcd hy
  | magA => exact (hx.gcdA hy).inatAbs
  | magB => exact (hx.gcdB hy).inatAbs
  | negA => exact (hx.gcdA hy).isNeg
  | negB => exact (hx.gcdB hy).isNeg

namespace StackVM

/-- A combined width budget is used only in the proof. -/
private def budget (p : Prim) (x : Tree) := Tree.pair x (p.act x)

theorem implements_op_of_verified
    (hc : ∀ {p : Prog}, Verified p → Compiled p) (op : Op) : Implements (.op op) := by
  let t := Prim.op op
  have hin : BP (budget t) id id := BP.input
    ((Small.width _).mono fun _ => le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
  have hs : Small (budget t) (fun x => (op.act x.left.val x.right.val).size) := by
    apply (Small.width _).mono
    intro x
    change (op.act x.left.val x.right.val).size ≤
      x.width + ((op.act x.left.val x.right.val).size + 1) + 1
    omega
  obtain ⟨p,k,hv,hp⟩ := BP.operation op hin.left.treeVal hin.right.treeVal hs
  exact (hc hv).implementsOfRun ((PolyBound.id.add (.const 3)).pow k) hp

end StackVM
end BinaryPT

/- BinaryPT.Arithmetic -/

/-!
# Eliminating the arithmetic operations

This is an acyclic lowering. The loop compiler only needs addition and
comparison. These have direct implementations independent of the loop
compiler and of the algorithms for multiplication and extended gcd.
-/

namespace BinaryPT

open StackVM

theorem Wire.implements {p : Prim} (h : Wire p) : Implements p := by
  cases h with
  | copy => exact .copy
  | lit t => exact .lit t
  | left => exact .left
  | right => exact .right
  | isPair => exact .isPair
  | eq => exact .eq
  | width => exact width_of_add .add
  | add => exact .add
  | sub => exact .sub
  | lt => exact .lt
  | le => exact .le

theorem Verified.compiled_of_loop
    (hloop : ∀ {c a b : Prog}, Compiled c → Compiled a → Compiled b →
      Compiled (.loop c a b)) {p : Prog} (h : Verified p) : Compiled p := by
  induction h with
  | prim h => exact .prim h.implements
  | seq _ _ u v => exact .seq u v
  | pair _ _ u v => exact .pair u v
  | branch _ _ _ c u v => exact .branch c u v
  | loop _ _ _ c u v => exact hloop c u v

theorem arithmetic_of_loop
    (hloop : ∀ {c a b : Prog}, Compiled c → Compiled a → Compiled b →
      Compiled (.loop c a b)) : Arithmetic :=
  ⟨width_of_add .add, implements_op_of_verified (Verified.compiled_of_loop hloop)⟩

/-- No arithmetic subroutines remain as assumptions. -/
theorem arithmetic : StackVM.Arithmetic :=
  arithmetic_of_loop fun hc ha hb => .loop hc ha hb .add .lt

end BinaryPT

end ECSolve.TraceCRT

namespace ECSolve.TraceCRT.BinaryPT

open StackVM

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- A uniform polynomial computation can be called with arbitrary
binary stacks below the two arguments. All other stacks start and end empty. -/
theorem P.bitMachine (h : P X v) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i, ∀ s a : Word,
      m.Runs (io ((X i).bits ++ s) a) (io ((encode (v i)).bits ++ s) a)
        (((X i).width + 2)^k) :=
  h.stackMachineSuffix arithmetic

/-- The bound here counts steps of a single finite-control machine.
The polynomial and the machine are fixed before any input is supplied. -/
theorem P.bitSteps (h : P X v) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i,
      m.step^[(((X i).bits.length + 2)^k)] (some m.start, io (X i).bits []) =
        (none, io (encode (v i)).bits []) :=
  h.stackSteps arithmetic

#print axioms arithmetic
#print axioms P.bitMachine
#print axioms P.bitSteps

end ECSolve.TraceCRT.BinaryPT
