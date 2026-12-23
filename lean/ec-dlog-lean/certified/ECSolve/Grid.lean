import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Indices for evaluating a two-dimensional net by a halving ladder

An index (m,k) represents m times the second marked point plus k times
the anchor. A layer can be stored as a rectangle of five by eleven entries.
-/

namespace ECSolve.Grid

abbrev Idx := ℤ × ℤ

def up (p : Idx) : Idx := (p.1,p.2+1)
def down (p : Idx) : Idx := (p.1,p.2-1)

def small (p : Idx) : Bool :=
  decide ((p.1 = 0 ∧ -4 ≤ p.2 ∧ p.2 ≤ 4) ∨
          ((p.1 = 1 ∨ p.1 = -1) ∧ -2 ≤ p.2 ∧ p.2 ≤ 2))

def center (p : Idx) : Idx := (p.1/2,p.2/2)

def left (p : Idx) : Idx :=
  let m := p.1
  let k := p.2
  let i := (m+1)/2
  let j := m/2
  (i, if i = j then k/2+1 else
    if (m < 0 ∧ 0 ≤ k) ∨ (0 ≤ m ∧ k < 0) then (k+1)/2 else k/2)

def right (p : Idx) : Idx := (p.1-(left p).1,p.2-(left p).2)

def pivot (p : Idx) : Idx :=
  ((left p).1 - (right p).1,(left p).2 - (right p).2)

def child (p q : Idx) : Prop :=
  q = left p ∨ q = up (left p) ∨ q = down (left p) ∨
  q = right p ∨ q = up (right p) ∨ q = down (right p)

def Near (c p : Idx) : Prop :=
  c.1-2 ≤ p.1 ∧ p.1 ≤ c.1+2 ∧ c.2-5 ≤ p.2 ∧ p.2 ≤ c.2+5

def Bounded (t : ℕ) (p : Idx) : Prop :=
  p.1.natAbs ≤ 2^t ∧ p.2.natAbs ≤ 2^t+4

theorem pivot_cases (p : Idx) :
    pivot p = (0,1) ∨ pivot p = (0,2) ∨ pivot p = (1,0) ∨
      pivot p = (1,1) ∨ pivot p = (1,-1) := by
  simp only [pivot,right,left,Prod.mk.injEq]
  split_ifs <;> omega

theorem pivot_small (p : Idx) : small (pivot p) = true := by
  rcases pivot_cases p with h|h|h|h|h <;> rw [h] <;> decide

theorem child_bounds {p q : Idx} (h : child p q) :
    p.1-1 ≤ 2*q.1 ∧ 2*q.1 ≤ p.1+1 ∧ p.2-4 ≤ 2*q.2 ∧ 2*q.2 ≤ p.2+4 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [up,down,right,left] <;> split_ifs <;> omega

theorem child_near {c p q : Idx} (hp : Near c p) (h : child p q) : Near (center c) q := by
  have hh := child_bounds h
  unfold Near at *
  simp only [center]
  omega

theorem child_bounded {t : ℕ} {p q : Idx} (hp : Bounded (t+1) p) (h : child p q) :
    Bounded t q := by
  have hh := child_bounds h
  unfold Bounded at *
  rw [Nat.pow_succ] at hp
  omega

def Middle (p : Idx) : Prop :=
  (p.1 = 0 ∧ p.2.natAbs ≤ 5) ∨ (p.1.natAbs = 1 ∧ p.2.natAbs ≤ 3)

theorem start {p q : Idx} (hp : Bounded 0 p) (h : child p q) : Middle q := by
  simp only [Bounded,Nat.pow_zero] at hp
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Middle,up,down,right,left] <;> split_ifs <;> omega

theorem inner {p q : Idx} (hp : Middle p) (h : child p q) : small q = true := by
  unfold Middle at hp
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [small,decide_eq_true_eq,up,down,right,left] <;> split_ifs <;> simp only [decide_eq_true_eq] <;> omega

def depth (p : Idx) := Nat.clog 2 (max p.1.natAbs p.2.natAbs)

theorem at_depth (p : Idx) : Bounded (depth p) p := by
  have h : max p.1.natAbs p.2.natAbs ≤ 2^depth p := Nat.le_pow_clog (by decide) _
  unfold Bounded
  omega

end ECSolve.Grid
