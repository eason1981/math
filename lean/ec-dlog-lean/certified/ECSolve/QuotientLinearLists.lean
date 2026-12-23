/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryPT.FitLookup and BinaryPT.ListMapDedup.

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

import ECSolve.TraceCRTLists
import Mathlib.Data.List.Dedup

namespace ECSolve.TraceCRT

/-!
# First-match lookup on encoded tables

The fold keeps the first value of each suffix at the requested key.
Only the key representation needs to support equality.
-/

namespace BinaryPT

private theorem lookup_eq_foldr {A B : Type} [DecidableEq A] (a : A) (xs : List (A × B)) :
    xs.lookup a = xs.foldr (fun p z => if a = p.1 then Option.some p.2 else z) none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨u,v⟩
    by_cases h : a = u
    · subst u
      simp
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, h, ih]

theorem P.lookup {I : Type} {X : I → Tree} {A B : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]
    {xs : ∀ i, List (A i × B i)} {a : ∀ i, A i} (hxs : P X xs) (ha : P X a) :
    P X (fun i => (xs i).lookup (a i)) := by
  refine (hxs.foldr_of_width_le (P.none X B)
    (f := fun i p z => if a i = p.1 then Option.some p.2 else z) ?_ ?_).congr
    (fun _ => (lookup_eq_foldr _ _).symm)
  · intro J Y σ hs p z hp hz
    exact ((ha.pull hs).eq hp.fst).ite hp.snd.some hz
  · intro i p z
    split
    · rw [width_encode_some, width_encode_prod]
      omega
    · omega

end BinaryPT

/-!
# Pairwise filtering and duplicate removal

Each accumulator is a sublist of the corresponding suffix. The test
therefore needs to run only on members of the original input list.
-/

namespace BinaryPT

theorem width_encode_sublist {α : Type} [Pack α] {xs ys : List α} (h : xs.Sublist ys) :
    (encode xs).width ≤ (encode ys).width := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [width_encode_cons]; omega
  | cons_cons a _ ih => rw [width_encode_cons, width_encode_cons]; omega

namespace P

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
  {xs : ∀ i, List (A i)}

section

variable {r : ∀ i, A i → A i → Prop} [∀ i, DecidableRel (r i)]

theorem pwFilter_of_mem (hxs : P X xs)
    (hr : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {x y : ∀ j, A (σ j)}, (∀ j, x j ∈ xs (σ j)) → (∀ j, y j ∈ xs (σ j)) →
        P Y x → P Y y → P Y (fun j => decide (r (σ j) (x j) (y j)))) :
    P X (fun i => (xs i).pwFilter (r i)) := by
  let step (i : I) (x : A i) (acc : List (A i)) :=
    if ∀ y ∈ acc, r i x y then x :: acc else acc
  refine hxs.foldr_of_step (f := step) (nil (A := A)) ?_ ?_
  · intro J Y σ hs n hn _ hx ha
    let x (j : J) := (xs (σ j))[n j]'(hn j)
    let acc (j : J) := ((xs (σ j)).drop (n j + 1)).pwFilter (r (σ j))
    have hacc : P Y acc := ha
    have htest : PFOnList Y acc (fun j y => decide (r (σ j) (x j) y)) := by
      intro K Z τ ht y hym hy
      exact hr (hs.trans ht) (fun k => List.getElem_mem (hn (τ k)))
        (fun k => List.mem_of_mem_drop (List.pwFilter_subset _ (hym k))) (hx.pull ht) hy
    have hall : P Y (fun j => decide (∀ y ∈ acc j, r (σ j) (x j) y)) :=
      (hacc.all (p := fun j y => decide (r (σ j) (x j) y)) htest).congr fun _ => by
        rw [Bool.eq_iff_iff]
        simp
    exact hall.ite (hx.cons hacc) hacc
  · obtain ⟨k, hk⟩ := hxs.width
    refine ⟨k, fun i j _ => ?_⟩
    exact (width_encode_sublist (List.pwFilter_sublist (R := r i) ((xs i).drop j))).trans
      ((width_encode_drop_le _ _).trans (hk i))

theorem pwFilter (hxs : P X xs) (hr : PF₂ X (fun i x y => decide (r i x y))) :
    P X (fun i => (xs i).pwFilter (r i)) := by
  apply hxs.pwFilter_of_mem
  intro J Y σ h x y _ _ hx hy
  exact hr h hx hy

end

variable [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]

/-- Mathlib keeps the last occurrence of each value. -/
theorem dedup (hxs : P X xs) : P X (fun i => (xs i).dedup) := by
  apply hxs.pwFilter (r := fun _ x y => x ≠ y)
  intro J Y σ _ x y hx hy
  exact (hx.eq hy).bnot.congr fun _ => decide_not.symm

theorem nodup (hxs : P X xs) : P X (fun i => decide (xs i).Nodup) :=
  (hxs.dedup.eq hxs).congr fun _ => by simp [List.dedup_eq_self]

theorem mem {x : ∀ i, A i} (hx : P X x) (hxs : P X xs) :
    P X (fun i => decide (x i ∈ xs i)) := by
  refine (hxs.any (p := fun i y => decide (y = x i)) ?_).congr ?_
  · intro J Y σ h y _ hy
    exact hy.eq (hx.pull h)
  · intro i
    rw [Bool.eq_iff_iff]
    simp

end P

end BinaryPT

end ECSolve.TraceCRT
