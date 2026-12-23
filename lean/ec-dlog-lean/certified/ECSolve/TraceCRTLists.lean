/-
Adapted from the following BinaryPT modules in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
Container, ListBasic, Fold, ListMapBound, ListMap, Range.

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
import Mathlib.Data.List.FinRange

namespace ECSolve.TraceCRT

/- BinaryPT.Container -/

/-!
# Containers with uniform encodings

A case split restricts the input family to the chosen constructor. Its
payload is computable there, even when the other branch has an empty
payload type. In particular, projections need no default inhabitants.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree}
  {A B C : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, Pack (C i)]
  {x : ∀ i, A i} {y : ∀ i, B i} {z : ∀ i, C i}

namespace P

theorem unit (X : I → Tree) : P X (fun _ => ()) := P.const X ()

theorem boolToNat {b : I → Bool} (hb : P X b) : P X (fun i => (b i).toNat) := hb

theorem subtypeMk {p : ∀ i, A i → Prop} (hx : P X x) (h : ∀ i, p i (x i)) :
    P X (fun i => (⟨x i, h i⟩ : Subtype (p i))) := hx

theorem subtypeVal {p : ∀ i, A i → Prop} {u : ∀ i, Subtype (p i)} (hu : P X u) :
    P X (fun i => (u i).val) := hu

theorem finMk {n v : I → ℕ} (hv : P X v) (h : ∀ i, v i < n i) :
    P X (fun i => (⟨v i, h i⟩ : Fin (n i))) := hv

theorem finVal {n : I → ℕ} {u : ∀ i, Fin (n i)} (hu : P X u) :
    P X (fun i => (u i).val) := hu

theorem boolCases {b : I → Bool} (hb : P X b)
    (ht : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, b (σ j) = true) → P Y (fun j => z (σ j)))
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, b (σ j) = false) → P Y (fun j => z (σ j))) :
    P X z := by
  apply hb.branch
  · exact ht (.reindex X Subtype.val) (fun j => j.property)
  · exact hf (.reindex X Subtype.val) (fun j => j.property)

section Option

variable {o : ∀ i, Option (A i)}

theorem none (X : I → Tree) (A : I → Type) [∀ i, Pack (A i)] :
    P X (fun i => (Option.none : Option (A i))) :=
  P.const X (Tree.num 0)

theorem some (hx : P X x) : P X (fun i => Option.some (x i)) :=
  hx.raw.treePair (P.const X (Tree.num 0))

theorem isSome (ho : P X o) : P X (fun i => (o i).isSome) :=
  ho.raw.isPair.congr fun i => by cases o i <;> rfl

theorem isNone (ho : P X o) : P X (fun i => (o i).isNone) :=
  ho.isSome.bnot.congr fun i => by cases o i <;> rfl

theorem get (ho : P X o) (h : ∀ i, (o i).isSome = true) :
    P X (fun i => (o i).get (h i)) :=
  ho.raw.left.of_encode fun i =>
    congrArg (fun a => (encode a).left) (Option.some_get (h i)).symm

theorem optionCases (ho : P X o)
    (hn : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, o (σ j) = Option.none) → P Y (fun j => z (σ j)))
    (hs : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ j, A (σ j)}, (∀ j, o (σ j) = Option.some (a j)) →
        P Y a → P Y (fun j => z (σ j))) :
    P X z := by
  apply ho.isSome.boolCases
  · intro J Y σ h hsome
    exact hs h (fun j => (Option.some_get (hsome j)).symm) ((ho.pull h).get hsome)
  · intro J Y σ h hnone
    exact hn h fun j => Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hnone j))

theorem getD (ho : P X o) (hd : P X x) : P X (fun i => (o i).getD (x i)) := by
  apply ho.optionCases
  · intro J Y σ h hn
    exact (hd.pull h).congr fun j => by rw [hn j, Option.getD_none]
  · intro J Y σ h a hs ha
    exact ha.congr fun j => by rw [hs j, Option.getD_some]

theorem optionElim {f : ∀ i, A i → B i} (ho : P X o) (hd : P X y) (hf : PF X f) :
    P X (fun i => (o i).elim (y i) (f i)) := by
  apply ho.optionCases
  · intro J Y σ h hn
    exact (hd.pull h).congr fun j => by rw [hn j]; rfl
  · intro J Y σ h a hs ha
    exact (hf h ha).congr fun j => by rw [hs j]; rfl

theorem optionBind {f : ∀ i, A i → Option (B i)} (ho : P X o) (hf : PF X f) :
    P X (fun i => (o i).bind (f i)) :=
  (ho.optionElim (P.none X B) hf).congr fun i => by cases o i <;> rfl

theorem optionMap {f : ∀ i, A i → B i} (ho : P X o) (hf : PF X f) :
    P X (fun i => (o i).map (f i)) := by
  have h : PF X (fun i => Option.some ∘ f i) := fun {_ _ _} hs {_} ha => (hf hs ha).some
  exact (ho.optionBind h).congr fun _ => Option.map_eq_bind.symm

end Option

section Sum

variable {s : ∀ i, A i ⊕ B i}

theorem inl (hx : P X x) : P X (fun i => (Sum.inl (x i) : A i ⊕ B i)) :=
  (P.const X (Tree.num 0)).treePair hx.raw

theorem inr (hy : P X y) : P X (fun i => (Sum.inr (y i) : A i ⊕ B i)) :=
  (P.const X (Tree.num 1)).treePair hy.raw

theorem isRight (hs : P X s) : P X (fun i => (s i).isRight) :=
  hs.raw.left.of_encode fun i => by cases s i <;> rfl

theorem isLeft (hs : P X s) : P X (fun i => (s i).isLeft) :=
  hs.isRight.bnot.congr fun i => by cases s i <;> rfl

theorem getLeft (hs : P X s) (h : ∀ i, (s i).isLeft = true) :
    P X (fun i => (s i).getLeft (h i)) :=
  hs.raw.right.of_encode fun i =>
    congrArg (fun a => (encode a).right) ((s i).inl_getLeft (h i)).symm

theorem getRight (hs : P X s) (h : ∀ i, (s i).isRight = true) :
    P X (fun i => (s i).getRight (h i)) :=
  hs.raw.right.of_encode fun i =>
    congrArg (fun a => (encode a).right) ((s i).inr_getRight (h i)).symm

theorem sumCases (hs : P X s)
    (hl : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ j, A (σ j)}, (∀ j, s (σ j) = Sum.inl (a j)) →
        P Y a → P Y (fun j => z (σ j)))
    (hr : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {b : ∀ j, B (σ j)}, (∀ j, s (σ j) = Sum.inr (b j)) →
        P Y b → P Y (fun j => z (σ j))) :
    P X z := by
  apply hs.isLeft.boolCases
  · intro J Y σ h hleft
    exact hl h (fun j => ((s (σ j)).inl_getLeft (hleft j)).symm) ((hs.pull h).getLeft hleft)
  · intro J Y σ h hleft
    have hright := fun j => Sum.isLeft_eq_false.mp (hleft j)
    exact hr h (fun j => ((s (σ j)).inr_getRight (hright j)).symm) ((hs.pull h).getRight hright)

theorem getLeft? (hs : P X s) : P X (fun i => (s i).getLeft?) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact ha.some.congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact (P.none Y (fun j => A (σ j))).congr fun j => by rw [hr j]; rfl

theorem getRight? (hs : P X s) : P X (fun i => (s i).getRight?) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact (P.none Y (fun j => B (σ j))).congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact hb.some.congr fun j => by rw [hr j]; rfl

theorem sumElim {f : ∀ i, A i → C i} {g : ∀ i, B i → C i}
    (hs : P X s) (hf : PF X f) (hg : PF X g) :
    P X (fun i => Sum.elim (f i) (g i) (s i)) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact (hf h ha).congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact (hg h hb).congr fun j => by rw [hr j]; rfl

theorem sumMap {D : I → Type} [∀ i, Pack (D i)] {f : ∀ i, A i → C i} {g : ∀ i, B i → D i}
    (hs : P X s) (hf : PF X f) (hg : PF X g) :
    P X (fun i => Sum.map (f i) (g i) (s i)) := by
  apply hs.sumCases
  · intro J Y σ h a hl ha
    exact ((hf h ha).inl (B := fun j => D (σ j))).congr fun j => by rw [hl j]; rfl
  · intro J Y σ h b hr hb
    exact ((hg h hb).inr (A := fun j => C (σ j))).congr fun j => by rw [hr j]; rfl

end Sum

end P

namespace Bounded

theorem of_small {w : I → ℕ} (hw : Small X w) (h : ∀ i (a : A i), (encode a).width ≤ w i) :
    Bounded X A := by
  obtain ⟨k, hk⟩ := hw
  exact ⟨k, fun i a => (h i a).trans (hk i)⟩

/-- A fixed finite alphabet has a constant width bound, including the
empty alphabet. No enumeration is performed by the program. -/
theorem finite (X : I → Tree) (α : Type) [Pack α] [Finite α] :
    Bounded X (fun _ => α) := by
  obtain ⟨w, hw⟩ := (Set.finite_range (fun a : α => (encode a).width)).bddAbove
  exact of_small (Small.const X w) fun _ a => hw ⟨a, rfl⟩

theorem unit (X : I → Tree) : Bounded X (fun _ => Unit) :=
  of_small (Small.const X 1) (fun _ _ => le_rfl)

theorem bool (X : I → Tree) : Bounded X (fun _ => Bool) :=
  of_small (Small.const X 2) fun _ b => by cases b <;> decide

theorem fin_of_size {n : I → ℕ} (hn : Small X (fun i => (n i).size)) :
    Bounded X (fun i => Fin (n i)) :=
  of_small hn.succ fun _ a => Nat.succ_le_succ (Nat.size_le_size a.isLt.le)

theorem fin {n : I → ℕ} (hn : P X n) : Bounded X (fun i => Fin (n i)) :=
  fin_of_size hn.bitSize

theorem subtype (ha : Bounded X A) (p : ∀ i, A i → Prop) :
    Bounded X (fun i => Subtype (p i)) := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨k, fun i a => hk i a.val⟩

theorem prod (ha : Bounded X A) (hb : Bounded X B) :
    Bounded X (fun i => A i × B i) := by
  obtain ⟨a, h₁⟩ := ha
  obtain ⟨b, h₂⟩ := hb
  apply of_small (((Small.width X).cap a).add ((Small.width X).cap b)).succ
  exact fun i v => Nat.succ_le_succ (Nat.add_le_add (h₁ i v.1) (h₂ i v.2))

theorem option (ha : Bounded X A) : Bounded X (fun i => Option (A i)) := by
  obtain ⟨a, h⟩ := ha
  apply of_small (((Small.width X).cap a).add (Small.const X 2))
  intro i x
  cases x with
  | none => rw [width_encode_none]; omega
  | some v => rw [width_encode_some]; exact Nat.add_le_add_right (h i v) _

theorem sum (ha : Bounded X A) (hb : Bounded X B) :
    Bounded X (fun i => A i ⊕ B i) := by
  obtain ⟨a, h₁⟩ := ha
  obtain ⟨b, h₂⟩ := hb
  apply of_small ((((Small.width X).cap a).max ((Small.width X).cap b)).add (Small.const X 3))
  intro i x
  cases x with
  | inl v =>
    rw [width_encode_inl]
    exact Nat.add_le_add ((h₁ i v).trans (le_max_left _ _)) (by decide)
  | inr v =>
    rw [width_encode_inr]
    exact Nat.add_le_add_right ((h₂ i v).trans (le_max_right _ _)) _

/-- An upper bound on the number of entries is a numerical bound.
An upper bound on each entry concerns its binary width. -/
theorem list {n : I → ℕ} (ha : Bounded X A) (hn : Small X n) :
    Bounded X (fun i => {xs : List (A i) // xs.length ≤ n i}) := by
  obtain ⟨k, hk⟩ := ha
  apply of_small (hn.mul ((Small.width X).cap k).succ).succ
  intro i xs
  exact (width_encode_list_le xs.val (fun x _ => hk i x)).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ xs.property))

end Bounded

end BinaryPT

/- BinaryPT.ListBasic -/

/-!
# Lists with entries of arbitrary encoded width

The input list's encoded width provides a bound for computing its length.
An indexing operation subsequently walks at most the length of the list,
even when the requested index has exponentially large value.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
  {x : ∀ i, A i} {xs : ∀ i, List (A i)} {n : I → ℕ}

theorem nil : P X (fun i => ([] : List (A i))) :=
  (P.const X (0 : ℕ)).of_encode fun _ => rfl

theorem cons (hx : P X x) (hxs : P X xs) : P X (fun i => x i :: xs i) :=
  hx.pair hxs

theorem singleton (hx : P X x) : P X (fun i => [x i]) :=
  hx.cons nil

theorem tail (hxs : P X xs) : P X (fun i => (xs i).tail) :=
  hxs.raw.right.of_encode fun i => by cases xs i <;> rfl

theorem isEmpty (hxs : P X xs) : P X (fun i => (xs i).isEmpty) :=
  hxs.raw.isPair.bnot.congr fun i => by cases xs i <;> rfl

theorem head (hxs : P X xs) (hne : ∀ i, xs i ≠ []) :
    P X (fun i => (xs i).head (hne i)) :=
  hxs.raw.left.of_encode fun i =>
    congrArg (fun l => (encode l).left) (List.cons_head_tail (hne i)).symm

theorem head? (hxs : P X xs) : P X (fun i => (xs i).head?) := by
  have z := P.const X (Tree.num 0)
  exact (hxs.raw.isPair.bite (hxs.raw.left.treePair z) z).of_encode fun i => by
    cases xs i <;> rfl

theorem headD (hxs : P X xs) (hx : P X x) : P X (fun i => (xs i).headD (x i)) :=
  (hxs.head?.getD hx).congr fun _ => List.headD_eq_head?_getD.symm

/-- The nonempty branch receives the head and tail on its restricted input family. -/
theorem listCases {B : I → Type} [∀ i, Pack (B i)] {z : ∀ i, B i} (hxs : P X xs)
    (hn : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, xs (σ j) = []) → P Y (fun j => z (σ j)))
    (hc : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ j, A (σ j)} {l : ∀ j, List (A (σ j))}, (∀ j, xs (σ j) = a j :: l j) →
        P Y a → P Y l → P Y (fun j => z (σ j))) :
    P X z := by
  apply hxs.isEmpty.boolCases
  · intro J Y σ h he
    exact hn h fun j => List.isEmpty_iff.mp (he j)
  · intro J Y σ h he
    have hne := fun j => List.isEmpty_eq_false_iff.mp (he j)
    exact hc h (fun j => (List.cons_head_tail (hne j)).symm)
      ((hxs.pull h).head hne) (hxs.pull h).tail

theorem length_small (hxs : P X xs) : Small X (fun i => (xs i).length) :=
  hxs.width.mono fun i => length_le_width_encode (xs i)

private theorem width_drop_count_le {A : Type} [Pack A] (xs : List A) (j : ℕ) :
    (encode (xs.drop j)).width + min j xs.length ≤ (encode xs).width := by
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.drop_succ_cons, List.length_cons, width_encode_cons]
      have := ih j
      omega

private theorem width_state_le {A : Type} [Pack A] (xs : List A) (j : ℕ) :
    (encode (xs.drop j, min j xs.length)).width ≤ (encode xs).width + 2 := by
  rw [width_encode_prod, width_encode_nat]
  dsimp only
  have h : (min j xs.length).size ≤ min j xs.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have := width_drop_count_le xs j
  omega

private theorem count_step {A : Type} (xs : List A) (j : ℕ) :
    (if (xs.drop j).isEmpty then min j xs.length else j + 1) = min (j + 1) xs.length := by
  simp only [List.isEmpty_iff, List.drop_eq_nil_iff]
  split <;> omega

/-- Pop one entry per round. Once the list is empty the count stays fixed.
The state width never exceeds the original list's width plus two. -/
theorem length (hxs : P X xs) : P X (fun i => (xs i).length) := by
  let st (i : I) (j : ℕ) := ((xs i).drop j, min j (xs i).length)
  have result : P X (fun i => st i (encode (xs i)).width) := by
    refine hxs.widthCode.loop hxs.width st ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := hxs.width.add (Small.const X 2)
      exact ⟨k, fun i j _ => (width_state_le (xs i) j).trans (hk i)⟩
    · simpa only [st, List.drop_zero, Nat.zero_min] using hxs.pair (P.const X (0 : ℕ))
    · intro J Y σ _ j _ hj hs
      have count := hs.fst.isEmpty.bite hs.snd hj.succ
      exact (hs.fst.tail.pair count).congr fun t =>
        Prod.ext List.tail_drop (count_step (xs (σ t)) (j t))
  exact result.snd.congr fun i => Nat.min_eq_right (length_le_width_encode (xs i))

private theorem drop_min_length {A : Type} (xs : List A) (j : ℕ) :
    xs.drop (min j xs.length) = xs.drop j := by
  rcases le_total j xs.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]

theorem drop (hxs : P X xs) (hn : P X n) : P X (fun i => (xs i).drop (n i)) := by
  let st (i : I) (j : ℕ) := (xs i).drop j
  have result : P X (fun i => st i (min (n i) (xs i).length)) := by
    refine (hn.nmin hxs.length).loop (hxs.length_small.min_right n) st ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := hxs.width
      exact ⟨k, fun i j _ => (width_encode_drop_le (xs i) j).trans (hk i)⟩
    · simpa only [st, List.drop_zero] using hxs
    · intro J Y σ _ j _ _ hs
      exact hs.tail.congr fun _ => List.tail_drop
  exact result.congr fun i => drop_min_length (xs i) (n i)

theorem get? (hxs : P X xs) (hn : P X n) : P X (fun i => (xs i)[n i]?) :=
  (hxs.drop hn).head?.congr fun _ => List.head?_drop

theorem listGetD (hxs : P X xs) (hn : P X n) (hx : P X x) :
    P X (fun i => (xs i).getD (n i) (x i)) :=
  ((hxs.get? hn).getD hx).congr fun _ => List.getD_eq_getElem?_getD.symm

theorem getElem (hxs : P X xs) (hn : P X n) (h : ∀ i, n i < (xs i).length) :
    P X (fun i => (xs i)[n i]'(h i)) :=
  (hxs.get? hn).raw.left.of_encode fun i => by
    rw [encode_tree, List.getElem?_eq_getElem (h i)]
    rfl

theorem listGet {j : ∀ i, Fin (xs i).length} (hxs : P X xs) (hj : P X j) :
    P X (fun i => (xs i).get (j i)) :=
  hxs.getElem hj.finVal fun i => (j i).isLt

end BinaryPT.P

/- BinaryPT.Fold -/

/-!
# Polynomial-time list folds

In a left fold the reachable accumulators are folds of prefixes, in a
right fold they are folds of suffixes. The step may use the input and
the current index as well as the accumulator and current list element.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)]
  {xs : ∀ i, List (A i)} {z : ∀ i, B i}

section Left

variable {f : ∀ i, B i → A i → B i}

/-- Left fold with a step program required only along the actual run. -/
theorem foldl_of_step (hxs : P X xs) (hz : P X z)
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ} (hj : ∀ t, j t < (xs (σ t)).length), P Y j →
        P Y (fun t => ((xs (σ t)).take (j t)).foldl (f (σ t)) (z (σ t))) →
        P Y (fun t => (xs (σ t))[j t]'(hj t)) →
        P Y (fun t => f (σ t) (((xs (σ t)).take (j t)).foldl (f (σ t)) (z (σ t)))
          ((xs (σ t))[j t]'(hj t))))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).take j).foldl (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  refine (hxs.length.loop (A := fun i _ => B i) hxs.length_small
    (fun i j => ((xs i).take j).foldl (f i) (z i)) hw ?_ ?_).congr ?_
  · simpa only [List.take_zero, List.foldl_nil] using hz
  · intro J Y σ hs j hj hp hb
    refine (hstep hs hj hp hb ((hxs.pull hs).getElem hp hj)).congr ?_
    intro t
    rw [List.take_succ_eq_append_getElem (hj t), List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  · intro i
    rw [List.take_length]

/-- The left-fold step need only work on elements of the current list. -/
theorem foldl_of_mem (hxs : P X xs) (hz : P X z)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {b : ∀ t, B (σ t)} {a : ∀ t, A (σ t)}, P Y b → P Y a →
        (∀ t, a t ∈ xs (σ t)) → P Y (fun t => f (σ t) (b t) (a t)))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).take j).foldl (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  refine hxs.foldl_of_step hz ?_ hw
  intro J Y σ hs j hj _ hb ha
  exact hf hs hb ha fun t => List.getElem_mem (hj t)

/-- A polynomial step and a uniform width bound on all prefix folds suffice. -/
theorem foldl (hxs : P X xs) (hz : P X z) (hf : PF₂ X f)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).take j).foldl (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  refine hxs.foldl_of_mem hz ?_ hw
  intro J Y σ hs b a hb ha _
  exact hf hs hb ha

/-- A bounded accumulator type supplies the width bound for every prefix. -/
theorem foldl_bounded (hxs : P X xs) (hz : P X z) (hf : PF₂ X f) (hb : Bounded X B) :
    P X (fun i => (xs i).foldl (f i) (z i)) := by
  obtain ⟨k, hk⟩ := hb
  exact hxs.foldl hz hf ⟨k, fun i _ _ => hk i _⟩

end Left

section Right

variable {f : ∀ i, A i → B i → B i}

/-- Right fold with a step program required only along the actual run.
The index supplied to the step counts from the start of the list. -/
theorem foldr_of_step (hxs : P X xs) (hz : P X z)
    (hstep : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ} (hj : ∀ t, j t < (xs (σ t)).length), P Y j →
        P Y (fun t => (xs (σ t))[j t]'(hj t)) →
        P Y (fun t => ((xs (σ t)).drop (j t + 1)).foldr (f (σ t)) (z (σ t))) →
        P Y (fun t => f (σ t) ((xs (σ t))[j t]'(hj t))
          (((xs (σ t)).drop (j t + 1)).foldr (f (σ t)) (z (σ t)))))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  refine (hxs.length.loop (A := fun i _ => B i) hxs.length_small
    (fun i j => ((xs i).drop ((xs i).length - j)).foldr (f i) (z i)) ?_ ?_ ?_).congr ?_
  · obtain ⟨k, hk⟩ := hw
    exact ⟨k, fun i j _ => hk i _ (Nat.sub_le _ j)⟩
  · simpa only [Nat.sub_zero, List.drop_length, List.foldr_nil] using hz
  · intro J Y σ hs j hj hp hb
    let n : J → ℕ := fun t => (xs (σ t)).length - (j t + 1)
    have hn : P Y n := (hxs.pull hs).length.nsub hp.succ
    have hlt (t : J) : n t < (xs (σ t)).length := by
      have := hj t
      unfold n
      omega
    have hacc : P Y (fun t => ((xs (σ t)).drop (n t + 1)).foldr (f (σ t)) (z (σ t))) := by
      refine hb.congr ?_
      intro t
      have he : n t + 1 = (xs (σ t)).length - j t := by
        have := hj t
        unfold n
        omega
      rw [he]
    refine (hstep hs hlt hn ((hxs.pull hs).getElem hn hlt) hacc).congr ?_
    intro t
    change _ = ((xs (σ t)).drop (n t)).foldr (f (σ t)) (z (σ t))
    rw [List.drop_eq_getElem_cons (hlt t), List.foldr_cons]
  · intro i
    rw [Nat.sub_self, List.drop_zero]

/-- The right-fold step need only work on elements of the current list. -/
theorem foldr_of_mem (hxs : P X xs) (hz : P X z)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {a : ∀ t, A (σ t)} {b : ∀ t, B (σ t)}, P Y a → P Y b →
        (∀ t, a t ∈ xs (σ t)) → P Y (fun t => f (σ t) (a t) (b t)))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  refine hxs.foldr_of_step hz ?_ hw
  intro J Y σ hs j hj _ ha hb
  exact hf hs ha hb fun t => List.getElem_mem (hj t)

/-- A polynomial step and a uniform width bound on all suffix folds suffice. -/
theorem foldr (hxs : P X xs) (hz : P X z) (hf : PF₂ X f)
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode (((xs i).drop j).foldr (f i) (z i))).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  refine hxs.foldr_of_mem hz ?_ hw
  intro J Y σ hs a b ha hb _
  exact hf hs ha hb

/-- A bounded accumulator type supplies the width bound for every suffix. -/
theorem foldr_bounded (hxs : P X xs) (hz : P X z) (hf : PF₂ X f) (hb : Bounded X B) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  obtain ⟨k, hk⟩ := hb
  exact hxs.foldr hz hf ⟨k, fun i _ _ => hk i _⟩

/-- A step can spend one extra unit of width per element, paid for by
the corresponding pair node in the list encoding. -/
theorem foldr_of_width_le (hxs : P X xs) (hz : P X z) (hf : PF₂ X f)
    (hw : ∀ i a b, (encode (f i a b)).width ≤ (encode a).width + (encode b).width + 1) :
    P X (fun i => (xs i).foldr (f i) (z i)) := by
  have bound (i : I) (ys : List (A i)) :
      (encode (ys.foldr (f i) (z i))).width ≤ (encode ys).width + (encode (z i)).width := by
    induction ys with
    | nil => exact Nat.le_add_left _ _
    | cons a ys ih =>
      rw [List.foldr_cons, width_encode_cons]
      apply (hw i a _).trans
      omega
  obtain ⟨k, hk⟩ := hxs.width.add hz.width
  refine hxs.foldr hz hf ⟨k, fun i j _ => (bound i _).trans ?_⟩
  exact (Nat.add_le_add_right (width_encode_drop_le (xs i) j) _).trans (hk i)

end Right

section Sum

variable [∀ i, Zero (A i)] [∀ i, Add (A i)]

theorem sum (hxs : P X xs) (hz : P X (fun i => (0 : A i)))
    (ha : PF₂ X (fun i (a b : A i) => a + b))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode ((xs i).drop j).sum).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).sum) :=
  hxs.foldr hz ha hw

theorem sum_bounded (hxs : P X xs) (hz : P X (fun i => (0 : A i)))
    (ha : PF₂ X (fun i (a b : A i) => a + b)) (hb : Bounded X A) :
    P X (fun i => (xs i).sum) :=
  hxs.foldr_bounded hz ha hb

end Sum

section Product

variable [∀ i, One (A i)] [∀ i, Mul (A i)]

theorem prod (hxs : P X xs) (ho : P X (fun i => (1 : A i)))
    (hm : PF₂ X (fun i (a b : A i) => a * b))
    (hw : ∃ k : ℕ, ∀ i j, j ≤ (xs i).length →
      (encode ((xs i).drop j).prod).width ≤ ((X i).width + 2)^k) :
    P X (fun i => (xs i).prod) :=
  hxs.foldr ho hm hw

theorem prod_bounded (hxs : P X xs) (ho : P X (fun i => (1 : A i)))
    (hm : PF₂ X (fun i (a b : A i) => a * b)) (hb : Bounded X A) :
    P X (fun i => (xs i).prod) :=
  hxs.foldr_bounded ho hm hb

end Product

end BinaryPT.P

/- BinaryPT.ListMapBound -/

/-!
# Uniform bounds for list transformations

To bound a map, run the element program on the family of all pairs of
inputs and actual list members. The input list bounds the second
component, so the program gives one polynomial for every image element.
-/

namespace BinaryPT

section

variable {α : Type} [Pack α]

theorem width_encode_append (xs ys : List α) :
    (encode (xs ++ ys)).width + 1 = (encode xs).width + (encode ys).width := by
  simp only [width_encode_list, List.map_append, List.sum_append, List.length_append]
  omega

theorem width_encode_reverse (xs : List α) :
    (encode xs.reverse).width = (encode xs).width := by
  rw [width_encode_list, List.map_reverse, List.sum_reverse, List.length_reverse,
    width_encode_list xs]

theorem width_encode_flatten_le (xss : List (List α)) :
    (encode xss.flatten).width ≤ (encode xss).width := by
  induction xss with
  | nil => exact le_rfl
  | cons xs xss ih =>
    rw [List.flatten_cons, width_encode_cons]
    have := width_encode_append xs xss.flatten
    omega

theorem encode_list_map_val {p : α → Prop} (xs : List (Subtype p)) :
    encode (xs.map Subtype.val) = encode xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, encode_cons, encode_cons, encode_subtype, ih]

end

variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)]
  {xs : ∀ i, List (A i)} {f : ∀ i, A i → B i}

/-- A uniform program for a function applied to members of the given lists. -/
abbrev PFOnList (X : I → Tree) (xs : ∀ i, List (A i)) (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {x : ∀ j, A (σ j)}, (∀ j, x j ∈ xs (σ j)) → P Y x →
      P Y (fun j => f (σ j) (x j))

theorem PF.onList (hf : PF X f) (xs : ∀ i, List (A i)) : PFOnList X xs f :=
  fun {_ _ _} h {_} _ hx => hf h hx

theorem PFOnList.pull {J : Type} {Y : J → Tree} {σ : J → I}
    (hf : PFOnList X xs f) (h : Sub X Y σ) :
    PFOnList Y (fun j => xs (σ j)) (fun j => f (σ j)) :=
  fun {_ _ _} h' {_} hm hx => hf (h.trans h') hm hx

theorem PFOnList.width (hf : PFOnList X xs f) (hxs : P X xs) :
    ∃ k : ℕ, ∀ i, ∀ x ∈ xs i, (encode (f i x)).width ≤ ((X i).width + 2)^k := by
  let J := Σ i, {x // x ∈ xs i}
  let x : ∀ t : J, A t.1 := fun t => t.2.val
  let Y : J → Tree := fun t => .pair (X t.1) (encode (x t))
  have h : Sub X Y (fun t => t.1) := (P.input Y).left
  have hx : P Y x := (P.input Y).right
  obtain ⟨k, hk⟩ := (hf h (x := x) (fun t => t.2.property) hx).width
  obtain ⟨d, hd⟩ := ((Small.width X).add hxs.width).succ.cap k
  refine ⟨d, fun i a ha => (hk ⟨i, a, ha⟩).trans (le_trans ?_ (hd i))⟩
  exact Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.succ_le_succ (Nat.add_le_add_left (width_encode_of_mem ha) _)) _) _

theorem PFOnList.map_width (hf : PFOnList X xs f) (hxs : P X xs) :
    Small X (fun i => (encode ((xs i).map (f i))).width) := by
  obtain ⟨k, hk⟩ := hf.width hxs
  have hlen : Small X (fun i => (xs i).length) := hxs.width.mono fun i => length_le_width_encode _
  apply (hlen.mul ((Small.width X).cap k).succ).succ.mono
  intro i
  rw [← List.length_map (f := f i)]
  apply width_encode_list_le
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact hk i a ha

theorem P.attach (hxs : P X xs) : P X (fun i => (xs i).attach) := by
  apply hxs.of_encode
  intro i
  simpa only [List.attach_map_subtype_val] using encode_list_map_val (xs i).attach

theorem P.attachWith {p : ∀ i, A i → Prop} (hxs : P X xs)
    (h : ∀ i, ∀ x ∈ xs i, p i x) : P X (fun i => (xs i).attachWith (p i) (h i)) := by
  apply hxs.of_encode
  intro i
  have he : ((xs i).attachWith (p i) (h i)).map Subtype.val = xs i := by
    simpa only [List.map_id, id_eq] using List.attachWith_map_val (f := id) (h i)
  exact (congrArg encode he.symm).trans (encode_list_map_val _)

end BinaryPT

/- BinaryPT.ListMap -/

/-!
# Polynomial-time list transformations

The map step can use both the original input and a list member.
Its uniform bound controls all suffixes accumulated during the fold.
Flattening also has a direct bound from the nested list encoding.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {A B : I → Type}
  [∀ i, Pack (A i)] [∀ i, Pack (B i)] {xs : ∀ i, List (A i)}

theorem reverse (hxs : P X xs) : P X (fun i => (xs i).reverse) := by
  refine (hxs.foldl (f := fun _ acc x => x :: acc) (nil (A := A)) ?_ ?_).congr ?_
  · intro J Y σ _ acc x ha hx
    exact hx.cons ha
  · obtain ⟨k, hk⟩ := hxs.width
    refine ⟨k, fun i j _ => ?_⟩
    rw [List.foldl_flip_cons_eq_append', List.append_nil, List.reverse_take]
    exact (width_encode_drop_le _ _).trans ((width_encode_reverse _).le.trans (hk i))
  · intro i
    rw [List.foldl_flip_cons_eq_append', List.append_nil]

theorem take {n : I → ℕ} (hxs : P X xs) (hn : P X n) :
    P X (fun i => (xs i).take (n i)) :=
  (hxs.reverse.drop (hxs.length.nsub hn)).reverse.congr fun _ => by
    rw [← List.reverse_take, List.reverse_reverse]

theorem dropLast (hxs : P X xs) : P X (fun i => (xs i).dropLast) :=
  hxs.reverse.tail.reverse.congr fun _ => by rw [List.tail_reverse, List.reverse_reverse]

theorem getLast? (hxs : P X xs) : P X (fun i => (xs i).getLast?) :=
  hxs.reverse.head?.congr fun _ => List.head?_reverse

theorem append {ys : ∀ i, List (A i)} (hxs : P X xs) (hys : P X ys) :
    P X (fun i => xs i ++ ys i) := by
  refine (hxs.foldr (f := fun _ => List.cons) hys ?_ ?_).congr ?_
  · intro J Y σ _ x acc hx ha
    exact hx.cons ha
  · obtain ⟨k, hk⟩ := hxs.width.add hys.width
    refine ⟨k, fun i j _ => ?_⟩
    rw [List.foldr_cons_eq_append']
    have he := width_encode_append ((xs i).drop j) (ys i)
    exact (Nat.le_succ _).trans (he.le.trans
      ((Nat.add_le_add_right (width_encode_drop_le _ _) _).trans (hk i)))
  · exact fun _ => List.foldr_cons_eq_append'

/-- Map needs a program only for members of the given lists.
The output type may have unbounded width. -/
theorem map {f : ∀ i, A i → B i} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).map (f i)) := by
  refine (hxs.foldr_of_mem (f := fun i x acc => f i x :: acc) (nil (A := B)) ?_ ?_).congr ?_
  · intro J Y σ h x acc hx ha hm
    exact (hf h hm hx).cons ha
  · obtain ⟨k, hk⟩ := hf.map_width hxs
    refine ⟨k, fun i j _ => ?_⟩
    rw [← List.map_eq_foldr, List.map_drop]
    exact (width_encode_drop_le _ _).trans (hk i)
  · exact fun _ => List.map_eq_foldr.symm

theorem pmap {p : ∀ i, A i → Prop} {f : ∀ i x, p i x → B i}
    (hxs : P X xs) (h : ∀ i, ∀ x ∈ xs i, p i x)
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {x : ∀ j, A (σ j)} (hm : ∀ j, x j ∈ xs (σ j)), P Y x →
        P Y (fun j => f (σ j) (x j) (h _ _ (hm j)))) :
    P X (fun i => (xs i).pmap (f i) (h i)) := by
  refine (hxs.attach.map (f := fun i x => f i x.val (h _ _ x.property)) ?_).congr ?_
  · intro J Y σ hs x _ hx
    exact hf hs (fun j => (x j).property) hx.subtypeVal
  · exact fun i => (List.pmap_eq_map_attach (h i)).symm

private theorem foldr_append_eq_flatten {α : Type} (xss : List (List α)) :
    xss.foldr (· ++ ·) [] = xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => rw [List.foldr_cons, ih, List.flatten_cons]

theorem flatten {xss : ∀ i, List (List (A i))} (hxss : P X xss) :
    P X (fun i => (xss i).flatten) := by
  refine (hxss.foldr (f := fun _ xs acc => xs ++ acc) (nil (A := A)) ?_ ?_).congr ?_
  · intro J Y σ _ ys acc hy ha
    exact hy.append ha
  · obtain ⟨k, hk⟩ := hxss.width
    refine ⟨k, fun i j _ => ?_⟩
    rw [foldr_append_eq_flatten]
    exact (width_encode_flatten_le _).trans ((width_encode_drop_le _ _).trans (hk i))
  · exact fun _ => foldr_append_eq_flatten _

theorem flatMap {f : ∀ i, A i → List (B i)} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).flatMap (f i)) :=
  (hxs.map hf).flatten.congr fun _ => List.flatMap_def.symm

theorem product {ys : ∀ i, List (B i)} (hxs : P X xs) (hys : P X ys) :
    P X (fun i => (xs i).product (ys i)) := by
  refine hxs.flatMap (f := fun i x => (ys i).map (Prod.mk x)) ?_
  intro J Y σ hs x _ hx
  apply (hys.pull hs).map
  intro K Z τ ht y _ hy
  exact (hx.pull ht).pair hy

theorem optionToList {o : ∀ i, Option (A i)} (ho : P X o) : P X (fun i => (o i).toList) :=
  ho.of_encode fun i => by cases o i <;> rfl

theorem filterMap {f : ∀ i, A i → Option (B i)} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).filterMap (f i)) := by
  refine (hxs.flatMap (f := fun i x => (f i x).toList) ?_).congr ?_
  · intro J Y σ hs x hm hx
    exact (hf hs hm hx).optionToList
  · exact fun _ => (List.filterMap_eq_flatMap_toList _ _).symm

theorem findSome? {f : ∀ i, A i → Option (B i)} (hxs : P X xs) (hf : PFOnList X xs f) :
    P X (fun i => (xs i).findSome? (f i)) :=
  (hxs.filterMap hf).head?.congr fun _ => List.head?_filterMap

variable {p : ∀ i, A i → Bool}

theorem filter (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).filter (p i)) := by
  refine (hxs.filterMap (f := fun i => Option.guard (p i)) ?_).congr ?_
  · intro J Y σ hs x hm hx
    exact (hp hs hm hx).bite hx.some (P.none Y (fun j => A (σ j)))
  · exact fun i => congrFun List.filterMap_eq_filter (xs i)

theorem find? (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).find? (p i)) :=
  (hxs.filter hp).head?.congr fun _ => List.head?_filter

theorem any (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).any (p i)) :=
  (hxs.find? hp).isSome.congr fun _ => List.isSome_find?

theorem all (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).all (p i)) := by
  refine (hxs.any (p := fun i x => !(p i x)) ?_).bnot.congr ?_
  · intro J Y σ hs x hm hx
    exact (hp hs hm hx).bnot
  · exact fun _ => List.all_eq_not_any_not.symm

theorem countP (hxs : P X xs) (hp : PFOnList X xs p) :
    P X (fun i => (xs i).countP (p i)) :=
  (hxs.filter hp).length.congr fun _ => List.countP_eq_length_filter.symm

end BinaryPT.P

/- BinaryPT.Range -/

/-!
# Polynomially bounded enumerations

A uniform program on bounded inputs gives a common width bound on all
its outputs. For a finite table, evaluating the entries in descending
index order then prepending each one constructs the requested list.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree} {n : I → ℕ}
  {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]

/-- A bound for the image of a uniform function, including when the domain
has no elements on some inputs. -/
theorem PF.width_of_bounded {f : ∀ i, A i → B i} (hf : PF X f) (ha : Bounded X A) :
    ∃ k : ℕ, ∀ i a, (encode (f i a)).width ≤ ((X i).width + 2)^k := by
  let J := Σ i, A i
  let Z : J → Tree := fun t => X t.1
  let Y : J → Tree := fun t => .pair (Z t) (encode t.2)
  have hsub : Sub X Y (fun t => t.1) := (P.input Y).left
  have hx : P Y (fun t => t.2) := (P.input Y).right
  obtain ⟨k, hk⟩ := (hf hsub hx).width
  obtain ⟨d, hd⟩ := ha
  have sw : Small Z (fun t => (encode t.2).width) := ⟨d, fun t => hd t.1 t.2⟩
  obtain ⟨e, he⟩ := ((Small.width Z).add sw).succ.cap k
  exact ⟨e, fun i a => (hk ⟨i, a⟩).trans (he ⟨i, a⟩)⟩

variable {f : ∀ i, Fin (n i) → A i}

theorem PF.ofFn_width (hf : PF X f) (hs : Small X n) :
    Small X (fun i => (encode (List.ofFn (f i))).width) := by
  obtain ⟨k, hk⟩ := hf.width_of_bounded (Bounded.fin_of_size hs.size)
  apply (hs.mul ((Small.width X).cap k).succ).succ.mono
  intro i
  have h := width_encode_list_le (List.ofFn (f i)) (w := ((X i).width + 2)^k) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hk i j)
  rw [List.length_ofFn] at h
  exact h

namespace P

private theorem ofFn_step {m j : ℕ} {α : Type} (g : Fin m → α) (hj : j < m) :
    g ⟨m - (j+1), by omega⟩ :: (List.ofFn g).drop (m - j) =
      (List.ofFn g).drop (m - (j+1)) := by
  have h : m - (j+1) < (List.ofFn g).length := by rw [List.length_ofFn]; omega
  rw [List.drop_eq_getElem_cons h, List.getElem_ofFn, show m - (j+1) + 1 = m - j by omega]

/-- Build a finite table using only its length and a program for its entries. -/
theorem ofFn (hn : P X n) (hs : Small X n) (hf : PF X f) :
    P X (fun i => List.ofFn (f i)) := by
  let st (i : I) (j : ℕ) := (List.ofFn (f i)).drop (n i - j)
  refine (hn.loop hs st ?_ ?_ ?_).congr ?_
  · obtain ⟨k, hk⟩ := hf.ofFn_width hs
    exact ⟨k, fun i _ _ => (width_encode_drop_le _ _).trans (hk i)⟩
  · refine (nil (X := X) (A := A)).congr ?_
    intro i
    exact (List.drop_eq_nil_of_le (List.length_ofFn.le)).symm
  · intro J Y σ h j hj hp hst
    have hk := (hn.pull h).nsub hp.succ
    have hlt (t : J) : n (σ t) - (j t + 1) < n (σ t) := by have := hj t; omega
    exact ((hf h (hk.finMk hlt)).cons hst).congr fun t => ofFn_step _ (hj t)
  · intro i
    simp only [st, Nat.sub_self, List.drop_zero]

/-- Tabulate a natural-indexed function. Its program is needed only on
the indices strictly below the requested length. -/
theorem tabulate {g : ∀ i, ℕ → A i} (hn : P X n) (hs : Small X n)
    (hg : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j → P Y (fun t => g (σ t) (j t))) :
    P X (fun i => (List.range (n i)).map (g i)) := by
  refine (hn.ofFn hs (f := fun i k => g i k.val) ?_).congr ?_
  · intro J Y σ h j hj
    exact hg h (j := fun t => (j t).val) (fun t => (j t).isLt) hj.finVal
  · intro i
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]

theorem range (hn : P X n) (hs : Small X n) : P X (fun i => List.range (n i)) :=
  (hn.tabulate hs (g := fun _ => id) (fun {_ _ _} _ {_} _ hj => hj)).congr fun _ =>
    List.map_id _

theorem finRange (hn : P X n) (hs : Small X n) : P X (fun i => List.finRange (n i)) :=
  hn.ofFn hs (f := fun _ => id) (fun {_ _ _} _ {_} hx => hx)

/-- The starting point and stride need only have polynomial bit lengths. -/
theorem range'_step {a step : I → ℕ} (ha : P X a) (hn : P X n) (hs : Small X n)
    (hstep : P X step) : P X (fun i => List.range' (a i) (n i) (step i)) := by
  refine (hn.ofFn hs (f := fun i k => a i + step i * k.val) ?_).congr ?_
  · intro J Y σ h j hj
    exact (ha.pull h).nadd ((hstep.pull h).nmul hj.finVal)
  · intro i
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp only [List.getElem_ofFn, List.getElem_range']

theorem range' {a : I → ℕ} (ha : P X a) (hn : P X n) (hs : Small X n) :
    P X (fun i => List.range' (a i) (n i)) :=
  ha.range'_step hn hs (P.const X 1)

theorem replicate {x : ∀ i, A i} (hn : P X n) (hs : Small X n) (hx : P X x) :
    P X (fun i => List.replicate (n i) (x i)) :=
  (hn.ofFn hs (f := fun i _ => x i) (fun {_ _ _} h {_} _ => hx.pull h)).congr fun _ =>
    List.ofFn_const _ _

/-- Access any valid index of a computed table, even under a change of input. -/
theorem ofFn_entries (ht : P X (fun i => List.ofFn (f i))) : PF X f := by
  intro J Y σ h j hj
  have hlt (t : J) : (j t).val < (List.ofFn (f (σ t))).length := by
    rw [List.length_ofFn]
    exact (j t).isLt
  exact ((ht.pull h).getElem hj.finVal hlt).congr fun t => List.getElem_ofFn (hlt t)

/-- A finite table is computable exactly when its length is computable and
polynomially bounded, and one program computes each entry from its index. -/
theorem ofFn_iff :
    P X (fun i => List.ofFn (f i)) ↔ P X n ∧ Small X n ∧ PF X f := by
  constructor
  · intro ht
    exact ⟨ht.length.congr fun _ => List.length_ofFn,
      ht.length_small.congr fun _ => List.length_ofFn, ht.ofFn_entries⟩
  · rintro ⟨hn, hs, hf⟩
    exact hn.ofFn hs hf

end P
end BinaryPT

end ECSolve.TraceCRT
