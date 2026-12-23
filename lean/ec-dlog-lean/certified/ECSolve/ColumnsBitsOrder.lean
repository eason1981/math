import ECSolve.ColumnsBitsTable

/-!
# Canonical numbering of the digit columns

The numerical order agrees with the lexicographic order in the pullback
normalization. Both directions of the numbering are binary programs.
-/

namespace ECSolve.Columns
open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

section Order
variable {d : ℕ}

def slot : Col d → ℕ := Sum.elim Fin.val (fun j => 2*d-1+j.val)

theorem slot_lt (i : Col d) : slot i < 3*d-1 := by
  cases i <;> simp only [slot, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem slot_first (hd : 0 < d) : slot (first hd) = 0 := rfl

def unslot (i : Fin (3*d-1)) : Col d :=
  if h : i.val < 2*d-1 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-(2*d-1), by omega⟩

theorem slot_unslot (i : Fin (3*d-1)) : slot (unslot i) = i.val := by
  unfold unslot
  split
  · rfl
  · simp only [slot, Sum.elim_inr]
    omega

theorem unslot_slot (i : Col d) : unslot ⟨slot i, slot_lt i⟩ = i := by
  cases i with
  | inl i => simp [slot, unslot]
  | inr i =>
    simp only [unslot, slot, Sum.elim_inr, not_lt.mpr (Nat.le_add_right _ _), dite_false,
      Nat.add_sub_cancel_left]

def slots (d : ℕ) : Col d ≃ Fin (3*d-1) where
  toFun i := ⟨slot i, slot_lt i⟩
  invFun := unslot
  left_inv := unslot_slot
  right_inv i := Fin.ext (slot_unslot i)

theorem slot_injective : Function.Injective (slot (d := d)) :=
  fun _ _ he => (slots d).injective (Fin.ext he)

theorem precedes_iff (i j : Col d) : Edge.precedes i j ↔ slot i < slot j := by
  change toLex i < toLex j ↔ _
  cases i <;> cases j
  · exact Sum.Lex.inl_lt_inl_iff
  · exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (by simp only [slot,Sum.elim_inl,Sum.elim_inr]; omega)
  · exact iff_of_false Sum.Lex.not_inr_lt_inl (by simp only [slot,Sum.elim_inl,Sum.elim_inr]; omega)
  · rw [Sum.Lex.inr_lt_inr_iff]
    simp [slot]

theorem indices_get (i : Col d) :
    (indices d)[slot i]'(by rw [indices_length]; exact slot_lt i) = i := by
  cases i with
  | inl i =>
    unfold indices
    rw [List.getElem_append_left (by simp [slot])]; simpa [List.getElem_map, List.getElem_finRange, slot]
  | inr i =>
    unfold indices
    rw [List.getElem_append_right (by simp [slot]), List.getElem_map, List.getElem_finRange]
    simp [slot]

end Order

namespace Bits

variable {I : Type} {X : I → Tree} {d : I → ℕ}

theorem slot (hd : P X d) {j : ∀ i, Col (d i)} (hj : P X j) :
    P X (fun i => Columns.slot (j i)) := by
  apply hj.sumCases
  · intro J Y σ _ a he ha
    exact ha.finVal.congr fun i => by rw [he i]; rfl
  · intro J Y σ f a he ha
    exact (((leftSize hd).pull f).nadd ha.finVal).congr fun i => by rw [he i]; rfl

theorem slotFn (hd : P X d) : PF X (fun i => Columns.slot (d := d i)) :=
  fun {_ _ _} f {_} hj => slot (hd.pull f) hj

theorem unslot (hd : P X d) {j : ∀ i, Fin (3*d i-1)} (hj : P X j) :
    P X (fun i => Columns.unslot (j i)) := by
  have hl := (P.const X (0:ℕ)).pair hj.finVal
  have hr := (P.const X (1:ℕ)).pair (hj.finVal.nsub (leftSize hd))
  refine ((hj.finVal.nlt (leftSize hd)).ite hl hr).of_encode fun i => ?_
  unfold Columns.unslot
  split <;> rfl

theorem indices (hd : P X d) (hs : Small X d) :
    P X (fun i => Columns.indices (d i)) := by
  unfold Columns.indices
  apply P.append
  · apply ((leftSize hd).finRange (leftSmall hs)).map
    intro J Y σ _ a _ ha
    exact ha.inl
  · apply (hd.finRange hs).map
    intro J Y σ _ a _ ha
    exact ha.inr

theorem others (hd : P X d) (hs : Small X d) (hpos : ∀ i, 0 < d i) :
    P X (fun i => Columns.others (hpos i)) := by
  unfold Columns.others
  apply (indices hd hs).filter
  intro J Y σ h a _ ha
  exact test_not (ha.eq ((first_col (X := X) hpos).pull h))

end Bits
end ECSolve.Columns
