import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-!
# Generation of two-index values by short secants

The only possible divisors in the recursion have indices e, 2e, d, d+e
and d-e. Separate the induction principle from its application to any
coefficient ring. The second coordinate is halved before treating the
first coordinate along a row.
-/

namespace ECSolve
variable {A : Type*} [AddCommGroup A]

structure Generation (e d : A) (P : A → Prop) : Prop where
  base : ∀ k : ℤ, 0 ≤ k → k ≤ 4 → P (k • e)
  row : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → P (d+k • e)
  flip : ∀ v, P v → P (-v)
  secant : ∀ u v, (u-v = e ∨ u-v = e+e ∨ u-v = d ∨ u-v = d+e ∨ u-v = d-e) →
    P u → P (u+e) → P (u-e) → P v → P (v+e) → P (v-e) → P (u+v)

namespace Generation
variable {e d : A} {P : A → Prop} (g : Generation e d P)
include g

theorem positive (k : ℤ) (hk : 0 ≤ k) : P (k • e) := by
  induction hn : k.toNat using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hs : k ≤ 4
    · exact g.base _ hk hs
    let i := k/2+1
    let j := k-i
    have ht : i+j=k := by unfold j; omega
    have hd : i-j=1 ∨ i-j=2 := by unfold j i; omega
    have step (l : ℤ) (h : 0 ≤ l) (hl : l < k) : P (l • e) :=
      ih l.toNat (by omega) _ h rfl
    have triple (l : ℤ) (h : 0 < l) (hl : l+1 < k) :
        P (l • e) ∧ P (l • e+e) ∧ P (l • e-e) := by
      rw [show l • e+e = (l+1) • e by rw [add_zsmul,one_zsmul],
        show l • e-e = (l-1) • e by rw [sub_zsmul,one_zsmul,sub_eq_add_neg]]
      exact ⟨step _ (by omega) (by omega),step _ (by omega) hl,step _ (by omega) (by omega)⟩
    obtain ⟨a,b,c⟩ := triple i (by unfold i; omega) (by unfold i; omega)
    obtain ⟨p,q,r⟩ := triple j (by unfold j i; omega) (by unfold j i; omega)
    rw [← ht,add_zsmul]
    apply g.secant _ _ _ a b c p q r
    rw [sub_eq_add_neg,← sub_zsmul]
    rcases hd with hd|hd
    · left; rw [hd,one_zsmul]
    right;left; rw [hd,show (2:ℤ) • e = e+e by abel]

theorem axis (k : ℤ) : P (k • e) := by
  rcases le_total 0 k with h|h
  · exact g.positive k h
  simpa using g.flip _ (g.positive (-k) (by omega))

theorem adjacent (k : ℤ) : P (d+k • e) := by
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h : -2 ≤ k ∧ k ≤ 2
    · exact g.row k h.1 h.2
    let i := if k < 0 then (k+1)/2 else k/2
    let j := k-i
    have hi : -1 ≤ i-j ∧ i-j ≤ 1 ∧ i.natAbs < n ∧
        (i+1).natAbs < n ∧ (i-1).natAbs < n := by
      unfold j i
      split <;> omega
    obtain ⟨hl,hr,h₀,h₁,h₂⟩ := hi
    have ht : d+k • e = d+i • e+j • e := by
      rw [add_assoc,← add_zsmul,show i+j=k by unfold j;omega]
    rw [ht]
    apply g.secant
    · rw [add_sub_assoc, sub_eq_add_neg (i • e), ← sub_zsmul]
      rcases (show i-j=0 ∨ i-j=1 ∨ i-j= -1 by omega) with he|he|he
      · exact Or.inr (Or.inr (Or.inl (by rw [he,zero_zsmul,add_zero])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [he,one_zsmul]))))
      right;right;right;right
      rw [he,neg_zsmul,one_zsmul,sub_eq_add_neg]
    · exact ih _ h₀ _ rfl
    · rw [add_assoc,show i • e+e = (i+1) • e by rw [add_zsmul,one_zsmul]]
      exact ih _ h₁ _ rfl
    · rw [add_sub_assoc,show i • e-e = (i-1) • e by rw [sub_zsmul,one_zsmul,sub_eq_add_neg]]
      exact ih _ h₂ _ rfl
    · exact g.axis j
    · simpa only [add_zsmul,one_zsmul] using g.axis (j+1)
    · simpa only [sub_zsmul,add_zsmul,neg_zsmul,one_zsmul,sub_eq_add_neg] using g.axis (j-1)

theorem half (m : ℤ) (hm : 0 ≤ m) (k : ℤ) : P (m • d+k • e) := by
  induction hn : m.toNat using Nat.strong_induction_on generalizing m k with
  | ind n ih =>
    by_cases h : m < 2
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
      · rw [zero_zsmul,zero_add];exact g.axis k
      rw [one_zsmul];exact g.adjacent k
    let u := (m+1)/2
    let v := m/2
    let i := if u = v then k/2+1 else k/2
    let j := k-i
    have bound : u+v=m ∧ 0 ≤ u ∧ u < m ∧ 0 ≤ v ∧ v < m ∧ (u-v = 0 ∨ u-v = 1) := by
      unfold u v; omega
    have hj : i+j=k := by unfold j;omega
    have step (l : ℤ) (a : 0 ≤ l) (b : l < m) (w : ℤ) : P (l • d+w • e) :=
      ih l.toNat (by omega) l a w rfl
    rw [show m • d+k • e = (u • d+i • e)+(v • d+j • e) by
      rw [add_add_add_comm,←add_zsmul,←add_zsmul,bound.1,hj]]
    apply g.secant
    · rw [show u • d+i • e-(v • d+j • e) = (u-v) • d+(i-j) • e by
        rw [sub_zsmul d u v,sub_zsmul e i j,sub_eq_add_neg,neg_add,add_add_add_comm]]
      rcases bound.2.2.2.2.2 with hc|hc
      · have hi : i-j = 1 ∨ i-j = 2 := by unfold j i; split <;> omega
        rw [hc, zero_zsmul, zero_add]
        rcases hi with h|h
        · left; rw [h,one_zsmul]
        right;left; rw [h,show (2:ℤ) • e = e+e by abel]
      have hi : i-j = 0 ∨ i-j = -1 := by unfold j i; split <;> omega
      rw [hc,one_zsmul]
      right;right
      rcases hi with h|h
      · left;rw [h,zero_zsmul,add_zero]
      right;right;rw [h,neg_zsmul,one_zsmul,sub_eq_add_neg]
    · exact step u (by omega) (by omega) i
    · simpa only [add_zsmul,one_zsmul,add_assoc] using step u (by omega) (by omega) (i+1)
    · simpa only [sub_zsmul,add_zsmul,neg_zsmul,one_zsmul,sub_eq_add_neg,add_assoc] using step u (by omega) (by omega) (i-1)
    · exact step v (by omega) (by omega) j
    · simpa only [add_zsmul,one_zsmul,add_assoc] using step v (by omega) (by omega) (j+1)
    · simpa only [sub_zsmul,add_zsmul,neg_zsmul,one_zsmul,sub_eq_add_neg,add_assoc] using step v (by omega) (by omega) (j-1)

theorem all (m k : ℤ) : P (m • d+k • e) := by
  rcases le_total 0 m with h|h
  · exact g.half m h k
  simpa only [neg_zsmul,neg_add,neg_neg] using g.flip _ (g.half (-m) (by omega) (-k))

end Generation
end ECSolve
