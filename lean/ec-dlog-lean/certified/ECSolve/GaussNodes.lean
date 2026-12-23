import ECSolve.GaussSearch
import ECSolve.GaussReduce

/-! # Exact search coverage, visited nodes and cleared-input heights -/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.Enumeration BinaryEC.ThetaBox BinaryEC.ThetaPoisson
open BinaryEC.Poisson Matrix

variable {d r n p P B m I : ℕ}

def radius (P : ℕ) : ℚ := 70^2*(P:ℚ)

theorem radius_eq (h : Budget n p r B m P) :
    radius P = radiusCode n p r B m := by
  apply Rat.cast_injective (α:=ℝ)
  rw [radiusCode_cast,← h.value,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [radius]

noncomputable def visitLimit (r P : ℕ) := ((2:ℝ)^15)^r * (P:ℝ)^((r:ℝ)/2)

structure SearchReport (T : Table d) (x : QPoint d) (P : ℕ) : Prop where
  cover : ∀ y, y ∈ (search T x P).1 ↔ ell (Table.value T) (QPoint.value x) y ≤ 70^2*(P:ℝ)
  nodes : (search T x P).1.card ≤ (search T x P).2
  count : ((search T x P).2:ℝ) ≤ visitLimit (Fintype.card (Ax d)) P
  bound : ∀ H, IntData.inputBound (reorder (Table.imag T)) (x.a ∘ order d) (radius P) H →
    (searchData T x P).SmallBranches (IntData.inputHeight (Fintype.card (Ax d)) H)

theorem search_spec {T : Table d} (h : Budget n p (Fintype.card (Ax d)) B m P)
    (ho : Ordered d (Table.value T)) (hs : 1/2 ≤ pivot (Table.value T))
    (x : QPoint d) : SearchReport T x P := by
  obtain ⟨A,hA,hG⟩ := ho.stop hs
  let r := Fintype.card (Ax d)
  let V := reorder (Table.imag T)
  let c := x.a ∘ order d
  have hV : V.map (fun z => (z:ℝ)) = (imPart (Table.value T)).submatrix (order d) (order d) := by
    rw [Table.imag_val]
    rfl
  have hc : (fun i => (c i:ℝ)) = (QPoint.value x).a ∘ order d := rfl
  obtain ⟨H,hH⟩ := IntData.inputBound_exists V c (radiusCode n p r B m)
  have hen := integer_enumeration hA (hV.trans hG) h.dim h.n_pos h.p_pos h.sides h.denom hH
  rw [← h.value,← radius_eq h] at hen
  obtain ⟨hmem,hcard,hcount,_⟩ := hen
  have hm : (70 * Real.sqrt (P:ℝ))^2 = 70^2*(P:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  constructor
  · intro y
    obtain ⟨v,rfl⟩ := (indexEquiv (order d)).surjective y
    have hv : v ∈ (searchData T x P).search r ↔
        ell (Table.value T) (QPoint.value x) (indexEquiv (order d) v) ≤ 70^2*(P:ℝ) := by
      rw [← length_pull,← hm,← hV,← hc]
      exact hmem v
    rw [← hv,search_eq]
    simp [r]
  · rw [search_eq]
    simpa only [Finset.card_map, searchData, V, c, radius] using hcard
  · rw [search_eq]
    exact hcount
  · intro L hL
    rw [radius_eq h] at hL
    have hb := (integer_enumeration hA (hV.trans hG) h.dim h.n_pos h.p_pos h.sides
      h.denom hL).2.2.2.2.1
    rw [← radius_eq h] at hb
    exact hb

theorem search_sizes {T : Table d} {x : QPoint d}
    (hr : SearchReport T x P)
    (h : Budget n p (Fintype.card (Ax d)) B m P)
    (ht : Shared (Table.value T) (periodBits (Fintype.card (Ax d)) P I))
    (hg : StateGrid (stateDen P m m) (QPoint.value x))
    (hb : StateBound ((2:ℝ)^(stateBits (Fintype.card (Ax d)) P I)) (QPoint.value x))
    (hd : 0 < m) (hD : m ≤ 2^I) :
    let r := Fintype.card (Ax d)
    let H := searchBits r P I
    IntData.inputBound (reorder (Table.imag T)) (x.a ∘ order d) (radius P) H ∧
      (searchData T x P).SmallBranches (IntData.inputHeight r H) := by
  have hp := hg.parameter_bits hb (stateDen_pos _ hd hd) (stateDen_le h hD)
  have hi : IntData.inputBound (reorder (Table.imag T)) (x.a ∘ order d) (radius P)
      (searchBits (Fintype.card (Ax d)) P I) := by
    intro a
    change FractionBits (IntData.entry _ _ _ a) _
    rcases a with ⟨i,j⟩ | _ | i
    · exact (ht.imag (order d i) (order d j) (Cq.im _).symm).mono
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · rw [radius_eq h]
      exact (radius_fraction h).mono (Nat.le_add_left _ _)
    · exact (hp.1 (order d i) (x.a (order d i)) rfl).mono
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  exact ⟨hi,hr.bound _ hi⟩

end ECSolve.Gauss
