/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/SplitGeometry.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.Triangular
import DLog.Enumeration

/-! # Triangular blocks and exact squared energies -/

noncomputable section

namespace DLog.SplitGeometry

open Matrix DLog.Triangular

abbrev Cols (d n : ℕ) := Matrix (Fin d) (Fin n) ℝ

variable {d n m k : ℕ}

/-- The lengths read from a triangular factor with positive diagonal. -/
def lengths (R : Mat n) : List ℝ := List.ofFn (fun i => R i i)

theorem inv_upper {R : Mat n} (hr : Positive R) : R⁻¹.BlockTriangular id := by
  let := Matrix.invertibleOfIsUnitDet R (isUnit_iff_ne_zero.mpr hr.det_pos.ne')
  exact Matrix.blockTriangular_inv_of_blockTriangular hr.upper

theorem inv_diag {R : Mat n} (hr : Positive R) (i : Fin n) : R⁻¹ i i = (R i i)⁻¹ := by
  have h := congrArg (fun A : Mat n => A i i)
    (mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hr.det_pos.ne'))
  change (R * R⁻¹) i i = (1 : Mat n) i i at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at h
  · exact eq_inv_of_mul_eq_one_right h
  · intro j _ hji
    rcases hji.lt_or_gt with hlt | hgt
    · have hz : R i j = 0 := hr.upper hlt
      rw [hz, zero_mul]
    · have hz : R⁻¹ j i = 0 := inv_upper hr hgt
      rw [hz, mul_zero]
  · simp

section Energy

open DLog.Enumeration (Coeff energy)
open Real

def branch (a : ℝ) (b : ℤ → List ℤ → ℝ) (z : List ℤ) : ℝ :=
  match z.reverse with
  | [] => a
  | i :: t => b i t.reverse

private theorem energy_branch (a : ℝ) (b : ℤ → List ℤ → ℝ) (i : ℤ) (s : List ℝ)
    (z : List ℤ) (p : Coeff s) :
    energy (branch a b) s (z ++ [i]) p = energy (b i) s z p := by
  induction s generalizing z with
  | nil => rfl
  | cons h s ih =>
    obtain ⟨j, q⟩ := p
    have he : branch a b (z ++ [i]) = b i z := by simp [branch]
    rw [energy, he, energy]
    exact congrArg (_ + ·) (ih (j :: z) q)

def cut (R : Mat (n + 1)) : Mat n := R.submatrix Fin.castSucc Fin.castSucc

theorem cut_positive {R : Mat (n + 1)} (hr : Positive R) : Positive (cut R) :=
  ⟨fun {_ _} hij => hr.upper (Fin.castSucc_lt_castSucc_iff.mpr hij), fun i => hr.diag i.castSucc⟩

def shifted (R : Mat (n + 1)) (c : V (n + 1)) (i : ℤ) : V n :=
  fun j => R j.castSucc (Fin.last n) * i + c j.castSucc

private def snoc (n : ℕ) : ℤ × Z n ≃ Z (n + 1) := Fin.snocEquiv (fun _ => ℤ)

def squared (x : V n) : ℝ := x ⬝ᵥ x

private theorem snoc_sq {R : Mat (n + 1)} (hr : Positive R) (c : V (n + 1))
    (i : ℤ) (z : Z n) :
    squared (point R (snoc n (i, z)) + c) =
      (R (Fin.last n) (Fin.last n) *
        ((i : ℝ) - (-c (Fin.last n) / R (Fin.last n) (Fin.last n)))) ^ 2 +
      squared (point (cut R) z + shifted R c i) := by
  have head (j : Fin n) : (point R (snoc n (i, z)) + c) j.castSucc =
      (point (cut R) z + shifted R c i) j := by
    simp [point, mulVec, dotProduct, Fin.sum_univ_castSucc, snoc, cut, shifted, add_assoc]
  have last : (point R (snoc n (i, z)) + c) (Fin.last n) =
      R (Fin.last n) (Fin.last n) *
        ((i : ℝ) - (-c (Fin.last n) / R (Fin.last n) (Fin.last n))) := by
    have hz (j : Fin n) : R (Fin.last n) j.castSucc = 0 := hr.upper (Fin.castSucc_lt_last j)
    simp [point, mulVec, dotProduct, Fin.sum_univ_castSucc, snoc, hz, mul_sub,
      mul_div_cancel₀ _ (hr.diag (Fin.last n)).ne']
  rw [squared, dotProduct, Fin.sum_univ_castSucc, last, add_comm, sq]
  simp_rw [head]
  rfl

/-- Transport along an equality of length lists. Only the indexing type
changes. There is no coefficient permutation at this step. -/
def castCoeff {s t : List ℝ} (h : s = t) : Coeff s ≃ Coeff t :=
  Equiv.cast (congrArg Coeff h)

theorem energy_cast {s t : List ℝ} (h : s = t) (c : List ℤ → ℝ) (z : List ℤ)
    (p : Coeff s) : energy c s z p = energy c t z (castCoeff h p) := by
  subst t
  rfl

private theorem lengths_zero (R : Mat 0) (s : List ℝ) : (lengths R).reverse ++ s = s := by
  simp [lengths]

private theorem lengths_step (R : Mat (n + 1)) (s : List ℝ) :
    (lengths R).reverse ++ s =
      R (Fin.last n) (Fin.last n) :: ((lengths (cut R)).reverse ++ s) := by
  rw [lengths, List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.cons_append]
  rfl

/-- Ordered centers from back substitution. At the first node use the
negative last shift divided by the last diagonal entry. Assigning the
integer `i` adds `i` times the last column to the remaining shifts. The
second block is reached after the first block has been exhausted. -/
def triangularCenter : {n : ℕ} → Mat n → V n → (List ℤ → ℝ) → List ℤ → ℝ
  | 0, _, _, tail => tail
  | n + 1, R, c, tail =>
    branch (-c (Fin.last n) / R (Fin.last n) (Fin.last n))
      (fun i => triangularCenter (cut R) (shifted R c i) tail)

/-- The head coefficient is the last integer coordinate. This map reads
only the dimensions and length lists. It is independent of the center,
the phase and the summand. -/
def triangularEquiv : {n : ℕ} → (R : Mat n) → (s : List ℝ) →
    Coeff ((lengths R).reverse ++ s) ≃ Z n × Coeff s
  | 0, R, s => (castCoeff (lengths_zero R s)).trans (Equiv.uniqueProd (Coeff s) (Z 0)).symm
  | n + 1, R, s =>
    (castCoeff (lengths_step R s)).trans
      (((Equiv.refl ℤ).prodCongr (triangularEquiv (cut R) s)).trans
        ((Equiv.prodAssoc ℤ (Z n) (Coeff s)).symm.trans
          ((snoc n).prodCongr (Equiv.refl (Coeff s)))))

private theorem triangularEquiv_step (R : Mat (n + 1)) (s : List ℝ)
    (p : Coeff ((lengths R).reverse ++ s)) :
    triangularEquiv R s p =
      let q := castCoeff (lengths_step R s) p
      let z := triangularEquiv (cut R) s q.2
      (snoc n (q.1, z.1), z.2) := by
  rw [triangularEquiv]
  rfl

/-- Pointwise energy identity. The tail is an arbitrary second block. -/
theorem triangularEnergy_eq {R : Mat n} (hr : Positive R) (c : V n)
    (tail : List ℤ → ℝ) (s : List ℝ) (p : Coeff ((lengths R).reverse ++ s)) :
    energy (triangularCenter R c tail) ((lengths R).reverse ++ s) [] p =
      squared (point R (triangularEquiv R s p).1 + c) +
        energy tail s [] (triangularEquiv R s p).2 := by
  induction n with
  | zero =>
    rw [energy_cast (lengths_zero R s)]
    simp only [triangularCenter, triangularEquiv, squared, dotProduct, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add]
    rfl
  | succ n ih =>
    rw [energy_cast (lengths_step R s)]
    rw [triangularEquiv_step, triangularCenter]
    generalize castCoeff (lengths_step R s) p = q
    obtain ⟨i, q⟩ := q
    let h := R (Fin.last n) (Fin.last n)
    let a := -c (Fin.last n) / h
    let b := fun j => triangularCenter (cut R) (shifted R c j) tail
    change (h * ((i : ℝ) - a))^2 + energy (branch a b) _ ([] ++ [i]) q =
      squared (point R (snoc n (i, (triangularEquiv (cut R) s q).1)) + c) +
        energy tail s [] (triangularEquiv (cut R) s q).2
    rw [energy_branch, snoc_sq hr, add_assoc]
    exact congrArg (_ + ·) (ih (cut_positive hr) (shifted R c i) q)

/-- The coefficient map for a single block, with no trailing coordinates. -/
def blockEquiv (R : Mat n) : Coeff (lengths R).reverse ≃ Z n :=
  (castCoeff (List.append_nil (lengths R).reverse).symm).trans
    ((triangularEquiv R []).trans (Equiv.prodUnique (Z n) Unit))

theorem blockEnergy_eq {R : Mat n} (hr : Positive R) (c : V n)
    (p : Coeff (lengths R).reverse) :
    energy (triangularCenter R c (fun _ => 0)) (lengths R).reverse [] p =
      squared (point R (blockEquiv R p) + c) := by
  rw [energy_cast (List.append_nil (lengths R).reverse).symm, triangularEnergy_eq hr,
    energy, add_zero]
  rfl

end Energy

end DLog.SplitGeometry
