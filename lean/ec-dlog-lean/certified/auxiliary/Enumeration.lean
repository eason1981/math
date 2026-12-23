import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Gaussian mass and enumeration after lattice reduction

The main theorem is `BinaryEC.Enumeration.integer_enumeration`. It starts
from the reduced basis and the rational Gram matrix. It proves the count
of visited nodes, integer interval formulas with height bounds, absolute
summability and the truncation estimate uniform over all allowed centres.

We use zero-based indices. `ReducedRows` states the geometric output of HKZ
in orthonormal Gram-Schmidt coordinates and the stopping threshold.
`ReducedRows.lengths` derives the projected cube estimates from Minkowski's
theorem. `full_mass` also allows arbitrary shifts depending on a fixed suffix.

This file does not implement lattice reduction or assign machine costs
to integer arithmetic, determinant evaluation or the traversal strategy.
-/

noncomputable section

namespace BinaryEC.Enumeration

open Finset Real MeasureTheory

section Blocks

/-- Numerical input from the final reduced basis. For a block [a,b), the
cube estimate compares the first length with the determinant of the block. -/
structure LengthBounds (r : ℕ) (g : ℕ → ℝ) : Prop where
  positive : ∀ i < r, 0 < g i
  first : 0 < r → 1 / √2 ≤ g 0
  projected : ∀ a b : ℕ, a < b → b ≤ r →
    g a ^ (b-a) ≤ (√(↑(b-a) : ℝ))^(b-a) * ∏ i ∈ Ico a b, g i

variable {r : ℕ} {g : ℕ → ℝ}

private theorem segment_product (hg : LengthBounds r g)
    {a b : ℕ} (hab : a < b) (hb : b ≤ r)
    (ht : ∀ i, a < i → i < b → g i < 1) :
    (∏ i ∈ Ico a b, max 1 (1 / g i)) * (∏ i ∈ Ico a b, g i) =
      max (g a) 1 := by
  have hga := hg.positive a (lt_of_lt_of_le hab hb)
  rw [← prod_mul_distrib, prod_eq_single_of_mem a (mem_Ico.mpr ⟨le_rfl,hab⟩)]
  · rw [max_mul_of_nonneg _ _ hga.le, one_mul, one_div_mul_cancel hga.ne']
  · intro i hi hne
    obtain ⟨hai,hib⟩ := mem_Ico.mp hi
    have hgi := hg.positive i (lt_of_lt_of_le hib hb)
    rw [max_mul_of_nonneg _ _ hgi.le, one_mul, one_div_mul_cancel hgi.ne',
      max_eq_right (ht i (lt_of_le_of_ne hai (Ne.symm hne)) hib).le]

theorem segment_bound (hg : LengthBounds r g)
    {a b : ℕ} (hab : a < b) (hb : b ≤ r) (ha : a = 0 ∨ 1 ≤ g a)
    (ht : ∀ i, a < i → i < b → g i < 1) :
    (∏ i ∈ Ico a b, max 1 (1 / g i)) ≤ (√(2*(r : ℝ)))^(b-a) := by
  have hp : 0 < ∏ i ∈ Ico a b, g i :=
    prod_pos fun i hi => hg.positive i (lt_of_lt_of_le (mem_Ico.mp hi).2 hb)
  have hga := hg.positive a (lt_of_lt_of_le hab hb)
  have h₂ : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
  have h₁ : 1 ≤ √2 * g a := by
    rcases ha with rfl | h
    · have h := (div_le_iff₀ (show (0 : ℝ) < √2 by positivity)).mp (hg.first (by omega))
      rwa [mul_comm] at h
    · exact one_le_mul_of_one_le_of_one_le h₂ h
  have hhead : max (g a) 1 ≤ (√2 * g a) ^ (b-a) :=
    (max_le (le_mul_of_one_le_left hga.le h₂) h₁).trans
      (le_self_pow₀ h₁ (by omega))
  have hj : (↑(b-a) : ℝ) ≤ r := by exact_mod_cast (show b-a ≤ r by omega)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [segment_product hg hab hb ht, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_pow]
  calc
    _ ≤ (√2 * g a) ^ (b-a) := hhead
    _ = (√2)^(b-a) * g a^(b-a) := mul_pow _ _ _
    _ ≤ (√2)^(b-a) * ((√(r:ℝ))^(b-a) * ∏ i ∈ Ico a b, g i) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (hg.projected a b hab hb).trans ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hj) _) hp.le
    _ = _ := (mul_assoc _ _ _).symm

/-- Split a prefix at its last length at least one, or at the initial
position if the prefix contains no such length. -/
theorem gram_prefix (hg : LengthBounds r g) (n : ℕ) (hn : n ≤ r) :
    (∏ i ∈ range n, max 1 (1 / g i)) ≤ (√(2*(r : ℝ)))^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h]
    let starts := (range n).filter fun i => i = 0 ∨ 1 ≤ g i
    have hs : starts.Nonempty :=
      ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
    let a := starts.max' hs
    have hmem : a ∈ starts := starts.max'_mem hs
    obtain ⟨ha,hhead⟩ := mem_filter.mp hmem
    have han := mem_range.mp ha
    have ht : ∀ i, a < i → i < n → g i < 1 := by
      intro i hi hin
      by_contra! hgi
      exact (not_le_of_gt hi) (starts.le_max' i
        (mem_filter.mpr ⟨mem_range.mpr hin, Or.inr hgi⟩))
    rw [← prod_range_mul_prod_Ico _ han.le]
    calc
      _ ≤ (√(2*(r:ℝ)))^a * (√(2*(r:ℝ)))^(n-a) :=
        mul_le_mul (ih a han (by omega)) (segment_bound hg han hn hhead ht)
          (prod_nonneg fun _ _ => le_trans zero_le_one (le_max_left _ _)) (by positivity)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le han.le]

theorem gram (hg : LengthBounds r g) :
    (∏ i ∈ range r, max 1 (1 / g i)) ≤ (2*(r : ℝ)) ^ ((r : ℝ)/2) := by
  rw [show (r : ℝ)/2 = (1/2 : ℝ)*r by ring,
    Real.rpow_mul_natCast (by positivity : 0 ≤ 2*(r:ℝ)), ← Real.sqrt_eq_rpow]
  exact gram_prefix hg r le_rfl

end Blocks

section Geometry

private def cube (d : ℕ) (t : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioo (-t) t)

private theorem cube_volume {t : ℝ} (ht : 0 < t) (d : ℕ) :
    volume (cube d t) = ENNReal.ofReal ((2*t)^d) := by
  rw [cube, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, prod_const,
    card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ 2*t)]

private theorem cube_convex (d : ℕ) (t : ℝ) : Convex ℝ (cube d t) :=
  convex_pi (fun _ _ => convex_Ioo _ _)

private theorem cube_symm (d : ℕ) (t : ℝ) :
    ∀ x ∈ cube d t, -x ∈ cube d t := by
  intro x hx
  apply Set.mem_pi.mpr
  intro i hi
  have h := Set.mem_pi.mp hx i hi
  simp only [Set.mem_Ioo, Pi.neg_apply] at *
  constructor <;> linarith

private theorem cube_inside {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {x : Fin d → ℝ} (hx : x ∈ cube d (s / √(d:ℝ))) :
    (∑ i, (x i)^2) < s^2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : 0 < s / √(d:ℝ) := by positivity
  calc
    _ < ∑ _ : Fin d, (s / √(d:ℝ))^2 := by
      refine sum_lt_sum_of_nonempty ⟨⟨0,hd⟩,mem_univ _⟩ ?_
      intro i _
      rw [sq_lt_sq, abs_of_pos ht, abs_lt]
      exact Set.mem_pi.mp hx i (Set.mem_univ _)
    _ = s^2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, sq_sqrt hd'.le]
      field_simp

/-- Cube form of Minkowski's convex-body theorem. The ambient coordinates
carry product Lebesgue measure. The length condition is the sum of squares,
so the norm on the ambient function type does not enter this estimate. -/
theorem shortest_cube {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (B : Module.Basis (Fin d) ℝ (Fin d → ℝ))
    (hmin : ∀ x ∈ Submodule.span ℤ (Set.range B), x ≠ 0 →
      s^2 ≤ ∑ i, (x i)^2) :
    s^d ≤ (√(d:ℝ))^d * |(Matrix.of B).det| := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let t := s / √(d:ℝ)
  have ht : 0 < t := by unfold t; positivity
  by_contra! hsmall
  have hdet : |(Matrix.of B).det| < t^d := by
    unfold t
    rw [div_pow, lt_div_iff₀ (by positivity), mul_comm]
    exact hsmall
  have hvol : volume (ZSpan.fundamentalDomain B) *
      2 ^ Module.finrank ℝ (Fin d → ℝ) < volume (cube d t) := by
    rw [cube_volume ht, ZSpan.volume_fundamentalDomain, Module.finrank_pi,
      Fintype.card_fin, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_pow, mul_comm (2^d : ℝ)]
    exact mul_lt_mul_of_pos_right hdet (by positivity)
  letI : Countable (Submodule.span ℤ (Set.range B)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range B)))
  obtain ⟨x,hx,hxc⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' B volume) (cube_symm d t) (cube_convex d t) hvol
  have hne : (x : Fin d → ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
  exact (not_lt_of_ge (hmin x x.property hne)) (cube_inside hd hs hxc)

/-- Matrix form, with the basis vectors stored as rows. -/
theorem matrix_cube {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (M : Matrix (Fin d) (Fin d) ℝ) (hdet : M.det ≠ 0)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 →
      s^2 ≤ ∑ j, (∑ i, (z i:ℝ)*M i j)^2) :
    s^d ≤ (√(d:ℝ))^d * |M.det| := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet) (Module.finrank_pi ℝ).symm
  have hB : ⇑B = fun i => M i := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have he : Matrix.of B = M := by ext i j; rw [Matrix.of_apply, hB]
  rw [← he]
  apply shortest_cube hd hs
  intro x hx hne
  obtain ⟨z,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  have hz : z ≠ 0 := by
    intro h
    apply hne
    simp [h]
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.intCast_apply, zsmul_eq_mul, hB] using hmin z hz

/-- In the orthonormal coordinates of Gram-Schmidt, a basis has a lower
triangular row matrix. Projection away from the first a rows drops the
first a coordinates. Only indices below r are used. -/
def projectedSq (A : ℕ → ℕ → ℝ) (a r : ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Ico a r, (∑ i ∈ Ico a r, (z i:ℝ) * A i j)^2

/-- The geometric part of the HKZ hypotheses and the stopping threshold.
No particular bounds on the off-diagonal size-reduction coefficients are
needed for the enumeration estimate. -/
structure ReducedRows (r : ℕ) (A : ℕ → ℕ → ℝ) : Prop where
  lower : ∀ i j, i < j → j < r → A i j = 0
  positive : ∀ i < r, 0 < A i i
  first : 0 < r → 1 / √2 ≤ A 0 0
  shortest : ∀ a < r, ∀ z : ℕ → ℤ, (∃ i ∈ Ico a r, z i ≠ 0) →
    (A a a)^2 ≤ projectedSq A a r z

variable {r a b : ℕ} {A : ℕ → ℕ → ℝ}

private def extendBlock (a b : ℕ) (z : Fin (b-a) → ℤ) (i : ℕ) : ℤ :=
  if h : i ∈ Ico a b then z ⟨i-a,by obtain ⟨_,_⟩ := mem_Ico.mp h; omega⟩ else 0

private theorem extend_apply (z : Fin (b-a) → ℤ) (i : Fin (b-a)) :
    extendBlock a b z (a+i.val) = z i := by
  have h : a+i.val ∈ Ico a b := mem_Ico.mpr (by omega)
  rw [extendBlock, dif_pos h]
  exact congrArg z (Fin.ext (Nat.add_sub_cancel_left _ _))

private theorem trim_block (hA : ReducedRows r A) (hb : b ≤ r)
    (z : Fin (b-a) → ℤ) :
    projectedSq A a r (extendBlock a b z) =
      ∑ j : Fin (b-a), (∑ i : Fin (b-a), (z i:ℝ) * A (a+i.val) (a+j.val))^2 := by
  have hsub : Ico a b ⊆ Ico a r := Ico_subset_Ico le_rfl hb
  have hi (j : ℕ) :
      (∑ i ∈ Ico a r, (extendBlock a b z i:ℝ) * A i j) =
       ∑ i ∈ Ico a b, (extendBlock a b z i:ℝ) * A i j := by
    symm
    apply sum_subset hsub
    intro i _ h
    simp [extendBlock, h]
  unfold projectedSq
  simp_rw [hi]
  calc
    _ = ∑ j ∈ Ico a b, (∑ i ∈ Ico a b, (extendBlock a b z i:ℝ) * A i j)^2 := by
      symm
      apply sum_subset hsub
      intro j hj hj'
      obtain ⟨haj,hjr⟩ := mem_Ico.mp hj
      have hbj : b ≤ j := le_of_not_gt (fun h => hj' (mem_Ico.mpr ⟨haj,h⟩))
      have hz : (∑ i ∈ Ico a b, (extendBlock a b z i:ℝ) * A i j) = 0 := by
        refine sum_eq_zero ?_
        intro i h
        rw [hA.lower i j (lt_of_lt_of_le (mem_Ico.mp h).2 hbj) hjr, mul_zero]
      rw [hz, zero_pow (by decide : 2 ≠ 0)]
    _ = _ := by
      rw [sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl ?_
      intro j _
      rw [sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      simp only [extend_apply]

theorem ReducedRows.lengths (hA : ReducedRows r A) :
    LengthBounds r (fun i => A i i) := by
  refine ⟨hA.positive,hA.first,?_⟩
  intro a b hab hb
  let M : Matrix (Fin (b-a)) (Fin (b-a)) ℝ :=
    Matrix.of fun i j => A (a+i.val) (a+j.val)
  have htri : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i.val < j.val at hij
    exact hA.lower (a+i.val) (a+j.val) (by omega) (by omega)
  have hdet : M.det = ∏ i ∈ Ico a b, A i i := by
    rw [M.det_of_lowerTriangular htri, prod_Ico_eq_prod_range]
    exact Fin.prod_univ_eq_prod_range (fun i => A (a+i) (a+i)) (b-a)
  have hpos : 0 < M.det := by
    rw [hdet]
    exact prod_pos (fun i hi => hA.positive i (lt_of_lt_of_le (mem_Ico.mp hi).2 hb))
  change (A a a)^(b-a) ≤ (√(↑(b-a):ℝ))^(b-a) * (∏ i ∈ Ico a b, A i i)
  rw [← hdet, ← abs_of_pos hpos]
  apply matrix_cube (Nat.sub_pos_of_lt hab) (hA.positive a (by omega)) M hpos.ne'
  intro z hz
  have hne : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := hne
  have hz' : ∃ i ∈ Ico a r, extendBlock a b z i ≠ 0 :=
    ⟨a+i.val, mem_Ico.mpr (by omega), by rwa [extend_apply]⟩
  have h := hA.shortest a (by omega) _ hz'
  rw [trim_block hA hb] at h
  exact h

end Geometry

section Scalar

/-- The normalized one-dimensional Gaussian has integral s. -/
def bell (s a x : ℝ) : ℝ := exp (-(π / s^2) * (x-a)^2)

private theorem bell_integrable {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Integrable (bell s a) volume :=
  (integrable_exp_neg_mul_sq (show 0 < π/s^2 by positivity)).comp_sub_right a

theorem integral_bell {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∫ x : ℝ, bell s a x) = s := by
  have h : π / (π / s^2) = s^2 := by field_simp
  unfold bell
  rw [integral_sub_right_eq_self (fun x : ℝ => exp (-(π / s^2) * x^2)) a,
    integral_gaussian, h, sqrt_sq hs.le]

private def start (m z : ℤ) : ℤ := if z < m then z else z-1

private def cell (m z : ℤ) : Set ℝ :=
  Set.Ico (start m z : ℝ) ((start m z : ℝ)+1)

private theorem cells_disjoint {m i j : ℤ} (hi : i ≠ m) (hj : j ≠ m) (hne : i ≠ j) :
    Disjoint (cell m i) (cell m j) := by
  have h : start m i ≠ start m j := by
    unfold start
    split_ifs <;> omega
  rw [cell, cell, Set.Ico_disjoint_Ico]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have ha : (start m i : ℝ) + 1 ≤ (start m j : ℝ) :=
      by exact_mod_cast (show start m i + 1 ≤ start m j by omega)
    exact (min_le_left _ _).trans (ha.trans (le_max_right _ _))
  · have ha : (start m j : ℝ) + 1 ≤ (start m i : ℝ) :=
      by exact_mod_cast (show start m j + 1 ≤ start m i by omega)
    exact (min_le_right _ _).trans (ha.trans (le_max_left _ _))

/-- Assign one unit interval to each integer other than the nearest one.
Throughout this interval the point is at least as close to the centre. -/
private theorem cell_sq_le {a x : ℝ} {z : ℤ} (h : z ≠ round a)
    (hx : x ∈ cell (round a) z) :
    (x-a)^2 ≤ ((z:ℝ)-a)^2 := by
  have hround := abs_le.mp (abs_sub_round a)
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hnear : (z:ℝ) + 1 ≤ (round a : ℝ) :=
      by exact_mod_cast (show z+1 ≤ round a by omega)
    simp only [cell, start, if_pos hlt, Set.mem_Ico] at hx
    rw [show ((z : ℝ)-a)^2 = (a-(z:ℝ))^2 by ring]
    exact sq_le_sq' (by linarith) (by linarith)
  · have hnear : (round a : ℝ) + 1 ≤ (z:ℝ) :=
      by exact_mod_cast (show round a + 1 ≤ z by omega)
    simp only [cell, start, if_neg (not_lt.mpr hlt.le), Set.mem_Ico,
      Int.cast_sub, Int.cast_one] at hx
    exact sq_le_sq' (by linarith) (by linarith)

private theorem cell_bound {s : ℝ} (hs : 0 < s) {a : ℝ} {z : ℤ} (hz : z ≠ round a) :
    bell s a z ≤ ∫ x in cell (round a) z, bell s a x := by
  have hm : ∀ x ∈ cell (round a) z, bell s a z ≤ bell s a x := by
    intro x hx
    unfold bell
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (cell_sq_le hz hx) (neg_nonpos.mpr (by positivity))
  have hvol : volume.real (cell (round a) z) = 1 := by
    rw [cell, Real.volume_real_Ico, add_sub_cancel_left, max_eq_left zero_le_one]
  have h := setIntegral_ge_of_const_le (μ := volume) (f := bell s a)
    (s := cell (round a) z) measurableSet_Ico measure_Ico_lt_top.ne hm
    (bell_integrable hs a).integrableOn
  rwa [hvol, one_smul] at h

/-- The finite-set form of the one-dimensional Gaussian mass bound. -/
theorem bell_sum_le (S : Finset ℤ) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∑ z ∈ S, bell s a z) ≤ 1+s := by
  let m := round a
  let T := (insert m S).erase m
  have hp : (T : Set ℤ).Pairwise (Function.onFun Disjoint (cell m)) := by
    intro i hi j hj hij
    exact cells_disjoint (mem_erase.mp hi).1 (mem_erase.mp hj).1 hij
  have hsum : (∑ z ∈ T, bell s a z) ≤ s := by
    calc
      _ ≤ ∑ z ∈ T, ∫ x in cell m z, bell s a x :=
        sum_le_sum fun _ hz => cell_bound hs (mem_erase.mp hz).1
      _ = ∫ x in ⋃ z ∈ T, cell m z, bell s a x :=
        (integral_biUnion_finset T (fun _ _ => measurableSet_Ico) hp
          (fun _ _ => (bell_integrable hs a).integrableOn)).symm
      _ ≤ ∫ x : ℝ, bell s a x :=
        setIntegral_le_integral (bell_integrable hs a) (ae_of_all _ fun _ => exp_nonneg _)
      _ = s := integral_bell hs a
  have hpeak : bell s a m ≤ 1 := by
    unfold bell
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  calc
    _ ≤ ∑ z ∈ insert m S, bell s a z :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => exp_nonneg _)
    _ = (∑ z ∈ T, bell s a z) + bell s a m :=
      (sum_erase_add (insert m S) (fun z : ℤ => bell s a z) (mem_insert_self m S)).symm
    _ ≤ 1 + s := by linarith

theorem bell_mass {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Summable (fun z : ℤ => bell s a z) ∧ (∑' z : ℤ, bell s a z) ≤ 1+s := by
  have hpos : 0 ≤ fun z : ℤ => bell s a z := fun _ => exp_nonneg _
  exact ⟨summable_of_sum_le hpos (fun S => bell_sum_le S hs a),
    Real.tsum_le_of_sum_le hpos (fun S => bell_sum_le S hs a)⟩

end Scalar

section Triangular

abbrev Point (k : ℕ) := Fin k → ℤ
abbrev Centres (k : ℕ) := Fin k → Point k → ℝ

variable {k : ℕ}

/-- The shift of index i depends only on the coordinates strictly after i.
The shifts can be nonlinear, and vary from one enumeration to the next. -/
def Triangular (b : Centres k) : Prop :=
  ∀ i x y, (∀ j, i < j → x j = y j) → b i x = b i y

def distSq (g : Fin k → ℝ) (b : Centres k) (x : Point k) : ℝ :=
  ∑ i, (g i)^2 * ((x i : ℝ) - b i x)^2

theorem distSq_nonneg (g : Fin k → ℝ) (b : Centres k) (x : Point k) :
    0 ≤ distSq g b x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

def mass (g : Fin k → ℝ) (b : Centres k) (s : ℝ) (x : Point k) : ℝ :=
  exp (-(π / s^2) * distSq g b x)

private def drop (x : Point (k+1)) : Point k := fun i => x i.succ
private def pad (x : Point k) : Point (k+1) := Fin.cons 0 x

private def dropCentres (b : Centres (k+1)) : Centres k :=
  fun i x => b i.succ (pad x)

private theorem drop_triangular {b : Centres (k+1)} (hb : Triangular b) :
    Triangular (dropCentres b) := by
  intro i x y hxy
  apply hb
  intro j
  refine Fin.cases ?_ ?_ j
  · intro hi
    exact (Fin.not_lt_zero _ hi).elim
  · intro j' hj'
    simpa only [pad, Fin.cons_succ] using hxy j' (Fin.succ_lt_succ_iff.mp hj')

private theorem pad_agree {b : Centres (k+1)} (hb : Triangular b)
    (i : Fin (k+1)) (x : Point (k+1)) :
    b i x = b i (pad (drop x)) := by
  apply hb
  intro j
  refine Fin.cases ?_ ?_ j
  · intro hi
    exact (Fin.not_lt_zero _ hi).elim
  · intro j' _
    simp only [pad, drop, Fin.cons_succ]

private theorem mass_drop {g : Fin (k+1) → ℝ} (h0 : 0 < g 0)
    {b : Centres (k+1)} (hb : Triangular b) {s : ℝ} (hs : 0 < s)
    (x : Point (k+1)) :
    mass g b s x =
      bell (s / g 0) (b 0 (pad (drop x))) (x 0) *
      mass (fun i => g i.succ) (dropCentres b) s (drop x) := by
  have hd : distSq g b x =
      (g 0)^2 * ((x 0 : ℝ)-b 0 (pad (drop x)))^2 +
      distSq (fun i => g i.succ) (dropCentres b) (drop x) := by
    rw [distSq, Fin.sum_univ_succ, pad_agree hb 0 x]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    rw [pad_agree hb i.succ x]
    rfl
  unfold mass bell
  rw [hd, mul_add, exp_add]
  congr 2
  field_simp

private theorem first_injective (S : Finset (Point (k+1))) (y : Point k) :
    Set.InjOn (fun x : Point (k+1) => x 0)
      (↑(S.filter fun x => drop x = y) : Set (Point (k+1))) := by
  intro x hx z hz h
  have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
  funext i
  exact Fin.cases h (fun j => congrFun ht j) i

private theorem fiber_bound (S : Finset (Point (k+1))) (y : Point k)
    {g : Fin (k+1) → ℝ} (h0 : 0 < g 0)
    {b : Centres (k+1)} (hb : Triangular b) {s : ℝ} (hs : 0 < s) :
    (∑ x ∈ S with drop x = y, mass g b s x) ≤
      (1 + s / g 0) * mass (fun i => g i.succ) (dropCentres b) s y := by
  let F := S.filter fun x => drop x = y
  let M := mass (fun i => g i.succ) (dropCentres b) s y
  have hm : 0 ≤ M := exp_nonneg _
  let W : ℤ → ℝ := fun z => bell (s/g 0) (b 0 (pad y)) z
  calc
    _ = ∑ x ∈ F, W (x 0) * M := by
      refine sum_congr rfl ?_
      intro x hx
      rw [mass_drop h0 hb hs x, (mem_filter.mp hx).2]
    _ = (∑ z ∈ F.image (fun x => x 0), W z) * M := by
      rw [sum_image (first_injective S y), sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (bell_sum_le _ (div_pos hs h0) (b 0 (pad y))) hm

/-- The finite-set bound also covers nonrectangular sets. Removing the
earliest coordinate first is essential for suffix-dependent shifts. -/
theorem finite_mass {g : Fin k → ℝ} (hg : ∀ i, 0 < g i)
    {b : Centres k} (hb : Triangular b) {s : ℝ} (hs : 0 < s)
    (S : Finset (Point k)) :
    (∑ x ∈ S, mass g b s x) ≤ ∏ i, (1 + s / g i) := by
  induction k with
  | zero =>
    have hc : S.card ≤ 1 := card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
    simp only [mass, distSq, Finset.univ_eq_empty, sum_empty, mul_zero, exp_zero,
      prod_empty, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  | succ k ih =>
    let Z := S.image drop
    have hZ : ∀ x ∈ S, drop x ∈ Z := fun x hx => mem_image_of_mem _ hx
    rw [← sum_fiberwise_of_maps_to hZ, Fin.prod_univ_succ]
    refine le_trans (sum_le_sum fun y _ => fiber_bound S y (hg 0) hb hs) ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (ih (fun i => hg i.succ) (drop_triangular hb) Z)
      (by have := hg 0; positivity)

theorem full_mass {g : Fin k → ℝ} (hg : ∀ i, 0 < g i)
    {b : Centres k} (hb : Triangular b) {s : ℝ} (hs : 0 < s) :
    Summable (mass g b s) ∧
    (∑' x, mass g b s x) ≤ ∏ i, (1 + s / g i) := by
  have hp : 0 ≤ mass g b s := fun _ => exp_nonneg _
  exact ⟨summable_of_sum_le hp (finite_mass hg hb hs),
    Real.tsum_le_of_sum_le hp (finite_mass hg hb hs)⟩

end Triangular

section Layers

variable {r k : ℕ} {g : ℕ → ℝ} {s M : ℝ}

/-- k is the number of coordinates already fixed, in the range 0 to r.
The coordinates remain in their original order within the suffix. -/
def suffix (g : ℕ → ℝ) (r k : ℕ) (i : Fin k) : ℝ := g (r-k+i.val)

def factors (g : ℕ → ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  ∏ i ∈ range r, (1 + s / g i)

private theorem factor_le (h : 0 ≤ s) (x : ℝ) :
    1 + s / x ≤ (1+s) * max 1 (1/x) := by
  rw [add_mul, one_mul]
  exact add_le_add (le_max_left _ _)
    (by simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1/x)) h)

theorem factors_bound (hg : LengthBounds r g) (hs : 0 ≤ s) :
    factors g r s ≤ (1+s)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  have hp (i : ℕ) (hi : i ∈ range r) : 0 ≤ 1 + s / g i :=
    add_nonneg zero_le_one (div_nonneg hs (hg.positive i (mem_range.mp hi)).le)
  calc
    _ ≤ ∏ i ∈ range r, ((1+s) * max 1 (1/g i)) :=
      prod_le_prod₀ hp (fun i _ => factor_le hs (g i))
    _ = (1+s)^r * ∏ i ∈ range r, max 1 (1/g i) := by
      rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gram hg) (by positivity)

theorem suffix_pos (hg : LengthBounds r g) (hk : k ≤ r) (i : Fin k) :
    0 < suffix g r k i := hg.positive _ (by omega)

theorem suffix_factors (hg : LengthBounds r g) (hs : 0 ≤ s) (hk : k ≤ r) :
    (∏ i : Fin k, (1 + s / suffix g r k i)) ≤ factors g r s := by
  have hsub : Ico (r-k) r ⊆ range r := fun _ hi =>
    mem_range.mpr (mem_Ico.mp hi).2
  have h1 (i : ℕ) (hi : i ∈ range r) : 1 ≤ 1 + s / g i :=
    le_add_of_nonneg_right (div_nonneg hs (hg.positive i (mem_range.mp hi)).le)
  calc
    _ = ∏ i ∈ Ico (r-k) r, (1+s/g i) := by
      rw [prod_Ico_eq_prod_range, show r-(r-k) = k by omega]
      exact Fin.prod_univ_eq_prod_range (fun i => 1+s/g (r-k+i)) k
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ hsub
      (fun i hi => zero_le_one.trans (h1 i (hsub hi))) (fun i hi _ => h1 i hi)

/-- A layer can include all suffixes whose partial squared distance is at
most M. Later feasibility tests may only decrease this cardinality. -/
def layer (g : ℕ → ℝ) (r k : ℕ) (b : Centres k) (M : ℝ) : Set (Point k) :=
  {x | distSq (suffix g r k) b x ≤ M}

private theorem majorant (hs : 0 < s) (hM : M ≤ (r:ℝ)*s^2)
    {b : Centres k} {x : Point k} (hx : x ∈ layer g r k b M) :
    1 ≤ exp (π*r) * mass (suffix g r k) b s x := by
  rw [mass, ← exp_add]
  apply one_le_exp
  have hd : distSq (suffix g r k) b x ≤ (r:ℝ)*s^2 :=
    le_trans (show distSq (suffix g r k) b x ≤ M from hx) hM
  rw [neg_mul, ← sub_eq_add_neg, div_mul_eq_mul_div]
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd pi_pos.le))

/-- Bound for any finite set of nodes at depth k, using the full product
of factors even when k is smaller than r. -/
theorem finite_suffix_bound (hg : LengthBounds r g) (hk : k ≤ r)
    {b : Centres k} (hb : Triangular b) (hs : 0 < s) (hM : M ≤ (r:ℝ)*s^2)
    (S : Finset (Point k)) (had : ∀ x ∈ S, x ∈ layer g r k b M) :
    (S.card : ℝ) ≤ exp (π*r) * factors g r s := by
  calc
    _ = ∑ _ ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, exp (π*r) * mass (suffix g r k) b s x :=
      sum_le_sum fun x hx => majorant hs hM (had x hx)
    _ = exp (π*r) * ∑ x ∈ S, mass (suffix g r k) b s x := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((finite_mass (suffix_pos hg hk) hb hs S).trans (suffix_factors hg hs.le hk))
      (exp_nonneg _)

/-- No prior assertion of finiteness is needed for a layer. -/
theorem layer_bound (hg : LengthBounds r g) (hk : k ≤ r)
    {b : Centres k} (hb : Triangular b) (hs : 0 < s) (hM : M ≤ (r:ℝ)*s^2) :
    (layer g r k b M).Finite ∧
    ((layer g r k b M).ncard : ℝ) ≤ exp (π*r) * factors g r s := by
  have hfin : (layer g r k b M).Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (exp (π*r) * factors g r s)
    obtain ⟨T,hT,ht⟩ := Set.Infinite.exists_subset_card_eq hi n
    have h := finite_suffix_bound hg hk hb hs hM T (fun _ hx => hT hx)
    rw [ht] at h
    exact (not_lt_of_ge h) hn
  refine ⟨hfin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finite_suffix_bound hg hk hb hs hM _ (fun _ hx => hfin.mem_toFinset.mp hx)

/-- The layer k=0 is included and corresponds to the root. No compatibility
between different layers' shifts is needed for the upper bound. -/
def nodes (g : ℕ → ℝ) (r : ℕ) (b : (k : Fin (r+1)) → Centres k.val)
    (M : ℝ) : ℕ :=
  ∑ k : Fin (r+1), (layer g r k.val (b k) M).ncard

theorem node_product_bound (hg : LengthBounds r g)
    {b : (k : Fin (r+1)) → Centres k.val} (hb : ∀ k, Triangular (b k))
    (hs : 0 < s) (hM : M ≤ (r:ℝ)*s^2) :
    (nodes g r b M : ℝ) ≤ (r+1 : ℝ) * exp (π*r) * factors g r s := by
  unfold nodes
  rw [Nat.cast_sum, mul_assoc]
  have h := sum_le_card_nsmul (univ : Finset (Fin (r+1)))
    (fun k => ((layer g r k.val (b k) M).ncard : ℝ)) (exp (π*r) * factors g r s)
    (fun k _ => (layer_bound hg (show k.val ≤ r by omega) (hb k) hs hM).2)
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using h

theorem node_bound (hg : LengthBounds r g)
    {b : (k : Fin (r+1)) → Centres k.val} (hb : ∀ k, Triangular (b k))
    (hs : 0 < s) (hM : M ≤ (r:ℝ)*s^2) :
    (nodes g r b M : ℝ) ≤ (r+1 : ℝ) * exp (π*r) * (1+s)^r *
        (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  rw [mul_assoc ((r+1 : ℝ) * exp (π*r))]
  exact (node_product_bound hg hb hs hM).trans
    (mul_le_mul_of_nonneg_left (factors_bound hg hs.le) (by positivity))

end Layers

section Tails

variable {r : ℕ} {g : ℕ → ℝ} {b : Centres r} {M P : ℝ}

/-- A set of omitted vectors can be a strict subset of the outer tail.
Summability is included to rule out using the value of tsum on a divergent
series. The shifts are those of the actual centre. -/
theorem tail_bound (hg : LengthBounds r g) (hb : Triangular b)
    (T : Set (Point r))
    (hT : ∀ x ∈ T, M ≤ distSq (fun i => g i.val) b x) :
    Summable (T.indicator (mass (fun i => g i.val) b 1)) ∧
    (∑' x, T.indicator (mass (fun i => g i.val) b 1) x) ≤
      exp (-π*M/2) * (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  let G : Fin r → ℝ := fun i => g i.val
  have hp : ∀ i, 0 < G i := fun i => hg.positive i i.isLt
  have hpos : ∀ x, 0 ≤ T.indicator (mass G b 1) x :=
    Set.indicator_nonneg (fun _ _ => exp_nonneg _)
  have hdom : ∀ x, T.indicator (mass G b 1) x ≤
      exp (-π*M/2) * mass G b (√2) x := by
    intro x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, mass, mass, ← exp_add, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (show M ≤ distSq G b x from hT x hx) pi_pos.le
      norm_num
      linarith
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (exp_nonneg _) (exp_nonneg _)
  obtain ⟨hsm,hm⟩ := full_mass hp hb (show (0:ℝ) < √2 by positivity)
  have hs := hsm.mul_left (exp (-π*M/2))
  have hic := Summable.of_nonneg_of_le hpos hdom hs
  refine ⟨hic,(hic.tsum_le_tsum hdom hs).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hm.trans ?_) (exp_nonneg _)
  rw [Fin.prod_univ_eq_prod_range (fun i => 1+√2/g i) r]
  exact factors_bound hg (sqrt_nonneg _)

/-- The tail constant used after moving from the reference centre to an
actual centre by at most 33 times the square root of P. -/
theorem tail_37 (hg : LengthBounds r g) (hb : Triangular b) (hP : 0 ≤ P)
    (T : Set (Point r))
    (hT : ∀ x ∈ T, 37 * √P ≤ √(distSq (fun i => g i.val) b x)) :
    (∑' x, T.indicator (mass (fun i => g i.val) b 1) x) ≤
      exp (-37^2*π*P/2) * (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  have hsq : ∀ x ∈ T, 37^2 * P ≤ distSq (fun i => g i.val) b x := by
    intro x hx
    have h := pow_le_pow_left₀ (by positivity) (hT x hx) 2
    rwa [mul_pow, sq_sqrt hP, sq_sqrt (distSq_nonneg _ _ _)] at h
  rw [show -37^2*π*P/2 = -π*(37^2 * P)/2 by ring]
  exact (tail_bound hg hb T hsq).2

/-- Transfer from a fixed reference ball to every centre satisfying the
distance Lipschitz bound. No relation between the two centres is hidden in
the finite enumeration argument. -/
theorem shared_tail (hg : LengthBounds r g) (hb : Triangular b) (hP : 0 ≤ P)
    (b₀ : Centres r)
    (hmove : ∀ x : Point r,
      √(distSq (fun i => g i.val) b₀ x) ≤ √(distSq (fun i => g i.val) b x) + 33 * √P) :
    (∑' x, (layer g r r b₀ ((70 * √P)^2))ᶜ.indicator (mass (fun i => g i.val) b 1) x) ≤
      exp (-37^2*π*P/2) * (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  apply tail_37 hg hb hP
  intro x hx
  have h : (70 * √P)^2 < distSq (fun i => g i.val) b₀ x := by
    have he : suffix g r r = fun i => g i.val := by funext i; simp [suffix]
    simpa only [layer, Set.mem_compl_iff, Set.mem_setOf_eq, not_le, he] using hx
  have h₂ := sqrt_le_sqrt h.le
  rw [sqrt_sq (by positivity)] at h₂
  linarith [hmove x]

end Tails

section Radius
variable {r : ℕ} {g : ℕ → ℝ} {P : ℝ} {b : (k : Fin (r+1)) → Centres k.val}

theorem nodes_70 (hg : LengthBounds r g) (hb : ∀ k, Triangular (b k))
    (hr : 0 < r) (hP : 0 < P) :
    (nodes g r b ((70 * √P)^2) : ℝ) ≤
      (r+1:ℝ) * exp (π*r) * (1+70*√(P/r))^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  refine node_bound hg hb (by positivity) ?_
  rw [mul_pow, mul_pow, sq_sqrt hP.le, sq_sqrt (by positivity : 0 ≤ P/(r:ℝ))]
  exact le_of_eq (by field_simp)

private theorem scalar_radius (hr : 0 < r) (hP : (r:ℝ) ≤ P) :
    (1+70*√(P/r))*√(2*(r:ℝ)) ≤ 142*√P := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hP' := hr'.trans_le hP
  have h₂ : √2 ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hs := sqrt_le_sqrt hP
  calc
    _ = √2*(√(r:ℝ)+70*√P) := by
      rw [sqrt_div hP'.le, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      have h := sqrt_pos_of_pos hr'
      field_simp
    _ ≤ 2*(√(r:ℝ)+70*√P) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ _ := by linarith

private theorem exp_pi_le : exp π ≤ 81 := by
  calc
    _ ≤ exp ((4:ℕ) * (1:ℝ)) := exp_le_exp.mpr (by simpa using pi_lt_four.le)
    _ = exp 1 ^ (4:ℕ) := exp_nat_mul _ _
    _ ≤ (3:ℝ)^(4:ℕ) := pow_le_pow_left₀ (exp_nonneg _) exp_one_lt_three.le _
    _ = 81 := by norm_num

/-- An explicit version of the bound 2^O(r) P^(r/2). -/
theorem nodes_growth (hg : LengthBounds r g) (hb : ∀ k, Triangular (b k))
    (hr : 0 < r) (hP : (r:ℝ) ≤ P) :
    (nodes g r b ((70 * √P)^2) : ℝ) ≤
      ((2:ℝ)^15)^r * P ^ ((r:ℝ)/2) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hP' := hr'.trans_le hP
  have hc : (r:ℝ)+1 ≤ 2^r := by
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  have he : exp (π*r) ≤ (81:ℝ)^r := by
    rw [mul_comm π, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg _) exp_pi_le _
  have hpow {x : ℝ} (hx : 0 ≤ x) : x ^ ((r:ℝ)/2) = (√x)^r := by
    rw [show (r:ℝ)/2 = (1/2:ℝ)*r by ring, Real.rpow_mul_natCast hx,
      ← Real.sqrt_eq_rpow]
  refine (nodes_70 hg hb hr hP').trans ?_
  rw [hpow (by positivity : 0 ≤ 2*(r:ℝ)), hpow hP'.le, mul_assoc _ ((1+_)^r), ← mul_pow]
  calc
    _ ≤ ((2:ℝ)^r*81^r) * (142*√P)^r :=
      mul_le_mul (mul_le_mul hc he (exp_nonneg _) (by positivity))
        (pow_le_pow_left₀ (by positivity) (scalar_radius hr hP) _) (by positivity)
        (by positivity)
    _ = ((2:ℝ)*81*142)^r * (√P)^r := by rw [← mul_pow, mul_pow 142, ← mul_assoc, ← mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)*81*142 ≤ 2^15) _) (by positivity)

private theorem growth_eq (r : ℕ) (hP : 0 < P) :
    ((2:ℝ)^15)^r * P ^ ((r:ℝ)/2) =
      (2:ℝ) ^ ((15:ℝ)*r + logb 2 P * ((r:ℝ)/2)) := by
  rw [rpow_add (by norm_num : (0:ℝ)<2), rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    rpow_mul (by norm_num : (0:ℝ)≤2),
    rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hP]
  norm_num

private theorem growth_precision (hr : 0 < r) (hP : 600*(r:ℝ) ≤ P)
    (hl : (r:ℝ)*logb 2 (P+1) ≤ 3*P/100) :
    ((2:ℝ)^15)^r * P^((r:ℝ)/2) < (2:ℝ) ^ (P/20) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hP' : 0 < P := by linarith
  have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hP' (show P ≤ P+1 by linarith)
  rw [growth_eq r hP']
  exact rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by linarith [mul_le_mul_of_nonneg_left hlog hr'.le])

theorem nodes_precision (hg : LengthBounds r g) (hb : ∀ k, Triangular (b k))
    (hr : 0 < r) (hP : 600*(r:ℝ) ≤ P)
    (hl : (r:ℝ)*logb 2 (P+1) ≤ 3*P/100) :
    (nodes g r b ((70 * √P)^2) : ℝ) < (2:ℝ) ^ (P/20) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  exact lt_of_le_of_lt (nodes_growth hg hb hr (by linarith : (r:ℝ) ≤ P))
    (growth_precision hr hP hl)

end Radius

section Precision

/-- Real form of the precision budget in the analytic proposition. -/
def budget (n p r B m : ℝ) : ℝ :=
  100 * (n+p+1+r*(⌈logb 2 ((B+2)*(m+2)*(n+2)*(r+2))⌉₊ : ℝ))

theorem budget_lower {n p r B m : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hr : 1 ≤ r) (hB : 2 ≤ B) (hm : 1 ≤ m) :
    600*r ≤ budget n p r B m ∧
    r*logb 2 (r+2) ≤ budget n p r B m / 100 ∧
    100 * (p + 1) ≤ budget n p r B m := by
  let L := (B+2)*(m+2)*(n+2)*(r+2)
  have hp' : 0 < r := by linarith
  have hsmall : 36 * (r+2) ≤ L := by
    unfold L
    rw [show (36:ℝ) = 4 * 3 * 3 by norm_num]
    have hb' : 4 ≤ B+2 := by linarith
    have hm' : 3 ≤ m+2 := by linarith
    have hn' : 3 ≤ n+2 := by linarith
    gcongr
  have hbase : (1 : ℝ) < 2 := by norm_num
  have h6 : 6 ≤ logb 2 L := by
    apply (le_logb_iff_rpow_le hbase (by linarith : 0 < L)).mpr
    norm_num
    linarith
  have hlog := logb_le_logb_of_le hbase (by linarith : 0 < r+2) (by linarith : r+2 ≤ L)
  have hceil := Nat.le_ceil (logb 2 L)
  have a := mul_le_mul_of_nonneg_left (h6.trans hceil) hp'.le
  have c := mul_le_mul_of_nonneg_left (hlog.trans hceil) hp'.le
  change 600*r ≤ 100*(n+p+1+r*(⌈logb 2 L⌉₊:ℝ)) ∧
    r*logb 2 (r+2) ≤ 100*(n+p+1+r*(⌈logb 2 L⌉₊:ℝ))/100 ∧
    100*(p+1) ≤ 100*(n+p+1+r*(⌈logb 2 L⌉₊:ℝ))
  constructor
  · linarith
  · constructor <;> linarith

private theorem log_twice {x : ℝ} (hx : 600 ≤ x) :
    logb 2 (2*x) ≤ x/50 := by
  have hx' : 0 < x / 512 := by linarith
  have h : logb 2 (x/512) ≤ 2*(x/512-1) := by
    unfold logb
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    have h₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
    linarith [log_le_sub_one_of_pos hx',
      mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ x/512-1)]
  rw [show 2*x = 2^(10:ℕ) * (x/512) by ring,
    logb_mul (by norm_num) hx'.ne', logb_pow, logb_self_eq_one (by norm_num)]
  norm_num
  linarith

theorem log_budget {r P : ℝ} (hr : 1 ≤ r) (hP : 600*r ≤ P)
    (hl : r*logb 2 (r+2) ≤ P/100) :
    r*logb 2 (P+1) ≤ 3*P/100 := by
  have hr' : 0 < r := by linarith
  have hP' : 0 < P := by linarith
  have h : P+1 ≤ (r+2) * (2*(P/r)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hr']
    nlinarith
  have hl' := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [logb_mul (by positivity) (by positivity)] at hl'
  have hx := log_twice ((le_div_iff₀ hr').mpr hP)
  have he : r * (P/r / 50) = P/50 := by field_simp
  linarith [mul_le_mul_of_nonneg_left hl' hr'.le, mul_le_mul_of_nonneg_left hx hr'.le]

theorem nodes_budget {n p B m : ℝ} {r : ℕ} {g : ℕ → ℝ}
    (hg : LengthBounds r g) {b : (k : Fin (r+1)) → Centres k.val}
    (hb : ∀ k, Triangular (b k)) (hr : 0 < r)
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hB : 2 ≤ B) (hm : 1 ≤ m) :
    let P := budget n p r B m
    (nodes g r b ((70*√P)^2) : ℝ) < (2:ℝ) ^ (P/20) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  obtain ⟨hP,hl,_⟩ := budget_lower hn hp hr' hB hm
  exact nodes_precision hg hb hr hP (log_budget hr' hP hl)

end Precision

section MatrixLayers

variable {r k : ℕ} {A : ℕ → ℕ → ℝ} {P : ℝ}

/-- Shift in coefficient coordinates of the triangular row matrix. -/
def rowShift (A : ℕ → ℕ → ℝ) (r k : ℕ) (c : ℕ → ℝ) : Centres k :=
  fun j x => c (r-k+j.val) -
    (∑ i : Fin k with j < i,
      ((x i : ℝ) - c (r-k+i.val)) * A (r-k+i.val) (r-k+j.val)) /
    A (r-k+j.val) (r-k+j.val)

theorem triangular_rowShift (A : ℕ → ℕ → ℝ) (r k : ℕ) (c : ℕ → ℝ) :
    Triangular (rowShift A r k c) := by
  intro j x y h
  have he :
      (∑ i : Fin k with j < i,
        ((x i : ℝ) - c (r-k+i.val)) * A (r-k+i.val) (r-k+j.val)) =
      ∑ i : Fin k with j < i,
        ((y i : ℝ) - c (r-k+i.val)) * A (r-k+i.val) (r-k+j.val) := by
    exact sum_congr rfl fun i hi => by rw [h i (mem_filter.mp hi).2]
  rw [rowShift, rowShift, he]

/-- Partial squared length, formed directly from the projected rows.
There are no real variables standing in for earlier, unassigned integers. -/
def rowDistance (A : ℕ → ℕ → ℝ) (r k : ℕ) (c : ℕ → ℝ) (x : Point k) : ℝ :=
  ∑ j : Fin k,
    (∑ i : Fin k, ((x i : ℝ)-c (r-k+i.val)) * A (r-k+i.val) (r-k+j.val))^2

theorem distSq_rows (hA : ReducedRows r A) (hk : k ≤ r)
    (c : ℕ → ℝ) (x : Point k) :
    distSq (suffix (fun i => A i i) r k) (rowShift A r k c) x =
      rowDistance A r k c x := by
  refine sum_congr rfl ?_
  intro j _
  let f : Fin k → ℝ :=
    fun i => ((x i : ℝ)-c (r-k+i.val)) * A (r-k+i.val) (r-k+j.val)
  have htrim : (∑ i : Fin k with j < i, f i) = ∑ i ∈ univ.erase j, f i := by
    apply sum_subset
    · intro i hi
      exact mem_erase.mpr ⟨(mem_filter.mp hi).2.ne', mem_univ _⟩
    · intro i hi hn
      have hne := (mem_erase.mp hi).1
      have hlt : i < j := lt_of_le_of_ne
        (not_lt.mp (fun h => hn (mem_filter.mpr ⟨mem_univ i,h⟩))) hne
      have hzero := hA.lower (r-k+i.val) (r-k+j.val) (by omega) (by omega)
      simp [f,hzero]
  have hdiag := hA.positive (r-k+j.val) (by omega)
  change (A (r-k+j.val) (r-k+j.val))^2 *
    ((x j : ℝ) - (c (r-k+j.val) -
      (∑ i : Fin k with j < i, f i) / A (r-k+j.val) (r-k+j.val)))^2 =
    (∑ i : Fin k, f i)^2
  rw [htrim, ← add_sum_erase univ f (mem_univ j), ← mul_pow]
  congr 1
  dsimp only [f]
  field_simp
  ring

def rowLayer (A : ℕ → ℕ → ℝ) (r k : ℕ) (c : ℕ → ℝ) (M : ℝ) : Set (Point k) :=
  {x | rowDistance A r k c x ≤ M}

theorem rowLayer_eq (hA : ReducedRows r A) (hk : k ≤ r)
    (c : ℕ → ℝ) (M : ℝ) :
    rowLayer A r k c M = layer (fun i => A i i) r k (rowShift A r k c) M := by
  ext x
  simp only [rowLayer, layer, Set.mem_setOf_eq, distSq_rows hA hk]

def rowNodes (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (M : ℝ) : ℕ :=
  ∑ k : Fin (r+1), (rowLayer A r k.val c M).ncard

theorem rowNodes_eq (hA : ReducedRows r A) (c : ℕ → ℝ) (M : ℝ) :
    rowNodes A r c M =
      nodes (fun i => A i i) r (fun k => rowShift A r k.val c) M := by
  refine sum_congr rfl ?_
  intro k _
  rw [rowLayer_eq hA (show k.val ≤ r by omega)]

theorem rowLayer_finite (hA : ReducedRows r A) (hk : k ≤ r) (c : ℕ → ℝ)
    (hr : 0 < r) (hP : 0 < P) : (rowLayer A r k c ((70*√P)^2)).Finite := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have he : (70*√P)^2 ≤ (r:ℝ) * (70*√(P/r))^2 := by
    rw [mul_pow, mul_pow, sq_sqrt hP.le, sq_sqrt (by positivity : 0 ≤ P/(r:ℝ))]
    exact le_of_eq (by field_simp)
  rw [rowLayer_eq hA hk]
  exact (layer_bound hA.lengths hk (triangular_rowShift A r k c) (by positivity) he).1

theorem rowNodes_growth (hA : ReducedRows r A) (c : ℕ → ℝ)
    (hr : 0 < r) (hP : (r:ℝ) ≤ P) :
    (rowNodes A r c ((70 * √P)^2) : ℝ) ≤
      ((2:ℝ)^15)^r * P ^ ((r:ℝ)/2) := by
  rw [rowNodes_eq hA]
  exact nodes_growth hA.lengths (fun k => triangular_rowShift A r k.val c) hr hP

theorem rowNodes_precision (hA : ReducedRows r A) (c : ℕ → ℝ)
    {n p B m : ℝ} (hr : 0 < r) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) :
    let P := budget n p r B m
    (rowNodes A r c ((70*√P)^2) : ℝ) < (2:ℝ) ^ (P/20) := by
  dsimp only
  rw [rowNodes_eq hA]
  exact nodes_budget hA.lengths (fun k => triangular_rowShift A r k.val c) hr hn hp hB hm

end MatrixLayers

section SharedMatrix

variable {r : ℕ} {A : ℕ → ℕ → ℝ} {c c₀ : ℕ → ℝ} {P : ℝ}

private theorem sqrt_sum_add (u v : Fin r → ℝ) :
    √(∑ j, (u j+v j)^2) ≤ √(∑ j, (u j)^2) + √(∑ j, (v j)^2) := by
  have heq : (∑ j, (u j+v j)^2) =
      (∑ j, (u j)^2) + 2*(∑ j, u j*v j) + ∑ j, (v j)^2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [sqrt_le_left (by positivity), heq, add_sq, sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  linarith [Real.sum_mul_le_sqrt_mul_sqrt univ u v]

/-- The squared physical distance between coefficient vectors c and c₀. -/
def moveSq (A : ℕ → ℕ → ℝ) (r : ℕ) (c c₀ : ℕ → ℝ) : ℝ :=
  ∑ j : Fin r, (∑ i : Fin r, (c i.val - c₀ i.val) * A i.val j.val)^2

theorem moveSq_symm (A : ℕ → ℕ → ℝ) (r : ℕ) (c c₀ : ℕ → ℝ) :
    moveSq A r c c₀ = moveSq A r c₀ c := by
  refine sum_congr rfl ?_
  intro j _
  have h : (∑ i : Fin r, (c i.val - c₀ i.val) * A i.val j.val) =
      -(∑ i : Fin r, (c₀ i.val - c i.val) * A i.val j.val) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [h, neg_sq]

theorem row_triangle (A : ℕ → ℕ → ℝ) (c c₀ : ℕ → ℝ) (x : Point r) :
    √(rowDistance A r r c₀ x) ≤ √(rowDistance A r r c x) + √(moveSq A r c c₀) := by
  let u : Fin r → ℝ := fun j => ∑ i, ((x i:ℝ)-c i.val) * A i.val j.val
  let v : Fin r → ℝ := fun j => ∑ i : Fin r, (c i.val - c₀ i.val) * A i.val j.val
  have h : rowDistance A r r c₀ x = ∑ j, (u j+v j)^2 := by
    refine sum_congr rfl ?_
    intro j _
    dsimp only [u,v]
    rw [← sum_add_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    rw [Nat.sub_self, Nat.zero_add, Nat.zero_add]
    ring
  rw [h]
  simpa only [u, v, rowDistance, moveSq, Nat.sub_self, Nat.zero_add] using
    sqrt_sum_add u v

theorem retained_103 (hmove : √(moveSq A r c c₀) ≤ 33 * √P)
    {x : Point r} (hx : x ∈ rowLayer A r r c₀ ((70*√P)^2)) :
    √(rowDistance A r r c x) ≤ 103 * √P := by
  have hx' : rowDistance A r r c₀ x ≤ (70*√P)^2 := hx
  have hdist := (sqrt_le_left (by positivity)).mpr hx'
  have h := row_triangle A c₀ c x
  rw [moveSq_symm] at h
  linarith

theorem omitted_37 (hmove : √(moveSq A r c c₀) ≤ 33 * √P)
    {x : Point r} (hx : x ∉ rowLayer A r r c₀ ((70*√P)^2)) :
    37 * √P < √(rowDistance A r r c x) := by
  have hdist : 70*√P < √(rowDistance A r r c₀ x) :=
    lt_of_not_ge fun h => hx ((sqrt_le_left (by positivity)).mp h)
  linarith [row_triangle A c c₀ x]

/-- Tail at the actual centre c after enumerating at the reference centre
c₀. The nonnegative terms are the moduli of the complex summands. -/
def omittedMass (A : ℕ → ℕ → ℝ) (r : ℕ) (c c₀ : ℕ → ℝ) (P : ℝ) :
    Point r → ℝ :=
  (rowLayer A r r c₀ ((70*√P)^2))ᶜ.indicator
    (fun x : Point r => exp (-π * rowDistance A r r c x))

theorem omittedMass_bound (hA : ReducedRows r A) (hP : 0 ≤ P)
    (hmove : √(moveSq A r c c₀) ≤ 33 * √P) :
    Summable (omittedMass A r c c₀ P) ∧
    (∑' x, omittedMass A r c c₀ P x) ≤
      exp (-37^2*π*P/2) * (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  let g := fun i => A i i
  let b := rowShift A r r c
  let T := (rowLayer A r r c₀ ((70*√P)^2))ᶜ
  have hd : ∀ x, distSq (fun i : Fin r => g i.val) b x = rowDistance A r r c x := by
    have he : suffix g r r = fun i => g i.val := by funext i; simp [suffix]
    intro x
    rw [← he]
    exact distSq_rows hA le_rfl c x
  have hsq : ∀ x ∈ T, 37^2 * P ≤ distSq (fun i => g i.val) b x := by
    intro x hx
    have h := pow_le_pow_left₀ (by positivity) (omitted_37 hmove hx).le 2
    have hnn : 0 ≤ rowDistance A r r c x := by rw [← hd]; exact distSq_nonneg _ _ _
    rw [mul_pow, sq_sqrt hP, sq_sqrt hnn] at h
    rwa [hd]
  have hmass : omittedMass A r c c₀ P = T.indicator (mass (fun i => g i.val) b 1) := by
    have he : mass (fun i => g i.val) b 1 = fun x => exp (-π*rowDistance A r r c x) := by
      funext x
      simp only [mass, hd, one_pow, div_one]
    rw [he]
    rfl
  rw [hmass, show -37^2*π*P/2 = -π*(37^2 * P)/2 by ring]
  exact tail_bound hA.lengths (triangular_rowShift A r r c) T hsq

end SharedMatrix

section ComplexError

variable {r : ℕ} {A : ℕ → ℕ → ℝ} {c c₀ : ℕ → ℝ} {P : ℝ}

/-- A single complex sum, before the outer Poisson factor and integration.
The phase can be arbitrary and can vary with the actual centre. -/
theorem truncation_error (hA : ReducedRows r A) (hr : 0 < r) (hP : 0 < P)
    (hmove : √(moveSq A r c c₀) ≤ 33 * √P)
    {f : Point r → ℂ} (hf : ∀ x, ‖f x‖ ≤ exp (-π * rowDistance A r r c x)) :
    let K := (rowLayer_finite hA le_rfl c₀ hr hP).toFinset
    Summable f ∧
    ‖(∑' x, f x) - ∑ x ∈ K, f x‖ ≤
      exp (-37^2*π*P/2) * (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) := by
  let T := rowLayer A r r c₀ ((70 * √P)^2)
  let K := (rowLayer_finite hA le_rfl c₀ hr hP).toFinset
  have hK (x : Point r) : x ∈ K ↔ x ∈ T := Set.Finite.mem_toFinset _
  have heq : f = fun x => T.indicator f x + Tᶜ.indicator f x := by
    funext x
    by_cases h : x ∈ T <;> simp [h]
  have hzero : ∀ x ∉ K, T.indicator f x = 0 :=
    fun x hx => Set.indicator_of_notMem (mt (hK x).mpr hx) f
  have hkeep : Summable (T.indicator f) := summable_of_ne_finset_zero hzero
  have hdom : ∀ x, ‖Tᶜ.indicator f x‖ ≤ omittedMass A r c c₀ P x := by
    intro x
    unfold omittedMass
    change ‖Tᶜ.indicator f x‖ ≤ Tᶜ.indicator _ x
    by_cases h : x ∈ Tᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact hf x
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
  obtain ⟨hm,hbound⟩ := omittedMass_bound hA hP.le hmove
  have htail := Summable.of_norm_bounded hm hdom
  have habs := Summable.of_nonneg_of_le (fun x => norm_nonneg (Tᶜ.indicator f x)) hdom hm
  have hsum : (∑' x, T.indicator f x) = ∑ x ∈ K, f x := by
    rw [tsum_eq_sum hzero]
    exact sum_congr rfl fun x hx => Set.indicator_of_mem ((hK x).mp hx) f
  have hd : (∑' x, f x) - ∑ x ∈ K, f x = ∑' x, Tᶜ.indicator f x := by
    conv_lhs => lhs; rw [heq, hkeep.tsum_add htail, hsum]
    exact add_sub_cancel_left _ _
  dsimp only
  refine ⟨by rw [heq]; exact hkeep.add htail,?_⟩
  rw [hd]
  exact (norm_tsum_le_tsum_norm habs).trans ((habs.tsum_le_tsum hdom hm).trans hbound)

theorem tail_precision (hr : 0 < r) (hP : 600*(r:ℝ) ≤ P)
    (hl : (r:ℝ)*logb 2 (P+1) ≤ 3*P/100) :
    exp (-37^2*π*P/2) * (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) ≤ (2:ℝ)^(-P) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hpos : 0 < P := by linarith
  have hdec : exp (-37^2*π*P/2) ≤ (2:ℝ)^(-2*P) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2), exp_le_exp]
    have ht : -37^2*π/2 ≤ log 2 * (-2) := by linarith [pi_gt_three,log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_right ht hpos.le]
  have hfac : (1+√2)^r * (2*(r:ℝ)) ^ ((r:ℝ)/2) ≤
      ((2:ℝ)^15)^r * P ^ ((r:ℝ)/2) := by
    have hs : √2 ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (rpow_le_rpow (by positivity) (by linarith) (by positivity))
      (by positivity) (by positivity)
  rw [mul_assoc]
  refine le_trans (mul_le_mul hdec (hfac.trans (growth_precision hr hP hl).le)
    (by positivity) (by positivity)) ?_
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Aggregate error for the enumeration tail. M bounds the total absolute
outer weight, e.g. at most 2^(P/5) groups of weight at most 2^(P/50). -/
theorem weighted_tail_precision {p M : ℝ} (hp : 1 ≤ p)
    (hP : 100*(p+1) ≤ P)
    (hM : M ≤ (2:ℝ)^(P/5) * 2^(P/50)) :
    M * (2:ℝ)^(-P) < (2:ℝ)^(-p-5) := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hM (by positivity)) ?_
  rw [← rpow_add (by norm_num : (0:ℝ) < 2), ← rpow_add (by norm_num : (0:ℝ) < 2)]
  exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Uniform finite evaluation for a complex quadratic phase, with a fixed
reference ball. No differentiability of the phase is required here. -/
theorem complex_precision (hA : ReducedRows r A)
    {n p B m : ℝ} (hr : 0 < r) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hpdef : P = budget n p r B m)
    (hmove : √(moveSq A r c c₀) ≤ 33 * √P) (phase : Point r → ℝ) :
    let f := fun x : Point r =>
      Complex.exp ((↑(-π * rowDistance A r r c x) : ℂ) + Complex.I * (phase x : ℂ))
    ∃ K : Finset (Point r), (↑K : Set (Point r)) = rowLayer A r r c₀ ((70*√P)^2) ∧
      Summable f ∧ ‖(∑' x, f x) - ∑ x ∈ K, f x‖ ≤ (2:ℝ)^(-P) := by
  let f := fun x : Point r =>
    Complex.exp ((↑(-π * rowDistance A r r c x) : ℂ) + Complex.I * (phase x : ℂ))
  have hf : ∀ x, ‖f x‖ ≤ exp (-π * rowDistance A r r c x) := by
    intro x
    simp [f, Complex.norm_exp]
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hparam := budget_lower hn hp hr' hB hm
  rw [← hpdef] at hparam
  obtain ⟨hP,hl,_⟩ := hparam
  have hp' : 0 < P := by linarith
  have hfin := rowLayer_finite hA le_rfl c₀ hr hp'
  obtain ⟨hs,ht⟩ := truncation_error hA hr hp' hmove hf
  exact ⟨hfin.toFinset,hfin.coe_toFinset,hs,
    ht.trans (tail_precision hr hP (log_budget hr' hP hl))⟩

end ComplexError

section GramMatrix

open Matrix

variable {r : ℕ} {A : ℕ → ℕ → ℝ} {P : ℝ}

def rows (A : ℕ → ℕ → ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => A i.val j.val

def form (V : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) : ℝ :=
  u ⬝ᵥ V *ᵥ u

theorem form_gram (A : ℕ → ℕ → ℝ) (u : Fin r → ℝ) :
    form (rows A r * (rows A r)ᵀ) u = ∑ j : Fin r, (∑ i, u i * A i.val j.val)^2 := by
  rw [form, ← mulVec_mulVec, dotProduct_mulVec]
  refine sum_congr rfl ?_
  intro j _
  simp only [vecMul, mulVec, dotProduct, rows, Matrix.of_apply, transpose_apply, sq,
    mul_comm (A _ _) (u _)]

def extendCentre (c : Fin r → ℝ) (i : ℕ) : ℝ :=
  if hi : i < r then c ⟨i,hi⟩ else 0

theorem rowDistance_form (A : ℕ → ℕ → ℝ) (c : Fin r → ℝ) (x : Point r) :
    rowDistance A r r (extendCentre c) x =
      form (rows A r * (rows A r)ᵀ) ((fun i => (x i:ℝ)) - c) := by
  simp [rowDistance, form_gram, extendCentre]

theorem moveSq_form (A : ℕ → ℕ → ℝ) (c c₀ : Fin r → ℝ) :
    moveSq A r (extendCentre c) (extendCentre c₀) =
      form (rows A r * (rows A r)ᵀ) (c - c₀) := by
  simp [moveSq, form_gram, extendCentre]

theorem leaves_le_nodes (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (M : ℝ) :
    (rowLayer A r r c M).ncard ≤ rowNodes A r c M := by
  exact single_le_sum (f := fun k : Fin (r+1) => (rowLayer A r k.val c M).ncard)
    (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last r))

/-- One finite set for all allowed centre movements and all real phases.
The node bound includes every feasible suffix, not just the full vectors. -/
theorem shared_enumeration (hA : ReducedRows r A)
    {V : Matrix (Fin r) (Fin r) ℝ} (hV : V = rows A r * (rows A r)ᵀ)
    (c₀ : Fin r → ℝ) {n p B m : ℝ} (hr : 0 < r) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (hpdef : P = budget n p r B m) :
    ∃ K : Finset (Point r),
      (∀ x, x ∈ K ↔ form V ((fun i => (x i:ℝ)) - c₀) ≤ (70*√P)^2) ∧
      K.card ≤ rowNodes A r (extendCentre c₀) ((70*√P)^2) ∧
      (rowNodes A r (extendCentre c₀) ((70*√P)^2) : ℝ) < (2:ℝ)^(P/20) ∧
      ∀ c : Fin r → ℝ, √(form V (c-c₀)) ≤ 33 * √P → ∀ phase : Point r → ℝ,
       let f := fun x : Point r =>
         Complex.exp ((↑(-π * form V ((fun i => (x i:ℝ)) - c)) : ℂ) +
           Complex.I * (phase x : ℂ))
       Summable f ∧ ‖(∑' x, f x) - ∑ x ∈ K, f x‖ ≤ (2:ℝ)^(-P) := by
  subst V
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hpos : 0 < P := by linarith [(budget_lower hn hp hr' hB hm).1]
  have hfin := rowLayer_finite hA le_rfl (extendCentre c₀) hr hpos
  refine ⟨hfin.toFinset,?_,?_,?_,?_⟩
  · intro x
    rw [Set.Finite.mem_toFinset, ← rowDistance_form]
    rfl
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact leaves_le_nodes _ _ _ _
  · rw [hpdef]
    exact rowNodes_precision hA _ hr hn hp hB hm
  · intro c hc phase
    rw [← moveSq_form] at hc
    obtain ⟨K,hK,hs,ht⟩ := complex_precision hA hr hn hp hB hm hpdef hc phase
    have heq : K = hfin.toFinset := Finset.coe_injective (hK.trans hfin.coe_toFinset.symm)
    subst K
    simp_rw [rowDistance_form] at hs ht
    exact ⟨hs,ht⟩

end GramMatrix

section Branches

variable {r k : ℕ} {A : ℕ → ℕ → ℝ}

def child (z : ℤ) (x : Point k) : Point (k+1) := Fin.cons z x

def nextShift (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (x : Point k) : ℝ :=
  rowShift A r (k+1) c 0 (child 0 x)

private theorem shift_succ (hk : k < r) (A : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (x : Point k) (z : ℤ) (j : Fin k) :
    rowShift A r (k+1) c j.succ (child z x) = rowShift A r k c j x := by
  have he (i : Fin k) : r-(k+1)+i.succ.val = r-k+i.val := by rw [Fin.val_succ]; omega
  simp only [rowShift, sum_filter, Fin.sum_univ_succ, Fin.not_lt_zero, if_false,
    Fin.succ_lt_succ_iff, child, Fin.cons_succ, he, zero_add]

theorem child_distance (hA : ReducedRows r A) (hk : k < r)
    (c : ℕ → ℝ) (x : Point k) (z : ℤ) :
    rowDistance A r (k+1) c (child z x) =
      A (r-(k+1)) (r-(k+1)) ^ 2 * ((z:ℝ)-nextShift A r c x)^2 +
      rowDistance A r k c x := by
  have he (i : Fin k) : r-(k+1)+i.succ.val = r-k+i.val := by rw [Fin.val_succ]; omega
  have hd : drop (child z x) = x := by funext i; simp only [drop, child, Fin.cons_succ]
  have hshift : rowShift A r (k+1) c 0 (child z x) = nextShift A r c x := by
    rw [pad_agree (triangular_rowShift A r (k+1) c) 0 (child z x), hd]
    rfl
  rw [← distSq_rows hA hk, ← distSq_rows hA hk.le, distSq, Fin.sum_univ_succ,
    hshift, distSq]
  simp only [suffix, he, shift_succ hk, Fin.val_zero, Nat.add_zero]
  simp only [child, Fin.cons_zero, Fin.cons_succ]

def integerInterval (b w : ℝ) : Finset ℤ := Icc ⌈b-w⌉ ⌊b+w⌋

theorem integerInterval_iff {b d g M : ℝ} (hg : 0 < g) (z : ℤ) :
    g^2*((z:ℝ)-b)^2 + d ≤ M ↔
      d ≤ M ∧ z ∈ integerInterval b (√((M-d)/g^2)) := by
  by_cases hd : d ≤ M
  · have h : 0 ≤ (M-d)/g^2 := div_nonneg (sub_nonneg.mpr hd) (sq_nonneg g)
    rw [← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ (by positivity : 0 < g^2),
      Real.sq_le h, integerInterval, mem_Icc, Int.ceil_le, Int.le_floor, and_iff_right hd]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  · have h : 0 ≤ g^2*((z:ℝ)-b)^2 := by positivity
    exact iff_of_false (by linarith) (fun hc => hd hc.1)

/-- Every branch of the tree is an exact closed integer interval.
Boundary points are included, even when no squared distance remains. -/
theorem child_mem (hA : ReducedRows r A) (hk : k < r)
    (c : ℕ → ℝ) (M : ℝ) (x : Point k) (z : ℤ) :
    child z x ∈ rowLayer A r (k+1) c M ↔ x ∈ rowLayer A r k c M ∧
      z ∈ integerInterval (nextShift A r c x)
        (√((M-rowDistance A r k c x)/A (r-(k+1)) (r-(k+1))^2)) := by
  simp only [rowLayer, Set.mem_setOf_eq, child_distance hA hk]
  exact integerInterval_iff (hA.positive _ (by omega)) _

/-- Integer arithmetic for the shift t/D and squared half-width N/Q.
The lower endpoint uses Euclidean division with a positive divisor, even
when the centre is negative. -/
def clearedInterval (t D : ℤ) (N Q : ℕ) : Finset ℤ :=
  let w : ℤ := Nat.sqrt ((D.natAbs^2 * N)/Q)
  Icc (-((w-t)/D)) ((w+t)/D)

theorem clearedInterval_eq (t : ℤ) {D : ℤ} (hD : 0 < D)
    (N : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    clearedInterval t D N Q = integerInterval ((t:ℝ)/D) (√((N:ℝ)/Q)) := by
  ext z
  let w := Nat.sqrt ((D.natAbs^2 * N)/Q)
  have hmem : z ∈ clearedInterval t D N Q ↔ (z*D-t).natAbs ≤ w := by
    change z ∈ Icc (-(((w:ℤ)-t)/D)) (((w:ℤ)+t)/D) ↔ _
    rw [mem_Icc, neg_le, Int.le_ediv_iff_mul_le hD, Int.le_ediv_iff_mul_le hD,
      ← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hsq : z ∈ integerInterval ((t:ℝ)/D) (√((N:ℝ)/Q)) ↔
      ((z:ℝ) - t/D)^2 ≤ (N:ℝ)/Q := by
    rw [integerInterval, mem_Icc, Int.ceil_le, Int.le_floor,
      Real.sq_le (by positivity)]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have he : (D:ℝ)^2 * (((z:ℝ)-t/D)^2 * Q) = ((z:ℝ)*D-t)^2 * Q := by
    field_simp
  rw [hmem,hsq,le_div_iff₀ hq, ← mul_le_mul_iff_right₀ (sq_pos_of_pos hd), he]
  unfold w
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hQ, ← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub,
    Int.cast_mul, ← sq, sq_abs]

def candidates (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (M : ℝ) (x : Point k) :
    Finset ℤ :=
  integerInterval (nextShift A r c x)
    (√((M-rowDistance A r k c x)/A (r-(k+1)) (r-(k+1))^2))

/-- Recursive specification of the suffix sets, starting at the empty
suffix and extending only the prefixes of the reversed search order. -/
def enumerate (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (M : ℝ) :
    (k : ℕ) → Finset (Point k)
  | 0 => if 0 ≤ M then {0} else ∅
  | k+1 => (enumerate A r c M k).biUnion fun x =>
    (candidates A r c M x).image fun z => child z x

private theorem drop_child (x : Point k) (z : ℤ) : drop (child z x) = x := by
  funext i
  simp only [drop, child, Fin.cons_succ]

theorem enumerate_correct (hA : ReducedRows r A) (hk : k ≤ r)
    (c : ℕ → ℝ) (M : ℝ) :
    (↑(enumerate A r c M k) : Set (Point k)) = rowLayer A r k c M := by
  induction k with
  | zero =>
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    by_cases h : 0 ≤ M <;> simp [enumerate,rowLayer,rowDistance,h,hx]
  | succ k ih =>
    ext y
    rw [SetLike.mem_coe, enumerate, mem_biUnion]
    have hh (x : Point k) : x ∈ enumerate A r c M k ↔ x ∈ rowLayer A r k c M := by
      rw [← ih (by omega)]
      rfl
    constructor
    · rintro ⟨x,hx,hy⟩
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (child_mem hA hk c M x z).mpr ⟨(hh x).mp hx,hz⟩
    · intro hy
      have he : child (y 0) (drop y) = y := Fin.cons_self_tail y
      have h := (child_mem hA hk c M (drop y) (y 0)).mp (he.symm ▸ hy)
      exact ⟨drop y,(hh _).mpr h.1,mem_image.mpr ⟨y 0,h.2,he⟩⟩

/-- Each extension is visited once. Distinct parents have disjoint children. -/
theorem enumerate_card (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (M : ℝ) (k : ℕ) :
    (enumerate A r c M (k+1)).card =
      ∑ x ∈ enumerate A r c M k, (candidates A r c M x).card := by
  rw [enumerate, card_biUnion]
  · refine sum_congr rfl fun x _ => card_image_of_injective _ ?_
    intro z u he
    simpa only [child, Fin.cons_zero] using congrFun he 0
  · intro x _ y _ hxy
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,h⟩ := mem_image.mp hv
    exact hxy (by simpa only [drop_child] using congrArg drop h.symm)

/-- Root plus all integer-loop iterations, including internal nodes. -/
theorem total_extensions (hA : ReducedRows r A) (c : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    1 + (∑ k : Fin r, ∑ x ∈ enumerate A r c M k.val, (candidates A r c M x).card)
      = rowNodes A r c M := by
  have he (j : ℕ) (hj : j ≤ r) :
      (rowLayer A r j c M).ncard = (enumerate A r c M j).card := by
    rw [← enumerate_correct hA hj, Set.ncard_coe_finset]
  rw [rowNodes,Fin.sum_univ_succ,Fin.val_zero,he 0 (Nat.zero_le r),enumerate,
    if_pos hM,card_singleton]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.val_succ, he _ k.isLt, enumerate_card]

end Branches

section RationalData

open Matrix

variable {r k : ℕ} {A : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {M : ℝ}

def rationals : Subfield ℝ := (Rat.castHom ℝ).fieldRange

def RationalGram (r : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, (rows A r * (rows A r)ᵀ) i j ∈ rationals

theorem RationalGram.of_matrix {V : Matrix (Fin r) (Fin r) ℚ}
    (hV : V.map (fun z => (z:ℝ)) = rows A r * (rows A r)ᵀ) : RationalGram r A := by
  intro i j
  rw [← hV]
  exact RingHom.mem_fieldRange.mpr ⟨V i j,rfl⟩

/-- The triangular matrix A itself can be irrational. The products
Aᵢⱼ Aⱼⱼ are obtained by the rational LDL recurrence for its Gram matrix. -/
theorem RationalGram.column (hg : RationalGram r A) (hA : ReducedRows r A)
    (j : ℕ) (hj : j < r) : ∀ i < r, A i j * A j j ∈ rationals := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hi
    let f : ℕ → ℝ := fun n => A i n * A j n
    have hrow : (∑ n ∈ range r, f n) =
        (rows A r * (rows A r)ᵀ) ⟨i,hi⟩ ⟨j,hj⟩ := by
      rw [Matrix.mul_apply]
      exact (Fin.sum_univ_eq_sum_range f r).symm
    have hzero : (∑ n ∈ Ico (j+1) r, f n) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      obtain ⟨hjn,hnr⟩ := mem_Ico.mp hn
      simp only [f,hA.lower j n hjn hnr,mul_zero]
    have he : A i j * A j j =
        (rows A r * (rows A r)ᵀ) ⟨i,hi⟩ ⟨j,hj⟩ - ∑ n ∈ range j, f n := by
      rw [← hrow, ← sum_range_add_sum_Ico f (show j+1 ≤ r from hj), hzero, add_zero,
        sum_range_succ, add_sub_cancel_left]
    rw [he]
    refine rationals.sub_mem (hg _ _) (rationals.sum_mem fun n hn => ?_)
    have hnj := mem_range.mp hn
    have hnr := hnj.trans hj
    have hpos := hA.positive n hnr
    have heq : f n = (A i n * A n n) * (A j n * A n n) / (A n n * A n n) := by
      unfold f
      field_simp
    rw [heq]
    exact rationals.div_mem
      (rationals.mul_mem (ih n hnj hnr i hi) (ih n hnj hnr j hj)) (ih n hnj hnr n hnr)

theorem RationalGram.diagonal (hg : RationalGram r A) (hA : ReducedRows r A)
    (j : ℕ) (hj : j < r) : A j j ^ 2 ∈ rationals := by
  rw [sq]
  exact hg.column hA j hj j hj

theorem RationalGram.ratio (hg : RationalGram r A) (hA : ReducedRows r A)
    (i j : ℕ) (hi : i < r) (hj : j < r) : A i j / A j j ∈ rationals := by
  have hpos := hA.positive j hj
  rw [show A i j / A j j = A i j * A j j / A j j ^ 2 by field_simp]
  exact rationals.div_mem (hg.column hA j hj i hi) (hg.diagonal hA j hj)

theorem RationalGram.shift (hg : RationalGram r A) (hA : ReducedRows r A)
    (hc : ∀ i < r, c i ∈ rationals) (hk : k ≤ r) (j : Fin k) (x : Point k) :
    rowShift A r k c j x ∈ rationals := by
  rw [rowShift, sum_div]
  refine rationals.sub_mem (hc _ (by omega)) (rationals.sum_mem fun i _ => ?_)
  rw [mul_div_assoc]
  exact rationals.mul_mem (rationals.sub_mem (rationals.intCast_mem _) (hc _ (by omega)))
    (hg.ratio hA _ _ (by omega) (by omega))

theorem RationalGram.distance (hg : RationalGram r A) (hA : ReducedRows r A)
    (hc : ∀ i < r, c i ∈ rationals) (hk : k ≤ r) (x : Point k) :
    rowDistance A r k c x ∈ rationals := by
  rw [← distSq_rows hA hk, distSq]
  refine rationals.sum_mem fun j _ => ?_
  unfold suffix
  exact rationals.mul_mem (hg.diagonal hA _ (by omega))
    (rationals.pow_mem (rationals.sub_mem (rationals.intCast_mem _) (hg.shift hA hc hk j x)) _)

theorem rational_interval {b u : ℝ} (hb : b ∈ rationals) (hu : u ∈ rationals)
    (hu₀ : 0 ≤ u) :
    ∃ t D : ℤ, ∃ N Q : ℕ, 0 < D ∧ 0 < Q ∧
      integerInterval b (√u) = clearedInterval t D N Q := by
  obtain ⟨t,ht⟩ := RingHom.mem_fieldRange.mp hb
  obtain ⟨q,hq⟩ := RingHom.mem_fieldRange.mp hu
  change (t:ℝ) = b at ht
  change (q:ℝ) = u at hq
  have h0 : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp (hq.symm ▸ hu₀))
  have hd : 0 < (t.den:ℤ) := by exact_mod_cast t.den_pos
  refine ⟨t.num,t.den,q.num.toNat,q.den,hd,q.den_pos,?_⟩
  have hn : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [clearedInterval_eq _ hd _ q.den_pos, ← ht, ← hq, Rat.cast_def, Rat.cast_def,
    Int.cast_natCast, hn]

/-- Rational Gram data, squared radius and centre suffice at every
reachable node, including the equality case of zero residual radius. -/
theorem RationalGram.candidates (hg : RationalGram r A) (hA : ReducedRows r A)
    (hc : ∀ i < r, c i ∈ rationals) (hM : M ∈ rationals) (hk : k < r)
    {x : Point k} (hx : x ∈ enumerate A r c M k) :
    ∃ t D : ℤ, ∃ N Q : ℕ, 0 < D ∧ 0 < Q ∧
      candidates A r c M x = clearedInterval t D N Q := by
  have hx' : rowDistance A r k c x ≤ M := by
    change x ∈ rowLayer A r k c M
    rw [← enumerate_correct hA hk.le]
    exact hx
  exact rational_interval (hg.shift hA hc hk 0 (child 0 x))
    (rationals.div_mem (rationals.sub_mem hM (hg.distance hA hc hk.le x))
      (hg.diagonal hA (r-(k+1)) (by omega)))
    (div_nonneg (sub_nonneg.mpr hx') (sq_nonneg _))

end RationalData

section Heights

open Matrix

variable {r k H : ℕ} {A : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {M : ℝ}

theorem ReducedRows.inverse_bound (hA : ReducedRows r A) (j : ℕ) (hj : j < r) :
    1 / A j j ≤ (2:ℝ)^((r+1)*r) := by
  let f : ℕ → ℝ := fun i => max 1 (1 / A i i)
  have hle : (r:ℝ) ≤ (2:ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have hs : √(2*(r:ℝ)) ≤ (2:ℝ)^(r+1) := by
    rw [sqrt_le_left (by positivity)]
    calc
      2*(r:ℝ) ≤ 2*2^r := by gcongr
      _ = (2:ℝ)^(r+1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  calc
    1 / A j j ≤ f j := le_max_right _ _
    _ = ∏ i ∈ ({j} : Finset ℕ), f i := (prod_singleton _ _).symm
    _ ≤ ∏ i ∈ range r, f i := prod_le_prod_of_subset_of_one_le₀
      (singleton_subset_iff.mpr (mem_range.mpr hj)) (fun _ _ => zero_le_one.trans (le_max_left _ _))
      (fun _ _ _ => le_max_left _ _)
    _ ≤ (√(2*(r:ℝ)))^r := gram_prefix hA.lengths r le_rfl
    _ ≤ (2:ℝ)^((r+1)*r) := by rw [pow_mul]; exact pow_le_pow_left₀ (sqrt_nonneg _) hs _

private theorem matrix_height
    (hV : ∀ i, (rows A r * (rows A r)ᵀ) i i ≤ ((2:ℝ)^H)^2)
    (i j : ℕ) (hi : i < r) (hj : j < r) : |A i j| ≤ (2:ℝ)^H := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine le_trans ?_ (hV ⟨i,hi⟩)
  rw [Matrix.mul_apply]
  simp only [rows, Matrix.of_apply, Matrix.transpose_apply, ← sq]
  exact single_le_sum (f := fun n : Fin r => (A i n.val)^2) (fun _ _ => sq_nonneg _)
    (mem_univ ⟨j,hj⟩)

private theorem leading_component (hk : k < r) (hM : M ≤ ((2:ℝ)^H)^2)
    {x : Point (k+1)} (hx : x ∈ rowLayer A r (k+1) c M) :
    let a := r-(k+1)
    |((x 0:ℝ)-c a)*A a a +
      ∑ i : Fin k, ((x i.succ:ℝ)-c (r-k+i.val))*A (r-k+i.val) a| ≤ (2:ℝ)^H := by
  let f (j : Fin (k+1)) :=
    (∑ i : Fin (k+1), ((x i:ℝ)-c (r-(k+1)+i.val))*A (r-(k+1)+i.val) (r-(k+1)+j.val))^2
  have hf : f 0 ≤ M := le_trans
    (single_le_sum (f := f) (fun _ _ => sq_nonneg _) (mem_univ 0)) hx
  have he (i : Fin k) : r-(k+1)+i.succ.val = r-k+i.val := by rw [Fin.val_succ]; omega
  dsimp only
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  simpa only [f, Fin.sum_univ_succ, he, Fin.val_zero, Nat.add_zero] using hf.trans hM

private theorem next_height (hA : ReducedRows r A)
    (hV : ∀ i, (rows A r * (rows A r)ᵀ) i i ≤ ((2:ℝ)^H)^2)
    (hk : k < r) (hM : M ≤ ((2:ℝ)^H)^2)
    {x : Point (k+1)} (hx : x ∈ rowLayer A r (k+1) c M)
    (ht : ∀ i : Fin k, |(x i.succ:ℝ)-c (r-k+i.val)| ≤ (2:ℝ)^(H+((r+1)^2+H)*k)) :
    |(x 0:ℝ)-c (r-(k+1))| ≤ (2:ℝ)^(H+((r+1)^2+H)*(k+1)) := by
  let a := r-(k+1)
  let w := (x 0:ℝ)-c a
  let f (i : Fin k) := ((x i.succ:ℝ)-c (r-k+i.val))*A (r-k+i.val) a
  let R := (2:ℝ)^H
  let D := (2:ℝ)^(H+((r+1)^2+H)*k)
  have ha : a < r := by unfold a; omega
  have hpos := hA.positive a ha
  have hR : 0 < R := by unfold R; positivity
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hb : |∑ i, f i| ≤ (k:ℝ)*(D*R) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : ∀ i ∈ univ, |f i| ≤ D*R := by
      intro i _
      unfold f
      rw [abs_mul]
      exact mul_le_mul (ht i) (matrix_height hV _ a (by omega) ha) (abs_nonneg _) hD'
    simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun i => |f i|) (D*R) h
  have ht' : |w*A a a + ∑ i, f i| ≤ R := leading_component hk hM hx
  have hk' : (k:ℝ) ≤ r := by exact_mod_cast hk.le
  have hr' : (r:ℝ)+1 ≤ (2:ℝ)^(r+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := r+1)).le
  have hw : |w| * A a a ≤ (2:ℝ)^(r+1) * D * R := by
    calc
      _ = |(w*A a a + ∑ i, f i) - ∑ i, f i| := by
        rw [add_sub_cancel_right, abs_mul, abs_of_pos hpos]
      _ ≤ |w*A a a + ∑ i, f i| + |∑ i, f i| := abs_sub _ _
      _ ≤ D*R + (k:ℝ)*(D*R) := add_le_add (ht'.trans (le_mul_of_one_le_left hR.le hD)) hb
      _ = ((k:ℝ)+1) * D * R := by ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ = |w| * A a a * (1/A a a) := by rw [mul_assoc, mul_one_div_cancel hpos.ne', mul_one]
    _ ≤ (2:ℝ)^(r+1) * D * R * (2:ℝ)^((r+1)*r) :=
      mul_le_mul hw (hA.inverse_bound a ha) (by positivity) (by positivity)
    _ = _ := by
      unfold D R
      simp only [← pow_add]
      congr 1
      ring

theorem shifted_coordinate_bound (hA : ReducedRows r A)
    (hV : ∀ i, (rows A r * (rows A r)ᵀ) i i ≤ ((2:ℝ)^H)^2)
    (hk : k ≤ r) (hM : M ≤ ((2:ℝ)^H)^2)
    {x : Point k} (hx : x ∈ rowLayer A r k c M) :
    ∀ j : Fin k, |(x j:ℝ)-c (r-k+j.val)| ≤ (2:ℝ)^(H+((r+1)^2+H)*k) := by
  induction k with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    have ht : drop x ∈ rowLayer A r k c M := by
      refine ((child_mem hA hk c M (drop x) (x 0)).mp ?_).1
      have h : child (x 0) (drop x) = x := Fin.cons_self_tail x
      rwa [h]
    have hd := ih (Nat.le_of_succ_le hk) ht
    intro j
    refine Fin.cases ?_ ?_ j
    · exact next_height hA hV hk hM hx hd
    · intro i
      rw [show r-(k+1)+i.succ.val = r-k+i.val by rw [Fin.val_succ]; omega]
      refine (hd i).trans (pow_le_pow_right₀ (by norm_num) ?_)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ k)) _

/-- If the radius, centre coordinates and row norms are at most 2^H,
each integer in a visited suffix needs at most a polynomial number of bits. -/
theorem coordinate_bound (hA : ReducedRows r A)
    (hV : ∀ i, (rows A r * (rows A r)ᵀ) i i ≤ ((2:ℝ)^H)^2)
    (hc : ∀ i < r, |c i| ≤ (2:ℝ)^H)
    (hk : k ≤ r) (hM : M ≤ ((2:ℝ)^H)^2)
    {x : Point k} (hx : x ∈ enumerate A r c M k) (j : Fin k) :
    (x j).natAbs ≤ 2^(H+1+r*((r+1)^2+H)) := by
  have h : x ∈ rowLayer A r k c M := by rw [← enumerate_correct hA hk]; exact hx
  have hd := shifted_coordinate_bound hA hV hk hM h j
  let e := H+r*((r+1)^2+H)
  have he : H + ((r+1)^2+H)*k ≤ e := by unfold e; rw [Nat.mul_comm r]; gcongr
  have hx' : |(x j:ℝ)| ≤ (2:ℝ)^(H+1+r*((r+1)^2+H)) := by
    calc
      _ = |((x j:ℝ) - c (r-k+j.val)) + c (r-k+j.val)| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2:ℝ)^e + (2:ℝ)^e :=
        add_le_add (hd.trans (pow_le_pow_right₀ (by norm_num) he))
          ((hc _ (by omega)).trans
            (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
      _ = (2:ℝ)^(e+1) := by rw [pow_succ]; ring
      _ = _ := by unfold e; congr 1; omega
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat]
  exact hx'

end Heights

section Minors

open Matrix

variable {r i j d H : ℕ} {A : ℕ → ℕ → ℝ} {D : ℤ} {U : ℕ → ℕ → ℤ}

def gramEntry (A : ℕ → ℕ → ℝ) (r i j : ℕ) : ℝ :=
  ∑ n ∈ range r, A i n * A j n

theorem gramEntry_eq (A : ℕ → ℕ → ℝ) (i j : Fin r) :
    gramEntry A r i.val j.val = (rows A r * (rows A r)ᵀ) i j := by
  rw [Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range (fun n => A i.val n * A j.val n) r).symm

def minorRows {R : Type} (U : ℕ → ℕ → R) (d : ℕ) (ρ : Fin d → ℕ) :
    Matrix (Fin d) (Fin d) R := Matrix.of fun i j => U (ρ i) j.val

def leadingDet {R : Type} [CommRing R] (U : ℕ → ℕ → R) (d : ℕ) : R :=
  (minorRows U d Fin.val).det

def replaceLast (i j : ℕ) (k : Fin (j+1)) : ℕ :=
  if k.val = j then i else k.val

def replacedDet {R : Type} [CommRing R] (U : ℕ → ℕ → R) (i j : ℕ) : R :=
  (minorRows U (j+1) (replaceLast i j)).det

private theorem minor_gram (hA : ReducedRows r A) (hd : d ≤ r) (ρ : Fin d → ℕ) :
    minorRows (gramEntry A r) d ρ = minorRows A d ρ * (minorRows A d Fin.val)ᵀ := by
  ext i j
  let f : ℕ → ℝ := fun n => A (ρ i) n * A j.val n
  have he : (∑ n ∈ range d, f n) = ∑ n ∈ range r, f n := by
    refine sum_subset (range_mono hd) fun n hn hn' => ?_
    have hj : j.val < n := j.isLt.trans_le (not_lt.mp (mt mem_range.mpr hn'))
    simp only [f, hA.lower _ _ hj (mem_range.mp hn), mul_zero]
  rw [Matrix.mul_apply]
  exact he.symm.trans (Fin.sum_univ_eq_sum_range f d).symm

private theorem minor_triangular (hA : ReducedRows r A) (hd : d ≤ r) :
    (minorRows A d Fin.val).BlockTriangular OrderDual.toDual := by
  intro i j hij
  exact hA.lower _ _ (show i.val < j.val from hij) (j.isLt.trans_le hd)

theorem leadingDet_gram (hA : ReducedRows r A) (hd : d ≤ r) :
    leadingDet (gramEntry A r) d = ∏ n ∈ range d, (A n n)^2 := by
  rw [leadingDet, minor_gram hA hd, det_mul, det_transpose,
    det_of_lowerTriangular _ (minor_triangular hA hd), ← sq, prod_pow]
  exact congrArg (fun z : ℝ => z^2) (Fin.prod_univ_eq_prod_range (fun n => A n n) d)

theorem replacedDet_gram (hA : ReducedRows r A) (i : ℕ) (hj : j < r) :
    replacedDet (gramEntry A r) i j = leadingDet (gramEntry A r) j * (A i j * A j j) := by
  have hl : (minorRows A (j+1) (replaceLast i j)).BlockTriangular OrderDual.toDual := by
    intro p q hpq
    change p.val < q.val at hpq
    have hp : p.val ≠ j := by omega
    simpa only [minorRows, Matrix.of_apply, replaceLast, if_neg hp] using
      hA.lower _ _ hpq (by omega)
  rw [replacedDet, minor_gram hA hj, det_mul, det_transpose, det_of_lowerTriangular _ hl,
    det_of_lowerTriangular _ (minor_triangular hA hj), Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc (fun p : Fin (j+1) => minorRows A (j+1) Fin.val p p),
    leadingDet_gram hA hj.le, prod_pow,
    ← Fin.prod_univ_eq_prod_range (fun n => A n n) j]
  simp only [minorRows, Matrix.of_apply, replaceLast, Fin.val_castSucc, Fin.val_last,
    if_true, if_neg (Fin.isLt _).ne]
  ring

theorem integer_det_height (hd : d ≤ r) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ i j, |M i j| ≤ (2:ℤ)^H) :
    |M.det| ≤ (2:ℤ)^((r+H)*d) := by
  let f : Equiv.Perm (Fin d) → ℤ := fun σ =>
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M (σ i) i
  have hf : ∀ σ ∈ univ, |f σ| ≤ ((2:ℤ)^H)^d := by
    intro σ _
    have hσ : |((Equiv.Perm.sign σ : ℤˣ):ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [show f σ = _ from rfl, abs_mul, hσ, one_mul, abs_prod]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (M (σ i) i))
        (fun i _ => hM (σ i) i)
  have hfact : (d.factorial:ℤ) ≤ ((2:ℤ)^r)^d := by
    exact_mod_cast (Nat.factorial_le_pow d).trans
      (Nat.pow_le_pow_left (hd.trans Nat.lt_two_pow_self.le) d)
  have hs := sum_le_card_nsmul univ (fun σ => |f σ|) _ hf
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ, |f σ| := abs_sum_le_sum_abs f _
    _ ≤ _ := hs
    _ ≤ ((2:ℤ)^r)^d * ((2:ℤ)^H)^d := mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = _ := by rw [← mul_pow, ← pow_add, pow_mul]

/-- A common positive denominator for the Gram entries. The bit parameter
H bounds the denominator and all numerators after clearing fractions. -/
structure ClearedGram (r H : ℕ) (A : ℕ → ℕ → ℝ) (D : ℤ) (U : ℕ → ℕ → ℤ) : Prop where
  pos : 0 < D
  den : D ≤ 2^H
  entries : ∀ i < r, ∀ j < r, |U i j| ≤ 2^H
  eqn : ∀ i < r, ∀ j < r, (U i j:ℝ) = D * gramEntry A r i j

private theorem replaceLast_lt (hi : i < r) (hj : j < r) (k : Fin (j+1)) :
    replaceLast i j k < r := by
  unfold replaceLast
  split <;> omega

private theorem ClearedGram.minor_cast (h : ClearedGram r H A D U) (hd : d ≤ r)
    (ρ : Fin d → ℕ) (hρ : ∀ i, ρ i < r) :
    ((minorRows U d ρ).det:ℝ) = (D:ℝ)^d * (minorRows (gramEntry A r) d ρ).det := by
  have he : (Int.castRingHom ℝ).mapMatrix (minorRows U d ρ) =
      (D:ℝ) • minorRows (gramEntry A r) d ρ := by
    ext i j
    exact h.eqn _ (hρ i) _ (j.isLt.trans_le hd)
  change Int.castRingHom ℝ _ = _
  rw [RingHom.map_det, he, det_smul, Fintype.card_fin]

theorem ClearedGram.leading_cast (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hd : d ≤ r) :
    (leadingDet (R := ℤ) U d:ℝ) = (D:ℝ)^d * ∏ n ∈ range d, (A n n)^2 := by
  rw [← leadingDet_gram hA hd]
  exact h.minor_cast hd Fin.val (fun n => n.isLt.trans_le hd)

theorem ClearedGram.leading_pos (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hd : d ≤ r) : 0 < leadingDet (R := ℤ) U d := by
  have hD : (0:ℝ) < D := by exact_mod_cast h.pos
  rw [← Int.cast_pos (R := ℝ), h.leading_cast hA hd]
  exact mul_pos (by positivity) (prod_pos fun n hn =>
    sq_pos_of_pos (hA.positive n ((mem_range.mp hn).trans_le hd)))

theorem ClearedGram.leading_bound (h : ClearedGram r H A D U) (hd : d ≤ r) :
    |leadingDet (R := ℤ) U d| ≤ (2:ℤ)^((r+H)*d) :=
  integer_det_height hd _ fun i j =>
    h.entries _ (i.isLt.trans_le hd) _ (j.isLt.trans_le hd)

theorem ClearedGram.replaced_bound (h : ClearedGram r H A D U)
    (hi : i < r) (hj : j < r) :
    |replacedDet (R := ℤ) U i j| ≤ (2:ℤ)^((r+H)*(j+1)) :=
  integer_det_height hj _ fun p q =>
    h.entries _ (replaceLast_lt hi hj p) _ (q.isLt.trans_le hj)

theorem ClearedGram.replaced_cast (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hi : i < r) (hj : j < r) :
    (replacedDet (R := ℤ) U i j : ℝ) = (D:ℝ) * leadingDet (R := ℤ) U j * (A i j * A j j) := by
  have he : (replacedDet (R := ℤ) U i j:ℝ) =
      (D:ℝ)^(j+1) * replacedDet (gramEntry A r) i j :=
    h.minor_cast hj (replaceLast i j) (replaceLast_lt hi hj)
  rw [he, replacedDet_gram hA i hj, leadingDet_gram hA hj.le, h.leading_cast hA hj.le,
    pow_succ]
  ring

theorem ClearedGram.leading_succ (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hj : j < r) :
    (leadingDet (R := ℤ) U (j+1):ℝ) = (D:ℝ) * leadingDet (R := ℤ) U j * A j j ^ 2 := by
  rw [h.leading_cast hA hj, h.leading_cast hA hj.le, prod_range_succ, pow_succ]
  ring

/-- The squared Gram-Schmidt lengths are ratios of adjacent leading minors. -/
theorem ClearedGram.squared_length (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hj : j < r) :
    A j j ^ 2 = (leadingDet (R := ℤ) U (j+1):ℝ) / (D * leadingDet (R := ℤ) U j) := by
  have hD : (0:ℝ) < D := by exact_mod_cast h.pos
  have hd : (0:ℝ) < leadingDet (R := ℤ) U j := by exact_mod_cast h.leading_pos hA hj.le
  rw [h.leading_succ hA hj]
  field_simp

/-- Each size-reduction coefficient uses the same column denominator. -/
theorem ClearedGram.ratio (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hi : i < r) (hj : j < r) :
    A i j / A j j = (replacedDet (R := ℤ) U i j:ℝ) / leadingDet (R := ℤ) U (j+1) := by
  have hD : (0:ℝ) < D := by exact_mod_cast h.pos
  have hd : (0:ℝ) < leadingDet (R := ℤ) U j := by exact_mod_cast h.leading_pos hA hj.le
  have hp := hA.positive j hj
  rw [h.replaced_cast hA hi hj,h.leading_succ hA hj]
  field_simp

end Minors

section Denominators

def HasDen (D : ℤ) (x : ℝ) : Prop := ∃ n : ℤ, (n:ℝ) = x * D

namespace HasDen

variable {D E : ℤ} {x y : ℝ}

theorem of_fraction (n : ℤ) (hD : 0 < D) : HasDen D ((n:ℝ)/D) := by
  have hp : (0:ℝ) < D := by exact_mod_cast hD
  exact ⟨n,(div_mul_cancel₀ _ hp.ne').symm⟩

theorem enlarge (hx : HasDen D x) (h : D ∣ E) : HasDen E x := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨u,rfl⟩ := h
  exact ⟨n*u,by rw [Int.cast_mul, hn, Int.cast_mul, mul_assoc]⟩

theorem integer (D n : ℤ) : HasDen D (n:ℝ) := ⟨n*D,Int.cast_mul _ _⟩

theorem add (hx : HasDen D x) (hy : HasDen D y) : HasDen D (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n,by rw [Int.cast_add, hm, hn, add_mul]⟩

theorem sub (hx : HasDen D x) (hy : HasDen D y) : HasDen D (x-y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m-n,by rw [Int.cast_sub, hm, hn, sub_mul]⟩

theorem mul (hx : HasDen D x) (hy : HasDen E y) : HasDen (D*E) (x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m*n,by rw [Int.cast_mul, hm, hn, Int.cast_mul]; ring⟩

theorem pow (hx : HasDen D x) (k : ℕ) : HasDen (D^k) (x^k) := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m^k,by rw [Int.cast_pow, hm, mul_pow, Int.cast_pow]⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, HasDen D (f i)) : HasDen D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end HasDen

variable {r i j k H : ℕ} {A : ℕ → ℕ → ℝ} {D : ℤ} {U : ℕ → ℕ → ℤ}
  {c : ℕ → ℝ} {M : ℝ}

/-- A single positive integer T that works for all nodes and all levels. -/
def commonDen (r : ℕ) (D : ℤ) (U : ℕ → ℕ → ℤ) : ℤ :=
  D * ∏ j ∈ range (r+1), leadingDet (R := ℤ) U j

private theorem den_divides (r : ℕ) (D : ℤ) (U : ℕ → ℕ → ℤ) :
    D ∣ commonDen r D U := dvd_mul_right _ _

private theorem det_divides (D : ℤ) (U : ℕ → ℕ → ℤ) (hj : j ≤ r) :
    leadingDet (R := ℤ) U j ∣ commonDen r D U :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))) _

theorem ClearedGram.common_pos (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) : 0 < commonDen r D U :=
  mul_pos h.pos (prod_pos fun _ hj => h.leading_pos hA (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem ClearedGram.common_height (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) :
    commonDen r D U ≤ (2:ℤ)^(H + ((r+H)*r)*(r+1)) := by
  have he (j : ℕ) (hj : j ∈ range (r+1)) := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [commonDen,pow_add,pow_mul]
  refine mul_le_mul h.den ?_ (prod_nonneg fun j hj => (h.leading_pos hA (he j hj)).le)
    (by positivity)
  have hb (j : ℕ) (hj : j ∈ range (r+1)) : leadingDet (R := ℤ) U j ≤ (2:ℤ)^((r+H)*r) :=
    (le_abs_self _).trans ((h.leading_bound (he j hj)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (he j hj))))
  simpa only [prod_const, card_range] using
    prod_le_prod₀ (fun j hj => (h.leading_pos hA (he j hj)).le) hb

theorem ClearedGram.den_ratio (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hi : i < r) (hj : j < r) :
    HasDen (commonDen r D U) (A i j / A j j) := by
  rw [h.ratio hA hi hj]
  exact (HasDen.of_fraction _ (h.leading_pos hA hj)).enlarge (det_divides _ _ hj)

theorem ClearedGram.den_sq (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hj : j < r) :
    HasDen (commonDen r D U) (A j j ^ 2) := by
  rw [h.squared_length hA hj, ← Int.cast_mul]
  exact (HasDen.of_fraction _ (mul_pos h.pos (h.leading_pos hA hj.le))).enlarge
    (mul_dvd_mul_left D (dvd_prod_of_mem _ (mem_range.mpr (by omega))))

theorem ClearedGram.den_inverse_sq (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hj : j < r) :
    HasDen (commonDen r D U) ((A j j ^ 2)⁻¹) := by
  rw [h.squared_length hA hj, inv_div, ← Int.cast_mul]
  exact (HasDen.of_fraction _ (h.leading_pos hA hj)).enlarge (det_divides _ _ hj)

theorem ClearedGram.den_shift (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hc : ∀ i < r, HasDen D (c i)) (hk : k ≤ r)
    (j : Fin k) (x : Point k) :
    HasDen ((commonDen r D U)^2) (rowShift A r k c j x) := by
  have hcen (i : ℕ) (hi : i < r) : HasDen (commonDen r D U) (c i) :=
    (hc _ hi).enlarge (den_divides _ _ _)
  rw [rowShift, sum_div]
  refine ((hcen _ (by omega)).enlarge (dvd_pow_self _ (by decide))).sub
    (HasDen.sum fun i _ => ?_)
  rw [mul_div_assoc, sq]
  exact ((HasDen.integer _ _).sub (hcen _ (by omega))).mul
    (h.den_ratio hA (by omega) (by omega))

theorem ClearedGram.den_distance (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hc : ∀ i < r, HasDen D (c i)) (hk : k ≤ r)
    (x : Point k) :
    HasDen ((commonDen r D U)^5) (rowDistance A r k c x) := by
  rw [← distSq_rows hA hk, distSq]
  refine HasDen.sum fun j _ => ?_
  unfold suffix
  rw [show (commonDen r D U)^5 = commonDen r D U * ((commonDen r D U)^2)^2 by ring]
  exact (h.den_sq hA (by omega)).mul
    (((HasDen.integer _ _).sub (h.den_shift hA hc hk j x)).pow _)

def widthSq (A : ℕ → ℕ → ℝ) (r : ℕ) (c : ℕ → ℝ) (M : ℝ) (x : Point k) : ℝ :=
  (M-rowDistance A r k c x)/A (r-(k+1)) (r-(k+1))^2

theorem ClearedGram.den_width (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hc : ∀ i < r, HasDen D (c i)) (hM : HasDen D M)
    (hk : k < r) (x : Point k) :
    HasDen ((commonDen r D U)^6) (widthSq A r c M x) := by
  have hm : HasDen ((commonDen r D U)^5) M :=
    hM.enlarge ((den_divides _ _ _).trans (dvd_pow_self _ (by decide)))
  rw [widthSq, div_eq_mul_inv, pow_succ]
  exact (hm.sub (h.den_distance hA hc hk.le x)).mul (h.den_inverse_sq hA (by omega))

end Denominators

section IntervalHeights

open Matrix

variable {r i j k H : ℕ} {A : ℕ → ℕ → ℝ} {D : ℤ} {U : ℕ → ℕ → ℤ}
  {c : ℕ → ℝ} {M : ℝ}

/-- A uniform bit parameter, polynomial in the dimension and input height. -/
def encodingHeight (r H : ℕ) : ℕ :=
  H + ((r+H)*r)*(r+1) + (H + ((r+1)^2+H)*r) + (r+1)

theorem ClearedGram.diagonal_height (h : ClearedGram r H A D U) (i : Fin r) :
    (rows A r * (rows A r)ᵀ) i i ≤ ((2:ℝ)^H)^2 := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from h.pos)
  have hu : (U i.val i.val:ℝ) ≤ (2:ℝ)^H := by
    exact_mod_cast (le_abs_self _).trans (h.entries _ i.isLt _ i.isLt)
  rw [← gramEntry_eq, ← mul_le_mul_iff_right₀ (zero_lt_one.trans_le hD), ← h.eqn _ i.isLt _ i.isLt]
  exact hu.trans ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)).trans
    (le_mul_of_one_le_left (by positivity) hD))

theorem ClearedGram.ratio_height (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hi : i < r) (hj : j < r) :
    |A i j / A j j| ≤ (2:ℝ)^((r+H)*r) := by
  have hd : (1:ℝ) ≤ leadingDet (R := ℤ) U (j+1) := by
    exact_mod_cast (show (1:ℤ) ≤ leadingDet (R := ℤ) U (j+1) from h.leading_pos hA hj)
  rw [h.ratio hA hi hj, abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
  refine (div_le_self (abs_nonneg _) hd).trans ?_
  exact_mod_cast (h.replaced_bound hi hj).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hj))

private theorem nextShift_eq (hk : k < r) (A : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (x : Point k) :
    let a := r-(k+1)
    nextShift A r c x = c a -
      ∑ i : Fin k, ((x i:ℝ)-c (r-k+i.val)) * (A (r-k+i.val) a / A a a) := by
  have he (i : Fin k) : r-(k+1)+i.succ.val = r-k+i.val := by rw [Fin.val_succ]; omega
  simp only [nextShift, rowShift, sum_filter, Fin.sum_univ_succ, Fin.not_lt_zero,
    Fin.succ_pos, if_false, if_true, zero_add, Fin.val_zero, Nat.add_zero, he, child,
    Fin.cons_succ, sum_div, mul_div_assoc]

theorem ClearedGram.nextShift_height (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hc : ∀ i < r, |c i| ≤ (2:ℝ)^H)
    (hM : M ≤ ((2:ℝ)^H)^2) (hk : k < r) {x : Point k}
    (hx : x ∈ rowLayer A r k c M) :
    |nextShift A r c x| ≤ (2:ℝ)^(encodingHeight r H) := by
  let a := r-(k+1)
  let B := H + ((r+1)^2+H)*r
  let L := (r+H)*r
  let f (i : Fin k) := ((x i:ℝ)-c (r-k+i.val)) * (A (r-k+i.val) a / A a a)
  have ha : a < r := by unfold a; omega
  have hf (i : Fin k) (_ : i ∈ univ) : |f i| ≤ (2:ℝ)^(B+L) := by
    have hi := shifted_coordinate_bound hA h.diagonal_height hk.le hM hx i
    have hb : H+((r+1)^2+H)*k ≤ B := by unfold B; gcongr
    rw [show f i = _ from rfl, abs_mul, pow_add]
    exact mul_le_mul (hi.trans (pow_le_pow_right₀ (by norm_num) hb))
      (h.ratio_height hA (by omega) ha) (abs_nonneg _) (by positivity)
  have hs : |∑ i, f i| ≤ (k:ℝ)*2^(B+L) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_card_nsmul univ (fun i => |f i|) _ hf
  have hb : H ≤ B+L := by unfold B; omega
  have hk' : (k:ℝ)+1 ≤ (2:ℝ)^(r+1) := by
    exact_mod_cast (show k+1 ≤ 2^(r+1) from
      (Nat.succ_le_succ hk.le).trans Nat.lt_two_pow_self.le)
  have he : r+1+(B+L) ≤ encodingHeight r H := by
    unfold encodingHeight B L
    rw [Nat.mul_succ ((r+H)*r) r]
    omega
  rw [nextShift_eq hk]
  calc
    _ ≤ |c a| + |∑ i, f i| := abs_sub _ _
    _ ≤ 2^(B+L) + (k:ℝ)*2^(B+L) :=
      add_le_add ((hc a ha).trans (pow_le_pow_right₀ (by norm_num) hb)) hs
    _ = ((k:ℝ)+1)*2^(B+L) := by ring
    _ ≤ (2:ℝ)^(r+1)*2^(B+L) := mul_le_mul_of_nonneg_right hk' (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) he

theorem width_height (hA : ReducedRows r A) (hM : M ≤ ((2:ℝ)^H)^2)
    (hk : k < r) {x : Point k} (hx : x ∈ rowLayer A r k c M) :
    0 ≤ widthSq A r c M x ∧ widthSq A r c M x ≤ (2:ℝ)^(encodingHeight r H * 2) := by
  let a := r-(k+1)
  have ha : a < r := by unfold a; omega
  have hd : 0 ≤ rowDistance A r k c x := sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ M - rowDistance A r k c x := sub_nonneg.mpr hx
  have he : H+(r+1)*r ≤ encodingHeight r H := by
    have hle : (r+1)*r ≤ ((r+1)^2+H)*r :=
      Nat.mul_le_mul_right _ ((le_self_pow₀ (by omega : 1 ≤ r+1)
        (by decide : 2 ≠ 0)).trans (Nat.le_add_right _ _))
    unfold encodingHeight
    omega
  refine ⟨div_nonneg hm (sq_nonneg _),?_⟩
  rw [widthSq,div_eq_mul_inv, ← inv_pow, ← one_div]
  calc
    _ ≤ ((2:ℝ)^H)^2 * ((2:ℝ)^((r+1)*r))^2 :=
      mul_le_mul ((sub_le_self _ hd).trans hM)
        (pow_le_pow_left₀ (div_nonneg zero_le_one (hA.positive a ha).le)
          (hA.inverse_bound a ha) _) (sq_nonneg _) (by positivity)
    _ = (2:ℝ)^((H+(r+1)*r)*2) := by rw [← mul_pow, ← pow_add, ← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ he)

theorem HasDen.bounded_numerator {x : ℝ} {a b : ℕ} (hx : HasDen D x)
    (hp : 0 < D) (hd : D ≤ 2^a) (hb : |x| ≤ (2:ℝ)^b) :
    ∃ n : ℤ, |n| ≤ (2:ℤ)^(a+b) ∧ x = (n:ℝ)/D := by
  obtain ⟨n,hn⟩ := hx
  have hp' : (0:ℝ) < D := by exact_mod_cast hp
  have hd' : (D:ℝ) ≤ (2:ℝ)^a := by exact_mod_cast hd
  refine ⟨n,?_,(eq_div_iff hp'.ne').mpr hn.symm⟩
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, hn, abs_mul, abs_of_pos hp', Int.cast_pow,
    Int.cast_ofNat, pow_add, mul_comm ((2:ℝ)^a)]
  exact mul_le_mul hb hd' hp'.le (by positivity)

private theorem interval_data {T : ℤ} {J : ℕ} {b u : ℝ}
    (ht : 0 < T) (hT : T ≤ 2^J)
    (hb : HasDen (T^2) b) (hu : HasDen (T^6) u)
    (hb' : |b| ≤ (2:ℝ)^J) (hu₀ : 0 ≤ u) (hu' : u ≤ (2:ℝ)^(J*2)) :
    ∃ t : ℤ, ∃ N : ℕ, |t| ≤ (2:ℤ)^(J*3) ∧ N ≤ 2^(J*8) ∧
      b = (t:ℝ)/(T:ℝ)^2 ∧ u = (N:ℝ)/(T:ℝ)^6 ∧
      integerInterval b (√u) = clearedInterval t (T^2) N (T.natAbs^6) ∧
      (T^2).natAbs^2 * N ≤ 2^(J*12) := by
  have hpow (n : ℕ) : T^n ≤ (2:ℤ)^(J*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ ht.le hT n
  obtain ⟨t,ht',hbe⟩ := hb.bounded_numerator (by positivity) (hpow 2) hb'
  obtain ⟨n,hn',hue⟩ := hu.bounded_numerator (by positivity) (hpow 6)
    (by rwa [abs_of_nonneg hu₀])
  have hn₀ : (0:ℝ) ≤ n := by
    have hpos : (0:ℝ) < ↑(T^6 : ℤ) := by positivity
    rw [(eq_div_iff hpos.ne').mp hue |>.symm]
    exact mul_nonneg hu₀ hpos.le
  have hne : (n.natAbs:ℝ) = (n:ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hn₀]
  have hN : n.natAbs ≤ 2^(J*8) := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
    rwa [show J*8 = J*6+J*2 by omega]
  have htp : 0 < T.natAbs := Int.natAbs_pos.mpr ht.ne'
  have h₁ : (T^2).natAbs ≤ 2^(J*2) := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_of_pos (by positivity : 0 < T^2),
      Nat.cast_pow, Nat.cast_ofNat]
    exact hpow 2
  refine ⟨t,n.natAbs,?_,hN,?_,?_,?_,?_⟩
  · rwa [show J*3 = J*2+J by omega]
  · rwa [Int.cast_pow] at hbe
  · rw [hne, ← Int.cast_pow]
    exact hue
  · rw [clearedInterval_eq _ (pow_pos ht _) _ (pow_pos htp _),hbe,hue,hne,Nat.cast_pow,
      Nat.cast_natAbs,Int.cast_abs,abs_of_pos (by exact_mod_cast ht : (0:ℝ) < T),
      Int.cast_pow,Int.cast_pow]
  · calc
      _ ≤ (2^(J*2))^2 * 2^(J*8) := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) hN
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The two denominator powers work simultaneously for all visited suffixes.
The bound 12J applies to the numerator under the integer square root,
before division by the positive quantity |T|^6. -/
theorem ClearedGram.bounded_interval (h : ClearedGram r H A D U)
    (hA : ReducedRows r A) (hc : ∀ i < r, HasDen D (c i)) (hM : HasDen D M)
    (hc' : ∀ i < r, |c i| ≤ (2:ℝ)^H) (hM' : M ≤ ((2:ℝ)^H)^2)
    (hk : k < r) {x : Point k} (hx : x ∈ enumerate A r c M k) :
    let T := commonDen r D U
    let J := encodingHeight r H
    0 < T ∧ T ≤ 2^J ∧ ∃ t : ℤ, ∃ N : ℕ,
      |t| ≤ (2:ℤ)^(J*3) ∧ N ≤ 2^(J*8) ∧
      nextShift A r c x = (t:ℝ)/(T:ℝ)^2 ∧ widthSq A r c M x = (N:ℝ)/(T:ℝ)^6 ∧
      candidates A r c M x = clearedInterval t (T^2) N (T.natAbs^6) ∧
      (T^2).natAbs^2 * N ≤ 2^(J*12) := by
  have hx' : x ∈ rowLayer A r k c M := by
    rw [← enumerate_correct hA hk.le]
    exact hx
  have ht := h.common_pos hA
  have hT : commonDen r D U ≤ 2^(encodingHeight r H) :=
    (h.common_height hA).trans (pow_le_pow_right₀ (by norm_num)
      (by unfold encodingHeight; omega))
  obtain ⟨hu₀,hu'⟩ := width_height hA hM' hk hx'
  exact ⟨ht,hT,interval_data ht hT (h.den_shift hA hc hk 0 (child 0 x))
    (h.den_width hA hc hM hk x) (h.nextShift_height hA hc' hM' hk hx') hu₀ hu'⟩

end IntervalHeights

section IntegerFormulas

/-- Integer data encoding V, c and M with a common positive denominator. -/
structure IntData (r : ℕ) where
  D : ℤ
  U : ℕ → ℕ → ℤ
  C : ℕ → ℤ
  S : ℤ

namespace IntData

variable {r k : ℕ}

def scaledInt (T a d : ℤ) : ℤ := (T/d)*a

private theorem scale_cast {T d : ℤ} (a : ℤ) (hd : 0 < d) (ht : d ∣ T) :
    (scaledInt T a d : ℝ) = (a:ℝ)/d * T := by
  have he : ((T/d : ℤ):ℝ) * (d:ℝ) = (T:ℝ) := by exact_mod_cast Int.ediv_mul_cancel ht
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [scaledInt, Int.cast_mul, (eq_div_iff hp.ne').mpr he]
  ring

def T (I : IntData r) : ℤ := commonDen r I.D I.U

def mu (I : IntData r) (i j : ℕ) : ℤ :=
  scaledInt I.T (replacedDet I.U i j) (leadingDet I.U (j+1))

def diagonal (I : IntData r) (j : ℕ) : ℤ :=
  scaledInt I.T (leadingDet I.U (j+1)) (I.D * leadingDet I.U j)

def reciprocal (I : IntData r) (j : ℕ) : ℤ :=
  scaledInt I.T (I.D * leadingDet I.U j) (leadingDet I.U (j+1))

def centre (I : IntData r) (i : ℕ) : ℤ := scaledInt I.T (I.C i) I.D

def shift (I : IntData r) (j : Fin k) (x : Point k) : ℤ :=
  I.centre (r-k+j.val) * I.T -
  ∑ i : Fin k with j < i,
    (x i * I.T - I.centre (r-k+i.val)) * I.mu (r-k+i.val) (r-k+j.val)

def distance (I : IntData r) (x : Point k) : ℤ :=
  ∑ j : Fin k, I.diagonal (r-k+j.val) * (x j * I.T^2 - I.shift j x)^2

def width (I : IntData r) (x : Point k) : ℤ :=
  (scaledInt I.T I.S I.D * I.T^4 - I.distance x) * I.reciprocal (r-(k+1))

def branch (I : IntData r) (x : Point k) : Finset ℤ :=
  clearedInterval (I.shift 0 (child 0 x)) (I.T^2) (I.width x).toNat (I.T.natAbs^6)

/-- Integer recurrence for the sets of suffixes. It specifies the search
tree, with no requirement to store every node of a layer at once. -/
def search (I : IntData r) : (k : ℕ) → Finset (Point k)
  | 0 => if 0 ≤ I.S then {0} else ∅
  | k+1 => (I.search k).biUnion fun x => (I.branch x).image fun z => child z x

structure Encodes (I : IntData r) (H : ℕ) (A : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (M : ℝ) : Prop where
  gram : ClearedGram r H A I.D I.U
  centre_eq : ∀ i < r, (I.C i:ℝ) = c i * I.D
  radius_eq : (I.S:ℝ) = M * I.D
  centre_height : ∀ i < r, |c i| ≤ (2:ℝ)^H
  radius_height : M ≤ ((2:ℝ)^H)^2

namespace Encodes

variable {I : IntData r} {H i j : ℕ} {A : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {M : ℝ}

theorem mu_cast (h : I.Encodes H A c M) (hA : ReducedRows r A) (hi : i < r) (hj : j < r) :
    (I.mu i j : ℝ) = A i j / A j j * I.T := by
  rw [mu,scale_cast (T := I.T) _ (h.gram.leading_pos hA hj) (det_divides _ _ hj), h.gram.ratio hA hi hj]

theorem diagonal_cast (h : I.Encodes H A c M) (hA : ReducedRows r A) (hj : j < r) :
    (I.diagonal j : ℝ) = A j j ^ 2 * I.T := by
  have ht : I.D * leadingDet (R := ℤ) I.U j ∣ I.T :=
    mul_dvd_mul_left I.D (dvd_prod_of_mem _ (mem_range.mpr (by omega)))
  rw [diagonal,scale_cast (T := I.T) _ (mul_pos h.gram.pos (h.gram.leading_pos hA hj.le)) ht,
    h.gram.squared_length hA hj, Int.cast_mul]

theorem reciprocal_cast (h : I.Encodes H A c M) (hA : ReducedRows r A) (hj : j < r) :
    (I.reciprocal j : ℝ) = (A j j ^ 2)⁻¹ * I.T := by
  rw [reciprocal,scale_cast (T := I.T) _ (h.gram.leading_pos hA hj) (det_divides _ _ hj),
    h.gram.squared_length hA hj, inv_div,Int.cast_mul]

theorem centre_cast (h : I.Encodes H A c M) (hi : i < r) :
    (I.centre i : ℝ) = c i * I.T := by
  have hp : (0:ℝ) < I.D := by exact_mod_cast h.gram.pos
  rw [centre,scale_cast (T := I.T) _ h.gram.pos (den_divides _ _ _), h.centre_eq i hi,
    mul_div_cancel_right₀ _ hp.ne']

theorem shift_cast (h : I.Encodes H A c M) (hA : ReducedRows r A) (hk : k ≤ r)
    (j : Fin k) (x : Point k) :
    (I.shift j x : ℝ) = rowShift A r k c j x * (I.T:ℝ)^2 := by
  rw [shift,Int.cast_sub,Int.cast_mul,h.centre_cast (by omega),Int.cast_sum,
    rowShift,sub_mul,sum_div,sum_mul]
  congr 1
  · ring
  · refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_sub, Int.cast_mul, h.centre_cast (by omega),
      h.mu_cast hA (by omega) (by omega)]
    ring

theorem distance_cast (h : I.Encodes H A c M) (hA : ReducedRows r A) (hk : k ≤ r)
    (x : Point k) : (I.distance x : ℝ) = rowDistance A r k c x * (I.T:ℝ)^5 := by
  rw [distance,Int.cast_sum, ← distSq_rows hA hk, distSq, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,h.diagonal_cast hA (by omega),Int.cast_pow, Int.cast_sub,
    Int.cast_mul, Int.cast_pow,h.shift_cast hA hk]
  unfold suffix
  ring

theorem width_cast (h : I.Encodes H A c M) (hA : ReducedRows r A) (hk : k < r)
    (x : Point k) : (I.width x : ℝ) = widthSq A r c M x * (I.T:ℝ)^6 := by
  have hp : (0:ℝ) < I.D := by exact_mod_cast h.gram.pos
  rw [width, Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    scale_cast (T := I.T) _ h.gram.pos (den_divides _ _ _), h.radius_eq, mul_div_cancel_right₀ _ hp.ne',
    h.distance_cast hA hk.le, h.reciprocal_cast hA (by omega), widthSq]
  ring

theorem branch_correct (h : I.Encodes H A c M) (hA : ReducedRows r A) (hk : k < r)
    {x : Point k} (hx : x ∈ enumerate A r c M k) :
    let J := encodingHeight r H
    I.branch x = candidates A r c M x ∧
      0 < I.T ∧ I.T ≤ 2^J ∧ |I.shift 0 (child 0 x)| ≤ 2^(J*3) ∧
      0 ≤ I.width x ∧ I.width x ≤ 2^(J*8) ∧
      (I.T^2).natAbs^2 * (I.width x).toNat ≤ 2^(J*12) := by
  obtain ⟨ht,hT,t,N,ht',hN,hb,hu,he,hs⟩ := h.gram.bounded_interval hA
    (fun i hi => ⟨I.C i,h.centre_eq i hi⟩) ⟨I.S,h.radius_eq⟩ h.centre_height h.radius_height hk hx
  have hp : (0:ℝ) < I.T := by exact_mod_cast (show 0 < I.T from ht)
  have hshift : I.shift 0 (child 0 x) = t := by
    apply Int.cast_injective (α := ℝ)
    rw [h.shift_cast hA hk]
    exact (eq_div_iff (pow_pos hp 2).ne').mp hb
  have hw : I.width x = (N:ℤ) := by
    apply Int.cast_injective (α := ℝ)
    rw [h.width_cast hA hk,Int.cast_natCast]
    exact (eq_div_iff (pow_pos hp 6).ne').mp hu
  dsimp only
  rw [branch,hshift,hw,Int.toNat_natCast]
  exact ⟨he.symm,ht,hT,ht',Int.natCast_nonneg _,by exact_mod_cast hN,hs⟩

theorem search_correct (h : I.Encodes H A c M) (hA : ReducedRows r A) (hk : k ≤ r) :
    I.search k = enumerate A r c M k := by
  induction k with
  | zero =>
    have hp : (0:ℝ) < I.D := by exact_mod_cast h.gram.pos
    have he : 0 ≤ I.S ↔ 0 ≤ M := by
      rw [← Int.cast_nonneg_iff (R := ℝ), h.radius_eq, mul_nonneg_iff_of_pos_right hp]
    simp only [search, enumerate, he]
  | succ k ih =>
    rw [search, enumerate,ih (Nat.le_of_succ_le hk)]
    refine biUnion_congr rfl fun x hx => ?_
    rw [(h.branch_correct hA hk hx).1]

theorem search_cost (h : I.Encodes H A c M) (hA : ReducedRows r A) (hM : 0 ≤ M) :
    1 + (∑ k : Fin r, ∑ x ∈ I.search k.val, (I.branch x).card) =
      rowNodes A r c M := by
  rw [← total_extensions hA c hM]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [h.search_correct hA k.isLt.le]
  exact sum_congr rfl fun x hx => congrArg Finset.card (h.branch_correct hA k.isLt hx).1

end Encodes

section RationalInput

open Matrix

/-- Positions of all rational Gram entries, centre coordinates and squared
radius, including one position for the radius when the dimension is zero. -/
abbrev Address (r : ℕ) := (Fin r × Fin r) ⊕ Option (Fin r)

def entry (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) : Address r → ℚ
  | .inl (i,j) => V i j
  | .inr (some i) => c i
  | .inr none => M

def inputBound (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) (B : ℕ) : Prop :=
  ∀ a, |(entry V c M a).num| ≤ (2:ℤ)^B ∧ (entry V c M a).den ≤ 2^B

theorem inputBound_exists (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) :
    ∃ B, inputBound V c M B := by
  let f (a : Address r) := (entry V c M a).num.natAbs + (entry V c M a).den
  let B := ∑ a, f a
  refine ⟨B,fun a => ?_⟩
  have h : f a ≤ B := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hs := h.trans (Nat.lt_two_pow_self (n := B)).le
  constructor
  · rw [← Int.natCast_natAbs]
    have h₁ : (entry V c M a).num.natAbs ≤ 2^B := (Nat.le_add_right _ _).trans hs
    exact_mod_cast h₁
  · exact (Nat.le_add_left _ _).trans hs

def inputHeight (r B : ℕ) : ℕ := B*(r*r+(r+1))+B

def inputDen (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) : ℤ :=
  ∏ a, ((entry V c M a).den:ℤ)

def inputNum (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) (a : Address r) : ℤ :=
  scaledInt (inputDen V c M) (entry V c M a).num (entry V c M a).den

def fromRationals (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) : IntData r where
  D := inputDen V c M
  U := fun i j => if hi : i < r then
    if hj : j < r then inputNum V c M (.inl (⟨i,hi⟩,⟨j,hj⟩)) else 0
    else 0
  C := fun i => if hi : i < r then inputNum V c M (.inr (some ⟨i,hi⟩)) else 0
  S := inputNum V c M (.inr none)

variable {V : Matrix (Fin r) (Fin r) ℚ} {c : Fin r → ℚ} {M : ℚ} {B : ℕ}

private theorem den_pos (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (M : ℚ) :
    0 < inputDen V c M :=
  prod_pos fun a _ => by exact_mod_cast (entry V c M a).den_pos

private theorem den_height (h : inputBound V c M B) :
    inputDen V c M ≤ (2:ℤ)^(B*(r*r+(r+1))) := by
  have he : Fintype.card (Address r) = r*r+(r+1) := by
    simp only [Address, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have hb (a : Address r) (_ : a ∈ univ) : ((entry V c M a).den:ℤ) ≤ (2:ℤ)^B :=
    by exact_mod_cast (h a).2
  rw [pow_mul]
  simpa only [inputDen, prod_const, card_univ, he] using
    prod_le_prod₀ (fun a _ => Int.natCast_nonneg (entry V c M a).den) hb

private theorem num_cast (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ)
    (M : ℚ) (a : Address r) :
    (inputNum V c M a:ℝ) = (entry V c M a:ℝ) * inputDen V c M := by
  have hd : 0 < ((entry V c M a).den:ℤ) := by exact_mod_cast (entry V c M a).den_pos
  have ht : ((entry V c M a).den:ℤ) ∣ inputDen V c M := dvd_prod_of_mem _ (mem_univ a)
  rw [inputNum,scale_cast _ hd ht, Rat.cast_def,Int.cast_natCast]

private theorem entry_bound (h : inputBound V c M B) (a : Address r) :
    |(entry V c M a:ℝ)| ≤ (2:ℝ)^B := by
  have hd : (1:ℝ) ≤ (entry V c M a).den := by
    exact_mod_cast (show 1 ≤ (entry V c M a).den from (entry V c M a).den_pos)
  rw [Rat.cast_def,abs_div,abs_of_pos (zero_lt_one.trans_le hd)]
  exact (div_le_self (abs_nonneg _) hd).trans (by exact_mod_cast (h a).1)

private theorem num_height (h : inputBound V c M B) (a : Address r) :
    |inputNum V c M a| ≤ (2:ℤ)^(inputHeight r B) := by
  have hd : (0:ℝ) < inputDen V c M := by exact_mod_cast den_pos V c M
  have he : (inputDen V c M:ℝ) ≤ (2:ℝ)^(B*(r*r+(r+1))) := by exact_mod_cast den_height h
  rw [← Int.cast_le (R := ℝ), Int.cast_abs, num_cast, abs_mul, abs_of_pos hd, Int.cast_pow,
    Int.cast_ofNat, inputHeight, pow_add, mul_comm _ ((2:ℝ)^B)]
  exact mul_le_mul (entry_bound h a) he hd.le (by positivity)

/-- Clearing all input fractions multiplies the height by at most r²+r+2. -/
theorem fromRationals_correct {A : ℕ → ℕ → ℝ}
    (hV : V.map (fun z => (z:ℝ)) = rows A r * (rows A r)ᵀ) (h : inputBound V c M B) :
    (fromRationals V c M).Encodes (inputHeight r B) A
      (extendCentre fun i => (c i:ℝ)) (M:ℝ) := by
  have hb : B ≤ inputHeight r B := Nat.le_add_left _ _
  refine ⟨⟨den_pos V c M, (den_height h).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right _ _)),?_,?_⟩,?_,num_cast V c M (.inr none),?_,?_⟩
  · intro i hi j hj
    simp only [fromRationals, dif_pos hi,dif_pos hj]
    exact num_height h _
  · intro i hi j hj
    have he : gramEntry A r i j = (V ⟨i,hi⟩ ⟨j,hj⟩ : ℝ) :=
      (gramEntry_eq A ⟨i,hi⟩ ⟨j,hj⟩).trans (by rw [← hV]; rfl)
    simp only [fromRationals, dif_pos hi,dif_pos hj, num_cast,he,entry,mul_comm]
  · intro i hi
    simp only [fromRationals, dif_pos hi, extendCentre,num_cast,entry]
  · intro i hi
    simp only [extendCentre,dif_pos hi]
    exact (entry_bound h (.inr (some ⟨i,hi⟩))).trans (pow_le_pow_right₀ (by norm_num) hb)
  · exact (le_abs_self _).trans ((entry_bound h (.inr none)).trans
      ((pow_le_pow_right₀ (by norm_num) hb).trans
        (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))))

end RationalInput

def visits (I : IntData r) : ℕ :=
  1 + ∑ k : Fin r, ∑ x ∈ I.search k.val, (I.branch x).card

/-- Height bounds for stored suffixes and the integer input to a branch.
The powers are natural powers and the bounds are uniform over the tree. -/
def SmallBranches (I : IntData r) (H : ℕ) : Prop :=
  let J := encodingHeight r H
  (∀ k ≤ r, ∀ x ∈ I.search k, ∀ j : Fin k,
    (x j).natAbs ≤ 2^(H+1+r*((r+1)^2+H))) ∧
  (∀ k < r, ∀ x ∈ I.search k,
    0 < I.T ∧ I.T ≤ 2^J ∧ |I.shift 0 (child 0 x)| ≤ 2^(J*3) ∧
      0 ≤ I.width x ∧ I.width x ≤ 2^(J*8) ∧
      (I.T^2).natAbs^2 * (I.width x).toNat ≤ 2^(J*12))

theorem Encodes.small_branches {I : IntData r} {H : ℕ} {A : ℕ → ℕ → ℝ}
    {c : ℕ → ℝ} {M : ℝ} (h : I.Encodes H A c M) (hA : ReducedRows r A) :
    I.SmallBranches H := by
  constructor
  · intro k hk x hx j
    rw [h.search_correct hA hk] at hx
    exact coordinate_bound hA h.gram.diagonal_height h.centre_height hk h.radius_height hx j
  · intro k hk x hx
    rw [h.search_correct hA hk.le] at hx
    exact (h.branch_correct hA hk hx).2

end IntData
end IntegerFormulas

section Combined

open Matrix

/-- The squared reference radius is an integer when n, p and r are integers. -/
def radiusCode (n p r : ℕ) (B m : ℝ) : ℚ :=
  (490000*(n+p+1+r*⌈logb 2 ((B+2)*(m+2)*(n+2)*(r+2))⌉₊) : ℕ)

theorem radiusCode_cast (n p r : ℕ) (B m : ℝ) :
    (radiusCode n p r B m : ℝ) = (70*√(budget n p r B m))^2 := by
  have hp : 0 ≤ budget n p r B m := by unfold budget; positivity
  rw [mul_pow,sq_sqrt hp]
  unfold radiusCode budget
  push_cast
  ring

/-- Main enumeration statement for rational data in the final reduced
basis. The tree is specified solely by integer operations on the cleared
input. Its full vectors can be reused at every allowed centre, for any
real phase. The three geometric assumptions are the triangular reduced
rows, their Gram equality, and the displayed movement condition. -/
theorem integer_enumeration {r n p E : ℕ} {B m : ℝ}
    {A : ℕ → ℕ → ℝ} {V : Matrix (Fin r) (Fin r) ℚ} {c₀ : Fin r → ℚ}
    (hA : ReducedRows r A) (hV : V.map (fun z => (z:ℝ)) = rows A r * (rows A r)ᵀ)
    (hr : 0 < r) (hn : 1 ≤ n) (hp : 1 ≤ p) (hB : 2 ≤ B) (hm : 1 ≤ m)
    (hE : IntData.inputBound V c₀ (radiusCode n p r B m) E) :
    let P := budget n p r B m
    let I := IntData.fromRationals V c₀ (radiusCode n p r B m)
    let K := I.search r
    let W := V.map (fun z => (z:ℝ))
    let a₀ := fun i => (c₀ i:ℝ)
    (∀ x, x ∈ K ↔ form W ((fun i => (x i:ℝ)) - a₀) ≤ (70*√P)^2) ∧
    K.card ≤ I.visits ∧
    (I.visits : ℝ) ≤ ((2:ℝ)^15)^r * P^((r:ℝ)/2) ∧
    (I.visits : ℝ) < (2:ℝ)^(P/20) ∧
    I.SmallBranches (IntData.inputHeight r E) ∧
    ∀ a : Fin r → ℝ, √(form W (a-a₀)) ≤ 33*√P → ∀ phase : Point r → ℝ,
      let f := fun x : Point r =>
        Complex.exp ((↑(-π * form W ((fun i => (x i:ℝ)) - a)) : ℂ) +
          Complex.I * (phase x : ℂ))
      Summable (fun x => ‖f x‖) ∧ Summable f ∧
        ‖(∑' x, f x) - ∑ x ∈ K, f x‖ ≤ (2:ℝ)^(-P) := by
  let I := IntData.fromRationals V c₀ (radiusCode n p r B m)
  let P := budget n p r B m
  let a₀ := fun i => (c₀ i:ℝ)
  have h : I.Encodes (IntData.inputHeight r E) A (extendCentre a₀) ((70*√P)^2) := by
    rw [show (70*√P)^2 = (radiusCode n p r B m : ℝ) from (radiusCode_cast _ _ _ _ _).symm]
    exact IntData.fromRationals_correct hV hE
  have hv : I.visits = rowNodes A r (extendCentre a₀) ((70*√P)^2) :=
    h.search_cost hA (sq_nonneg _)
  obtain ⟨K,hmem,hcard,hvis,htail⟩ := shared_enumeration hA hV a₀ hr
    (show 1 ≤ (n:ℝ) by exact_mod_cast hn) (show 1 ≤ (p:ℝ) by exact_mod_cast hp)
    hB hm (show P = _ from rfl)
  have he : K = I.search r := by
    apply Finset.coe_injective
    rw [h.search_correct hA le_rfl,enumerate_correct hA le_rfl]
    ext x
    rw [SetLike.mem_coe,hmem,hV,← rowDistance_form]
    rfl
  subst K
  rw [← hv] at hcard hvis
  have hP : (r:ℝ) ≤ P := by
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have h₁ : 600*(r:ℝ) ≤ P := (budget_lower (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by exact_mod_cast hp : 1 ≤ (p:ℝ)) hr' hB hm).1
    linarith
  have hcount := rowNodes_growth hA (extendCentre a₀) hr hP
  rw [← hv] at hcount
  refine ⟨hmem,hcard,hcount,hvis,h.small_branches hA,?_⟩
  intro a ha phase
  obtain ⟨hs,ht⟩ := htail a ha phase
  exact ⟨hs.norm,hs,ht⟩

private theorem scale_identity {n : ℝ} (hn : 1 ≤ n) :
    √(n*logb 2 (n+2)) = √(n/logb 2 (n+2))*logb 2 (n+2) := by
  have hl : 0 < logb 2 (n+2) := logb_pos (by norm_num) (by linarith)
  have hn' : 0 < n := by linarith
  calc
    _ = √((n/logb 2 (n+2))*logb 2 (n+2)^2) := by congr 1; field_simp
    _ = _ := by rw [sqrt_mul (by positivity),sqrt_sq hl.le]

private theorem log_dimension {n : ℝ} (hn : 1 ≤ n) :
    1 ≤ logb 2 (n+2) ∧ logb 2 (n+2) ≤ 2*√(n*logb 2 (n+2)) := by
  have hbase : (1:ℝ) < 2 := by norm_num
  have hl : 1 ≤ logb 2 (n+2) := by
    have h := logb_le_logb_of_le hbase (by norm_num : (0:ℝ)<2)
      (show 2 ≤ n+2 by linarith)
    rwa [logb_self_eq_one hbase] at h
  have ht : logb 2 (n+2) ≤ 4*n := by
    rw [logb,div_le_iff₀ (log_pos hbase)]
    nlinarith [log_le_sub_one_of_pos (show 0 < n+2 by linarith), log_two_gt_d9]
  refine ⟨hl,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,sq_sqrt (mul_nonneg (zero_le_one.trans hn) (zero_le_one.trans hl))]
  nlinarith

/-- A finite constant for P/n when p ≤ c n and both the side bound and
the phase denominator are at most 2^(a X). -/
def budgetConstant (a c δ : ℝ) : ℝ :=
  100*(2+c+δ*(2*a+8+logb 2 (δ+1)))

theorem budget_scale {n p r B m a c δ : ℝ}
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hB : 2 ≤ B) (hm : 1 ≤ m)
    (hδ : 0 ≤ δ) (hp : p ≤ c*n)
    (hr' : r ≤ δ*√(n/logb 2 (n+2)))
    (hB' : B ≤ (2:ℝ)^(a*√(n*logb 2 (n+2))))
    (hm' : m ≤ (2:ℝ)^(a*√(n*logb 2 (n+2)))) :
    budget n p r B m ≤ budgetConstant a c δ * n := by
  let L := logb 2 (n+2)
  let X := √(n*L)
  let Y := √(n/L)
  let Z := logb 2 (δ+1)
  have hn' : 0 < n := by linarith
  have hB₀ : 0 < B := by linarith
  have hm₀ : 0 < m := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hl : 1 ≤ L := (log_dimension hn).1
  have hl' : 0 < L := by linarith
  have hx : 1 ≤ X := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hn hl)
  have hy : Y ≤ n := le_of_sq_le_sq (by
    unfold Y
    rw [sq_sqrt (by positivity)]
    exact (div_le_self hn'.le hl).trans (le_self_pow₀ hn (by decide))) hn'.le
  have hxy : Y*X = n := by
    unfold Y X
    rw [← sqrt_mul (by positivity), show n/L*(n*L) = n*n by field_simp, sqrt_mul_self hn'.le]
  have hz : 0 ≤ Z := logb_nonneg hb (by linarith)
  have h1 : logb 2 (B+2) ≤ 1+a*X := by
    have h := logb_le_logb_of_le hb (by linarith : 0 < B+2) (show B+2 ≤ 2*B by linarith)
    rw [logb_mul (by norm_num) hB₀.ne', logb_self_eq_one hb] at h
    exact h.trans (add_le_add_right ((logb_le_iff_le_rpow hb hB₀).mpr hB') _)
  have h2 : logb 2 (m+2) ≤ 2+a*X := by
    have h := logb_le_logb_of_le hb (by positivity : 0 < m+2) (show m+2 ≤ 2^2*m by linarith)
    rw [logb_mul (by norm_num) hm₀.ne', logb_pow, logb_self_eq_one hb] at h
    norm_num at h
    exact h.trans (add_le_add_right ((logb_le_iff_le_rpow hb hm₀).mpr hm') _)
  have h3 : logb 2 (r+2) ≤ Z+L := by
    have hh : r ≤ δ*n := hr'.trans (mul_le_mul_of_nonneg_left hy hδ)
    have h := logb_le_logb_of_le hb (by positivity : 0 < r+2)
      (show r+2 ≤ (δ+1)*(n+2) by nlinarith)
    rwa [logb_mul (by positivity) (by positivity)] at h
  let R := (B+2)*(m+2)*(n+2)*(r+2)
  have hv : 1 ≤ R := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_) ?_ <;> linarith
  have ht : (⌈logb 2 R⌉₊:ℝ) ≤ (2*a+8+Z)*X := by
    have hu := Nat.ceil_lt_add_one (logb_nonneg hb hv)
    have he : logb 2 R = logb 2 (B+2)+logb 2 (m+2)+L+logb 2 (r+2) := by
      unfold R L
      rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity)]
    have hL : L ≤ 2*X := (log_dimension hn).2
    linarith [le_mul_of_one_le_right hz hx]
  have hg : r*(⌈logb 2 R⌉₊:ℝ) ≤ δ*(2*a+8+Z)*n := by
    calc
      _ ≤ (δ*Y)*((2*a+8+Z)*X) := mul_le_mul hr' ht (by positivity) (by positivity)
      _ = δ*(2*a+8+Z)*(Y*X) := by ring
      _ = _ := by rw [hxy]
  change 100*(n+p+1+r*(⌈logb 2 R⌉₊:ℝ)) ≤ 100*(2+c+δ*(2*a+8+Z))*n
  linarith

/-- Finite-parameter form of the exponent δX/2 + O(Y) for one group.
Here X = √(n L), Y = √(n/L), L = log₂(n+2). -/
theorem growth_scale {n δ C P : ℝ} {r : ℕ}
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hp : 0 < P) (hP : P ≤ C*(n+2))
    (hr : (r:ℝ) ≤ δ*√(n/logb 2 (n+2))) :
    ((2:ℝ)^15)^r * P^((r:ℝ)/2) ≤
      (2:ℝ)^(δ/2 * √(n*logb 2 (n+2)) + δ*(15+logb 2 C/2)*√(n/logb 2 (n+2))) := by
  have hl : 0 < logb 2 (n+2) := logb_pos (by norm_num) (by linarith)
  have hc := logb_nonneg (by norm_num : (1:ℝ)<2) hC
  have ht := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hp hP
  rw [logb_mul (by linarith) (by linarith)] at ht
  rw [growth_eq r hp, scale_identity hn]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ (r:ℝ)*(15+(logb 2 C+logb 2 (n+2))/2) := by
      linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r)]
    _ ≤ δ*√(n/logb 2 (n+2))*(15+(logb 2 C+logb 2 (n+2))/2) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by ring

theorem growth_epsilon {n δ C P ε : ℝ} {r : ℕ}
    (hn : 1 ≤ n) (hC : 1 ≤ C) (hp : 0 < P) (hP : P ≤ C*(n+2))
    (hr : (r:ℝ) ≤ δ*√(n/logb 2 (n+2)))
    (he : δ*(15+logb 2 C/2) ≤ ε*logb 2 (n+2)) :
    ((2:ℝ)^15)^r * P^((r:ℝ)/2) ≤ (2:ℝ)^((δ/2 + ε)*√(n*logb 2 (n+2))) := by
  refine (growth_scale hn hC hp hP hr).trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [scale_identity hn]
  linarith [mul_le_mul_of_nonneg_right he (sqrt_nonneg (n/logb 2 (n+2)))]

/-- Exact tree size at the paper's parameter scale for a single group.
The constants a, c and δ bound input size, requested precision and
dimension respectively. All denominators in the search are cleared. -/
theorem visits_scale {r n p : ℕ} {B m a c δ : ℝ}
    {A : ℕ → ℕ → ℝ} {V : Matrix (Fin r) (Fin r) ℚ} (c₀ : Fin r → ℚ)
    (hA : ReducedRows r A) (hV : V.map (fun z => (z:ℝ)) = rows A r * (rows A r)ᵀ)
    (hr : 0 < r) (hn : 1 ≤ n) (hp : 1 ≤ p) (hB : 2 ≤ B) (hm : 1 ≤ m)
    (hδ : 0 ≤ δ) (hp' : (p:ℝ) ≤ c*n)
    (hr' : (r:ℝ) ≤ δ*√(n/logb 2 (n+2)))
    (hB' : B ≤ (2:ℝ)^(a*√(n*logb 2 (n+2))))
    (hm' : m ≤ (2:ℝ)^(a*√(n*logb 2 (n+2)))) :
    let I := IntData.fromRationals V c₀ (radiusCode n p r B m)
    let L := logb 2 (n+2)
    let C := budgetConstant a c δ
    (I.visits:ℝ) ≤ (2:ℝ)^(δ/2 * √(n*L) + δ*(15+logb 2 C/2)*√(n/L)) := by
  let P := budget n p r B m
  let C := budgetConstant a c δ
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  have hmin : (n:ℝ) ≤ P := by
    unfold P budget
    have h : (0:ℝ) ≤ r*(⌈logb 2 ((B+2)*(m+2)*(n+2)*(r+2))⌉₊ : ℝ) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) p]
  have hmax : P ≤ C*n :=
    budget_scale hn' (Nat.cast_nonneg r) hB hm hδ hp' hr' hB' hm'
  have hC : 1 ≤ C :=
    (mul_le_mul_iff_left₀ hn₀).mp (by rw [one_mul]; exact hmin.trans hmax)
  obtain ⟨E,hE⟩ := IntData.inputBound_exists V c₀ (radiusCode n p r B m)
  have hcount := (integer_enumeration hA hV hr hn hp hB hm hE).2.2.1
  exact hcount.trans (growth_scale hn' hC (hn₀.trans_le hmin)
    (hmax.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hC))) hr')

end Combined

end BinaryEC.Enumeration
