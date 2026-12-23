import ECSolve.HKZSweep
import ECSolve.HKZFuel

/-!
# Controlling every LLL and planar pass by the cleared potential

A positive integral leading determinant is at least one. Their product
bounds each leading determinant, hence also each successive ratio.
The cleared potential of the initial basis fits within the exponent
given by the actual fuel. Every executed exchange decreases this
potential, including the planar comparison at threshold one.
-/

namespace ECSolve.HKZ

open Matrix
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.Triangular (Mat Positive)
open DLog.GramMatrix (Valid change)
open DLog.GramData (leading)
open DLog.RationalLLL (potential clearedPotential denominator fuel sweep readTable)

variable {n D b : ℕ}

private theorem leading_ratio {G : QMat n} (hg : Valid G) {R : Mat n}
    (hr : Positive R) (he : castMatrix G = Rᵀ * R) (i : Fin n) :
    ((leading G (i.val+1)).det : ℝ) = (R i i)^2 * ((leading G i.val).det : ℝ) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h1 : (leading G 1).det = G 0 0 := by
        rw [leading, dif_pos (by omega : 1 ≤ n+1), det_fin_one]
        rfl
      rw [Fin.val_zero, zero_add, h1, det_isEmpty, Rat.cast_one, mul_one]
      exact DLog.QuasiNodes.gram_zero hr he
    | succ i =>
      have ht := DLog.HKZ.tailBlock_positive hr
      have hp := DLog.ExactReduction.project_gram hr he
      have hu := ih (DLog.ReductionSpec.project_valid hg) ht hp i
      rw [Fin.val_succ, DLog.RationalLLL.leading_det_succ hg i.isLt,
        DLog.RationalLLL.leading_det_succ hg i.isLt.le,
        lll_project_eq, Rat.cast_mul, Rat.cast_mul, hu, mul_left_comm]
      rfl

private theorem leading_scaled (G : QMat n) (d : ℚ) (k : ℕ) :
    (leading (d • G) k).det = d^k * (leading G k).det := by
  have he : leading (d • G) k = d • leading G k := by
    rw [leading, leading]
    split
    · rfl
    · exact (smul_zero _).symm
  rw [he, det_smul, Fintype.card_fin]

private theorem leading_one {G : QMat n} (hg : Valid G)
    (hi : ∀ i j, ∃ a : ℤ, G i j = (a:ℚ)) {k : ℕ} (hk : k ≤ n) :
    1 ≤ (leading G k).det := by
  obtain ⟨a, ha⟩ := DLog.RationalLLL.leading_det_integral hi k
  have hp := DLog.RationalLLL.leading_det_pos hg hk
  rw [ha, Int.cast_pos] at hp
  rw [ha]
  exact_mod_cast (show (1:ℤ) ≤ a by omega)

private theorem leading_le {G : QMat n} (hg : Valid G)
    (hi : ∀ i j, ∃ a : ℤ, G i j = (a:ℚ)) (i : Fin n) :
    (leading G (i.val+1)).det ≤ potential G := by
  rw [DLog.RationalLLL.potential_eq_prod_leading hg,
    ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr i.isLt)]
  exact le_mul_of_one_le_right (DLog.RationalLLL.leading_det_pos hg i.isLt).le
    (Finset.one_le_prod₀ fun j hj => leading_one hg hi
      (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)))

theorem orth_bound_of_potential {G : QMat n} (hg : Valid G) (hd : 0 < D)
    (hi : Integral G D) (hp : potential ((D:ℚ) • G) ≤ (2:ℚ)^b)
    {R : Mat n} (hr : Positive R) (he : castMatrix G = Rᵀ * R) : OrthDiag R b := by
  let H := (D:ℚ) • G
  have hv : Valid H := scale_valid hg (Nat.cast_pos.mpr hd)
  have hint : ∀ i j, ∃ a : ℤ, H i j = (a:ℚ) := hi
  intro i
  have hlo : (1:ℝ) ≤ ((leading H i.val).det : ℝ) := by
    exact_mod_cast leading_one hv hint i.isLt.le
  have hhi : ((leading H (i.val+1)).det : ℝ) ≤ (2:ℝ)^b := by
    exact_mod_cast (leading_le hv hint i).trans hp
  have heq : ((leading H (i.val+1)).det : ℝ) =
      (R i i)^2 * ((D:ℝ) * ((leading H i.val).det : ℝ)) := by
    simp only [H, leading_scaled, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, leading_ratio hg hr he]
    rw [pow_succ]
    ring
  rw [heq] at hhi
  exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ D by exact_mod_cast (show 1 ≤ D from hd)) hlo)).trans hhi

private theorem rat_le_num_pow {x : ℚ} (hx : 0 ≤ x) :
    x ≤ (2:ℚ)^(x.num.natAbs.log2+1) := by
  calc
    x ≤ (x.den : ℚ) * x := le_mul_of_one_le_left hx
      (by exact_mod_cast (show 1 ≤ x.den from x.den_pos))
    _ = (x.num : ℚ) := Rat.den_mul_eq_num _
    _ ≤ (x.num.natAbs : ℚ) := by rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    _ ≤ _ := by exact_mod_cast (Nat.lt_log2_self (n := x.num.natAbs)).le

theorem initial_potential {G : QMat n} (hg : Valid G) :
    clearedPotential G 1 ≤ (2:ℚ)^(fuel G) := by
  have hp := zero_le_one.trans (DLog.RationalLLL.clearedPotential_ge_one hg 1 isUnit_one)
  apply (rat_le_num_pow hp).trans
  simp only [fuel, DLog.FastMatrix.tabulate_eq, clearedPotential, DLog.ReductionSpec.change_one]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem bounded_pass {G : QMat n} (hg : Valid G) {T : ZMat n} (hu : IsUnit T)
    (hp : clearedPotential G T ≤ (2:ℚ)^(fuel G)) (δ : ℚ) :
    Diag (change (change G T) (readTable (sweep δ (change G T)).cols)) (n+fuel G) := by
  have hi : Integral G (denominator G) := DLog.RationalLLL.denominator_integral G
  have hint : Integral (change G T) (denominator G) := by
    simpa only [one_mul] using (hi.minors.change T).integral
  obtain ⟨R, hr, he⟩ := gram_triangular (hg.change hu)
  have hh := orth_bound_of_potential (hg.change hu) (DLog.RationalLLL.denominator_pos G)
    hint hp hr he
  rw [sweep_cols_eq]
  exact hh.shear hr he

theorem exchange_drop {G : QMat n} (hg : Valid G) {T : ZMat n} (hu : IsUnit T)
    {δ : ℚ} (hd : δ ≤ 1) {i j : Fin n}
    (hv : (sweep δ (change G T)).violation = some (i,j)) :
    let S := (readTable (sweep δ (change G T)).cols).submatrix id (Equiv.swap i j)
    clearedPotential G (T*S) ≤ clearedPotential G T := by
  let M := readTable (sweep δ (change G T)).cols
  have hm : IsUnit M := by
    rw [isUnit_iff_isUnit_det, DLog.RationalLLL.sweep_det]
    exact isUnit_one
  have hs := DLog.RationalLLL.swap_isUnit hm i j
  have hl := (DLog.RationalLLL.violation_drop_of_le_one hd (hg.change hu) hv).1.le
  have hd' : (0:ℚ) < denominator G := Nat.cast_pos.mpr (DLog.RationalLLL.denominator_pos G)
  simp only [clearedPotential, DLog.ReductionSpec.change_mul]
  rw [DLog.RationalLLL.potential_scale ((hg.change hu).change hs) hd',
    DLog.RationalLLL.potential_scale (hg.change hu) hd']
  exact mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_of_le_one_left (DLog.RationalLLL.potential_pos (hg.change hu)).le hd))
    (pow_nonneg hd'.le _)

end ECSolve.HKZ
