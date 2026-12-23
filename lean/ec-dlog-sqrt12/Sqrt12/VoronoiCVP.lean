import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import DLog.LLLRun

/-!
# Micciancio–Voulgaris Voronoi-Cell CVP and LLL Preprocessing (Appendix A.2)

This file formalizes Appendix A.2 of the paper (`gaussian.tex`, lines 48–68) in an exact
integral positive-definite metric `D : Matrix (Fin r) (Fin r) ℤ` and an integral lattice
`L₀ = B · ℤ^k` (including full-rank `k = r` and prefix lattices `L_i` for `i ≤ r`).

Main results:
1. **Voronoi cell characterization by parity representatives (`voronoi_iff_list_Q`,
   `voronoi_iff_list`)**: `x ∈ 𝒱` iff `∀ v ∈ 𝒜, 2⟨x, v⟩_D ≤ ‖v‖_D²`.
2. **Greedy CVP step & convexity (`cvpStep_decreases`, `cvpStep_preserves_two_voronoi`)**:
   each greedy step strictly decreases `‖x‖_D²` and preserves `2𝒱`.
3. **`3^k` coset bound in `2𝒱` (`two_voronoi_mod_three_inj`, `two_voronoi_coset_card_le`)**:
   reduction modulo `3 L₀` is injective on `(x + L₀) ∩ 2𝒱`, bounding greedy descent from
   `2𝒱` to `𝒱` by `< 3^k` steps.
4. **Scaling descent (`mem_pow_two_voronoi`, `cvp_spec`)**: descending through
   `2^(j-1) L₀, ..., L₀` finds an exact closest vector in at most `j * 3^k` greedy steps.
5. **LLL preprocessing & prefix-list construction (`lllBasis_lovasz`,
   `shortest_coset_last_coord_bound`, `buildVoronoiList_spec`, `preprocessVoronoi_spec`,
   `buildVoronoiList_query_count`)**: exact computable `buildVoronoiList` and `preprocessVoronoi`
   with `2^{O(r)}` queries and `2^{O(r)} · (bit-length)` step-count bounds.
-/

namespace Sqrt12.VoronoiCVP

open Matrix Finset

/-! ## Section 1: Integral Positive-Definite Metric and Bilinear Form -/

abbrev Vec (r : ℕ) := Fin r → ℤ
abbrev QVec (r : ℕ) := Fin r → ℚ

/-- Integral bilinear form `⟨x, y⟩_D = xᵀ D y`. -/
def innerD {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x y : Vec r) : ℤ :=
  dotProduct x (D *ᵥ y)

/-- Integral squared norm `‖x‖_D² = xᵀ D x`. -/
def normSqD {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : Vec r) : ℤ :=
  innerD D x x

/-- Cast an integral vector to a rational vector. -/
def toQVec {r : ℕ} (x : Vec r) : QVec r := fun i => (x i : ℚ)

/-- Rational bilinear form `⟨x, y⟩_D = xᵀ D y`. -/
def qInnerD {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x y : QVec r) : ℚ :=
  dotProduct x ((D.map (Int.cast : ℤ → ℚ)) *ᵥ y)

/-- Rational squared norm `‖x‖_D² = xᵀ D x`. -/
def qNormSqD {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : QVec r) : ℚ :=
  qInnerD D x x

/-- Integral symmetric positive-definite metric on `ℤ^r`. -/
structure IntPD {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) : Prop where
  symm : D.IsSymm
  pos : ∀ x : Vec r, x ≠ 0 → 0 < normSqD D x

section MetricLemmas

variable {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}

theorem innerD_symm (hD : IntPD D) (x y : Vec r) : innerD D x y = innerD D y x := by
  unfold innerD
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hD.symm.eq]

theorem innerD_zero_left (y : Vec r) : innerD D 0 y = 0 := by
  simp [innerD]

theorem innerD_zero_right (x : Vec r) : innerD D x 0 = 0 := by
  simp [innerD]

theorem innerD_add_left (x y z : Vec r) : innerD D (x + y) z = innerD D x z + innerD D y z := by
  simp [innerD, add_dotProduct]

theorem innerD_add_right (x y z : Vec r) : innerD D x (y + z) = innerD D x y + innerD D x z := by
  simp [innerD, mulVec_add, dotProduct_add]

theorem innerD_sub_left (x y z : Vec r) : innerD D (x - y) z = innerD D x z - innerD D y z := by
  simp [innerD, sub_dotProduct]

theorem innerD_sub_right (x y z : Vec r) : innerD D x (y - z) = innerD D x y - innerD D x z := by
  simp [innerD, mulVec_sub, dotProduct_sub]

theorem innerD_neg_left (x y : Vec r) : innerD D (-x) y = -innerD D x y := by
  simp [innerD, neg_dotProduct]

theorem innerD_neg_right (x y : Vec r) : innerD D x (-y) = -innerD D x y := by
  simp [innerD, mulVec_neg, dotProduct_neg]

theorem innerD_smul_left (c : ℤ) (x y : Vec r) : innerD D (c • x) y = c * innerD D x y := by
  rw [innerD, smul_dotProduct, smul_eq_mul, innerD]

theorem innerD_smul_right (c : ℤ) (x y : Vec r) : innerD D x (c • y) = c * innerD D x y := by
  rw [innerD, mulVec_smul, dotProduct_smul, smul_eq_mul, innerD]

theorem normSqD_zero : normSqD D 0 = 0 := by
  simp [normSqD, innerD]

theorem normSqD_neg (x : Vec r) : normSqD D (-x) = normSqD D x := by
  simp [normSqD, innerD_neg_left, innerD_neg_right]

theorem normSqD_smul (c : ℤ) (x : Vec r) : normSqD D (c • x) = c ^ 2 * normSqD D x := by
  rw [normSqD, innerD_smul_left, innerD_smul_right, normSqD]
  ring

theorem normSqD_add (hD : IntPD D) (x y : Vec r) :
    normSqD D (x + y) = normSqD D x + 2 * innerD D x y + normSqD D y := by
  unfold normSqD
  rw [innerD_add_left, innerD_add_right, innerD_add_right, innerD_symm hD y x]
  ring

theorem normSqD_sub (hD : IntPD D) (x y : Vec r) :
    normSqD D (x - y) = normSqD D x - 2 * innerD D x y + normSqD D y := by
  unfold normSqD
  rw [innerD_sub_left, innerD_sub_right, innerD_sub_right, innerD_symm hD y x]
  ring

theorem normSqD_parallelogram (hD : IntPD D) (x y : Vec r) :
    normSqD D (x + y) + normSqD D (x - y) = 2 * (normSqD D x + normSqD D y) := by
  rw [normSqD_add hD, normSqD_sub hD]
  ring

theorem normSqD_nonneg (hD : IntPD D) (x : Vec r) : 0 ≤ normSqD D x := by
  by_cases hx : x = 0
  · subst hx; simp [normSqD_zero]
  · exact (hD.pos x hx).le

theorem normSqD_ge_one (hD : IntPD D) {x : Vec r} (hx : x ≠ 0) : 1 ≤ normSqD D x := by
  have := hD.pos x hx
  omega

theorem normSqD_eq_zero_iff (hD : IntPD D) (x : Vec r) : normSqD D x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    linarith [hD.pos x hx]
  · rintro rfl
    exact normSqD_zero

theorem cauchy_schwarz_int (hD : IntPD D) (x y : Vec r) :
    (innerD D x y) ^ 2 ≤ normSqD D x * normSqD D y := by
  by_cases hy : y = 0
  · subst hy
    simp [innerD_zero_right, normSqD_zero]
  · have hpos : 0 < normSqD D y := hD.pos y hy
    have hnn : 0 ≤ normSqD D (normSqD D y • x - innerD D x y • y) := normSqD_nonneg hD _
    rw [normSqD_sub hD, normSqD_smul, normSqD_smul, innerD_smul_left, innerD_smul_right] at hnn
    have hfac : normSqD D y * (normSqD D x * normSqD D y - (innerD D x y) ^ 2) ≥ 0 := by
      linarith
    nlinarith

-- Rational bilinear form lemmas

theorem qInnerD_symm (hD : IntPD D) (x y : QVec r) : qInnerD D x y = qInnerD D y x := by
  unfold qInnerD
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
  have hsym : (D.map (Int.cast : ℤ → ℚ))ᵀ = D.map (Int.cast : ℤ → ℚ) := by
    ext i j
    simp [Matrix.transpose_apply, hD.symm.apply i j]
  rw [hsym]

theorem qInnerD_zero_left (y : QVec r) : qInnerD D 0 y = 0 := by
  simp [qInnerD]

theorem qInnerD_zero_right (x : QVec r) : qInnerD D x 0 = 0 := by
  simp [qInnerD]

theorem qInnerD_add_left (x y z : QVec r) :
    qInnerD D (x + y) z = qInnerD D x z + qInnerD D y z := by
  simp [qInnerD, add_dotProduct]

theorem qInnerD_add_right (x y z : QVec r) :
    qInnerD D x (y + z) = qInnerD D x y + qInnerD D x z := by
  simp [qInnerD, mulVec_add, dotProduct_add]

theorem qInnerD_sub_left (x y z : QVec r) :
    qInnerD D (x - y) z = qInnerD D x z - qInnerD D y z := by
  simp [qInnerD, sub_dotProduct]

theorem qInnerD_sub_right (x y z : QVec r) :
    qInnerD D x (y - z) = qInnerD D x y - qInnerD D x z := by
  simp [qInnerD, mulVec_sub, dotProduct_sub]

theorem qInnerD_neg_left (x y : QVec r) : qInnerD D (-x) y = -qInnerD D x y := by
  simp [qInnerD, neg_dotProduct]

theorem qInnerD_neg_right (x y : QVec r) : qInnerD D x (-y) = -qInnerD D x y := by
  simp [qInnerD, mulVec_neg, dotProduct_neg]

theorem qInnerD_smul_left (c : ℚ) (x y : QVec r) :
    qInnerD D (c • x) y = c * qInnerD D x y := by
  simp [qInnerD, smul_dotProduct]

theorem qInnerD_smul_right (c : ℚ) (x y : QVec r) :
    qInnerD D x (c • y) = c * qInnerD D x y := by
  simp [qInnerD, mulVec_smul, dotProduct_smul]

theorem qNormSqD_sub (hD : IntPD D) (x y : QVec r) :
    qNormSqD D (x - y) = qNormSqD D x - 2 * qInnerD D x y + qNormSqD D y := by
  unfold qNormSqD
  rw [qInnerD_sub_left, qInnerD_sub_right, qInnerD_sub_right, qInnerD_symm hD y x]
  ring

theorem toQVec_add (x y : Vec r) : toQVec (x + y) = toQVec x + toQVec y := by
  ext i; simp [toQVec]

theorem toQVec_sub (x y : Vec r) : toQVec (x - y) = toQVec x - toQVec y := by
  ext i; simp [toQVec]

theorem toQVec_neg (x : Vec r) : toQVec (-x) = -toQVec x := by
  ext i; simp [toQVec]

theorem toQVec_smul (c : ℤ) (x : Vec r) : toQVec (c • x) = (c : ℚ) • toQVec x := by
  ext i; simp [toQVec]

theorem toQVec_zero : toQVec (0 : Vec r) = 0 := by
  ext i; simp [toQVec]

theorem qInnerD_toQVec (x y : Vec r) :
    qInnerD D (toQVec x) (toQVec y) = (innerD D x y : ℚ) := by
  unfold qInnerD innerD toQVec
  simp only [dotProduct, mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

theorem qNormSqD_toQVec (x : Vec r) : qNormSqD D (toQVec x) = (normSqD D x : ℚ) :=
  qInnerD_toQVec x x

theorem qNormSqD_pos (hD : IntPD D) {x : QVec r} (hx : x ≠ 0) : 0 < qNormSqD D x := by
  let d : ℕ := ∏ i : Fin r, (x i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (x i).den_pos
  have hd_qpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hd_div : ∀ i : Fin r, (x i).den ∣ d := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let y : Vec r := fun i => (x i).num * ((d / (x i).den : ℕ) : ℤ)
  have hy_eq : toQVec y = (d : ℚ) • x := by
    ext i
    simp only [toQVec, y, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hmul : (d / (x i).den) * (x i).den = d := Nat.div_mul_cancel (hd_div i)
    have hden_ne : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_pos.ne'
    have hnum : ((x i).num : ℚ) = x i * ((x i).den : ℚ) := by
      rw [mul_comm, Rat.den_mul_eq_num]
    rw [hnum, mul_assoc, ← Nat.cast_mul, mul_comm (x i).den, hmul, mul_comm]
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hx
    have h1 : (d : ℚ) • x = 0 := by rw [← hy_eq, h0, toQVec_zero]
    ext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hd_qpos.ne'
  have hy_pos : (0 : ℚ) < (normSqD D y : ℚ) := Int.cast_pos.mpr (hD.pos y hy_ne)
  rw [← qNormSqD_toQVec, hy_eq] at hy_pos
  unfold qNormSqD at hy_pos ⊢
  rw [qInnerD_smul_left, qInnerD_smul_right] at hy_pos
  have hsq : (0 : ℚ) < (d : ℚ) * (d : ℚ) := mul_pos hd_qpos hd_qpos
  nlinarith

end MetricLemmas

/-! ## Section 2: Integral Lattices, Voronoi Cells, and Parity Characterization -/

/-- A column-basis matrix has full column rank if `z ↦ B *ᵥ z` is injective. -/
def FullColRank {r k : ℕ} (B : Matrix (Fin r) (Fin k) ℤ) : Prop :=
  Function.Injective B.mulVec

theorem fullColRank_of_det_ne_zero {r : ℕ} {B : Matrix (Fin r) (Fin r) ℤ} (hB : B.det ≠ 0) :
    FullColRank B := by
  intro z₁ z₂ h
  have hsub : B *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, h, sub_self]
  have hadj : B.adjugate *ᵥ (B *ᵥ (z₁ - z₂)) = B.adjugate *ᵥ 0 := congrArg (B.adjugate *ᵥ ·) hsub
  rw [mulVec_mulVec, Matrix.adjugate_mul, mulVec_zero, smul_mulVec, one_mulVec] at hadj
  ext i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
  have := (mul_eq_zero.mp hi).resolve_left hB
  omega

/-- Membership in the integral lattice `L₀ = B · ℤ^k ⊆ ℤ^r`. -/
def inLattice {r k : ℕ} (B : Matrix (Fin r) (Fin k) ℤ) (w : Vec r) : Prop :=
  ∃ z : Fin k → ℤ, B *ᵥ z = w

/-- Membership in the scaled lattice `m L₀ = {m • u | u ∈ L₀}`. -/
def inScaledLattice {r k : ℕ} (B : Matrix (Fin r) (Fin k) ℤ) (m : ℤ) (w : Vec r) : Prop :=
  ∃ u : Vec r, inLattice B u ∧ w = m • u

section LatticeLemmas

variable {r k : ℕ} {B : Matrix (Fin r) (Fin k) ℤ}

theorem inLattice_zero : inLattice B 0 := ⟨0, mulVec_zero B⟩

theorem inLattice_add {u v : Vec r} (hu : inLattice B u) (hv : inLattice B v) :
    inLattice B (u + v) := by
  rcases hu with ⟨zu, rfl⟩
  rcases hv with ⟨zv, rfl⟩
  exact ⟨zu + zv, by rw [mulVec_add]⟩

theorem inLattice_sub {u v : Vec r} (hu : inLattice B u) (hv : inLattice B v) :
    inLattice B (u - v) := by
  rcases hu with ⟨zu, rfl⟩
  rcases hv with ⟨zv, rfl⟩
  exact ⟨zu - zv, by rw [mulVec_sub]⟩

theorem inLattice_neg {u : Vec r} (hu : inLattice B u) : inLattice B (-u) := by
  rcases hu with ⟨zu, rfl⟩
  exact ⟨-zu, by rw [mulVec_neg]⟩

theorem inLattice_smul (c : ℤ) {u : Vec r} (hu : inLattice B u) : inLattice B (c • u) := by
  rcases hu with ⟨zu, rfl⟩
  exact ⟨c • zu, by rw [mulVec_smul]⟩

theorem inScaledLattice_iff_smul (m : ℤ) (w : Vec r) :
    inScaledLattice B m w ↔ inLattice (m • B) w := by
  constructor
  · rintro ⟨u, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by rw [smul_mulVec]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨B *ᵥ z, ⟨z, rfl⟩, by rw [smul_mulVec]⟩

theorem inScaledLattice_sub_inLattice {m : ℤ} {w : Vec r} (hw : inScaledLattice B m w) :
    inLattice B w := by
  rcases hw with ⟨u, hu, rfl⟩
  exact inLattice_smul m hu

theorem fullColRank_smul {m : ℤ} (hm : m ≠ 0) (hB : FullColRank B) : FullColRank (m • B) := by
  intro z₁ z₂ h
  apply hB
  ext i
  have hi := congrFun h i
  simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ hm hi

end LatticeLemmas

/-- Rational scaled closed Voronoi cell `t 𝒱(L₀)` in ambient `ℚ^r`:
`x ∈ t 𝒱(L₀)` iff `∀ w ∈ L₀, 2⟨x, w⟩_D ≤ t ‖w‖_D²`. -/
def inVoronoiQ {r k : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin r) (Fin k) ℤ)
    (t : ℚ) (x : QVec r) : Prop :=
  ∀ w, inLattice B w → 2 * qInnerD D x (toQVec w) ≤ t * (normSqD D w : ℚ)

/-- Integral closed Voronoi cell `𝒱(L₀)` in ambient `ℤ^r`. -/
def inVoronoi {r k : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin r) (Fin k) ℤ)
    (x : Vec r) : Prop :=
  ∀ w, inLattice B w → 2 * innerD D x w ≤ normSqD D w

/-- Integral scaled closed Voronoi cell `t 𝒱(L₀)` in ambient `ℤ^r`. -/
def inScaledVoronoi {r k : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin r) (Fin k) ℤ)
    (t : ℤ) (x : Vec r) : Prop :=
  ∀ w, inLattice B w → 2 * innerD D x w ≤ t * normSqD D w

theorem inVoronoi_iff_scaled_one {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}
    {B : Matrix (Fin r) (Fin k) ℤ} {x : Vec r} :
    inVoronoi D B x ↔ inScaledVoronoi D B 1 x := by
  simp [inVoronoi, inScaledVoronoi]

theorem inScaledVoronoi_iff_inVoronoiQ {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}
    {B : Matrix (Fin r) (Fin k) ℤ} {t : ℤ} {x : Vec r} :
    inScaledVoronoi D B t x ↔ inVoronoiQ D B (t : ℚ) (toQVec x) := by
  constructor <;> intro h w hw
  · have h' := h w hw
    rw [qInnerD_toQVec]
    exact_mod_cast h'
  · have h' := h w hw
    rw [qInnerD_toQVec] at h'
    exact_mod_cast h'

theorem inVoronoi_iff_inVoronoiQ {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}
    {B : Matrix (Fin r) (Fin k) ℤ} {x : Vec r} :
    inVoronoi D B x ↔ inVoronoiQ D B 1 (toQVec x) := by
  simpa [inVoronoi_iff_scaled_one] using
    (inScaledVoronoi_iff_inVoronoiQ (D := D) (B := B) (t := 1) (x := x))

/-- `x ∈ 𝒱(L₀)` iff `x` is a shortest vector in its coset `x + L₀`. -/
theorem inVoronoi_iff_shortest {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {x : Vec r} :
    inVoronoi D B x ↔ ∀ w, inLattice B w → normSqD D x ≤ normSqD D (x - w) := by
  constructor <;> intro h w hw
  · have h1 := h w hw
    rw [normSqD_sub hD]
    linarith
  · have h1 := h w hw
    rw [normSqD_sub hD] at h1
    linarith

/-- Scaling the lattice by `m > 0` scales the Voronoi cell by `m`:
`t 𝒱(m L₀) = (t * m) 𝒱(L₀)`. -/
theorem inScaledVoronoi_lattice_scale {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}
    {B : Matrix (Fin r) (Fin k) ℤ} {m : ℤ} (hm : 0 < m) {t : ℤ} {x : Vec r} :
    inScaledVoronoi D (m • B) t x ↔ inScaledVoronoi D B (t * m) x := by
  constructor
  · intro h w hw
    have hmw : inLattice (m • B) (m • w) :=
      (inScaledLattice_iff_smul m (m • w)).mp ⟨w, hw, rfl⟩
    have h1 := h (m • w) hmw
    rw [innerD_smul_right, normSqD_smul] at h1
    nlinarith
  · intro h w hw
    rcases (inScaledLattice_iff_smul m w).mpr hw with ⟨u, hu, rfl⟩
    have h1 := h u hu
    rw [innerD_smul_right, normSqD_smul]
    nlinarith

/-- A valid Voronoi parity-representative list `𝒜` for `L₀ = B · ℤ^k`:
contains nonzero lattice vectors, is closed under negation, and contains a shortest
vector in every nonzero coset of `L₀ / 2L₀` (`gaussian.tex` line 52). -/
structure IsVoronoiList {r k : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin r) (Fin k) ℤ)
    (A : List (Vec r)) : Prop where
  mem_lattice : ∀ v ∈ A, inLattice B v
  ne_zero : ∀ v ∈ A, v ≠ 0
  neg_closed : ∀ v ∈ A, -v ∈ A
  coset_min : ∀ w, inLattice B w → ¬ inScaledLattice B 2 w →
    ∃ v ∈ A, inScaledLattice B 2 (w - v) ∧ normSqD D v ≤ normSqD D w

/-- Scaling a valid Voronoi list by `m ≠ 0` gives a valid Voronoi list for `m L₀`. -/
theorem IsVoronoiList.scale {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)}
    (hA : IsVoronoiList D B A) {m : ℤ} (hm : m ≠ 0) :
    IsVoronoiList D (m • B) (A.map (fun v => m • v)) where
  mem_lattice := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (inScaledLattice_iff_smul m (m • u)).mp ⟨u, hA.mem_lattice u hu, rfl⟩
  ne_zero := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    intro h0
    apply hA.ne_zero u hu
    ext i
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hm
  neg_closed := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    refine List.mem_map.mpr ⟨-u, hA.neg_closed u hu, ?_⟩
    simp
  coset_min := by
    intro w hw hnot2
    rcases (inScaledLattice_iff_smul m w).mpr hw with ⟨u, hu, rfl⟩
    have hu_not2 : ¬ inScaledLattice B 2 u := by
      intro ⟨q, hq, hqeq⟩
      apply hnot2
      refine ⟨m • q, (inScaledLattice_iff_smul m (m • q)).mp ⟨q, hq, rfl⟩, ?_⟩
      rw [hqeq, smul_comm]
    rcases hA.coset_min u hu hu_not2 with ⟨v, hv, ⟨q, hq, hqeq⟩, hnorm⟩
    refine ⟨m • v, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_, ?_⟩
    · refine ⟨m • q, (inScaledLattice_iff_smul m (m • q)).mp ⟨q, hq, rfl⟩, ?_⟩
      rw [← smul_sub, hqeq, smul_comm]
    · rw [normSqD_smul, normSqD_smul]
      exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg m)

/-- **Voronoi cell characterization by parity representatives (`gaussian.tex` line 52):**
For any ambient rational vector `x ∈ ℚ^r`, `x ∈ 𝒱(L₀)` iff `2⟨x, v⟩_D ≤ ‖v‖_D²` for all `v ∈ 𝒜`.
Proof by strong induction on `‖w‖_D² ∈ ℕ` using `(w + v)/2` and `(w - v)/2`. -/
theorem voronoi_iff_list_Q {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A)
    (x : QVec r) :
    inVoronoiQ D B 1 x ↔ ∀ v ∈ A, 2 * qInnerD D x (toQVec v) ≤ (normSqD D v : ℚ) := by
  constructor
  · intro hx v hv
    simpa only [one_mul] using hx v (hA.mem_lattice v hv)
  · intro hlist
    have hind : ∀ n : ℕ, ∀ w : Vec r, inLattice B w → (normSqD D w).toNat = n →
        2 * qInnerD D x (toQVec w) ≤ (normSqD D w : ℚ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro w hw hn
        by_cases hw0 : w = 0
        · subst hw0
          simp [toQVec_zero, qInnerD_zero_right, normSqD_zero]
        · by_cases hwA : w ∈ A
          · exact hlist w hwA
          · by_cases hw2 : inScaledLattice B 2 w
            · -- Subcase: `w = 2 u` with `u ∈ L₀`
              rcases hw2 with ⟨u, hu, rfl⟩
              have hu0 : u ≠ 0 := by
                intro h0; subst h0; exact hw0 (by simp)
              have hu_pos : 0 < normSqD D u := hD.pos u hu0
              have hw_ns : normSqD D ((2 : ℤ) • u) = 4 * normSqD D u := by
                rw [normSqD_smul]; norm_num
              have hlt : (normSqD D u).toNat < n := by
                rw [← hn, hw_ns]
                omega
              have hiu := ih (normSqD D u).toNat hlt u hu rfl
              have hu_posQ : (0 : ℚ) < (normSqD D u : ℚ) := Int.cast_pos.mpr hu_pos
              rw [toQVec_smul, qInnerD_smul_right, hw_ns]
              push_cast
              linarith
            · -- Subcase: `w ∉ 2 L₀` and `w ∉ A`
              rcases hA.coset_min w hw hw2 with ⟨v, hvA, ⟨u₂, hu₂, hu₂eq⟩, hvle⟩
              have hvL : inLattice B v := hA.mem_lattice v hvA
              let u₁ : Vec r := u₂ + v
              have hu₁ : inLattice B u₁ := inLattice_add hu₂ hvL
              have hsum : u₁ + u₂ = w := by
                have h1 : (2 : ℤ) • u₂ = u₂ + u₂ := two_zsmul u₂
                ext i
                have hi := congrFun hu₂eq i
                have h1i := congrFun h1 i
                simp only [u₁, Pi.add_apply, Pi.sub_apply] at hi h1i ⊢
                omega
              have hdiff : u₁ - u₂ = v := by
                ext i; simp [u₁]
              have hu₂_ne : u₂ ≠ 0 := by
                intro h0
                rw [h0, smul_zero] at hu₂eq
                have hweq : w = v := sub_eq_zero.mp hu₂eq
                exact hwA (hweq ▸ hvA)
              have hu₁_ne : u₁ ≠ 0 := by
                intro h0
                have hweq : w = -v := by
                  ext i
                  have hs := congrFun hsum i
                  have hd := congrFun hdiff i
                  have hz := congrFun h0 i
                  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hs hd hz ⊢
                  omega
                exact hwA (hweq ▸ hA.neg_closed v hvA)
              have hu₁_pos : 0 < normSqD D u₁ := hD.pos u₁ hu₁_ne
              have hu₂_pos : 0 < normSqD D u₂ := hD.pos u₂ hu₂_ne
              have hpara := normSqD_parallelogram hD u₁ u₂
              rw [hsum, hdiff] at hpara
              have hle_sum : normSqD D u₁ + normSqD D u₂ ≤ normSqD D w := by linarith
              have hlt₁ : (normSqD D u₁).toNat < n := by
                rw [← hn]; omega
              have hlt₂ : (normSqD D u₂).toNat < n := by
                rw [← hn]; omega
              have h1 := ih (normSqD D u₁).toNat hlt₁ u₁ hu₁ rfl
              have h2 := ih (normSqD D u₂).toNat hlt₂ u₂ hu₂ rfl
              have hle_sumQ : (normSqD D u₁ : ℚ) + (normSqD D u₂ : ℚ) ≤ (normSqD D w : ℚ) := by
                exact_mod_cast hle_sum
              conv_lhs => rw [← hsum]
              rw [toQVec_add, qInnerD_add_right]
              linarith
    intro w hw
    simpa only [one_mul] using hind (normSqD D w).toNat w hw rfl

/-- Integral version of `voronoi_iff_list_Q`: `x ∈ 𝒱(L₀)` iff `∀ v ∈ 𝒜, 2⟨x, v⟩_D ≤ ‖v‖_D²`. -/
theorem voronoi_iff_list {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A)
    (x : Vec r) :
    inVoronoi D B x ↔ ∀ v ∈ A, 2 * innerD D x v ≤ normSqD D v := by
  rw [inVoronoi_iff_inVoronoiQ, voronoi_iff_list_Q hD hA]
  constructor <;> intro h v hv
  · have h' := h v hv
    rw [qInnerD_toQVec] at h'
    exact_mod_cast h'
  · rw [qInnerD_toQVec]
    exact_mod_cast h v hv

/-! ## Section 3: Greedy CVP Step, Convexity (`2𝒱` Invariance), and `3^k` Coset Bound -/

/-- Find an element `v ∈ A` maximizing `2⟨x, v⟩_D / ‖v‖_D²` strictly above `1` using pure
integer cross-multiplication (no division). Returns `none` iff `∀ v ∈ A, 2⟨x, v⟩_D ≤ ‖v‖_D²`. -/
def bestVoronoi {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : Vec r) :
    List (Vec r) → Option (Vec r)
  | [] => none
  | v :: vs =>
    match bestVoronoi D x vs with
    | none =>
      if 2 * innerD D x v > normSqD D v then some v else none
    | some u =>
      if 2 * innerD D x v > normSqD D v ∧
         innerD D x v * normSqD D u > innerD D x u * normSqD D v then
        some v
      else
        some u

theorem bestVoronoi_none_iff {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : Vec r) (A : List (Vec r)) :
    bestVoronoi D x A = none ↔ ∀ v ∈ A, 2 * innerD D x v ≤ normSqD D v := by
  induction A with
  | nil => simp [bestVoronoi]
  | cons v vs ih =>
    simp only [bestVoronoi]
    cases hb : bestVoronoi D x vs with
    | none =>
      have hvs := ih.mp hb
      simp only [List.mem_cons, forall_eq_or_imp]
      split_ifs with h
      · constructor
        · intro h1; cases h1
        · intro ⟨h1, _⟩; omega
      · constructor
        · intro _; exact ⟨by omega, hvs⟩
        · intro _; rfl
    | some u =>
      have hne : ¬ ∀ w ∈ vs, 2 * innerD D x w ≤ normSqD D w := by
        intro hall
        have := ih.mpr hall
        rw [hb] at this
        cases this
      constructor
      · intro hnone
        dsimp only at hnone
        split_ifs at hnone
      · intro hall
        exact (hne fun w hw => hall w (List.mem_cons_of_mem v hw)).elim

theorem bestVoronoi_some_spec {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} {x : Vec r}
    {A : List (Vec r)} (hpos : ∀ v ∈ A, 0 < normSqD D v) {v : Vec r}
    (hv : bestVoronoi D x A = some v) :
    v ∈ A ∧
    normSqD D v < 2 * innerD D x v ∧
    ∀ u ∈ A, innerD D x u * normSqD D v ≤ innerD D x v * normSqD D u := by
  induction A generalizing v with
  | nil => simp [bestVoronoi] at hv
  | cons a vs ih =>
    have ha_pos : 0 < normSqD D a := hpos a (List.mem_cons_self ..)
    have hvs_pos : ∀ w ∈ vs, 0 < normSqD D w := fun w hw => hpos w (List.mem_cons_of_mem a hw)
    simp only [bestVoronoi] at hv
    cases hb : bestVoronoi D x vs with
    | none =>
      rw [hb] at hv
      have hvs_le := (bestVoronoi_none_iff D x vs).mp hb
      split_ifs at hv with ha
      · cases hv
        refine ⟨List.mem_cons_self .., ha, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_vs
        · exact le_rfl
        · have hu_pos := hvs_pos u hu_vs
          have hu_le := hvs_le u hu_vs
          nlinarith
    | some w =>
      rw [hb] at hv
      dsimp only at hv
      obtain ⟨hw_mem, hw_gt, hw_max⟩ := ih hvs_pos hb
      have hw_pos := hvs_pos w hw_mem
      split_ifs at hv with hcond
      · cases hv
        refine ⟨List.mem_cons_self .., hcond.1, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_vs
        · exact le_rfl
        · have hu_pos := hvs_pos u hu_vs
          have h1 := hw_max u hu_vs
          have h2 := hcond.2
          -- inner x u * ns w ≤ inner x w * ns u and inner x w * ns a < inner x a * ns w
          -- multiply by ns a > 0 and ns u > 0, cancel ns w > 0
          nlinarith
      · cases hv
        refine ⟨List.mem_cons_of_mem a hw_mem, hw_gt, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_vs
        · by_cases ha_gt : 2 * innerD D x u > normSqD D u
          · by_contra hlt
            exact hcond ⟨ha_gt, not_le.mp hlt⟩
          · nlinarith
        · exact hw_max u hu_vs

/-- One greedy Voronoi CVP step (`gaussian.tex` lines 54–56):
returns `none` if `x ∈ 𝒱` (`ρ ≤ 1`), else `some (x - v)` for an attaining `v ∈ 𝒜`. -/
def cvpStep {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r)) (x : Vec r) :
    Option (Vec r) :=
  (bestVoronoi D x A).map (fun v => x - v)

theorem cvpStep_none_iff {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A) (x : Vec r) :
    cvpStep D A x = none ↔ inVoronoi D B x := by
  simp only [cvpStep, Option.map_eq_none_iff, bestVoronoi_none_iff, voronoi_iff_list hD hA]

/-- **Greedy step strict decrease (`gaussian.tex` line 56):**
If `cvpStep D A x = some x'`, then `x - x' ∈ L₀` and `‖x'‖_D² < ‖x‖_D²`. -/
theorem cvpStep_decreases {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A)
    {x x' : Vec r} (hstep : cvpStep D A x = some x') :
    inLattice B (x - x') ∧ normSqD D x' < normSqD D x := by
  simp only [cvpStep, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨v, hv, rfl⟩
  have hpos : ∀ u ∈ A, 0 < normSqD D u := fun u hu => hD.pos u (hA.ne_zero u hu)
  obtain ⟨hv_mem, hv_gt, _⟩ := bestVoronoi_some_spec hpos hv
  refine ⟨?_, ?_⟩
  · have : x - (x - v) = v := by ext i; simp
    rw [this]
    exact hA.mem_lattice v hv_mem
  · rw [normSqD_sub hD]
    linarith

/-- **Greedy step preserves `2𝒱` via convexity (`gaussian.tex` line 56):**
With `ρ = 2⟨x, v⟩_D / ‖v‖_D² > 1`, `y = x / ρ ∈ 𝒱` and `‖y - v‖ = ‖y‖`, so `y - v ∈ 𝒱`;
convexity gives `(x - v) / ρ = (1 - 1/ρ) y + (1/ρ)(y - v) ∈ 𝒱`, hence `x ∈ 2𝒱 → x - v ∈ 2𝒱`. -/
theorem cvpStep_preserves_two_voronoi {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A)
    {x x' : Vec r} (hx : inScaledVoronoi D B 2 x) (hstep : cvpStep D A x = some x') :
    inScaledVoronoi D B 2 x' := by
  simp only [cvpStep, Option.map_eq_some_iff] at hstep
  rcases hstep with ⟨v, hv, rfl⟩
  have hpos : ∀ u ∈ A, 0 < normSqD D u := fun u hu => hD.pos u (hA.ne_zero u hu)
  obtain ⟨hv_mem, hv_gt, hv_max⟩ := bestVoronoi_some_spec hpos hv
  have hv_pos_int : 0 < normSqD D v := hpos v hv_mem
  have hv_pos : (0 : ℚ) < (normSqD D v : ℚ) := Int.cast_pos.mpr hv_pos_int
  have hv_L : inLattice B v := hA.mem_lattice v hv_mem
  let ρ : ℚ := (2 * (innerD D x v : ℚ)) / (normSqD D v : ℚ)
  have hρ_gt1 : 1 < ρ := by
    rw [lt_div_iff₀ hv_pos, one_mul]
    exact_mod_cast hv_gt
  have hρ_pos : 0 < ρ := by linarith
  have hρ_le2 : ρ ≤ 2 := by
    rw [div_le_iff₀ hv_pos]
    have h2v := hx v hv_L
    exact_mod_cast h2v
  -- Define `y = ρ⁻¹ • x ∈ ℚ^r`
  let y : QVec r := ρ⁻¹ • toQVec x
  have hy_vor : inVoronoiQ D B 1 y := by
    rw [voronoi_iff_list_Q hD hA]
    intro u hu
    have hu_pos : (0 : ℚ) < (normSqD D u : ℚ) := Int.cast_pos.mpr (hpos u hu)
    have hmaxQ : (innerD D x u : ℚ) * (normSqD D v : ℚ) ≤
        (innerD D x v : ℚ) * (normSqD D u : ℚ) := by
      exact_mod_cast hv_max u hu
    rw [qInnerD_smul_left, qInnerD_toQVec]
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have hmul : ρ * (2 * (ρ⁻¹ * (innerD D x u : ℚ))) ≤ ρ * (normSqD D u : ℚ) := by
      have hlhs : ρ * (2 * (ρ⁻¹ * (innerD D x u : ℚ))) = 2 * (innerD D x u : ℚ) := by
        field_simp
      rw [hlhs]
      show 2 * (innerD D x u : ℚ) ≤ (2 * (innerD D x v : ℚ) / (normSqD D v : ℚ)) * (normSqD D u : ℚ)
      rw [div_mul_eq_mul_div, le_div_iff₀ hv_pos]
      linarith
    exact le_of_mul_le_mul_left hmul hρ_pos
  -- Verify `2⟨y, v⟩_D = ‖v‖_D²`
  have hyv_eq : 2 * qInnerD D y (toQVec v) = (normSqD D v : ℚ) := by
    rw [qInnerD_smul_left, qInnerD_toQVec]
    show 2 * ((2 * (innerD D x v : ℚ) / (normSqD D v : ℚ))⁻¹ * (innerD D x v : ℚ)) = _
    have hxv_ne : (innerD D x v : ℚ) ≠ 0 := by
      have : (normSqD D v : ℚ) < 2 * (innerD D x v : ℚ) := by exact_mod_cast hv_gt
      linarith
    field_simp
  -- Hence `y - v ∈ 𝒱`
  have hyv_vor : inVoronoiQ D B 1 (y - toQVec v) := by
    intro w hw
    have hvw : inLattice B (v + w) := inLattice_add hv_L hw
    have h1 := hy_vor (v + w) hvw
    rw [one_mul, toQVec_add, qInnerD_add_right, normSqD_add hD] at h1
    rw [one_mul, qInnerD_sub_left, qInnerD_toQVec]
    push_cast at h1
    linarith
  -- Convex combination: `(x - v) / ρ = (1 - 1/ρ) y + (1/ρ)(y - v) ∈ 𝒱`
  rw [inScaledVoronoi_iff_inVoronoiQ]
  intro w hw
  have h1 := hy_vor w hw
  have h2 := hyv_vor w hw
  rw [one_mul] at h1 h2
  have hcomb : toQVec (x - v) = (ρ - 1) • y + (y - toQVec v) := by
    ext i
    simp only [toQVec_sub, y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    field_simp
    ring
  rw [hcomb, qInnerD_add_left, qInnerD_smul_left]
  have hw_nn : (0 : ℚ) ≤ (normSqD D w : ℚ) := by exact_mod_cast normSqD_nonneg hD w
  have hρ1_nn : 0 ≤ ρ - 1 := by linarith
  have hstep1 : 2 * ((ρ - 1) * qInnerD D y (toQVec w) + qInnerD D (y - toQVec v) (toQVec w)) ≤
      (ρ - 1) * (normSqD D w : ℚ) + (normSqD D w : ℚ) := by
    nlinarith
  have hstep2 : (ρ - 1) * (normSqD D w : ℚ) + (normSqD D w : ℚ) = ρ * (normSqD D w : ℚ) := by
    ring
  have hstep3 : ρ * (normSqD D w : ℚ) ≤ ((2 : ℤ) : ℚ) * (normSqD D w : ℚ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right hρ_le2 hw_nn
  linarith

/-- **`3 L₀` injectivity in `2𝒱` (`gaussian.tex` line 56):**
Two points in `2𝒱` differing by `3 w` (`w ∈ L₀`) must be equal, since `3‖w‖² ≤ 2‖w‖²`. -/
theorem two_voronoi_mod_three_inj {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {x₁ x₂ : Vec r}
    (h₁ : inScaledVoronoi D B 2 x₁) (h₂ : inScaledVoronoi D B 2 x₂)
    (h3 : inScaledLattice B 3 (x₁ - x₂)) :
    x₁ = x₂ := by
  rcases h3 with ⟨w, hw, hdiff⟩
  have h1w := h₁ w hw
  have h2w := h₂ (-w) (inLattice_neg hw)
  rw [innerD_neg_right, normSqD_neg] at h2w
  have hsub : 2 * innerD D (x₁ - x₂) w ≤ 4 * normSqD D w := by
    rw [innerD_sub_left]; linarith
  rw [hdiff, innerD_smul_left] at hsub
  have hw_ns : normSqD D w = 0 := by
    have hnn := normSqD_nonneg hD w
    change 2 * (3 * normSqD D w) ≤ 4 * normSqD D w at hsub
    omega
  have hw0 : w = 0 := (normSqD_eq_zero_iff hD w).mp hw_ns
  rw [hw0, smul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **`3^k` coset bound in `2𝒱` (`gaussian.tex` line 56):**
Any finite set of points in `(x + L₀) ∩ 2𝒱` has cardinality at most `3^k`. -/
theorem two_voronoi_coset_card_le {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} (x : Vec r) (S : Finset (Vec r))
    (hS : ∀ y ∈ S, inLattice B (y - x) ∧ inScaledVoronoi D B 2 y) :
    S.card ≤ 3 ^ k := by
  have hcoord : ∀ y : {y // y ∈ S}, ∃ z : Fin k → ℤ, B *ᵥ z = y.1 - x := fun y => (hS y.1 y.2).1
  choose z hz using hcoord
  let f : {y // y ∈ S} → (Fin k → ZMod 3) := fun y i => ((z y i : ℤ) : ZMod 3)
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ heq
    have hdiv : ∀ i : Fin k, (3 : ℤ) ∣ (z y₁ i - z y₂ i) := by
      intro i
      have hi : ((z y₁ i : ℤ) : ZMod 3) = ((z y₂ i : ℤ) : ZMod 3) := congrFun heq i
      have hsub0 : (((z y₁ i - z y₂ i : ℤ) : ZMod 3)) = 0 := by
        push_cast; rw [hi, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hsub0
    choose q hq using hdiv
    have h3 : inScaledLattice B 3 (y₁.1 - y₂.1) := by
      refine ⟨B *ᵥ q, ⟨q, rfl⟩, ?_⟩
      have hdiff : y₁.1 - y₂.1 = (y₁.1 - x) - (y₂.1 - x) := by ext i; simp
      rw [hdiff, ← hz y₁, ← hz y₂, ← mulVec_sub, ← mulVec_smul]
      congr 1
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact hq i
    exact Subtype.ext (two_voronoi_mod_three_inj hD (hS y₁.1 y₁.2).2 (hS y₂.1 y₂.2).2 h3)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  exact hcard

/-- Greedy Voronoi descent loop with explicit fuel budget. -/
def cvpLoop {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r)) :
    ℕ → Vec r → Vec r
  | 0, x => x
  | fuel + 1, x =>
    match cvpStep D A x with
    | none => x
    | some x' => cvpLoop D A fuel x'

/-- Greedy Voronoi descent loop returning `(result, steps_taken)`. -/
def cvpLoopWithSteps {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r)) :
    ℕ → Vec r → Vec r × ℕ
  | 0, x => (x, 0)
  | fuel + 1, x =>
    match cvpStep D A x with
    | none => (x, 0)
    | some x' =>
      let res := cvpLoopWithSteps D A fuel x'
      (res.1, res.2 + 1)

theorem cvpLoopWithSteps_fst {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r))
    (fuel : ℕ) (x : Vec r) :
    (cvpLoopWithSteps D A fuel x).1 = cvpLoop D A fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    simp only [cvpLoopWithSteps, cvpLoop]
    cases cvpStep D A x with
    | none => rfl
    | some x' => exact ih x'

theorem cvpLoopWithSteps_steps_le {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r))
    (fuel : ℕ) (x : Vec r) :
    (cvpLoopWithSteps D A fuel x).2 ≤ fuel := by
  induction fuel generalizing x with
  | zero => simp [cvpLoopWithSteps]
  | succ fuel ih =>
    simp only [cvpLoopWithSteps]
    cases cvpStep D A x with
    | none => simp
    | some x' =>
      dsimp only
      have := ih x'
      omega

/-- Trace the exact sequence of visited points during `cvpLoop`. -/
private def cvpTrace {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r)) :
    ℕ → Vec r → List (Vec r)
  | 0, x => [x]
  | fuel + 1, x =>
    match cvpStep D A x with
    | none => [x]
    | some x' => x :: cvpTrace D A fuel x'

private theorem cvpTrace_le_head {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A)
    (fuel : ℕ) (x : Vec r) :
    ∀ y ∈ cvpTrace D A fuel x, normSqD D y ≤ normSqD D x := by
  induction fuel generalizing x with
  | zero =>
    intro y hy
    simp only [cvpTrace, List.mem_singleton] at hy
    subst hy; exact le_rfl
  | succ f ih =>
    intro y hy
    cases hs : cvpStep D A x with
    | none =>
      simp only [cvpTrace, hs, List.mem_singleton] at hy
      subst hy; exact le_rfl
    | some x' =>
      simp only [cvpTrace, hs, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact le_rfl
      · obtain ⟨_, hdec⟩ := cvpStep_decreases hD hA hs
        exact (ih x' y hy').trans hdec.le

private theorem cvpTrace_spec {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {A : List (Vec r)} (hA : IsVoronoiList D B A)
    (fuel : ℕ) (x : Vec r) (hx : inScaledVoronoi D B 2 x) :
    let res := cvpLoopWithSteps D A fuel x
    let tr := cvpTrace D A fuel x
    inLattice B (x - res.1) ∧
    normSqD D res.1 ≤ normSqD D x ∧
    (res.2 < fuel → inVoronoi D B res.1) ∧
    tr.length = res.2 + 1 ∧
    (∀ y ∈ tr, inLattice B (y - x) ∧ inScaledVoronoi D B 2 y) ∧
    tr.Pairwise (fun a b => normSqD D b < normSqD D a) := by
  induction fuel generalizing x with
  | zero =>
    simp only [cvpLoopWithSteps, cvpTrace]
    refine ⟨?_, le_rfl, fun h => (Nat.not_lt_zero _ h).elim, rfl, ?_, List.pairwise_singleton _ _⟩
    · simpa using (inLattice_zero (B := B))
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨by simpa using (inLattice_zero (B := B)), hx⟩
  | succ fuel ih =>
    cases hstep : cvpStep D A x with
    | none =>
      have hxv : inVoronoi D B x := (cvpStep_none_iff hD hA x).mp hstep
      simp only [cvpLoopWithSteps, cvpTrace, hstep]
      refine ⟨by simpa using (inLattice_zero (B := B)), le_rfl, fun _ => hxv, rfl, ?_,
        List.pairwise_singleton _ _⟩
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact ⟨by simpa using (inLattice_zero (B := B)), hx⟩
    | some x' =>
      obtain ⟨hlat_step, hdec_step⟩ := cvpStep_decreases hD hA hstep
      have hx' : inScaledVoronoi D B 2 x' := cvpStep_preserves_two_voronoi hD hA hx hstep
      obtain ⟨hlat_rec, hns_rec, hvor_rec, hlen_rec, hmem_rec, hpw_rec⟩ := ih x' hx'
      simp only [cvpLoopWithSteps, cvpTrace, hstep]
      refine ⟨?_, hns_rec.trans hdec_step.le, ?_, ?_, ?_, ?_⟩
      · have heq : x - (cvpLoopWithSteps D A fuel x').1 =
            (x - x') + (x' - (cvpLoopWithSteps D A fuel x').1) := by ext i; simp
        rw [heq]
        exact inLattice_add hlat_step hlat_rec
      · intro hlt
        exact hvor_rec (by omega)
      · simp [hlen_rec]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy_tail
        · exact ⟨by simpa using (inLattice_zero (B := B)), hx⟩
        · obtain ⟨hy_lat, hy_vor⟩ := hmem_rec y hy_tail
          refine ⟨?_, hy_vor⟩
          have heq : y - x = (y - x') - (x - x') := by ext i; simp
          rw [heq]
          exact inLattice_sub hy_lat hlat_step
      · refine List.pairwise_cons.mpr ⟨?_, hpw_rec⟩
        intro y hy
        exact lt_of_le_of_lt (cvpTrace_le_head hD hA fuel x' y hy) hdec_step

/-- **Exact termination of greedy descent from `2𝒱` to `𝒱` in `< 3^k` steps (`gaussian.tex` line 56).** -/
theorem cvpLoop_terminates {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ}
    {A : List (Vec r)} (hA : IsVoronoiList D B A)
    {x : Vec r} (hx : inScaledVoronoi D B 2 x) :
    let res := cvpLoopWithSteps D A (3 ^ k) x
    res.1 = cvpLoop D A (3 ^ k) x ∧
    inLattice B (x - res.1) ∧
    inVoronoi D B res.1 ∧
    normSqD D res.1 ≤ normSqD D x ∧
    res.2 < 3 ^ k := by
  obtain ⟨hlat, hns, hvor, hlen, hmem, hpw⟩ := cvpTrace_spec hD hA (3 ^ k) x hx
  have hnodup : (cvpTrace D A (3 ^ k) x).Nodup :=
    hpw.imp fun h => fun heq => by subst heq; exact lt_irrefl _ h
  have hcard_eq : (cvpTrace D A (3 ^ k) x).toFinset.card = (cvpTrace D A (3 ^ k) x).length :=
    List.toFinset_card_of_nodup hnodup
  have hcard_le : (cvpTrace D A (3 ^ k) x).toFinset.card ≤ 3 ^ k :=
    two_voronoi_coset_card_le hD x _ fun y hy => hmem y (List.mem_toFinset.mp hy)
  have hsteps_lt : (cvpLoopWithSteps D A (3 ^ k) x).2 < 3 ^ k := by omega
  exact ⟨cvpLoopWithSteps_fst D A (3 ^ k) x, hlat, hvor hsteps_lt, hns, hsteps_lt⟩

/-! ## Section 4: Scaling Descent and Exact Computable CVP -/

/-- Scale exponent `j` with `4^j ≥ 4 ‖x‖_D² + 1` (equivalently `2^j ≥ 2‖x‖_D + 1`). -/
def scaleExp {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : Vec r) : ℕ :=
  let n := (normSqD D x).toNat
  if n = 0 then 0 else Nat.log 2 (2 * Nat.sqrt n + 2) + 1

/-- If `4^j ≥ 4 ‖x‖_D²`, then `x ∈ 2^j 𝒱(L₀)` (`gaussian.tex` line 56). -/
theorem mem_pow_two_voronoi {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ} {x : Vec r} {j : ℕ}
    (hj : 4 * normSqD D x ≤ (4 : ℤ) ^ j) :
    inScaledVoronoi D B ((2 : ℤ) ^ j) x := by
  intro w _hw
  by_cases hw0 : w = 0
  · subst hw0
    simp [innerD_zero_right, normSqD_zero]
  · have hw1 : 1 ≤ normSqD D w := normSqD_ge_one hD hw0
    have hcs := cauchy_schwarz_int hD x w
    have h4 : (4 : ℤ) ^ j = ((2 : ℤ) ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4nn : (0 : ℤ) ≤ (4 : ℤ) ^ j := by positivity
    have hns_le : normSqD D w ≤ (normSqD D w) ^ 2 := by nlinarith
    have hsq : (2 * innerD D x w) ^ 2 ≤ ((2 : ℤ) ^ j * normSqD D w) ^ 2 := by
      calc (2 * innerD D x w) ^ 2 = 4 * (innerD D x w) ^ 2 := by ring
        _ ≤ 4 * (normSqD D x * normSqD D w) := by linarith
        _ = (4 * normSqD D x) * normSqD D w := by ring
        _ ≤ (4 : ℤ) ^ j * normSqD D w :=
          mul_le_mul_of_nonneg_right hj (by linarith)
        _ ≤ (4 : ℤ) ^ j * (normSqD D w) ^ 2 := mul_le_mul_of_nonneg_left hns_le h4nn
        _ = ((2 : ℤ) ^ j * normSqD D w) ^ 2 := by rw [h4]; ring
    have hrhs_pos : 0 ≤ (2 : ℤ) ^ j * normSqD D w := by positivity
    nlinarith

theorem scaleExp_pow_ge {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D) (x : Vec r) :
    4 * normSqD D x + 1 ≤ (4 : ℤ) ^ (scaleExp D x) := by
  unfold scaleExp
  set n := (normSqD D x).toNat
  have hnn : 0 ≤ normSqD D x := normSqD_nonneg hD x
  have hn_eq : (n : ℤ) = normSqD D x := Int.toNat_of_nonneg hnn
  dsimp only
  split_ifs with h0
  · rw [← hn_eq, h0]; norm_num
  · have hlt : 2 * Nat.sqrt n + 2 < 2 ^ (Nat.log 2 (2 * Nat.sqrt n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hsqrt : n < (Nat.sqrt n + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
    have h2 : 2 * (Nat.sqrt n + 1) + 1 ≤ 2 ^ (Nat.log 2 (2 * Nat.sqrt n + 2) + 1) := by omega
    have h4nat : 4 * n + 1 ≤ 4 ^ (Nat.log 2 (2 * Nat.sqrt n + 2) + 1) := by
      have h4eq : 4 ^ (Nat.log 2 (2 * Nat.sqrt n + 2) + 1) =
          (2 ^ (Nat.log 2 (2 * Nat.sqrt n + 2) + 1)) ^ 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4eq]
      have hsq : (2 * (Nat.sqrt n + 1) + 1) ^ 2 ≤
          (2 ^ (Nat.log 2 (2 * Nat.sqrt n + 2) + 1)) ^ 2 := Nat.pow_le_pow_left h2 2
      nlinarith
    rw [← hn_eq]
    exact_mod_cast h4nat

theorem scaleExp_mem_voronoi {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    (B : Matrix (Fin r) (Fin k) ℤ) (x : Vec r) :
    inScaledVoronoi D B ((2 : ℤ) ^ (scaleExp D x)) x :=
  mem_pow_two_voronoi hD (by linarith [scaleExp_pow_ge hD x])

theorem scaleExp_le_log {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : Vec r) :
    scaleExp D x ≤ Nat.log 2 ((normSqD D x).toNat + 1) + 4 := by
  unfold scaleExp
  set n := (normSqD D x).toNat
  dsimp only
  split_ifs with h0
  · omega
  · have hsq_le : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    have hle : 2 * Nat.sqrt n + 2 ≤ 4 * (n + 1) := by omega
    have hlog1 : Nat.log 2 (2 * Nat.sqrt n + 2) ≤ Nat.log 2 (4 * (n + 1)) :=
      Nat.log_mono_right hle
    have h4 : 4 * (n + 1) = (n + 1) * 2 * 2 := by ring
    have hlog2 : Nat.log 2 (4 * (n + 1)) ≤ Nat.log 2 (n + 1) + 2 := by
      rw [h4, Nat.log_mul_base (by norm_num) (by omega),
        Nat.log_mul_base (by norm_num) (by omega)]
    omega

/-- One scaling stage: descend from `2^{s+1} 𝒱(L₀) = 2 𝒱(2^s L₀)` to `2^s 𝒱(L₀) = 𝒱(2^s L₀)`
using the scaled Voronoi list `2^s • A` in at most `3^k` greedy steps. -/
def cvpScale {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r))
    (s : ℕ) (x : Vec r) : Vec r :=
  let scale : ℤ := (2 : ℤ) ^ s
  cvpLoop D (A.map (fun v => scale • v)) (3 ^ k) x

/-- One scaling stage returning `(result, steps_taken)`. -/
def cvpScaleWithSteps {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r))
    (s : ℕ) (x : Vec r) : Vec r × ℕ :=
  let scale : ℤ := (2 : ℤ) ^ s
  cvpLoopWithSteps D (A.map (fun v => scale • v)) (3 ^ k) x

/-- Multi-scale Voronoi descent from `2^j 𝒱(L₀)` down to `𝒱(L₀)`. -/
def cvpDescend {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r)) :
    ℕ → Vec r → Vec r
  | 0, x => x
  | j + 1, x => cvpDescend D k A j (cvpScale D k A j x)

/-- Multi-scale Voronoi descent returning `(result, total_steps)`. -/
def cvpDescendWithSteps {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r)) :
    ℕ → Vec r → Vec r × ℕ
  | 0, x => (x, 0)
  | j + 1, x =>
    let r1 := cvpScaleWithSteps D k A j x
    let r2 := cvpDescendWithSteps D k A j r1.1
    (r2.1, r1.2 + r2.2)

/-- **Exact computable Voronoi-cell CVP (`gaussian.tex` lines 54–56):**
returns a shortest vector `y ∈ x + L₀` (so `x - y ∈ L₀` is a closest lattice vector to `x`). -/
def cvp {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r)) (x : Vec r) : Vec r :=
  cvpDescend D k A (scaleExp D x) x

/-- Exact computable Voronoi-cell CVP returning `(shortest_coset_vec, total_greedy_steps)`. -/
def cvpWithSteps {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r)) (x : Vec r) :
    Vec r × ℕ :=
  cvpDescendWithSteps D k A (scaleExp D x) x

theorem cvpDescend_spec {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ}
    {A : List (Vec r)} (hA : IsVoronoiList D B A)
    (j : ℕ) (x : Vec r) (hx : inScaledVoronoi D B ((2 : ℤ) ^ j) x) :
    let res := cvpDescendWithSteps D k A j x
    res.1 = cvpDescend D k A j x ∧
    inLattice B (x - res.1) ∧
    inVoronoi D B res.1 ∧
    normSqD D res.1 ≤ normSqD D x ∧
    res.2 ≤ j * 3 ^ k := by
  induction j generalizing x with
  | zero =>
    simp only [cvpDescendWithSteps, cvpDescend, pow_zero, zero_mul] at hx ⊢
    exact ⟨trivial, by simpa using (inLattice_zero (B := B)),
      inVoronoi_iff_scaled_one.mpr hx, le_rfl, le_rfl⟩
  | succ j ih =>
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
    have h2ne : (2 : ℤ) ^ j ≠ 0 := h2pos.ne'
    have hx_scaled : inScaledVoronoi D (((2 : ℤ) ^ j) • B) 2 x := by
      rw [inScaledVoronoi_lattice_scale h2pos]
      simpa only [pow_succ'] using hx
    have hA_scaled : IsVoronoiList D (((2 : ℤ) ^ j) • B) (A.map (fun v => ((2 : ℤ) ^ j) • v)) :=
      hA.scale h2ne
    obtain ⟨hfst1, hlat1, hvor1, hns1, hsteps1⟩ :=
      cvpLoop_terminates hD hA_scaled hx_scaled
    have hlat1_B : inLattice B (x - (cvpScaleWithSteps D k A j x).1) :=
      inScaledLattice_sub_inLattice ((inScaledLattice_iff_smul ((2 : ℤ) ^ j) _).mpr hlat1)
    have hx'_vor : inScaledVoronoi D B ((2 : ℤ) ^ j) (cvpScaleWithSteps D k A j x).1 := by
      have h1 : inScaledVoronoi D (((2 : ℤ) ^ j) • B) 1 (cvpScaleWithSteps D k A j x).1 :=
        inVoronoi_iff_scaled_one.mp hvor1
      rw [inScaledVoronoi_lattice_scale h2pos, one_mul] at h1
      exact h1
    obtain ⟨hfst2, hlat2, hvor2, hns2, hsteps2⟩ := ih _ hx'_vor
    simp only [cvpDescendWithSteps, cvpDescend]
    refine ⟨?_, ?_, hvor2, hns2.trans hns1, ?_⟩
    · rw [hfst2]
      exact congrArg (cvpDescend D k A j) hfst1
    · have heq : x - (cvpDescendWithSteps D k A j (cvpScaleWithSteps D k A j x).1).1 =
          (x - (cvpScaleWithSteps D k A j x).1) +
          ((cvpScaleWithSteps D k A j x).1 -
            (cvpDescendWithSteps D k A j (cvpScaleWithSteps D k A j x).1).1) := by
        ext i; simp
      rw [heq]
      exact inLattice_add hlat1_B hlat2
    · calc (cvpScaleWithSteps D k A j x).2 +
            (cvpDescendWithSteps D k A j (cvpScaleWithSteps D k A j x).1).2
          ≤ 3 ^ k + j * 3 ^ k := Nat.add_le_add hsteps1.le hsteps2
        _ = (j + 1) * 3 ^ k := by ring

/-- **Main exact CVP correctness and step-count bound (`gaussian.tex` lines 54–56, 67):**
For any target `x ∈ ℤ^r`, `cvp D k A x` returns an exact shortest vector in `x + L₀`
using at most `scaleExp D x * 3^k ≤ (log₂(‖x‖_D² + 1) + 4) * 3^k` greedy steps. -/
theorem cvp_spec {r k : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {B : Matrix (Fin r) (Fin k) ℤ}
    {A : List (Vec r)} (hA : IsVoronoiList D B A) (x : Vec r) :
    let res := cvpWithSteps D k A x
    res.1 = cvp D k A x ∧
    inLattice B (x - res.1) ∧
    inVoronoi D B res.1 ∧
    (∀ w, inLattice B w → normSqD D res.1 ≤ normSqD D (x - w)) ∧
    normSqD D res.1 ≤ normSqD D x ∧
    res.2 ≤ scaleExp D x * 3 ^ k ∧
    res.2 ≤ (Nat.log 2 ((normSqD D x).toNat + 1) + 4) * 3 ^ k := by
  obtain ⟨hfst, hlat, hvor, hns, hsteps⟩ :=
    cvpDescend_spec hD hA (scaleExp D x) x (scaleExp_mem_voronoi hD B x)
  refine ⟨hfst, hlat, hvor, ?_, hns, hsteps, ?_⟩
  · intro w hw
    have hu : inLattice B (w - (x - (cvpWithSteps D k A x).1)) := inLattice_sub hw hlat
    have hmin : normSqD D (cvpWithSteps D k A x).1 ≤
        normSqD D ((cvpWithSteps D k A x).1 - (w - (x - (cvpWithSteps D k A x).1))) :=
      (inVoronoi_iff_shortest hD).mp hvor _ hu
    have heq : (cvpWithSteps D k A x).1 - (w - (x - (cvpWithSteps D k A x).1)) = x - w := by
      ext i; simp; ring
    rwa [heq] at hmin
  · exact hsteps.trans (Nat.mul_le_mul_right (3 ^ k) (scaleExp_le_log D x))

/-! ## Section 5: Cholesky Factorization and LLL Preprocessing (`gaussian.tex` line 58) -/

/-- Integral Gram matrix `Bᵀ D B` of a full-rank basis `B` in metric `D`. -/
def gramMat {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Bᵀ * D * B

/-- Rational Gram matrix `Bᵀ D B` as a `DLog.RationalGeometry.QMat r`. -/
def gramQMat {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) : DLog.RationalGeometry.QMat r :=
  (gramMat D B).map (Int.cast : ℤ → ℚ)

/-- Symmetric positive-definite predicate for rational matrices. -/
private structure RatPD {n : ℕ} (G : DLog.RationalGeometry.QMat n) : Prop where
  symm : G.IsSymm
  pos : ∀ x : QVec n, x ≠ 0 → 0 < dotProduct x (G *ᵥ x)

/-- Cholesky / upper-triangular factorization of any symmetric positive-definite rational matrix
by induction on dimension via rational Schur complement. -/
private theorem ratPD_cholesky :
    ∀ {n : ℕ} {G : DLog.RationalGeometry.QMat n}, RatPD G →
      ∃ R : DLog.Triangular.Mat n, DLog.Triangular.Positive R ∧
        DLog.RationalGeometry.castMatrix G = Rᵀ * R
  | 0, _, _ =>
    ⟨0, ⟨fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩, by ext i; exact Fin.elim0 i⟩
  | n + 1, G, hG => by
    let e0 : QVec (n + 1) := Matrix.vecCons 1 0
    have he0 : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [e0] at this
    have ha_pos : (0 : ℚ) < G 0 0 := by
      have hpos := hG.pos e0 he0
      have hval : dotProduct e0 (G *ᵥ e0) = G 0 0 := by
        simp [e0, dotProduct, mulVec, Fin.sum_univ_succ]
      rwa [hval] at hpos
    have ha_ne : G 0 0 ≠ 0 := ha_pos.ne'
    let a : ℚ := G 0 0
    let u : Fin n → ℚ := fun j => G 0 j.succ / a
    let S : DLog.RationalGeometry.QMat n :=
      Matrix.of fun i j => G i.succ j.succ - G i.succ 0 * u j
    have hS_symm : S.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, S, Matrix.of_apply, u]
      have h1 : G j.succ i.succ = G i.succ j.succ := hG.symm.apply i.succ j.succ
      have h2 : G j.succ 0 = G 0 j.succ := hG.symm.apply 0 j.succ
      have h3 : G 0 i.succ = G i.succ 0 := hG.symm.apply i.succ 0
      rw [h1, h2, h3]
      ring
    have hS_pos : ∀ y : QVec n, y ≠ 0 → 0 < dotProduct y (S *ᵥ y) := by
      intro y hy
      let x0 : ℚ := -(∑ j : Fin n, u j * y j)
      let x : QVec (n + 1) := Matrix.vecCons x0 y
      have hx_ne : x ≠ 0 := by
        intro h0
        apply hy
        ext j
        exact congrFun h0 j.succ
      have hx_pos := hG.pos x hx_ne
      have hsym_col : ∀ i : Fin n, G i.succ 0 = a * u i := by
        intro i
        have h1 : G i.succ 0 = G 0 i.succ := hG.symm.apply 0 i.succ
        simp only [u, a]
        rw [h1, mul_div_cancel₀ _ ha_ne]
      have hsym_row : ∀ j : Fin n, G 0 j.succ = a * u j := by
        intro j
        simp only [u, a]
        rw [mul_div_cancel₀ _ ha_ne]
      have hquad : dotProduct x (G *ᵥ x) = dotProduct y (S *ᵥ y) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_succ, x, Matrix.cons_val_zero,
          Matrix.cons_val_succ]
        have hrow0 : G 0 0 * x0 + ∑ j : Fin n, G 0 j.succ * y j = 0 := by
          simp_rw [hsym_row, mul_assoc, ← Finset.mul_sum]
          change a * x0 + a * ∑ j : Fin n, u j * y j = 0
          simp only [x0]
          ring
        rw [hrow0, mul_zero, zero_add]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        simp only [S, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, hsym_col i]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        simp only [x0]
        ring
      rwa [← hquad]
    obtain ⟨R', hR'_pos, hR'_gram⟩ := ratPD_cholesky ⟨hS_symm, hS_pos⟩
    have haR_pos : (0 : ℝ) < (a : ℝ) := Rat.cast_pos.mpr ha_pos
    let s : ℝ := Real.sqrt (a : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr haR_pos
    have hs_sq : s * s = (a : ℝ) := Real.mul_self_sqrt haR_pos.le
    let R : DLog.Triangular.Mat (n + 1) :=
      Matrix.of (Matrix.vecCons (Matrix.vecCons s (fun j => s * (u j : ℝ)))
        (fun i => Matrix.vecCons 0 (R' i)))
    refine ⟨R, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero => exact (Fin.not_lt_zero j hij).elim
      | succ i =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact hR'_pos.upper (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => exact hs_pos
      | succ i => exact hR'_pos.diag i
    · ext i j
      simp only [DLog.RationalGeometry.castMatrix, Matrix.map_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_succ]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
            zero_mul, Finset.sum_const_zero, add_zero]
          exact hs_sq.symm
        | succ j =>
          simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
            zero_mul, Finset.sum_const_zero, add_zero]
          have : s * (s * (u j : ℝ)) = (s * s) * (u j : ℝ) := by ring
          rw [this, hs_sq]
          simp only [u, a, Rat.cast_div]
          rw [mul_div_cancel₀ _ (Rat.cast_ne_zero.mpr ha_ne)]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
            mul_zero, Finset.sum_const_zero, add_zero]
          have : s * (u i : ℝ) * s = (s * s) * (u i : ℝ) := by ring
          rw [this, hs_sq]
          have hsym : G i.succ 0 = G 0 i.succ := hG.symm.apply 0 i.succ
          rw [hsym]
          simp only [u, a, Rat.cast_div]
          rw [mul_div_cancel₀ _ (Rat.cast_ne_zero.mpr ha_ne)]
        | succ j =>
          simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
          have hS_ij : ((S i j : ℚ) : ℝ) = ∑ k : Fin n, R' k i * R' k j := by
            have := congrArg (fun M : DLog.Triangular.Mat n => M i j) hR'_gram
            simpa only [DLog.RationalGeometry.castMatrix, Matrix.map_apply, Matrix.mul_apply,
              Matrix.transpose_apply] using this
          rw [← hS_ij]
          simp only [S, Matrix.of_apply, Rat.cast_sub, Rat.cast_mul]
          have hsym : G i.succ 0 = G 0 i.succ := hG.symm.apply 0 i.succ
          have hmul : s * (u i : ℝ) * (s * (u j : ℝ)) = (s * s) * (u i : ℝ) * (u j : ℝ) := by ring
          rw [hmul, hs_sq, hsym]
          simp only [u, a, Rat.cast_div]
          rw [mul_div_cancel₀ _ (Rat.cast_ne_zero.mpr ha_ne)]
          ring

/-- Any integral positive-definite matrix `D` admits a positive upper-triangular Cholesky factor. -/
theorem intPD_cholesky {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D) :
    ∃ R : DLog.Triangular.Mat r, DLog.Triangular.Positive R ∧
      DLog.RationalGeometry.castMatrix (D.map (Int.cast : ℤ → ℚ)) = Rᵀ * R := by
  apply ratPD_cholesky
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.transpose_apply, hD.symm.apply i j]
  · intro x hx
    exact qNormSqD_pos hD hx

/-- The rational Gram matrix `Bᵀ D B` of a full-rank integral basis in an `IntPD` metric
satisfies `DLog.GramMatrix.Valid`. -/
theorem gramQMat_valid {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB : B.det ≠ 0) :
    DLog.GramMatrix.Valid (gramQMat D B) := by
  obtain ⟨R, hRpos, hRgram⟩ := intPD_cholesky hD
  let BR : DLog.Triangular.Mat r := B.map (Int.cast : ℤ → ℝ)
  have hBR_det : BR.det ≠ 0 := by
    change (B.map (Int.cast : ℤ → ℝ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hB
  refine ⟨R * BR, by rw [Matrix.det_mul]; exact mul_ne_zero hRpos.det_pos.ne' hBR_det, ?_⟩
  have hDcast : D.map (Int.cast : ℤ → ℝ) = Rᵀ * R := by
    rw [← hRgram]
    ext i j
    simp [DLog.RationalGeometry.castMatrix]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R BR, ← hDcast,
    ← Matrix.mul_assoc]
  ext i j
  simp only [gramQMat, gramMat, DLog.RationalGeometry.castMatrix, Matrix.map_apply,
    Matrix.mul_apply, Matrix.transpose_apply, BR]
  push_cast
  rfl

/-- Unimodular LLL basis transformation from `DLog.RationalLLL.lll` on `Bᵀ D B`. -/
def lllTransform {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  DLog.RationalLLL.lll (gramQMat D B)

/-- LLL-reduced integral basis `B' = B * lll(Bᵀ D B)` in metric `D`. -/
def lllBasis {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  B * lllTransform D B

theorem lllTransform_isUnit {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) :
    IsUnit (lllTransform D B) :=
  DLog.RationalLLL.lll_isUnit (gramQMat D B)

theorem lllBasis_det_ne_zero {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ} (hB : B.det ≠ 0) :
    (lllBasis D B).det ≠ 0 := by
  rw [lllBasis, Matrix.det_mul]
  exact mul_ne_zero hB ((Matrix.isUnit_iff_isUnit_det _).mp (lllTransform_isUnit D B)).ne_zero

theorem lllBasis_same_lattice {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) (w : Vec r) :
    inLattice (lllBasis D B) w ↔ inLattice B w := by
  obtain ⟨V, hUV⟩ := isUnit_iff_exists_inv.mp (lllTransform_isUnit D B)
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨lllTransform D B *ᵥ z, by rw [lllBasis, mulVec_mulVec]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨V *ᵥ z, by rw [lllBasis, mulVec_mulVec, Matrix.mul_assoc, hUV, Matrix.mul_one]⟩

theorem gramQMat_mul_right {r : ℕ} (D B U : Matrix (Fin r) (Fin r) ℤ) :
    gramQMat D (B * U) = DLog.GramMatrix.change (gramQMat D B) U := by
  simp only [DLog.GramMatrix.change, DLog.FastMatrix.tabulate_eq, gramQMat, gramMat,
    Matrix.transpose_mul]
  change (Uᵀ * Bᵀ * D * (B * U)).map (Int.castRingHom ℚ) =
    (U.map (Int.castRingHom ℚ))ᵀ *
      ((Bᵀ * D * B).map (Int.castRingHom ℚ)) * U.map (Int.castRingHom ℚ)
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.transpose_map]
  simp only [Matrix.mul_assoc]

/-- Lovász condition (`gaussian.tex` line 58): Gram–Schmidt squared lengths `h_i² = R_{i,i}²`
satisfy `h_{i+1}² ≥ h_i² / 2` (equivalently `h_i² ≤ 2 h_{i+1}²`). -/
def IsLovaszReduced {r : ℕ} (R : DLog.Triangular.Mat r) : Prop :=
  DLog.Triangular.Positive R ∧
  ∀ (i : ℕ) (h : i + 1 < r),
    (R ⟨i, by omega⟩ ⟨i, by omega⟩) ^ 2 ≤ 2 * (R ⟨i + 1, h⟩ ⟨i + 1, h⟩) ^ 2

private theorem sweep_none_lovasz :
    ∀ {n : ℕ} {G : DLog.RationalGeometry.QMat n} {R : DLog.Triangular.Mat n},
      DLog.Triangular.Positive R →
      DLog.RationalGeometry.castMatrix G = Rᵀ * R →
      (DLog.RationalLLL.sweep (3 / 4) G).violation = none →
      IsLovaszReduced R
  | 0, _, _, hR, _, _ => ⟨hR, fun i h => by omega⟩
  | 1, _, _, hR, _, _ => ⟨hR, fun i h => by omega⟩
  | n + 2, G, R, hR, hG, hterm => by
    have hg : DLog.GramMatrix.Valid G := ⟨R, hR.det_pos.ne', hG⟩
    obtain ⟨hpair, htail⟩ := DLog.RationalLLL.terminal_pair hg hterm
    let G' := DLog.RationalLLL.project G (DLog.RationalLLL.coefficients G)
    let R' : DLog.Triangular.Mat (n + 1) := R.submatrix Fin.succ Fin.succ
    have hR' : DLog.Triangular.Positive R' :=
      ⟨fun {_ _} hij => hR.upper (Fin.succ_lt_succ_iff.mpr hij), fun i => hR.diag i.succ⟩
    have hG' : DLog.RationalGeometry.castMatrix G' = R'ᵀ * R' :=
      DLog.RationalLLL.projected_gram hR hG
    have ih := sweep_none_lovasz hR' hG' htail
    refine ⟨hR, ?_⟩
    intro i hi
    cases i with
    | zero =>
      have h0 : (G 0 0 : ℝ) = (R 0 0) ^ 2 := by
        rw [sq]; exact DLog.RationalLLL.gram_first hR hG 0
      have h1 : (G' 0 0 : ℝ) = (R' 0 0) ^ 2 := by
        rw [sq]; exact DLog.RationalLLL.gram_first hR' hG' 0
      have hpairR : (G 0 0 : ℝ) ≤ 2 * (G' 0 0 : ℝ) := by exact_mod_cast hpair
      rw [h0, h1] at hpairR
      simpa only [R', Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.zero_eta, zero_add, Fin.mk_one] using hpairR
    | succ k =>
      have hk : k + 1 < n + 1 := by omega
      simpa only [R', Matrix.submatrix_apply, Fin.succ_mk] using ih.2 k hk

/-- **LLL preprocessing guarantee (`gaussian.tex` line 58):**
Applying `DLog.RationalLLL.lll` with parameter `3/4` to `Bᵀ D B` yields a unimodularly equivalent
basis `B' = lllBasis D B` whose Gram–Schmidt orthogonalization satisfies `h_{i+1}² ≥ h_i² / 2`. -/
theorem lllBasis_lovasz {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB : B.det ≠ 0) :
    ∃ R : DLog.Triangular.Mat r,
      IsLovaszReduced R ∧
      DLog.RationalGeometry.castMatrix (gramQMat D (lllBasis D B)) = Rᵀ * R := by
  have hg : DLog.GramMatrix.Valid (gramQMat D B) := gramQMat_valid hD hB
  obtain ⟨N, hN, hterm, hout, _⟩ := DLog.RationalLLL.lll_terminal hg
  let G₁ := DLog.GramMatrix.change (gramQMat D B) N
  have hg₁ : DLog.GramMatrix.Valid G₁ := hg.change hN
  obtain ⟨F₁, hF₁, hG₁⟩ := hg₁
  obtain ⟨U₁, hU₁, hR₁⟩ := DLog.Triangular.triangularize hF₁
  let R₁ := U₁ * F₁
  have hG₁R : DLog.RationalGeometry.castMatrix G₁ = R₁ᵀ * R₁ := by
    rw [hG₁, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᵀ, hU₁, Matrix.one_mul]
  have hlov₁ : IsLovaszReduced R₁ := sweep_none_lovasz hR₁ hG₁R hterm
  have hspec := DLog.RationalLLL.sizeReduce_spec hR₁ hG₁R
  let M := DLog.RationalLLL.sizeReduce G₁
  let R := R₁ * DLog.Realization.castMat M
  have hR_pos : DLog.Triangular.Positive R := hspec.1
  have hR_diag : ∀ i, R i i = R₁ i i := hspec.2.1
  refine ⟨R, ⟨hR_pos, fun i hi => by rw [hR_diag, hR_diag]; exact hlov₁.2 i hi⟩, ?_⟩
  have hMeq : DLog.RationalLLL.readTable (DLog.RationalLLL.sweep (3 / 4) G₁).cols = M := by
    simp only [M, DLog.RationalLLL.sizeReduce, DLog.FastMatrix.tabulate_eq]
  have hlll_eq : lllTransform D B = N * M := by
    rw [lllTransform, hout, hMeq]
  rw [lllBasis, gramQMat_mul_right, hlll_eq, DLog.ReductionSpec.change_mul,
    DLog.GramMatrix.cast_change, hG₁R]
  simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]

/-! ## Section 6: Prefix-List Construction (`gaussian.tex` line 58) & Complexity Bounds -/

/-- Prefix basis `B_m` consisting of the first `m ≤ r` columns of `B`. -/
def prefixBasis {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m : ℕ) (hm : m ≤ r) :
    Matrix (Fin r) (Fin m) ℤ :=
  B.submatrix id (Fin.castLE hm)

/-- Zero-pad a prefix coordinate vector `z : Fin m → ℤ` to `Vec r`. -/
def liftPrefix {r : ℕ} (m : ℕ) (z : Fin m → ℤ) : Vec r :=
  fun j => if h : j.val < m then z ⟨j.val, h⟩ else 0

theorem prefixBasis_full {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) :
    prefixBasis B r le_rfl = B := by
  ext i j; simp [prefixBasis]

theorem prefixBasis_mulVec_eq_lift {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) {m : ℕ} (hm : m ≤ r)
    (z : Fin m → ℤ) :
    prefixBasis B m hm *ᵥ z = B *ᵥ liftPrefix m z := by
  ext i
  simp only [prefixBasis, mulVec, dotProduct, Matrix.submatrix_apply, id_eq, liftPrefix]
  have hsplit : ∑ j : Fin r, B i j * (if h : j.val < m then z ⟨j.val, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m),
        B i j * (if h : j.val < m then z ⟨j.val, h⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  refine Finset.sum_nbij (fun j : Fin m => Fin.castLE hm j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    have hlt : j.val < m := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    simp [Fin.castLE, j.isLt]

/-- In Gram–Schmidt coordinates `R` (`Bᵀ D B = Rᵀ R`), the squared norm of `B *ᵥ z` is `‖R *ᵥ z‖₂²`. -/
theorem normSqD_eq_triangular_sum {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    {R : DLog.Triangular.Mat r}
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R) (z : Vec r) :
    (normSqD D (B *ᵥ z) : ℝ) = ∑ j : Fin r, (∑ t : Fin r, R j t * (z t : ℝ)) ^ 2 := by
  have h1 : normSqD D (B *ᵥ z) = dotProduct z (gramMat D B *ᵥ z) := by
    symm
    unfold normSqD innerD gramMat
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [h1]
  have h2 : ((dotProduct z (gramMat D B *ᵥ z) : ℤ) : ℝ) =
      dotProduct (fun i => (z i : ℝ)) ((DLog.RationalGeometry.castMatrix (gramQMat D B)) *ᵥ
        (fun i => (z i : ℝ))) := by
    simp only [dotProduct, mulVec, gramQMat, DLog.RationalGeometry.castMatrix, Matrix.map_apply]
    push_cast
    rfl
  rw [h2, hGR, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec, sq]

/-- For a prefix vector `z : Fin m → ℤ`, `‖B_m *ᵥ z‖_D² = ∑_{j < m} (∑_{j ≤ t < m} R_{j,t} z_t)²`. -/
theorem normSqD_prefix_eq_triangular_sum {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    {R : DLog.Triangular.Mat r} (hR : DLog.Triangular.Positive R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R)
    {m : ℕ} (hm : m ≤ r) (z : Fin m → ℤ) :
    (normSqD D (prefixBasis B m hm *ᵥ z) : ℝ) =
      ∑ j : Fin m, (∑ t : Fin m, R (Fin.castLE hm j) (Fin.castLE hm t) * (z t : ℝ)) ^ 2 := by
  rw [prefixBasis_mulVec_eq_lift B hm z, normSqD_eq_triangular_sum hGR (liftPrefix m z)]
  have hinner : ∀ j : Fin r,
      ∑ t : Fin r, R j t * ((liftPrefix m z t : ℤ) : ℝ) =
      ∑ t : Fin m, R j (Fin.castLE hm t) * (z t : ℝ) := by
    intro j
    simp only [liftPrefix]
    have hfilt : ∑ t : Fin r, R j t * ((if h : t.val < m then z ⟨t.val, h⟩ else 0 : ℤ) : ℝ) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < m),
          R j t * ((if h : t.val < m then z ⟨t.val, h⟩ else 0 : ℤ) : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun t : Fin m => Fin.castLE hm t) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro t ht
      exact ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro t _; simp [Fin.castLE, t.isLt]
  simp_rw [hinner]
  have hzero : ∀ j : Fin r, ¬ j.val < m →
      (∑ t : Fin m, R j (Fin.castLE hm t) * (z t : ℝ)) ^ 2 = 0 := by
    intro j hj
    have hsum0 : ∑ t : Fin m, R j (Fin.castLE hm t) * (z t : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have hlt : Fin.castLE hm t < j := by
        change t.val < j.val; omega
      have hup : R j (Fin.castLE hm t) = 0 := hR.upper hlt
      rw [hup, zero_mul]
    rw [hsum0]; ring
  have hfilt : ∑ j : Fin r, (∑ t : Fin m, R j (Fin.castLE hm t) * (z t : ℝ)) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < m),
        (∑ t : Fin m, R j (Fin.castLE hm t) * (z t : ℝ)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact hzero j hj
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun j : Fin m => Fin.castLE hm j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; rfl

/-- Geometric sum bound for Lovász-reduced Gram–Schmidt lengths (`gaussian.tex` line 58):
`∑_{j ≤ i} h_j² ≤ (2^{i+1} - 1) h_i²`. -/
theorem lovasz_prefix_sum_le {r : ℕ} {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R) :
    ∀ (i : ℕ) (hi : i < r),
      ∑ j : Fin (i + 1), (R ⟨j.val, by omega⟩ ⟨j.val, by omega⟩) ^ 2 ≤
        ((2 : ℝ) ^ (i + 1) - 1) * (R ⟨i, hi⟩ ⟨i, hi⟩) ^ 2
  | 0, hi => by
    rw [Fin.sum_univ_one]
    change (R ⟨0, hi⟩ ⟨0, hi⟩) ^ 2 ≤ ((2 : ℝ) ^ (0 + 1) - 1) * (R ⟨0, hi⟩ ⟨0, hi⟩) ^ 2
    norm_num
  | i + 1, hi => by
    have hi' : i < r := by omega
    have ih := lovasz_prefix_sum_le hR i hi'
    have hstep := hR.2 i hi
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (i + 1) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := one_le_pow₀ (by norm_num)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hpow_nn
    have hpow2 : ((2 : ℝ) ^ (i + 1) - 1) * (2 * (R ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) ^ 2) +
        (R ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) ^ 2 =
        ((2 : ℝ) ^ (i + 2) - 1) * (R ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) ^ 2 := by
      rw [pow_succ]; ring
    linarith

/-- Digit `{0, 1}` corresponding to a parity bit. -/
def digit (b : Bool) : ℤ := if b then 1 else 0

private theorem exists_parity_near (c : ℝ) (b : Bool) :
    ∃ z : ℤ, z % 2 = digit b ∧ |(z : ℝ) - c| ≤ 1 := by
  let d : ℤ := digit b
  let q : ℤ := round ((c - (d : ℝ)) / 2)
  refine ⟨2 * q + d, ?_, ?_⟩
  · cases b <;> simp [d, digit]
  · have hr := abs_sub_round ((c - (d : ℝ)) / 2)
    have heq : (((2 * q + d : ℤ) : ℝ) - c) = -(2 * ((c - (d : ℝ)) / 2 - (q : ℝ))) := by
      push_cast; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- **Back-substitution rounding bound (`gaussian.tex` line 58):**
For any parity pattern `ε : Fin (i+1) → Bool`, rounding from top coordinate down produces
a vector in `ε + 2 L_{i+1}` with squared norm at most `(2^{i+1} - 1) h_i²`. -/
theorem back_substitution_exists {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R)
    {i : ℕ} (hi : i < r) (ε : Fin (i + 1) → Bool) :
    ∃ z : Fin (i + 1) → ℤ,
      (∀ j : Fin (i + 1), z j % 2 = digit (ε j)) ∧
      (normSqD D (prefixBasis B (i + 1) hi *ᵥ z) : ℝ) ≤
        ((2 : ℝ) ^ (i + 1) - 1) * (R ⟨i, hi⟩ ⟨i, hi⟩) ^ 2 := by
  have hbuild : ∀ k : ℕ, k ≤ i + 1 →
      ∃ z : Fin (i + 1) → ℤ,
        (∀ j : Fin (i + 1), i + 1 - k ≤ j.val → z j % 2 = digit (ε j)) ∧
        (∀ j : Fin (i + 1), i + 1 - k ≤ j.val →
          |∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (z t : ℝ)| ≤
            R (Fin.castLE hi j) (Fin.castLE hi j)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun j hj => by omega, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz_par, hz_bd⟩ := ih (by omega)
      let j0 : Fin (i + 1) := ⟨i - k, by omega⟩
      let hdiag : ℝ := R (Fin.castLE hi j0) (Fin.castLE hi j0)
      have hdiag_pos : 0 < hdiag := hR.1.diag (Fin.castLE hi j0)
      let tailSum : ℝ :=
        ∑ t ∈ Finset.univ.filter (fun t : Fin (i + 1) => j0 < t),
          R (Fin.castLE hi j0) (Fin.castLE hi t) * (z t : ℝ)
      obtain ⟨z0, hz0_par, hz0_near⟩ := exists_parity_near (-tailSum / hdiag) (ε j0)
      let z' : Fin (i + 1) → ℤ := fun t => if t = j0 then z0 else z t
      refine ⟨z', ?_, ?_⟩
      · intro j hj
        by_cases hjj0 : j = j0
        · subst hjj0; simp [z', hz0_par]
        · have hjgt : i + 1 - k ≤ j.val := by
            have hne : j.val ≠ j0.val := fun h => hjj0 (Fin.ext h)
            simp only [j0] at hne
            omega
          simpa [z', hjj0] using hz_par j hjgt
      · intro j hj
        by_cases hjj0 : j = j0
        · subst hjj0
          have hdecomp :
              ∑ t : Fin (i + 1), R (Fin.castLE hi j0) (Fin.castLE hi t) * (z' t : ℝ) =
              hdiag * (z0 : ℝ) + tailSum := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            have hself : R (Fin.castLE hi j0) (Fin.castLE hi j0) * (z' j0 : ℝ) =
                hdiag * (z0 : ℝ) := by simp [z', hdiag]
            rw [hself]
            congr 1
            have hrest :
                ∑ t ∈ Finset.univ.erase j0,
                  R (Fin.castLE hi j0) (Fin.castLE hi t) * (z' t : ℝ) =
                ∑ t ∈ Finset.univ.filter (fun t : Fin (i + 1) => j0 < t),
                  R (Fin.castLE hi j0) (Fin.castLE hi t) * (z t : ℝ) := by
              rw [Finset.sum_filter]
              symm
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
              simp only [lt_irrefl, ↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun t ht => ?_
              have htne : t ≠ j0 := (Finset.mem_erase.mp ht).1
              by_cases hlt : j0 < t
              · simp [hlt, z', htne]
              · have hgt : t < j0 := lt_of_le_of_ne (not_lt.mp hlt) htne
                have hupper : R (Fin.castLE hi j0) (Fin.castLE hi t) = 0 :=
                  hR.1.upper (show Fin.castLE hi t < Fin.castLE hi j0 from hgt)
                simp [hlt, hupper]
            exact hrest
          rw [hdecomp]
          have hfac : hdiag * (z0 : ℝ) + tailSum = hdiag * ((z0 : ℝ) - (-tailSum / hdiag)) := by
            field_simp [hdiag_pos.ne']
            ring
          rw [hfac, abs_mul, abs_of_pos hdiag_pos]
          calc hdiag * |(z0 : ℝ) - (-tailSum / hdiag)| ≤ hdiag * 1 :=
                mul_le_mul_of_nonneg_left hz0_near hdiag_pos.le
            _ = hdiag := mul_one _
        · have hjgt : j0 < j := by
            have hne : j.val ≠ j0.val := fun h => hjj0 (Fin.ext h)
            change j0.val < j.val
            simp only [j0] at hne ⊢
            omega
          have hsame :
              ∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (z' t : ℝ) =
              ∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (z t : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases htj : t = j0
            · subst htj
              have hupper : R (Fin.castLE hi j) (Fin.castLE hi j0) = 0 :=
                hR.1.upper (show Fin.castLE hi j0 < Fin.castLE hi j from hjgt)
              simp [hupper]
            · simp [z', htj]
          rw [hsame]
          have hjge : i + 1 - k ≤ j.val := by
            have : j0.val < j.val := hjgt
            simp only [j0] at this
            omega
          exact hz_bd j hjge
  obtain ⟨z, hz_par, hz_bd⟩ := hbuild (i + 1) le_rfl
  refine ⟨z, fun j => hz_par j (by omega), ?_⟩
  rw [normSqD_prefix_eq_triangular_sum hR.1 hGR hi z]
  have hsq_le : ∀ j : Fin (i + 1),
      (∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (z t : ℝ)) ^ 2 ≤
      (R (Fin.castLE hi j) (Fin.castLE hi j)) ^ 2 := by
    intro j
    have h1 := hz_bd j (by omega)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j : Fin (i + 1),
          (∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (z t : ℝ)) ^ 2
      ≤ ∑ j : Fin (i + 1), (R (Fin.castLE hi j) (Fin.castLE hi j)) ^ 2 :=
        Finset.sum_le_sum fun j _ => hsq_le j
    _ ≤ ((2 : ℝ) ^ (i + 1) - 1) * (R ⟨i, hi⟩ ⟨i, hi⟩) ^ 2 :=
        lovasz_prefix_sum_le hR i hi

/-- **Last-coordinate bound for shortest parity coset representatives (`gaussian.tex` line 58):**
Any shortest vector `B_{i+1} *ᵥ z*` in `ε + 2 L_{i+1}` has last coordinate `k = z*_i` satisfying
`k² ≤ 2^{i+1} - 1`, hence `|k| ≤ ⌊√(2^{i+1} - 1)⌋`. -/
theorem shortest_coset_last_coord_bound {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R)
    {i : ℕ} (hi : i < r) (ε : Fin (i + 1) → Bool)
    {zStar : Fin (i + 1) → ℤ}
    (hmin : ∀ z : Fin (i + 1) → ℤ, (∀ j, z j % 2 = digit (ε j)) →
      normSqD D (prefixBasis B (i + 1) hi *ᵥ zStar) ≤
      normSqD D (prefixBasis B (i + 1) hi *ᵥ z)) :
    (zStar ⟨i, Nat.lt_succ_self i⟩) ^ 2 ≤ (2 : ℤ) ^ (i + 1) - 1 ∧
    (zStar ⟨i, Nat.lt_succ_self i⟩).natAbs ≤ Nat.sqrt (2 ^ (i + 1) - 1) := by
  obtain ⟨zBack, hzBack_par, hzBack_bd⟩ := back_substitution_exists hR hGR hi ε
  have hle_int := hmin zBack hzBack_par
  have hle_real : (normSqD D (prefixBasis B (i + 1) hi *ᵥ zStar) : ℝ) ≤
      ((2 : ℝ) ^ (i + 1) - 1) * (R ⟨i, hi⟩ ⟨i, hi⟩) ^ 2 :=
    le_trans (by exact_mod_cast hle_int) hzBack_bd
  rw [normSqD_prefix_eq_triangular_sum hR.1 hGR hi zStar] at hle_real
  let lastIdx : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hterm_le :
      (∑ t : Fin (i + 1), R (Fin.castLE hi lastIdx) (Fin.castLE hi t) * (zStar t : ℝ)) ^ 2 ≤
      ∑ j : Fin (i + 1),
        (∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (zStar t : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin (i + 1) =>
      (∑ t : Fin (i + 1), R (Fin.castLE hi j) (Fin.castLE hi t) * (zStar t : ℝ)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ lastIdx)
  have hlast_sum :
      ∑ t : Fin (i + 1), R (Fin.castLE hi lastIdx) (Fin.castLE hi t) * (zStar t : ℝ) =
      R ⟨i, hi⟩ ⟨i, hi⟩ * (zStar lastIdx : ℝ) := by
    rw [Finset.sum_eq_single lastIdx]
    · rfl
    · intro t _ htne
      have hlt : Fin.castLE hi t < Fin.castLE hi lastIdx := by
        change t.val < i
        have : t.val ≠ i := fun h => htne (Fin.ext h)
        omega
      have hup : R (Fin.castLE hi lastIdx) (Fin.castLE hi t) = 0 := hR.1.upper hlt
      rw [hup, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlast_sum, mul_pow] at hterm_le
  have hdiag_pos : 0 < (R ⟨i, hi⟩ ⟨i, hi⟩) ^ 2 := pow_pos (hR.1.diag ⟨i, hi⟩) 2
  have hsqR : ((zStar lastIdx : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (i + 1) - 1 := by
    have hmul := hterm_le.trans hle_real
    nlinarith
  have hsqZ : (zStar lastIdx) ^ 2 ≤ (2 : ℤ) ^ (i + 1) - 1 := by
    have : (((zStar lastIdx) ^ 2 : ℤ) : ℝ) ≤ (((2 : ℤ) ^ (i + 1) - 1 : ℤ) : ℝ) := by
      push_cast; exact hsqR
    exact_mod_cast this
  refine ⟨hsqZ, ?_⟩
  rw [Nat.le_sqrt]
  have hnat : (zStar lastIdx).natAbs ^ 2 ≤ 2 ^ (i + 1) - 1 := by
    have h1 : (((zStar lastIdx).natAbs ^ 2 : ℕ) : ℤ) = (zStar lastIdx) ^ 2 := by
      push_cast; exact sq_abs _
    have hge : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : ((2 ^ (i + 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 1) - 1 := by
      rw [Nat.cast_sub hge]; push_cast; rfl
    have h3 : (((zStar lastIdx).natAbs ^ 2 : ℕ) : ℤ) ≤ ((2 ^ (i + 1) - 1 : ℕ) : ℤ) := by
      rw [h1, h2]; exact hsqZ
    exact_mod_cast h3
  simpa [sq] using hnat

/-! ### Computable Prefix-List Construction (`buildVoronoiList`) -/

/-- All `2^m` parity bit-patterns `Fin m → Bool`. -/
def parityPatterns : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (parityPatterns m).map (fun ε => Fin.snoc ε false) ++
    (parityPatterns m).map (fun ε => Fin.snoc ε true)

theorem parityPatterns_length (m : ℕ) : (parityPatterns m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [parityPatterns, ih, pow_succ]
    ring

theorem mem_parityPatterns {m : ℕ} (ε : Fin m → Bool) : ε ∈ parityPatterns m := by
  induction m with
  | zero =>
    simp only [parityPatterns, List.mem_singleton]
    ext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [parityPatterns, List.mem_append, List.mem_map]
    let ε' : Fin m → Bool := Fin.init ε
    have hmem : ε' ∈ parityPatterns m := ih ε'
    have hsnoc : Fin.snoc ε' (ε (Fin.last m)) = ε := Fin.snoc_init_self ε
    cases hb : ε (Fin.last m)
    · left
      exact ⟨ε', hmem, by rw [← hb, hsnoc]⟩
    · right
      exact ⟨ε', hmem, by rw [← hb, hsnoc]⟩

/-- Decidable check whether a parity pattern is identically `false`. -/
def isZeroParity {m : ℕ} (ε : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun j => !ε j)

theorem isZeroParity_eq_true_iff {m : ℕ} (ε : Fin m → Bool) :
    isZeroParity ε = true ↔ ∀ j : Fin m, ε j = false := by
  simp only [isZeroParity, List.all_eq_true, List.mem_finRange, Bool.not_eq_true', forall_const]

/-- All nonzero parity patterns `Fin m → Bool`. -/
def nonzeroParityPatterns (m : ℕ) : List (Fin m → Bool) :=
  (parityPatterns m).filter (fun ε => !isZeroParity ε)

theorem nonzeroParityPatterns_length_le (m : ℕ) :
    (nonzeroParityPatterns m).length ≤ 2 ^ m := by
  rw [nonzeroParityPatterns]
  exact (List.length_filter_le _ _).trans_eq (parityPatterns_length m)

theorem mem_nonzeroParityPatterns_iff {m : ℕ} (ε : Fin m → Bool) :
    ε ∈ nonzeroParityPatterns m ↔ ∃ j : Fin m, ε j = true := by
  simp only [nonzeroParityPatterns, List.mem_filter, mem_parityPatterns, true_and,
    Bool.not_eq_true']
  constructor
  · intro h
    by_contra hall
    have hfalse : ∀ j : Fin m, ε j = false := by
      intro j
      cases hj : ε j
      · rfl
      · exact (hall ⟨j, hj⟩).elim
    have := (isZeroParity_eq_true_iff ε).mpr hfalse
    rw [h] at this
    cases this
  · rintro ⟨j, hj⟩
    cases hz : isZeroParity ε
    · rfl
    · have := (isZeroParity_eq_true_iff ε).mp hz j
      rw [hj] at this
      cases this

/-- All integers `k ∈ [-K, K]` of prescribed parity `b`. -/
def parityRange (K : ℕ) (b : Bool) : List ℤ :=
  ((List.range (2 * K + 1)).map (fun t : ℕ => (t : ℤ) - (K : ℤ))).filter
    (fun k => decide (k % 2 = digit b))

theorem parityRange_length_le (K : ℕ) (b : Bool) :
    (parityRange K b).length ≤ 2 * K + 1 := by
  unfold parityRange
  exact (List.length_filter_le _ _).trans (by simp)

theorem mem_parityRange_iff {K : ℕ} {b : Bool} {k : ℤ} :
    k ∈ parityRange K b ↔ k.natAbs ≤ K ∧ k % 2 = digit b := by
  unfold parityRange
  rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
  simp only [List.mem_range]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hpar⟩
    exact ⟨by omega, hpar⟩
  · rintro ⟨habs, hpar⟩
    refine ⟨⟨(k + (K : ℤ)).toNat, by omega, by omega⟩, hpar⟩

theorem parityRange_nonempty {K : ℕ} (hK : 1 ≤ K) (b : Bool) :
    parityRange K b ≠ [] := by
  intro hempty
  have hmem : digit b ∈ parityRange K b := by
    rw [mem_parityRange_iff]
    cases b
    · simp [digit]
    · simp [digit, hK]
  rw [hempty] at hmem
  cases hmem

/-- Pick a vector minimizing `normSqD D` from a list (using `fallback` if empty). -/
def pickShortest {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (fallback : Vec r) :
    List (Vec r) → Vec r
  | [] => fallback
  | x :: xs =>
    xs.foldl (fun best y => if normSqD D y < normSqD D best then y else best) x

private theorem foldl_shortest_spec {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ)
    (xs : List (Vec r)) (acc : Vec r) :
    let res := xs.foldl (fun best y => if normSqD D y < normSqD D best then y else best) acc
    (res = acc ∨ res ∈ xs) ∧
    normSqD D res ≤ normSqD D acc ∧
    ∀ y ∈ xs, normSqD D res ≤ normSqD D y := by
  induction xs generalizing acc with
  | nil =>
    simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    let acc' := if normSqD D a < normSqD D acc then a else acc
    obtain ⟨hmem, hle_acc', hle_rest⟩ := ih acc'
    have hacc'_le_acc : normSqD D acc' ≤ normSqD D acc := by
      dsimp only [acc']; split_ifs <;> linarith
    have hacc'_le_a : normSqD D acc' ≤ normSqD D a := by
      dsimp only [acc']; split_ifs <;> linarith
    refine ⟨?_, hle_acc'.trans hacc'_le_acc, ?_⟩
    · rcases hmem with heq | hrest
      · change rest.foldl _ acc' = acc ∨ _
        rw [heq]
        by_cases hlt : normSqD D a < normSqD D acc
        · simp [acc', hlt]
        · simp [acc', hlt]
      · exact Or.inr (List.mem_cons_of_mem a hrest)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy_rest
      · exact hle_acc'.trans hacc'_le_a
      · exact hle_rest y hy_rest

theorem pickShortest_spec {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (fallback : Vec r)
    {xs : List (Vec r)} (hne : xs ≠ []) :
    pickShortest D fallback xs ∈ xs ∧
    ∀ y ∈ xs, normSqD D (pickShortest D fallback xs) ≤ normSqD D y := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest =>
    obtain ⟨hmem, hle_x, hle_rest⟩ := foldl_shortest_spec D rest x
    refine ⟨?_, ?_⟩
    · change rest.foldl _ x ∈ x :: rest
      rcases hmem with heq | hrest
      · rw [heq]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x hrest
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy_rest
      · exact hle_x
      · exact hle_rest y hy_rest

/-- Target vector `k b_i + ∑_{j < i} digit(ε_j) b_j` for enumerating the last coordinate `k`. -/
def cosetTarget {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (i : ℕ) (hi : i < r)
    (ε : Fin (i + 1) → Bool) (k : ℤ) : Vec r :=
  prefixBasis B (i + 1) hi *ᵥ (fun j => if j.val = i then k else digit (ε j))

/-- Compute a shortest representative of coset `ε + 2 L_{i+1}` by querying `cvp` on `2 L_i`
over all `|k| ≤ ⌊√(2^{i+1} - 1)⌋` of parity `ε_i`. -/
def buildCosetRep {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) (i : ℕ) (hi : i < r)
    (prev2 : List (Vec r)) (ε : Fin (i + 1) → Bool) : Vec r :=
  let K := Nat.sqrt (2 ^ (i + 1) - 1)
  let ks := parityRange K (ε ⟨i, Nat.lt_succ_self i⟩)
  let candidates := ks.map (fun k => cvp D i prev2 (cosetTarget B i hi ε k))
  pickShortest D (cosetTarget B i hi ε (digit (ε ⟨i, Nat.lt_succ_self i⟩))) candidates

/-- Build the Voronoi list `𝒜_{i+1}` for `L_{i+1}` from the Voronoi list `𝒜_i` for `L_i`. -/
def buildNextVoronoiList {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) (i : ℕ) (hi : i < r)
    (prev : List (Vec r)) : List (Vec r) :=
  let prev2 := prev.map (fun v => (2 : ℤ) • v)
  (nonzeroParityPatterns (i + 1)).flatMap fun ε =>
    let w := buildCosetRep D B i hi prev2 ε
    [w, -w]

/-- Iteratively construct the Voronoi list for prefix lattice `L_m` (`m ≤ r`). -/
def buildVoronoiPrefix {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) :
    (m : ℕ) → m ≤ r → List (Vec r)
  | 0, _ => []
  | i + 1, hi => buildNextVoronoiList D B i hi (buildVoronoiPrefix D B i (Nat.le_of_succ_le hi))

/-- **Exact computable Voronoi-list construction (`gaussian.tex` line 58):**
builds a valid Voronoi list `𝒜` for `L₀ = B · ℤ^r` from an LLL-reduced basis `B`. -/
def buildVoronoiList {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) : List (Vec r) :=
  buildVoronoiPrefix D B r le_rfl

/-- **Full preprocessing (`gaussian.tex` line 58):**
applies exact rational LLL (`3/4`) to `Bᵀ D B`, then builds the Voronoi list `𝒜` for `L₀`. -/
def preprocessVoronoi {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin r) (Fin r) ℤ × List (Vec r) :=
  let B' := lllBasis D B
  (B', buildVoronoiList D B')

private theorem cosetTarget_sub_prefix {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    {i : ℕ} (hi : i < r) (ε : Fin (i + 1) → Bool) (k : ℤ)
    (z : Fin i → ℤ) :
    cosetTarget B i hi ε k - ((2 : ℤ) • prefixBasis B i (Nat.le_of_succ_le hi)) *ᵥ z =
      prefixBasis B (i + 1) hi *ᵥ
        (fun j => if h : j.val < i then digit (ε j) - 2 * z ⟨j.val, h⟩ else k) := by
  have hi' : i ≤ r := Nat.le_of_succ_le hi
  rw [cosetTarget, smul_mulVec, ← mulVec_smul, prefixBasis_mulVec_eq_lift B hi,
    prefixBasis_mulVec_eq_lift B hi', prefixBasis_mulVec_eq_lift B hi, ← mulVec_sub]
  congr 1
  ext t
  simp only [liftPrefix, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : t.val < i
  · have h2 : t.val < i + 1 := by omega
    have hne : t.val ≠ i := by omega
    simp [h1, h2, hne]
  · by_cases h2 : t.val < i + 1
    · have heq : t.val = i := by omega
      simp [heq]
    · simp [h1, h2]

private theorem prefix_coset_decompose {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    {i : ℕ} (hi : i < r) (ε : Fin (i + 1) → Bool) (z : Fin (i + 1) → ℤ)
    (hpar : ∀ j : Fin (i + 1), z j % 2 = digit (ε j)) :
    let k := z ⟨i, Nat.lt_succ_self i⟩
    inLattice ((2 : ℤ) • prefixBasis B i (Nat.le_of_succ_le hi))
      (cosetTarget B i hi ε k - prefixBasis B (i + 1) hi *ᵥ z) := by
  intro k
  let q : Fin i → ℤ := fun j => (digit (ε ⟨j.val, by omega⟩) - z ⟨j.val, by omega⟩) / 2
  refine ⟨q, ?_⟩
  have hi' : i ≤ r := Nat.le_of_succ_le hi
  rw [cosetTarget, smul_mulVec, ← mulVec_smul, prefixBasis_mulVec_eq_lift B hi',
    prefixBasis_mulVec_eq_lift B hi, prefixBasis_mulVec_eq_lift B hi, ← mulVec_sub]
  congr 1
  ext t
  simp only [liftPrefix, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : t.val < i
  · have h2 : t.val < i + 1 := by omega
    have hne : t.val ≠ i := by omega
    simp only [h1, h2, hne, ↓reduceDIte, ↓reduceIte, q]
    have hp := hpar ⟨t.val, h2⟩
    omega
  · by_cases h2 : t.val < i + 1
    · have heq : t.val = i := by omega
      simp only [heq, lt_irrefl, ↓reduceDIte, Nat.lt_succ_self, ↓reduceIte, k, sub_self]
    · simp [h1, h2]

private theorem buildCosetRep_spec {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R)
    {i : ℕ} (hi : i < r) {prev : List (Vec r)}
    (hprev : IsVoronoiList D (prefixBasis B i (Nat.le_of_succ_le hi)) prev)
    (ε : Fin (i + 1) → Bool) :
    let w := buildCosetRep D B i hi (prev.map (fun v => (2 : ℤ) • v)) ε
    (∃ z : Fin (i + 1) → ℤ,
      (∀ j, z j % 2 = digit (ε j)) ∧ prefixBasis B (i + 1) hi *ᵥ z = w) ∧
    (∀ z : Fin (i + 1) → ℤ, (∀ j, z j % 2 = digit (ε j)) →
      normSqD D w ≤ normSqD D (prefixBasis B (i + 1) hi *ᵥ z)) := by
  let prev2 := prev.map (fun v => (2 : ℤ) • v)
  have hprev2 : IsVoronoiList D ((2 : ℤ) • prefixBasis B i (Nat.le_of_succ_le hi)) prev2 :=
    hprev.scale (by norm_num)
  let K := Nat.sqrt (2 ^ (i + 1) - 1)
  have hK1 : 1 ≤ K := by
    rw [Nat.le_sqrt]
    have : 2 ≤ 2 ^ (i + 1) := by
      have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]; omega
    omega
  let b := ε ⟨i, Nat.lt_succ_self i⟩
  let ks := parityRange K b
  have hks_ne : ks ≠ [] := parityRange_nonempty hK1 b
  let candidates := ks.map (fun k => cvp D i prev2 (cosetTarget B i hi ε k))
  have hcand_ne : candidates ≠ [] := by
    intro h0; exact hks_ne (List.map_eq_nil_iff.mp h0)
  obtain ⟨hw_mem, hw_min⟩ :=
    pickShortest_spec D (cosetTarget B i hi ε (digit b)) hcand_ne
  change buildCosetRep D B i hi prev2 ε ∈ candidates at hw_mem
  rcases List.mem_map.mp hw_mem with ⟨k0, hk0_mem, hk0_eq⟩
  obtain ⟨_, hk0_par⟩ := mem_parityRange_iff.mp hk0_mem
  have hcvp0 := cvp_spec hD hprev2 (cosetTarget B i hi ε k0)
  refine ⟨?_, ?_⟩
  · -- `w` has the required parity `ε`
    rcases hcvp0.2.1 with ⟨q, hq⟩
    have hweq : buildCosetRep D B i hi prev2 ε =
        cosetTarget B i hi ε k0 - ((2 : ℤ) • prefixBasis B i (Nat.le_of_succ_le hi)) *ᵥ q := by
      rw [← hk0_eq, ← hcvp0.1, hq]
      ext t; simp
    rw [hweq, cosetTarget_sub_prefix]
    refine ⟨fun j => if h : j.val < i then digit (ε j) - 2 * q ⟨j.val, h⟩ else k0, ?_, rfl⟩
    intro j
    by_cases hj : j.val < i
    · simp only [hj, ↓reduceDIte]
      cases ε j <;> simp [digit]
    · have hji : j = ⟨i, Nat.lt_succ_self i⟩ := by
        apply Fin.ext
        dsimp only
        have hjlt : j.val < i + 1 := j.isLt
        omega
      subst hji
      simp only [lt_irrefl, ↓reduceDIte]
      exact hk0_par
  · -- `w` minimizes `normSqD D` over ALL vectors in coset `ε + 2 L_{i+1}`
    -- Pick a global minimizer `zStar` in coset `ε` via `Nat.find` on squared norms
    have hex_n : ∃ n : ℕ, ∃ z : Fin (i + 1) → ℤ,
        (∀ j, z j % 2 = digit (ε j)) ∧ (normSqD D (prefixBasis B (i + 1) hi *ᵥ z)).toNat = n :=
      ⟨(normSqD D (prefixBasis B (i + 1) hi *ᵥ (fun j => digit (ε j)))).toNat,
        fun j => digit (ε j),
        fun j => by cases h : ε j <;> simp [digit, h], rfl⟩
    classical
    let nMin := Nat.find hex_n
    obtain ⟨zStar, hzStar_par, hzStar_n⟩ := Nat.find_spec hex_n
    have hzStar_min : ∀ z : Fin (i + 1) → ℤ, (∀ j, z j % 2 = digit (ε j)) →
        normSqD D (prefixBasis B (i + 1) hi *ᵥ zStar) ≤
        normSqD D (prefixBasis B (i + 1) hi *ᵥ z) := by
      intro z hz
      have hle_nat : nMin ≤ (normSqD D (prefixBasis B (i + 1) hi *ᵥ z)).toNat :=
        Nat.find_min' hex_n ⟨z, hz, rfl⟩
      have hnn1 := normSqD_nonneg hD (prefixBasis B (i + 1) hi *ᵥ zStar)
      have hnn2 := normSqD_nonneg hD (prefixBasis B (i + 1) hi *ᵥ z)
      omega
    obtain ⟨_, hlast_le⟩ := shortest_coset_last_coord_bound hR hGR hi ε hzStar_min
    let kStar := zStar ⟨i, Nat.lt_succ_self i⟩
    have hkStar_mem : kStar ∈ ks :=
      mem_parityRange_iff.mpr ⟨hlast_le, hzStar_par ⟨i, Nat.lt_succ_self i⟩⟩
    have hcand_kStar : cvp D i prev2 (cosetTarget B i hi ε kStar) ∈ candidates :=
      List.mem_map.mpr ⟨kStar, hkStar_mem, rfl⟩
    have hw_le_cand := hw_min _ hcand_kStar
    have hcvp_star := cvp_spec hD hprev2 (cosetTarget B i hi ε kStar)
    have hdecomp := prefix_coset_decompose B hi ε zStar hzStar_par
    have hcand_le_star :
        normSqD D (cvp D i prev2 (cosetTarget B i hi ε kStar)) ≤
        normSqD D (prefixBasis B (i + 1) hi *ᵥ zStar) := by
      rw [← hcvp_star.1]
      have h1 := hcvp_star.2.2.2.1 _ hdecomp
      have heq : cosetTarget B i hi ε kStar -
          (cosetTarget B i hi ε kStar - prefixBasis B (i + 1) hi *ᵥ zStar) =
          prefixBasis B (i + 1) hi *ᵥ zStar := by ext t; simp
      rwa [heq] at h1
    intro z hz
    exact hw_le_cand.trans (hcand_le_star.trans (hzStar_min z hz))

/-- **Prefix-list correctness & size bound (`gaussian.tex` line 58):**
For every `m ≤ r`, `buildVoronoiPrefix D B m hm` is a valid Voronoi list for `L_m`
with length at most `2^{m+1}`. -/
theorem buildVoronoiPrefix_spec {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB : B.det ≠ 0)
    {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R) :
    ∀ (m : ℕ) (hm : m ≤ r),
      IsVoronoiList D (prefixBasis B m hm) (buildVoronoiPrefix D B m hm) ∧
      (buildVoronoiPrefix D B m hm).length ≤ 2 ^ (m + 1)
  | 0, _ => by
    refine ⟨⟨by simp [buildVoronoiPrefix], by simp [buildVoronoiPrefix],
      by simp [buildVoronoiPrefix], ?_⟩, by simp [buildVoronoiPrefix]⟩
    intro w ⟨z, hz⟩ hnot2
    exfalso
    apply hnot2
    refine ⟨0, inLattice_zero, ?_⟩
    rw [← hz, smul_zero]
    ext i
    simp [mulVec, dotProduct]
  | i + 1, hi => by
    have hi' : i ≤ r := Nat.le_of_succ_le hi
    obtain ⟨hprev, _⟩ := buildVoronoiPrefix_spec hD hB hR hGR i hi'
    let prev := buildVoronoiPrefix D B i hi'
    let prev2 := prev.map (fun v => (2 : ℤ) • v)
    have hfull : FullColRank (prefixBasis B (i + 1) hi) := by
      intro z₁ z₂ h
      have hlift : liftPrefix (r := r) (i + 1) z₁ = liftPrefix (r := r) (i + 1) z₂ := by
        apply fullColRank_of_det_ne_zero hB
        rw [← prefixBasis_mulVec_eq_lift B hi, ← prefixBasis_mulVec_eq_lift B hi]
        exact h
      ext j
      have hj := congrFun hlift (Fin.castLE hi j)
      simpa [liftPrefix, Fin.castLE, j.isLt] using hj
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · -- `mem_lattice`
      intro v hv
      simp only [buildVoronoiPrefix, buildNextVoronoiList, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with ⟨ε, _, rfl | rfl⟩
      · obtain ⟨⟨z, _, hz⟩, _⟩ := buildCosetRep_spec hD hR hGR hi hprev ε
        exact ⟨z, hz⟩
      · obtain ⟨⟨z, _, hz⟩, _⟩ := buildCosetRep_spec hD hR hGR hi hprev ε
        exact inLattice_neg ⟨z, hz⟩
    · -- `ne_zero`
      intro v hv hv0
      simp only [buildVoronoiPrefix, buildNextVoronoiList, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with ⟨ε, hε_mem, heq | heq⟩
      · obtain ⟨j, hj⟩ := (mem_nonzeroParityPatterns_iff ε).mp hε_mem
        obtain ⟨⟨z, hz_par, hz_eq⟩, _⟩ := buildCosetRep_spec hD hR hGR hi hprev ε
        have hz0 : z = 0 := hfull (by rw [hz_eq, ← heq, hv0, mulVec_zero])
        have hparj := hz_par j
        rw [hz0, hj] at hparj
        simp [digit] at hparj
      · obtain ⟨j, hj⟩ := (mem_nonzeroParityPatterns_iff ε).mp hε_mem
        obtain ⟨⟨z, hz_par, hz_eq⟩, _⟩ := buildCosetRep_spec hD hR hGR hi hprev ε
        have hw0 : buildCosetRep D B i hi prev2 ε = 0 := by
          have : -buildCosetRep D B i hi prev2 ε = 0 := heq.symm.trans hv0
          exact neg_eq_zero.mp this
        have hz0 : z = 0 := hfull (by rw [hz_eq, hw0, mulVec_zero])
        have hparj := hz_par j
        rw [hz0, hj] at hparj
        simp [digit] at hparj
    · -- `neg_closed`
      intro v hv
      simp only [buildVoronoiPrefix, buildNextVoronoiList, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hv ⊢
      rcases hv with ⟨ε, hε_mem, rfl | rfl⟩
      · exact ⟨ε, hε_mem, Or.inr rfl⟩
      · exact ⟨ε, hε_mem, Or.inl (neg_neg _)⟩
    · -- `coset_min`
      intro w ⟨z, hz⟩ hnot2
      let ε : Fin (i + 1) → Bool := fun j => decide (z j % 2 = 1)
      have hz_par : ∀ j : Fin (i + 1), z j % 2 = digit (ε j) := by
        intro j
        simp only [ε, digit]
        split_ifs with h
        · exact of_decide_eq_true h
        · have hne : z j % 2 ≠ 1 := of_decide_eq_false (Bool.eq_false_iff.mpr h)
          omega
      have hε_nz : ∃ j : Fin (i + 1), ε j = true := by
        by_contra hall
        apply hnot2
        let q : Fin (i + 1) → ℤ := fun j => z j / 2
        refine ⟨prefixBasis B (i + 1) hi *ᵥ q, ⟨q, rfl⟩, ?_⟩
        rw [← hz, ← mulVec_smul]
        congr 1
        ext j
        have hfalse : ε j = false := by
          cases h : ε j
          · rfl
          · exact (hall ⟨j, h⟩).elim
        have hp := hz_par j
        rw [hfalse] at hp
        simp only [digit, Bool.false_eq_true, ↓reduceIte] at hp
        simp only [Pi.smul_apply, smul_eq_mul, q]
        omega
      have hε_mem : ε ∈ nonzeroParityPatterns (i + 1) :=
        (mem_nonzeroParityPatterns_iff ε).mpr hε_nz
      let v := buildCosetRep D B i hi prev2 ε
      obtain ⟨⟨zv, hzv_par, hzv_eq⟩, hv_min⟩ := buildCosetRep_spec hD hR hGR hi hprev ε
      refine ⟨v, ?_, ?_, ?_⟩
      · simp only [buildVoronoiPrefix, buildNextVoronoiList, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false]
        exact ⟨ε, hε_mem, Or.inl rfl⟩
      · let q : Fin (i + 1) → ℤ := fun j => (z j - zv j) / 2
        refine ⟨prefixBasis B (i + 1) hi *ᵥ q, ⟨q, rfl⟩, ?_⟩
        change w - buildCosetRep D B i hi prev2 ε = _
        rw [← hz, ← hzv_eq, ← mulVec_sub, ← mulVec_smul]
        congr 1
        ext j
        have h1 := hz_par j
        have h2 := hzv_par j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q]
        omega
      · rw [← hz]
        exact hv_min z hz_par
    · -- length bound `≤ 2 ^ (i + 2)`
      simp only [buildVoronoiPrefix, buildNextVoronoiList, List.length_flatMap]
      have hsum : ∀ (l : List (Fin (i + 1) → Bool)) (f : (Fin (i + 1) → Bool) → ℕ),
          (∀ ε ∈ l, f ε = 2) → (l.map f).sum = 2 * l.length := by
        intro l f hf
        induction l with
        | nil => simp
        | cons a tl iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons,
            hf a (List.mem_cons_self ..),
            iht (fun ε hε => hf ε (List.mem_cons_of_mem a hε))]
          ring
      rw [hsum (nonzeroParityPatterns (i + 1))
        (fun ε => ([buildCosetRep D B i hi prev2 ε, -buildCosetRep D B i hi prev2 ε]).length)
        (fun _ _ => rfl)]
      have hle := nonzeroParityPatterns_length_le (i + 1)
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 hle

/-- **Voronoi-list construction theorem (`gaussian.tex` line 58):**
Given an LLL-reduced basis `B`, `buildVoronoiList D B` produces a valid Voronoi list for `L₀`
of length at most `2^{r+1}`. -/
theorem buildVoronoiList_spec {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB : B.det ≠ 0)
    {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R) :
    IsVoronoiList D B (buildVoronoiList D B) ∧
    (buildVoronoiList D B).length ≤ 2 ^ (r + 1) := by
  have h := buildVoronoiPrefix_spec hD hB hR hGR r le_rfl
  rwa [prefixBasis_full] at h

/-- Number of `cvp` queries executed at stage `i + 1` of `buildVoronoiPrefix`. -/
def stageQueries (i : ℕ) : ℕ :=
  ((nonzeroParityPatterns (i + 1)).map (fun ε =>
    (parityRange (Nat.sqrt (2 ^ (i + 1) - 1)) (ε ⟨i, Nat.lt_succ_self i⟩)).length)).sum

/-- Total number of `cvp` queries executed by `buildVoronoiList` in dimension `r`. -/
def totalBuildQueries : ℕ → ℕ
  | 0 => 0
  | i + 1 => totalBuildQueries i + stageQueries i

/-- **Preprocessing query-count bound (`gaussian.tex` lines 58, 67):**
`buildVoronoiList` performs at most `∑_{m=1}^r 2^m (2⌊√(2^m - 1)⌋ + 1) ≤ 2^{2r+2}` queries. -/
theorem buildVoronoiList_query_count (r : ℕ) :
    totalBuildQueries r ≤
      ∑ m ∈ Finset.Icc 1 r, 2 ^ m * (2 * Nat.sqrt (2 ^ m - 1) + 1) ∧
    totalBuildQueries r ≤ 2 ^ (2 * r + 2) := by
  have hstage : ∀ i : ℕ,
      stageQueries i ≤ 2 ^ (i + 1) * (2 * Nat.sqrt (2 ^ (i + 1) - 1) + 1) := by
    intro i
    unfold stageQueries
    have hmap_le :
        ((nonzeroParityPatterns (i + 1)).map (fun ε =>
          (parityRange (Nat.sqrt (2 ^ (i + 1) - 1)) (ε ⟨i, Nat.lt_succ_self i⟩)).length)).sum ≤
        (nonzeroParityPatterns (i + 1)).length * (2 * Nat.sqrt (2 ^ (i + 1) - 1) + 1) := by
      have hpoint : ∀ x ∈ (nonzeroParityPatterns (i + 1)).map (fun ε =>
          (parityRange (Nat.sqrt (2 ^ (i + 1) - 1)) (ε ⟨i, Nat.lt_succ_self i⟩)).length),
          x ≤ 2 * Nat.sqrt (2 ^ (i + 1) - 1) + 1 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨ε, _, rfl⟩
        exact parityRange_length_le _ _
      have hlen : ((nonzeroParityPatterns (i + 1)).map (fun ε =>
          (parityRange (Nat.sqrt (2 ^ (i + 1) - 1)) (ε ⟨i, Nat.lt_succ_self i⟩)).length)).length =
          (nonzeroParityPatterns (i + 1)).length := List.length_map ..
      rw [← hlen]
      exact List.sum_le_card_nsmul _ _ hpoint
    exact hmap_le.trans (Nat.mul_le_mul_right _ (nonzeroParityPatterns_length_le (i + 1)))
  have hpart1 : ∀ n : ℕ,
      totalBuildQueries n ≤ ∑ m ∈ Finset.Icc 1 n, 2 ^ m * (2 * Nat.sqrt (2 ^ m - 1) + 1) := by
    intro n
    induction n with
    | zero => simp [totalBuildQueries]
    | succ n ih =>
      rw [totalBuildQueries]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem, add_comm (2 ^ (n + 1) * _)]
      exact Nat.add_le_add ih (hstage n)
  have hpart2 : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc 1 n, 2 ^ m * (2 * Nat.sqrt (2 ^ m - 1) + 1)) ≤ 2 ^ (2 * n + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hsqrt_le : Nat.sqrt (2 ^ (n + 1) - 1) ≤ 2 ^ (n + 1) - 1 := Nat.sqrt_le_self _
      have hpow_ge : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hterm : 2 ^ (n + 1) * (2 * Nat.sqrt (2 ^ (n + 1) - 1) + 1) ≤
          2 * 4 ^ (n + 1) := by
        have h1 : 2 * Nat.sqrt (2 ^ (n + 1) - 1) + 1 ≤ 2 * 2 ^ (n + 1) := by omega
        calc 2 ^ (n + 1) * (2 * Nat.sqrt (2 ^ (n + 1) - 1) + 1)
            ≤ 2 ^ (n + 1) * (2 * 2 ^ (n + 1)) := Nat.mul_le_mul_left _ h1
          _ = 2 * (2 ^ (n + 1) * 2 ^ (n + 1)) := by ring
          _ = 2 * 4 ^ (n + 1) := by
              rw [← mul_pow]; norm_num
      have h4eq : ∀ k : ℕ, 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
        intro k
        rw [pow_add, pow_mul]; ring
      calc 2 ^ (n + 1) * (2 * Nat.sqrt (2 ^ (n + 1) - 1) + 1) +
            ∑ m ∈ Finset.Icc 1 n, 2 ^ m * (2 * Nat.sqrt (2 ^ m - 1) + 1)
          ≤ 2 * 4 ^ (n + 1) + 2 ^ (2 * n + 2) := Nat.add_le_add hterm ih
        _ = 2 * (4 * 4 ^ n) + 4 * 4 ^ n := by rw [pow_succ', h4eq n]
        _ ≤ 4 * (4 * 4 ^ n) := by omega
        _ = 2 ^ (2 * (n + 1) + 2) := by rw [h4eq (n + 1), pow_succ']
  exact ⟨hpart1 r, (hpart1 r).trans (hpart2 r)⟩

/-- **End-to-end Voronoi-cell CVP + LLL preprocessing theorem (`gaussian.tex` Appendix A.2):**
Given ONLY an integral positive-definite metric `D` and full-rank integral basis `B` (`B.det ≠ 0`),
`preprocessVoronoi D B` computes `(B', A)` such that:
1. `B'` generates the exact same lattice `L₀ = B · ℤ^r`,
2. `A` is a valid Voronoi list for `L₀` of length `≤ 2^{r+1}`,
3. for every target `x : Vec r`, `cvp D r A x` returns an exact shortest vector in `x + L₀`
   in at most `(log₂(‖x‖_D² + 1) + 4) * 3^r` greedy steps and at most
   `2^{3r+1} * (log₂(‖x‖_D² + 1) + 4)` list-entry evaluations. -/
theorem preprocessVoronoi_spec {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB : B.det ≠ 0) :
    let res := preprocessVoronoi D B
    res.1.det ≠ 0 ∧
    (∀ w, inLattice res.1 w ↔ inLattice B w) ∧
    IsVoronoiList D B res.2 ∧
    res.2.length ≤ 2 ^ (r + 1) ∧
    ∀ x : Vec r,
      let q := cvpWithSteps D r res.2 x
      q.1 = cvp D r res.2 x ∧
      inLattice B (x - q.1) ∧
      (∀ w, inLattice B w → normSqD D q.1 ≤ normSqD D (x - w)) ∧
      q.2 ≤ (Nat.log 2 ((normSqD D x).toNat + 1) + 4) * 3 ^ r ∧
      q.2 * res.2.length ≤ 2 ^ (3 * r + 1) * (Nat.log 2 ((normSqD D x).toNat + 1) + 4) := by
  obtain ⟨R, hR, hGR⟩ := lllBasis_lovasz hD hB
  have hB'_det : (lllBasis D B).det ≠ 0 := lllBasis_det_ne_zero hB
  obtain ⟨hA_B', hA_len⟩ := buildVoronoiList_spec hD hB'_det hR hGR
  have hsame := lllBasis_same_lattice D B
  have hA_B : IsVoronoiList D B (buildVoronoiList D (lllBasis D B)) := by
    refine ⟨fun v hv => (hsame v).mp (hA_B'.mem_lattice v hv), hA_B'.ne_zero, hA_B'.neg_closed, ?_⟩
    intro w hw hnot2
    have hw' : inLattice (lllBasis D B) w := (hsame w).mpr hw
    have hnot2' : ¬ inScaledLattice (lllBasis D B) 2 w := by
      rintro ⟨u, hu, rfl⟩
      exact hnot2 ⟨u, (hsame u).mp hu, rfl⟩
    obtain ⟨v, hv, ⟨u, hu, hu_eq⟩, hnorm⟩ := hA_B'.coset_min w hw' hnot2'
    exact ⟨v, hv, ⟨u, (hsame u).mp hu, hu_eq⟩, hnorm⟩
  refine ⟨hB'_det, hsame, hA_B, hA_len, ?_⟩
  intro x
  obtain ⟨hfst, hlat, _, hmin, _, _, hsteps_log⟩ := cvp_spec hD hA_B x
  refine ⟨hfst, hlat, hmin, hsteps_log, ?_⟩
  have h3_le_4 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have h42 : 4 ^ r * 2 ^ (r + 1) = 2 ^ (3 * r + 1) := by
    have h4 : 4 ^ r = 2 ^ (2 * r) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, ← pow_add]
    congr 1; omega
  calc (cvpWithSteps D r (buildVoronoiList D (lllBasis D B)) x).2 *
          (buildVoronoiList D (lllBasis D B)).length
      ≤ ((Nat.log 2 ((normSqD D x).toNat + 1) + 4) * 3 ^ r) * 2 ^ (r + 1) :=
        Nat.mul_le_mul hsteps_log hA_len
    _ = (Nat.log 2 ((normSqD D x).toNat + 1) + 4) * (3 ^ r * 2 ^ (r + 1)) := by ring
    _ ≤ (Nat.log 2 ((normSqD D x).toNat + 1) + 4) * (4 ^ r * 2 ^ (r + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3_le_4)
    _ = 2 ^ (3 * r + 1) * (Nat.log 2 ((normSqD D x).toNat + 1) + 4) := by rw [h42]; ring

/-! ## Section 7: Direct Bridge Helpers for Appendix A.1 (`Doubling`) -/

/-- Exact closest lattice vector `w ∈ L₀` to target `x ∈ ℤ^r`. -/
def closestLatticeVector {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r))
    (x : Vec r) : Vec r :=
  x - cvp D r A x

theorem closestLatticeVector_spec {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) {A : List (Vec r)} (hA : IsVoronoiList D B A) (x : Vec r) :
    inLattice B (closestLatticeVector D A x) ∧
    ∀ w, inLattice B w → normSqD D (x - closestLatticeVector D A x) ≤ normSqD D (x - w) := by
  obtain ⟨hfst, hlat, _, hmin, _, _, _⟩ := cvp_spec hD hA x
  rw [hfst] at hlat hmin
  refine ⟨hlat, ?_⟩
  have hsub : x - closestLatticeVector D A x = cvp D r A x := by
    unfold closestLatticeVector; ext i; simp
  rw [hsub]
  exact hmin

/-- Find ALL shortest vectors (including all ties) in `x + L₀` by querying `cvp` on each
`2 L₀` parity translate and retaining global minimizers (`gaussian.tex` line 40). -/
def allMinCosetReps {r : ℕ} (D B : Matrix (Fin r) (Fin r) ℤ) (A : List (Vec r))
    (x : Vec r) : List (Vec r) :=
  let A2 := A.map (fun v => (2 : ℤ) • v)
  let cands := (parityPatterns r).map (fun ε => cvp D r A2 (x + B *ᵥ (fun j => digit (ε j))))
  let dMin := normSqD D (cvp D r A x)
  cands.filter (fun y => decide (normSqD D y = dMin))

/-- Every shortest vector in `x + L₀` appears in `allMinCosetReps`, and every entry of
`allMinCosetReps` is a shortest vector in `x + L₀` (`gaussian.tex` line 40). -/
theorem allMinCosetReps_spec {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) {A : List (Vec r)} (hA : IsVoronoiList D B A) (x : Vec r) :
    ∀ y : Vec r,
      y ∈ allMinCosetReps D B A x ↔
      (inLattice B (y - x) ∧ ∀ w, inLattice B w → normSqD D y ≤ normSqD D (x - w)) := by
  let A2 := A.map (fun v => (2 : ℤ) • v)
  have hA2 : IsVoronoiList D ((2 : ℤ) • B) A2 := hA.scale (by norm_num)
  obtain ⟨hfst, hlat_cvp, _, hmin_cvp, _, _, _⟩ := cvp_spec hD hA x
  rw [hfst] at hlat_cvp hmin_cvp
  intro y
  simp only [allMinCosetReps, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ε, _, rfl⟩, hns_eq⟩
    obtain ⟨hfst2, hlat2, _, _, _, _, _⟩ :=
      cvp_spec hD hA2 (x + B *ᵥ (fun j => digit (ε j)))
    rw [hfst2] at hlat2
    have hlat2_B : inLattice B (x + B *ᵥ (fun j => digit (ε j)) -
        cvp D r A2 (x + B *ᵥ (fun j => digit (ε j)))) :=
      inScaledLattice_sub_inLattice ((inScaledLattice_iff_smul 2 _).mpr hlat2)
    refine ⟨?_, ?_⟩
    · have heq : cvp D r A2 (x + B *ᵥ (fun j => digit (ε j))) - x =
          B *ᵥ (fun j => digit (ε j)) -
          (x + B *ᵥ (fun j => digit (ε j)) - cvp D r A2 (x + B *ᵥ (fun j => digit (ε j)))) := by
        ext i; simp; ring
      rw [heq]
      exact inLattice_sub ⟨fun j => digit (ε j), rfl⟩ hlat2_B
    · intro w hw
      rw [hns_eq]
      exact hmin_cvp w hw
  · rintro ⟨⟨z, hz⟩, hy_min⟩
    let ε : Fin r → Bool := fun j => decide (z j % 2 = 1)
    let t := x + B *ᵥ (fun j => digit (ε j))
    let u := cvp D r A2 t
    obtain ⟨hfst2, hlat2, _, hmin2, _, _, _⟩ := cvp_spec hD hA2 t
    rw [hfst2] at hlat2 hmin2
    have hy_in_2 : inLattice ((2 : ℤ) • B) (t - y) := by
      let q : Fin r → ℤ := fun j => (digit (ε j) - z j) / 2
      refine ⟨q, ?_⟩
      have hty : t - y = B *ᵥ (fun j => digit (ε j)) - (y - x) := by ext i; simp [t]; ring
      rw [hty, ← hz, ← mulVec_sub, smul_mulVec, ← mulVec_smul]
      congr 1
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, q, ε, digit]
      split_ifs with h
      · have h1 := of_decide_eq_true h; omega
      · have h2 : z j % 2 ≠ 1 := of_decide_eq_false (Bool.eq_false_iff.mpr h); omega
    have hu_le_y : normSqD D u ≤ normSqD D y := by
      have h1 := hmin2 (t - y) hy_in_2
      have hsub : t - (t - y) = y := by ext i; simp
      rwa [hsub] at h1
    have hlat_u : inLattice B (x - u) := by
      have hu2_B : inLattice B (t - u) :=
        inScaledLattice_sub_inLattice ((inScaledLattice_iff_smul 2 _).mpr hlat2)
      have heq : x - u = (t - u) - B *ᵥ (fun j => digit (ε j)) := by ext i; simp [t]; ring
      rw [heq]
      exact inLattice_sub hu2_B ⟨fun j => digit (ε j), rfl⟩
    have hy_le_u : normSqD D y ≤ normSqD D u := by
      have h1 := hy_min (x - u) hlat_u
      have hsub : x - (x - u) = u := by ext i; simp
      rwa [hsub] at h1
    have hns_yu : normSqD D y = normSqD D u := le_antisymm hy_le_u hu_le_y
    -- By parallelogram law, `y` and `u` lie in the same `2 L₀` coset and both minimize norm, so `y = u`
    have hdiff2 : inScaledLattice B 2 (u - y) := by
      have h1 : inLattice ((2 : ℤ) • B) ((t - y) - (t - u)) := inLattice_sub hy_in_2 hlat2
      have heq : (t - y) - (t - u) = u - y := by ext i; simp
      rw [heq] at h1
      exact (inScaledLattice_iff_smul 2 _).mpr h1
    rcases hdiff2 with ⟨d, hd, hdeq⟩
    have hmid_lat : inLattice B (x - (y + d)) := by
      have hy_lat : inLattice B (x - y) := by
        have : x - y = -(y - x) := by ext i; simp
        rw [this]
        exact inLattice_neg ⟨z, hz⟩
      have heq : x - (y + d) = (x - y) - d := by ext i; simp; ring
      rw [heq]
      exact inLattice_sub hy_lat hd
    have hmid_ge : normSqD D y ≤ normSqD D (y + d) := by
      have h1 := hy_min (x - (y + d)) hmid_lat
      have hsub : x - (x - (y + d)) = y + d := by ext i; simp
      rwa [hsub] at h1
    have hpara := normSqD_parallelogram hD (y + d) d
    have hsum1 : (y + d) + d = u := by
      ext i
      have hi := congrFun hdeq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      omega
    have hdiff1 : (y + d) - d = y := by ext i; simp
    rw [hsum1, hdiff1] at hpara
    have hd_ns : normSqD D d = 0 := by
      have hnn := normSqD_nonneg hD d
      linarith
    have hd0 : d = 0 := (normSqD_eq_zero_iff hD d).mp hd_ns
    have hyu : y = u := by
      rw [hd0, smul_zero] at hdeq
      exact (sub_eq_zero.mp hdeq).symm
    have hns_min : normSqD D y = normSqD D (cvp D r A x) := by
      have h1 : normSqD D y ≤ normSqD D (cvp D r A x) := by
        have h := hy_min (x - cvp D r A x) hlat_cvp
        have heq : x - (x - cvp D r A x) = cvp D r A x := by ext i; simp
        rwa [heq] at h
      have h2 : normSqD D (cvp D r A x) ≤ normSqD D y := by
        have hlat_yx : inLattice B (x - y) := by
          have : x - y = -(y - x) := by ext i; simp
          rw [this]; exact inLattice_neg ⟨z, hz⟩
        have h := hmin_cvp (x - y) hlat_yx
        have heq : x - (x - y) = y := by ext i; simp
        rwa [heq] at h
      exact le_antisymm h1 h2
    exact ⟨⟨ε, mem_parityPatterns ε, hyu.symm⟩, hns_min⟩

end Sqrt12.VoronoiCVP

/-! ## Section 8: Axiom Verification -/
#print axioms Sqrt12.VoronoiCVP.voronoi_iff_list_Q
#print axioms Sqrt12.VoronoiCVP.voronoi_iff_list
#print axioms Sqrt12.VoronoiCVP.cvpStep_decreases
#print axioms Sqrt12.VoronoiCVP.cvpStep_preserves_two_voronoi
#print axioms Sqrt12.VoronoiCVP.two_voronoi_mod_three_inj
#print axioms Sqrt12.VoronoiCVP.two_voronoi_coset_card_le
#print axioms Sqrt12.VoronoiCVP.cvpLoop_terminates
#print axioms Sqrt12.VoronoiCVP.mem_pow_two_voronoi
#print axioms Sqrt12.VoronoiCVP.cvp_spec
#print axioms Sqrt12.VoronoiCVP.lllBasis_lovasz
#print axioms Sqrt12.VoronoiCVP.shortest_coset_last_coord_bound
#print axioms Sqrt12.VoronoiCVP.buildVoronoiList_spec
#print axioms Sqrt12.VoronoiCVP.buildVoronoiList_query_count
#print axioms Sqrt12.VoronoiCVP.preprocessVoronoi_spec
#print axioms Sqrt12.VoronoiCVP.closestLatticeVector_spec
#print axioms Sqrt12.VoronoiCVP.allMinCosetReps_spec

