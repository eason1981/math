import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.LevelOne

/-!
# Finite quadratic module and Weil representation for residue-shell theta series

For `A : ℕ`, `B = A^2 + 1`, `N₀ = 4 * B`, and `h : ℕ`, this file constructs:
* The discriminant module `D A h = Fin h → ZMod (2 * B) × ZMod (2 * B)` of `L_B^h`,
* The quadratic form `Q` and nondegenerate bilinear pairing `beta` modulo `1`,
* The Weil generator matrices `U_T` and `U_S` and the representation subgroup
  `weilSubgroup A h ≤ SL(2, ℤ) × (Matrix (D A h) (D A h) ℂ)ˣ`,
* The Heisenberg operators `X_op`, `Z_op`, `V_op` and their conjugation laws under `U_T` and `U_S`,
* The common-multiplier theorem on `Γ₁(N₀)` for the integral cosets `deltaZ A h z`.
-/

noncomputable section

namespace Sqrt12.Weil

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Real MatrixGroups

/-- The base `B = A^2 + 1`. -/
def Bval (A : ℕ) : ℕ := A ^ 2 + 1

/-- The level `N₀ = 4 * B`. -/
def N0 (A : ℕ) : ℕ := 4 * Bval A

lemma Bval_eq (A : ℕ) : Bval A = A ^ 2 + 1 := rfl

lemma N0_eq (A : ℕ) : N0 A = 4 * Bval A := rfl

lemma Bval_pos (A : ℕ) : 0 < Bval A := Nat.succ_pos _

lemma two_Bval_pos (A : ℕ) : 0 < 2 * Bval A := Nat.mul_pos (by decide) (Bval_pos A)

lemma N0_pos (A : ℕ) : 0 < N0 A := Nat.mul_pos (by decide) (Bval_pos A)

instance instNeZeroBval (A : ℕ) : NeZero (Bval A) := ⟨(Bval_pos A).ne'⟩
instance instNeZeroTwoBval (A : ℕ) : NeZero (2 * Bval A) := ⟨(two_Bval_pos A).ne'⟩
instance instNeZeroN0 (A : ℕ) : NeZero (N0 A) := ⟨(N0_pos A).ne'⟩

/-- Additive character `e(t) = exp(2πi t)` on `ℚ`. -/
def e (t : ℚ) : ℂ := Complex.exp (2 * π * I * (t : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℚ) : e (x + y) = e x * e y := by
  simp only [e, Rat.cast_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℚ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Rat.cast_neg, mul_neg, Complex.exp_neg]

lemma e_sub (x y : ℚ) : e (x - y) = e x * (e y)⁻¹ := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (n : ℤ) : e (n : ℚ) = 1 := by
  simp only [e, Rat.cast_intCast]
  rw [show (2 : ℂ) * π * I * (n : ℂ) = (n : ℂ) * (2 * π * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma e_eq_of_sub_int {x y : ℚ} (h : ∃ n : ℤ, x - y = (n : ℚ)) : e x = e y := by
  obtain ⟨n, hn⟩ := h
  have hx : x = y + n := by linarith
  rw [hx, e_add, e_int, mul_one]

lemma e_eq_one_iff (x : ℚ) : e x = 1 ↔ ∃ n : ℤ, x = (n : ℚ) := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2pi : (2 : ℂ) * π * I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEq : (x : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi
      simpa [mul_comm, mul_left_comm, mul_assoc] using hn
    exact_mod_cast hEq
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    simp only [Rat.cast_intCast]
    ring

lemma e_int_mul (n : ℤ) (x : ℚ) : e ((n : ℚ) * x) = (e x) ^ n := by
  simp only [e, Rat.cast_mul, Rat.cast_intCast]
  rw [← Complex.exp_int_mul]
  congr 1
  ring

lemma e_ne_zero (x : ℚ) : e x ≠ 0 := Complex.exp_ne_zero _

/-- One-coordinate discriminant group `D1 A = (ZMod (2B)) × (ZMod (2B))`. -/
abbrev D1 (A : ℕ) := ZMod (2 * Bval A) × ZMod (2 * Bval A)

/-- `h`-coordinate discriminant group `D A h = Fin h → D1 A`. -/
abbrev D (A h : ℕ) := Fin h → D1 A

/-- Integer lift of the quadratic form `Q1` on `ℤ × ℤ`. -/
def Q1Int (A : ℕ) (a b : ℤ) : ℚ :=
  let B : ℤ := (Bval A : ℤ)
  ((B * a ^ 2 - 2 * (A : ℤ) * a * b + b ^ 2 : ℤ) : ℚ) / (4 * (Bval A : ℚ))

/-- Integer lift of the bilinear form `beta1` on `(ℤ × ℤ) × (ℤ × ℤ)`. -/
def beta1Int (A : ℕ) (a b a' b' : ℤ) : ℚ :=
  let B : ℤ := (Bval A : ℤ)
  ((B * a * a' - (A : ℤ) * (a * b' + b * a') + b * b' : ℤ) : ℚ) / (2 * (Bval A : ℚ))

/-- Quadratic form on one coordinate `D1 A`. -/
def Q1 (A : ℕ) (x : D1 A) : ℚ :=
  Q1Int A (x.1.val : ℤ) (x.2.val : ℤ)

/-- Bilinear pairing on one coordinate `D1 A`. -/
def beta1 (A : ℕ) (x y : D1 A) : ℚ :=
  beta1Int A (x.1.val : ℤ) (x.2.val : ℤ) (y.1.val : ℤ) (y.2.val : ℤ)

/-- Quadratic form on `D A h`. -/
def Q (A h : ℕ) (x : D A h) : ℚ :=
  ∑ i : Fin h, Q1 A (x i)

/-- Bilinear pairing on `D A h`. -/
def beta (A h : ℕ) (x y : D A h) : ℚ :=
  ∑ i : Fin h, beta1 A (x i) (y i)

private lemma zmod_lift_eq_iff {m : ℕ} (a b : ℤ) :
    (a : ZMod m) = (b : ZMod m) ↔ ∃ k : ℤ, a = b + (m : ℤ) * k := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩

lemma Q1Int_congr (A : ℕ) {a₁ a₂ b₁ b₂ : ℤ}
    (ha : (a₁ : ZMod (2 * Bval A)) = (a₂ : ZMod (2 * Bval A)))
    (hb : (b₁ : ZMod (2 * Bval A)) = (b₂ : ZMod (2 * Bval A))) :
    ∃ n : ℤ, Q1Int A a₁ b₁ - Q1Int A a₂ b₂ = (n : ℚ) := by
  obtain ⟨k, rfl⟩ := (zmod_lift_eq_iff a₁ a₂).mp ha
  obtain ⟨l, rfl⟩ := (zmod_lift_eq_iff b₁ b₂).mp hb
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  refine ⟨(Bval A : ℤ) * a₂ * k + (Bval A : ℤ) ^ 2 * k ^ 2 -
    (A : ℤ) * (a₂ * l + b₂ * k + 2 * (Bval A : ℤ) * k * l) + b₂ * l + (Bval A : ℤ) * l ^ 2, ?_⟩
  simp only [Q1Int]
  push_cast
  field_simp [hB]
  ring

lemma beta1Int_congr (A : ℕ) {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℤ}
    (ha : (a₁ : ZMod (2 * Bval A)) = (a₂ : ZMod (2 * Bval A)))
    (hb : (b₁ : ZMod (2 * Bval A)) = (b₂ : ZMod (2 * Bval A)))
    (ha' : (a₁' : ZMod (2 * Bval A)) = (a₂' : ZMod (2 * Bval A)))
    (hb' : (b₁' : ZMod (2 * Bval A)) = (b₂' : ZMod (2 * Bval A))) :
    ∃ n : ℤ, beta1Int A a₁ b₁ a₁' b₁' - beta1Int A a₂ b₂ a₂' b₂' = (n : ℚ) := by
  obtain ⟨k, rfl⟩ := (zmod_lift_eq_iff a₁ a₂).mp ha
  obtain ⟨l, rfl⟩ := (zmod_lift_eq_iff b₁ b₂).mp hb
  obtain ⟨k', rfl⟩ := (zmod_lift_eq_iff a₁' a₂').mp ha'
  obtain ⟨l', rfl⟩ := (zmod_lift_eq_iff b₁' b₂').mp hb'
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  refine ⟨(Bval A : ℤ) * (a₂ * k' + k * a₂' + 2 * (Bval A : ℤ) * k * k') -
    (A : ℤ) * (a₂ * l' + k * b₂' + 2 * (Bval A : ℤ) * k * l' +
      b₂ * k' + l * a₂' + 2 * (Bval A : ℤ) * l * k') +
    (b₂ * l' + l * b₂' + 2 * (Bval A : ℤ) * l * l'), ?_⟩
  simp only [beta1Int]
  push_cast
  field_simp [hB]
  ring

lemma e_Q1_eq_of_lift (A : ℕ) (x : D1 A) {a b : ℤ}
    (ha : (a : ZMod (2 * Bval A)) = x.1) (hb : (b : ZMod (2 * Bval A)) = x.2) :
    e (Q1 A x) = e (Q1Int A a b) := by
  apply e_eq_of_sub_int
  apply Q1Int_congr A
  · simp [ha]
  · simp [hb]

lemma e_beta1_eq_of_lift (A : ℕ) (x y : D1 A) {a b a' b' : ℤ}
    (ha : (a : ZMod (2 * Bval A)) = x.1) (hb : (b : ZMod (2 * Bval A)) = x.2)
    (ha' : (a' : ZMod (2 * Bval A)) = y.1) (hb' : (b' : ZMod (2 * Bval A)) = y.2) :
    e (beta1 A x y) = e (beta1Int A a b a' b') := by
  apply e_eq_of_sub_int
  apply beta1Int_congr A <;> simp [ha, hb, ha', hb']

lemma Q1Int_add (A : ℕ) (a b a' b' : ℤ) :
    Q1Int A (a + a') (b + b') = Q1Int A a b + Q1Int A a' b' + beta1Int A a b a' b' := by
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  simp only [Q1Int, beta1Int]
  push_cast
  field_simp [hB]
  ring

lemma Q1Int_smul (A : ℕ) (r a b : ℤ) :
    Q1Int A (r * a) (r * b) = (r : ℚ) ^ 2 * Q1Int A a b := by
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  simp only [Q1Int]
  push_cast
  field_simp [hB]

lemma beta1Int_symm (A : ℕ) (a b a' b' : ℤ) :
    beta1Int A a b a' b' = beta1Int A a' b' a b := by
  simp only [beta1Int]
  push_cast
  ring

lemma beta1Int_self (A : ℕ) (a b : ℤ) :
    beta1Int A a b a b = 2 * Q1Int A a b := by
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  simp only [beta1Int, Q1Int]
  push_cast
  field_simp [hB]
  ring

lemma beta1Int_add_left (A : ℕ) (a₁ b₁ a₂ b₂ a' b' : ℤ) :
    beta1Int A (a₁ + a₂) (b₁ + b₂) a' b' = beta1Int A a₁ b₁ a' b' + beta1Int A a₂ b₂ a' b' := by
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  simp only [beta1Int]
  push_cast
  field_simp [hB]
  ring

lemma beta1Int_smul_left (A : ℕ) (r a b a' b' : ℤ) :
    beta1Int A (r * a) (r * b) a' b' = (r : ℚ) * beta1Int A a b a' b' := by
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  simp only [beta1Int]
  push_cast
  field_simp [hB]

lemma e_Q_add (A h : ℕ) (x y : D A h) :
    e (Q A h (x + y)) = e (Q A h x) * e (Q A h y) * e (beta A h x y) := by
  simp only [Q, beta, e, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change e (Q1 A (x i + y i)) = e (Q1 A (x i)) * e (Q1 A (y i)) * e (beta1 A (x i) (y i))
  rw [e_Q1_eq_of_lift A (x i + y i) (a := (x i).1.val + (y i).1.val)
    (b := (x i).2.val + (y i).2.val) (by simp) (by simp),
    Q1Int_add, e_add, e_add]
  rfl

lemma e_Q_smul (A h : ℕ) (r : ℤ) (x : D A h) :
    e (Q A h (r • x)) = e ((r : ℚ) ^ 2 * Q A h x) := by
  simp only [Q, Finset.mul_sum, e, Rat.cast_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change e (Q1 A (r • x i)) = e ((r : ℚ) ^ 2 * Q1 A (x i))
  rw [e_Q1_eq_of_lift A (r • x i) (a := r * (x i).1.val) (b := r * (x i).2.val)
    (by simp [zsmul_eq_mul]) (by simp [zsmul_eq_mul]), Q1Int_smul]
  rfl

lemma beta_symm (A h : ℕ) (x y : D A h) : beta A h x y = beta A h y x := by
  simp only [beta]
  refine Finset.sum_congr rfl fun i _ => beta1Int_symm A _ _ _ _

lemma beta_self (A h : ℕ) (x : D A h) : beta A h x x = 2 * Q A h x := by
  simp only [beta, Q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => beta1Int_self A _ _

lemma e_beta_add_left (A h : ℕ) (x y z : D A h) :
    e (beta A h (x + y) z) = e (beta A h x z) * e (beta A h y z) := by
  simp only [beta, e, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change e (beta1 A (x i + y i) (z i)) = e (beta1 A (x i) (z i)) * e (beta1 A (y i) (z i))
  rw [e_beta1_eq_of_lift A (x i + y i) (z i)
    (a := (x i).1.val + (y i).1.val) (b := (x i).2.val + (y i).2.val)
    (a' := (z i).1.val) (b' := (z i).2.val) (by simp) (by simp) (by simp) (by simp),
    beta1Int_add_left, e_add]
  rfl

lemma e_beta_add_right (A h : ℕ) (x y z : D A h) :
    e (beta A h x (y + z)) = e (beta A h x y) * e (beta A h x z) := by
  rw [beta_symm, e_beta_add_left, beta_symm, beta_symm A h z x]

lemma e_beta_neg_left (A h : ℕ) (x y : D A h) :
    e (beta A h (-x) y) = (e (beta A h x y))⁻¹ := by
  have h0 : e (beta A h 0 y) = 1 := by
    simp only [beta, beta1, beta1Int, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero,
      Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_zero, Int.cast_zero, zero_div,
      Finset.sum_const_zero, e_zero]
  have h1 := e_beta_add_left A h x (-x) y
  rw [add_neg_cancel, h0] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

lemma e_beta_neg_right (A h : ℕ) (x y : D A h) :
    e (beta A h x (-y)) = (e (beta A h x y))⁻¹ := by
  rw [beta_symm, e_beta_neg_left, beta_symm]

lemma e_beta_sub_left (A h : ℕ) (x y z : D A h) :
    e (beta A h (x - y) z) = e (beta A h x z) * (e (beta A h y z))⁻¹ := by
  rw [sub_eq_add_neg, e_beta_add_left, e_beta_neg_left]

lemma e_beta_sub_right (A h : ℕ) (x y z : D A h) :
    e (beta A h x (y - z)) = e (beta A h x y) * (e (beta A h x z))⁻¹ := by
  rw [sub_eq_add_neg, e_beta_add_right, e_beta_neg_right]

lemma e_beta_smul_left (A h : ℕ) (r : ℤ) (x y : D A h) :
    e (beta A h (r • x) y) = e ((r : ℚ) * beta A h x y) := by
  simp only [beta, Finset.mul_sum, e, Rat.cast_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  change e (beta1 A (r • x i) (y i)) = e ((r : ℚ) * beta1 A (x i) (y i))
  rw [e_beta1_eq_of_lift A (r • x i) (y i)
    (a := r * (x i).1.val) (b := r * (x i).2.val)
    (a' := (y i).1.val) (b' := (y i).2.val)
    (by simp [zsmul_eq_mul]) (by simp [zsmul_eq_mul]) (by simp) (by simp),
    beta1Int_smul_left]
  rfl

lemma e_beta_smul_right (A h : ℕ) (r : ℤ) (x y : D A h) :
    e (beta A h x (r • y)) = e ((r : ℚ) * beta A h x y) := by
  rw [beta_symm, e_beta_smul_left, beta_symm]

lemma N0_mul_Q_int (A h : ℕ) (x : D A h) :
    ∃ n : ℤ, (N0 A : ℚ) * Q A h x = (n : ℚ) := by
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  refine ⟨∑ i : Fin h, ((Bval A : ℤ) * ((x i).1.val : ℤ) ^ 2 -
    2 * (A : ℤ) * ((x i).1.val : ℤ) * ((x i).2.val : ℤ) + ((x i).2.val : ℤ) ^ 2), ?_⟩
  simp only [Q, Q1, Q1Int, N0_eq, Nat.cast_mul, Nat.cast_ofNat, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [hB]

lemma N0_smul_D (A h : ℕ) (x : D A h) : (N0 A : ℤ) • x = 0 := by
  have h0 : ((N0 A : ℕ) : ZMod (2 * Bval A)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨2, by rw [N0_eq]; ring⟩
  funext i
  ext
  · simp [zsmul_eq_mul, h0]
  · simp [zsmul_eq_mul, h0]

/-- Nondegeneracy of `beta1` on `D1 A`. -/
lemma beta1_nondegenerate (A : ℕ) (x : D1 A) (hx : ∀ y : D1 A, e (beta1 A x y) = 1) : x = 0 := by
  have h1' : e (beta1 A x (1, 0)) = e (beta1Int A x.1.val x.2.val 1 0) :=
    e_beta1_eq_of_lift A x (1, 0) (by simp) (by simp) (by simp) (by simp)
  have h2' : e (beta1 A x (0, 1)) = e (beta1Int A x.1.val x.2.val 0 1) :=
    e_beta1_eq_of_lift A x (0, 1) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨n₁, hn₁⟩ := (e_eq_one_iff _).mp (h1'.symm.trans (hx (1, 0)))
  obtain ⟨n₂, hn₂⟩ := (e_eq_one_iff _).mp (h2'.symm.trans (hx (0, 1)))
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  simp only [beta1Int, mul_one, mul_zero, add_zero, zero_add] at hn₁ hn₂
  have hEq1 : (Bval A : ℤ) * (x.1.val : ℤ) - (A : ℤ) * (x.2.val : ℤ) = (2 * Bval A : ℤ) * n₁ := by
    have : (((Bval A : ℤ) * (x.1.val : ℤ) - (A : ℤ) * (x.2.val : ℤ) : ℤ) : ℚ) =
        (((2 * Bval A : ℤ) * n₁ : ℤ) : ℚ) := by
      have h' := (div_eq_iff (mul_ne_zero (by norm_num) hB)).mp hn₁
      push_cast at h' ⊢
      linarith
    exact_mod_cast this
  have hEq2 : -(A : ℤ) * (x.1.val : ℤ) + (x.2.val : ℤ) = (2 * Bval A : ℤ) * n₂ := by
    have : ((-(A : ℤ) * (x.1.val : ℤ) + (x.2.val : ℤ) : ℤ) : ℚ) =
        (((2 * Bval A : ℤ) * n₂ : ℤ) : ℚ) := by
      have h' := (div_eq_iff (mul_ne_zero (by norm_num) hB)).mp hn₂
      push_cast at h' ⊢
      linarith
    exact_mod_cast this
  have hBdef : (Bval A : ℤ) = (A : ℤ) ^ 2 + 1 := by simp [Bval_eq]
  have hdvd1 : (2 * Bval A : ℤ) ∣ (x.1.val : ℤ) := by
    refine ⟨n₁ + (A : ℤ) * n₂, ?_⟩
    nlinarith
  have hdvd2 : (2 * Bval A : ℤ) ∣ (x.2.val : ℤ) := by
    refine ⟨(A : ℤ) * n₁ + (Bval A : ℤ) * n₂, ?_⟩
    nlinarith
  ext
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1.val : ℤ) (2 * Bval A)).mpr (by simpa using hdvd1)
    simpa using this
  · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.2.val : ℤ) (2 * Bval A)).mpr (by simpa using hdvd2)
    simpa using this

/-- Nondegeneracy of `beta` on `D A h`. -/
lemma beta_nondegenerate (A h : ℕ) (x : D A h) (hx : ∀ y : D A h, e (beta A h x y) = 1) :
    x = 0 := by
  funext i
  apply beta1_nondegenerate A (x i)
  intro y1
  let y : D A h := Function.update 0 i y1
  have hy := hx y
  have hsum : beta A h x y = beta1 A (x i) y1 := by
    simp only [beta]
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [y, hji, beta1, beta1Int]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rwa [hsum] at hy

/-- Character orthogonality for `beta` on `D A h`. -/
lemma sum_e_beta (A h : ℕ) (x : D A h) :
    ∑ y : D A h, e (beta A h x y) = if x = 0 then (Fintype.card (D A h) : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    have h0 : ∀ y : D A h, e (beta A h 0 y) = 1 := fun y => by
      simp [beta, beta1, beta1Int, e_zero]
    simp [h0]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ z : D A h, e (beta A h x z) ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hx (beta_nondegenerate A h x hall)
    obtain ⟨z, hz⟩ := hex
    have hshift : e (beta A h x z) * ∑ y : D A h, e (beta A h x y) =
        ∑ y : D A h, e (beta A h x y) := by
      rw [Finset.mul_sum]
      calc
        ∑ y : D A h, e (beta A h x z) * e (beta A h x y)
            = ∑ y : D A h, e (beta A h x (z + y)) := by
              refine Finset.sum_congr rfl fun y _ => (e_beta_add_right A h x z y).symm
        _ = ∑ y : D A h, e (beta A h x y) := by
              exact Equiv.sum_comp (Equiv.addLeft z) (fun y => e (beta A h x y))
    have hsub : (e (beta A h x z) - 1) * ∑ y : D A h, e (beta A h x y) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hz)

lemma sum_e_neg_beta (A h : ℕ) (x : D A h) :
    ∑ y : D A h, e (-beta A h x y) = if x = 0 then (Fintype.card (D A h) : ℂ) else 0 := by
  have h1 : ∑ y : D A h, e (-beta A h x y) = ∑ y : D A h, e (beta A h (-x) y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e_neg, e_beta_neg_left]
  rw [h1, sum_e_beta]
  simp

lemma card_D (A h : ℕ) : (Fintype.card (D A h) : ℂ) = ((2 * Bval A : ℂ) ^ 2) ^ h := by
  simp only [D, D1, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- The integral coset `δ_z ∈ D A h` associated to `z : Fin h → ZMod (A^2 + 1)`. -/
def deltaZ1 (A : ℕ) (z : ZMod (Bval A)) : D1 A :=
  ((2 * z.val : ℕ), 0)

def deltaZ (A h : ℕ) (z : Fin h → ZMod (Bval A)) : D A h :=
  fun i => deltaZ1 A (z i)

lemma e_Q_deltaZ (A h : ℕ) (z : Fin h → ZMod (Bval A)) :
    e (Q A h (deltaZ A h z)) = 1 := by
  simp only [Q, e, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_eq_one fun i _ => ?_
  change e (Q1 A (deltaZ1 A (z i))) = 1
  rw [e_Q1_eq_of_lift A (deltaZ1 A (z i)) (a := (2 * (z i).val : ℤ)) (b := 0)
    (by simp [deltaZ1]) (by simp [deltaZ1])]
  have hB : (Bval A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  have hq : Q1Int A (2 * (z i).val : ℤ) 0 = (((z i).val : ℤ) ^ 2 : ℤ) := by
    simp only [Q1Int]
    push_cast
    field_simp [hB]
    ring
  rw [hq, e_int]

/-! ### Weil matrices `U_T`, `U_S` and Heisenberg operators -/

/-- The `T`-matrix of the Weil representation: `(U_T)_{δ, γ} = e(Q(δ)) δ_{δ, γ}`. -/
def U_T (A h : ℕ) : Matrix (D A h) (D A h) ℂ :=
  Matrix.diagonal (fun δ => e (Q A h δ))

/-- The inverse of `U_T`. -/
def U_T_inv (A h : ℕ) : Matrix (D A h) (D A h) ℂ :=
  Matrix.diagonal (fun δ => e (-Q A h δ))

/-- The `S`-matrix of the Weil representation:
`(U_S)_{δ, γ} = ((-I)^h / (2B)^h) * e(-beta(δ, γ))`. -/
def U_S (A h : ℕ) : Matrix (D A h) (D A h) ℂ :=
  Matrix.of fun δ γ => ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ γ)

/-- The inverse of `U_S`:
`(U_S_inv)_{δ, γ} = (I^h / (2B)^h) * e(beta(δ, γ))`. -/
def U_S_inv (A h : ℕ) : Matrix (D A h) (D A h) ℂ :=
  Matrix.of fun δ γ => (I ^ h / (2 * Bval A : ℂ) ^ h) * e (beta A h δ γ)

private lemma hUS_factor (A h : ℕ) :
    ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * (I ^ h / (2 * Bval A : ℂ) ^ h) =
      (((2 * Bval A : ℂ) ^ 2) ^ h)⁻¹ := by
  rw [div_mul_div_comm, ← mul_pow, ← mul_pow, show (-I : ℂ) * I = 1 by simp, one_pow, one_div,
    ← sq]

private lemma h2B_pow_ne_zero (A h : ℕ) : ((2 * Bval A : ℂ) ^ 2) ^ h ≠ 0 :=
  pow_ne_zero h (pow_ne_zero 2 (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Bval_pos A).ne')))

lemma U_T_mul_inv (A h : ℕ) : U_T A h * U_T_inv A h = 1 := by
  ext δ γ
  simp only [U_T, U_T_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · rw [← e_add, add_neg_cancel, e_zero]
  · rfl

lemma U_T_inv_mul (A h : ℕ) : U_T_inv A h * U_T A h = 1 := by
  ext δ γ
  simp only [U_T, U_T_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · rw [← e_add, neg_add_cancel, e_zero]
  · rfl

lemma U_S_mul_inv (A h : ℕ) : U_S A h * U_S_inv A h = 1 := by
  ext δ μ
  simp only [U_S, U_S_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  calc
    ∑ γ : D A h, ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ γ) *
        ((I ^ h / (2 * Bval A : ℂ) ^ h) * e (beta A h γ μ))
        = (((-I) ^ h / (2 * Bval A : ℂ) ^ h) * (I ^ h / (2 * Bval A : ℂ) ^ h)) *
          ∑ γ : D A h, e (beta A h (μ - δ) γ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [e_beta_sub_left, beta_symm A h μ γ, e_neg]
            ring
    _ = (((2 * Bval A : ℂ) ^ 2) ^ h)⁻¹ *
          (if μ - δ = 0 then (Fintype.card (D A h) : ℂ) else 0) := by
            rw [hUS_factor, sum_e_beta]
    _ = if δ = μ then 1 else 0 := by
            rw [card_D]
            by_cases hEq : δ = μ
            · subst hEq
              simp only [sub_self, ↓reduceIte]
              exact inv_mul_cancel₀ (h2B_pow_ne_zero A h)
            · have hne : μ - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
              simp [hEq, hne]

lemma U_S_inv_mul (A h : ℕ) : U_S_inv A h * U_S A h = 1 := by
  ext δ μ
  simp only [U_S, U_S_inv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  calc
    ∑ γ : D A h, (I ^ h / (2 * Bval A : ℂ) ^ h) * e (beta A h δ γ) *
        (((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h γ μ))
        = (((-I) ^ h / (2 * Bval A : ℂ) ^ h) * (I ^ h / (2 * Bval A : ℂ) ^ h)) *
          ∑ γ : D A h, e (beta A h (δ - μ) γ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [e_beta_sub_left, beta_symm A h γ μ, e_neg]
            ring
    _ = (((2 * Bval A : ℂ) ^ 2) ^ h)⁻¹ *
          (if δ - μ = 0 then (Fintype.card (D A h) : ℂ) else 0) := by
            rw [hUS_factor, sum_e_beta]
    _ = if δ = μ then 1 else 0 := by
            rw [card_D]
            by_cases hEq : δ = μ
            · subst hEq
              simp only [sub_self, ↓reduceIte]
              exact inv_mul_cancel₀ (h2B_pow_ne_zero A h)
            · have hne : δ - μ ≠ 0 := sub_ne_zero.mpr hEq
              simp [hEq, hne]

/-- Unit form of `U_T`. -/
def U_T_unit (A h : ℕ) : (Matrix (D A h) (D A h) ℂ)ˣ :=
  ⟨U_T A h, U_T_inv A h, U_T_mul_inv A h, U_T_inv_mul A h⟩

/-- Unit form of `U_S`. -/
def U_S_unit (A h : ℕ) : (Matrix (D A h) (D A h) ℂ)ˣ :=
  ⟨U_S A h, U_S_inv A h, U_S_mul_inv A h, U_S_inv_mul A h⟩

/-- Heisenberg shift operator `(X_op a)_{δ, γ} = 1_{γ = δ + a}`. -/
def X_op (A h : ℕ) (a : D A h) : Matrix (D A h) (D A h) ℂ :=
  Matrix.of fun δ γ => if γ = δ + a then 1 else 0

/-- Heisenberg phase operator `(Z_op a)_{δ, γ} = e(beta(a, δ)) 1_{γ = δ}`. -/
def Z_op (A h : ℕ) (a : D A h) : Matrix (D A h) (D A h) ℂ :=
  Matrix.diagonal (fun δ => e (beta A h a δ))

/-- Weyl operator `V_op r s a = e(-rs Q(a)) X_{ra} Z_{sa}`. -/
def V_op (A h : ℕ) (r s : ℤ) (a : D A h) : Matrix (D A h) (D A h) ℂ :=
  e (-(r : ℚ) * (s : ℚ) * Q A h a) • (X_op A h (r • a) * Z_op A h (s • a))

lemma X_op_mul (A h : ℕ) (a b : D A h) :
    X_op A h a * X_op A h b = X_op A h (a + b) := by
  ext δ μ
  simp only [X_op, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (δ + a)]
  · simp [add_assoc]
  · intro γ _ hγ
    simp [hγ]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

lemma Z_op_mul (A h : ℕ) (a b : D A h) :
    Z_op A h a * Z_op A h b = Z_op A h (a + b) := by
  ext δ μ
  simp only [Z_op, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs
  · exact (e_beta_add_left A h a b δ).symm
  · rfl

lemma X_op_mul_Z_op (A h : ℕ) (a b : D A h) :
    X_op A h a * Z_op A h b = e (beta A h a b) • (Z_op A h b * X_op A h a) := by
  ext δ μ
  simp only [X_op, Z_op, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs with hEq
  · subst hEq
    rw [one_mul, mul_one, e_beta_add_right, beta_symm A h b a]
    ring
  · simp

lemma Z_op_mul_X_op (A h : ℕ) (a b : D A h) :
    Z_op A h b * X_op A h a = e (-beta A h a b) • (X_op A h a * Z_op A h b) := by
  rw [X_op_mul_Z_op, smul_smul, e_neg, inv_mul_cancel₀ (e_ne_zero _), one_smul]

lemma U_T_conj_Z_op (A h : ℕ) (a : D A h) :
    U_T A h * Z_op A h a * U_T_inv A h = Z_op A h a := by
  ext δ μ
  simp only [U_T, U_T_inv, Z_op, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs
  · rw [mul_right_comm, ← e_add, add_neg_cancel, e_zero, one_mul]
  · rfl

lemma U_T_conj_X_op (A h : ℕ) (a : D A h) :
    U_T A h * X_op A h a * U_T_inv A h = e (Q A h a) • (X_op A h a * Z_op A h (-a)) := by
  ext δ μ
  simp only [U_T, U_T_inv, X_op, Z_op, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs with hEq
  · subst hEq
    have hQ : e (Q A h (δ + a)) = e (Q A h δ) * e (Q A h a) * e (beta A h a δ) := by
      rw [e_Q_add, beta_symm A h δ a]
    have h1 : e (-Q A h (δ + a)) = (e (Q A h δ))⁻¹ * (e (Q A h a))⁻¹ * (e (beta A h a δ))⁻¹ := by
      rw [e_neg, hQ, mul_inv, mul_inv]
    have h2 : e (beta A h (-a) (δ + a)) = (e (beta A h a δ))⁻¹ * (e (Q A h a))⁻¹ ^ 2 := by
      rw [e_beta_neg_left, e_beta_add_right, beta_self,
        show (2 : ℚ) * Q A h a = Q A h a + Q A h a by ring, e_add, mul_inv, mul_inv, sq]
    rw [h1, h2]
    have hne1 := e_ne_zero (Q A h δ)
    have hne2 := e_ne_zero (Q A h a)
    field_simp [hne1, hne2]
  · simp

lemma U_T_conj_V_op (A h : ℕ) (r s : ℤ) (a : D A h) :
    U_T A h * V_op A h r s a * U_T_inv A h = V_op A h r (s - r) a := by
  simp only [V_op, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : U_T A h * (X_op A h (r • a) * Z_op A h (s • a)) * U_T_inv A h =
      (U_T A h * X_op A h (r • a) * U_T_inv A h) * (U_T A h * Z_op A h (s • a) * U_T_inv A h) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U_T_inv A h), U_T_inv_mul, Matrix.one_mul]
  rw [h1, U_T_conj_X_op, U_T_conj_Z_op, Matrix.smul_mul, Matrix.mul_assoc, Z_op_mul, smul_smul,
    e_Q_smul, ← e_add]
  have hsmul : -(r • a) + s • a = (s - r) • a := by
    rw [← neg_smul, ← add_smul, neg_add_eq_sub]
  rw [hsmul]
  congr 2
  push_cast
  ring

lemma U_S_conj_X_op (A h : ℕ) (a : D A h) :
    U_S A h * X_op A h a * U_S_inv A h = Z_op A h a := by
  ext δ μ
  simp only [U_S, U_S_inv, X_op, Z_op, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  have hinner : ∀ x : D A h, (∑ y : D A h, ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ y) *
      if x = y + a then 1 else 0) =
      ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ (x - a)) := by
    intro x
    rw [Finset.sum_eq_single (x - a)]
    · simp [sub_add_cancel]
    · intro y _ hy
      have hne : x ≠ y + a := fun heq => hy (eq_sub_of_add_eq heq.symm)
      simp [hne]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  simp_rw [hinner]
  calc
    ∑ x : D A h, ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ (x - a)) *
        ((I ^ h / (2 * Bval A : ℂ) ^ h) * e (beta A h x μ))
        = (((-I) ^ h / (2 * Bval A : ℂ) ^ h) * (I ^ h / (2 * Bval A : ℂ) ^ h)) *
          e (beta A h a δ) * ∑ x : D A h, e (beta A h (μ - δ) x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [e_neg, e_beta_sub_right, mul_inv, inv_inv, beta_symm A h δ a,
              e_beta_sub_left, beta_symm A h μ x]
            ring
    _ = (((2 * Bval A : ℂ) ^ 2) ^ h)⁻¹ * e (beta A h a δ) *
          (if μ - δ = 0 then (Fintype.card (D A h) : ℂ) else 0) := by
            rw [hUS_factor, sum_e_beta]
    _ = if δ = μ then e (beta A h a δ) else 0 := by
            rw [card_D]
            by_cases hEq : δ = μ
            · subst hEq
              simp only [sub_self, ↓reduceIte]
              rw [mul_comm _ (e _), mul_assoc, inv_mul_cancel₀ (h2B_pow_ne_zero A h), mul_one]
            · have hne : μ - δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
              simp [hEq, hne]

lemma U_S_conj_Z_op (A h : ℕ) (a : D A h) :
    U_S A h * Z_op A h a * U_S_inv A h = X_op A h (-a) := by
  ext δ μ
  rw [Matrix.mul_apply]
  have hentry : ∀ γ : D A h, (U_S A h * Z_op A h a) δ γ =
      ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ γ) * e (beta A h a γ) := by
    intro γ
    simp [U_S, Z_op, Matrix.mul_diagonal]
  simp_rw [hentry]
  simp only [U_S_inv, X_op, Matrix.of_apply]
  calc
    ∑ γ : D A h, ((-I) ^ h / (2 * Bval A : ℂ) ^ h) * e (-beta A h δ γ) * e (beta A h a γ) *
        ((I ^ h / (2 * Bval A : ℂ) ^ h) * e (beta A h γ μ))
        = (((-I) ^ h / (2 * Bval A : ℂ) ^ h) * (I ^ h / (2 * Bval A : ℂ) ^ h)) *
          ∑ γ : D A h, e (beta A h (μ - (δ + -a)) γ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun γ _ => ?_
            rw [e_beta_sub_left, e_beta_add_left, e_beta_neg_left, mul_inv, inv_inv,
              e_neg, beta_symm A h γ μ]
            ring
    _ = (((2 * Bval A : ℂ) ^ 2) ^ h)⁻¹ *
          (if μ - (δ + -a) = 0 then (Fintype.card (D A h) : ℂ) else 0) := by
            rw [hUS_factor, sum_e_beta]
    _ = if μ = δ + -a then 1 else 0 := by
            rw [card_D]
            by_cases hEq : μ = δ + -a
            · subst hEq
              simp only [sub_self, ↓reduceIte]
              exact inv_mul_cancel₀ (h2B_pow_ne_zero A h)
            · have hne : μ - (δ + -a) ≠ 0 := sub_ne_zero.mpr hEq
              simp [hEq, hne]

lemma U_S_conj_V_op (A h : ℕ) (r s : ℤ) (a : D A h) :
    U_S A h * V_op A h r s a * U_S_inv A h = V_op A h (-s) r a := by
  simp only [V_op, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : U_S A h * (X_op A h (r • a) * Z_op A h (s • a)) * U_S_inv A h =
      (U_S A h * X_op A h (r • a) * U_S_inv A h) * (U_S A h * Z_op A h (s • a) * U_S_inv A h) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U_S_inv A h), U_S_inv_mul, Matrix.one_mul]
  rw [h1, U_S_conj_X_op, U_S_conj_Z_op, Z_op_mul_X_op, smul_smul, ← neg_smul]
  have hbeta : e (-beta A h ((-s) • a) (r • a)) = e (2 * (r : ℚ) * (s : ℚ) * Q A h a) := by
    have hinner : e (beta A h ((-s) • a) (r • a)) = e (-(2 * (r : ℚ) * (s : ℚ) * Q A h a)) := by
      rw [e_beta_smul_left, e_int_mul, e_beta_smul_right, beta_self, ← e_int_mul]
      congr 1
      push_cast
      ring
    rw [e_neg, hinner, e_neg, inv_inv]
  rw [hbeta, ← e_add]
  congr 2
  push_cast
  ring

/-- `V_op r s a` depends only on `(r, s)` modulo `N₀`. -/
lemma V_op_congr (A h : ℕ) {r₁ r₂ s₁ s₂ : ℤ}
    (hr : (r₁ : ZMod (N0 A)) = (r₂ : ZMod (N0 A)))
    (hs : (s₁ : ZMod (N0 A)) = (s₂ : ZMod (N0 A))) (a : D A h) :
    V_op A h r₁ s₁ a = V_op A h r₂ s₂ a := by
  obtain ⟨kr, rfl⟩ := (zmod_lift_eq_iff r₁ r₂).mp hr
  obtain ⟨ks, rfl⟩ := (zmod_lift_eq_iff s₁ s₂).mp hs
  have hr_smul : (r₂ + (N0 A : ℤ) * kr) • a = r₂ • a := by
    rw [add_smul, mul_comm (N0 A : ℤ), SemigroupAction.mul_smul, N0_smul_D, smul_zero, add_zero]
  have hs_smul : (s₂ + (N0 A : ℤ) * ks) • a = s₂ • a := by
    rw [add_smul, mul_comm (N0 A : ℤ), SemigroupAction.mul_smul, N0_smul_D, smul_zero, add_zero]
  simp only [V_op, hr_smul, hs_smul]
  congr 1
  obtain ⟨q, hq⟩ := N0_mul_Q_int A h a
  apply e_eq_of_sub_int
  refine ⟨-(r₂ * ks + kr * s₂ + (N0 A : ℤ) * kr * ks) * q, ?_⟩
  push_cast
  have hsub : -((r₂ : ℚ) + (N0 A : ℚ) * (kr : ℚ)) * ((s₂ : ℚ) + (N0 A : ℚ) * (ks : ℚ)) * Q A h a -
      -(r₂ : ℚ) * (s₂ : ℚ) * Q A h a =
      -((r₂ : ℚ) * (ks : ℚ) + (kr : ℚ) * (s₂ : ℚ) + (N0 A : ℚ) * (kr : ℚ) * (ks : ℚ)) *
        ((N0 A : ℚ) * Q A h a) := by ring
  rw [hsub, hq]

/-! ### The Weil representation subgroup and the common multiplier on `Γ₁(N₀)` -/

/-- The subgroup of `SL(2, ℤ) × (Matrix (D A h) (D A h) ℂ)ˣ` generated by
`(T, U_T_unit)` and `(S, U_S_unit)`. -/
def weilSubgroup (A h : ℕ) : Subgroup (SL(2, ℤ) × (Matrix (D A h) (D A h) ℂ)ˣ) :=
  Subgroup.closure {(ModularGroup.T, U_T_unit A h), (ModularGroup.S, U_S_unit A h)}

lemma T_mem_weilSubgroup (A h : ℕ) : (ModularGroup.T, U_T_unit A h) ∈ weilSubgroup A h :=
  Subgroup.subset_closure (by simp)

lemma S_mem_weilSubgroup (A h : ℕ) : (ModularGroup.S, U_S_unit A h) ∈ weilSubgroup A h :=
  Subgroup.subset_closure (by simp)

/-- Every `M ∈ SL(2, ℤ)` lifts to some `(M, U) ∈ weilSubgroup A h`. -/
lemma exists_weilMatrix (A h : ℕ) (M : SL(2, ℤ)) :
    ∃ U : (Matrix (D A h) (D A h) ℂ)ˣ, (M, U) ∈ weilSubgroup A h := by
  have hM : M ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  refine Subgroup.closure_induction (p := fun g _ => ∃ U, (g, U) ∈ weilSubgroup A h)
    ?_ ?_ ?_ ?_ hM
  · intro g hg
    rcases hg with rfl | rfl
    · exact ⟨U_S_unit A h, S_mem_weilSubgroup A h⟩
    · exact ⟨U_T_unit A h, T_mem_weilSubgroup A h⟩
  · exact ⟨1, (weilSubgroup A h).one_mem⟩
  · rintro g₁ g₂ _ _ ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩
    exact ⟨U₁ * U₂, (weilSubgroup A h).mul_mem hU₁ hU₂⟩
  · rintro g _ ⟨U, hU⟩
    refine ⟨U⁻¹, ?_⟩
    have hinv := (weilSubgroup A h).inv_mem hU
    rwa [Prod.inv_mk] at hinv

/-- Right action of `M⁻¹` on pairs `(r, s) ∈ ℤ × ℤ` as row vectors. -/
def rowAct (M : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (v.1 * M⁻¹ 0 0 + v.2 * M⁻¹ 1 0, v.1 * M⁻¹ 0 1 + v.2 * M⁻¹ 1 1)

lemma rowAct_one (v : ℤ × ℤ) : rowAct 1 v = v := by
  simp [rowAct]

lemma rowAct_mul (M₁ M₂ : SL(2, ℤ)) (v : ℤ × ℤ) :
    rowAct (M₁ * M₂) v = rowAct M₁ (rowAct M₂ v) := by
  simp only [rowAct, _root_.mul_inv_rev, coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

lemma rowAct_T (r s : ℤ) : rowAct ModularGroup.T (r, s) = (r, s - r) := by
  have hTinv : (ModularGroup.T⁻¹ : SL(2, ℤ)) = ⟨!![1, -1; 0, 1], by decide⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  simp only [rowAct, hTinv]
  ext
  · norm_num
  · norm_num; ring

lemma rowAct_S (r s : ℤ) : rowAct ModularGroup.S (r, s) = (-s, r) := by
  have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = ⟨!![0, 1; -1, 0], by decide⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  simp only [rowAct, hSinv]
  ext <;> norm_num

/-- Conjugation law of `weilSubgroup A h` on the Weyl operators `V_op`. -/
lemma weilSubgroup_conj_V_op (A h : ℕ) {M : SL(2, ℤ)} {U : (Matrix (D A h) (D A h) ℂ)ˣ}
    (hMU : (M, U) ∈ weilSubgroup A h) (r s : ℤ) (a : D A h) :
    U.val * V_op A h r s a * U⁻¹.val =
      V_op A h (rowAct M (r, s)).1 (rowAct M (r, s)).2 a := by
  revert r s
  refine Subgroup.closure_induction
    (p := fun p _ => ∀ r s : ℤ, p.2.val * V_op A h r s a * p.2⁻¹.val =
      V_op A h (rowAct p.1 (r, s)).1 (rowAct p.1 (r, s)).2 a)
    ?_ ?_ ?_ ?_ hMU
  · intro p hp r s
    rcases hp with rfl | rfl
    · rw [rowAct_T]
      exact U_T_conj_V_op A h r s a
    · rw [rowAct_S]
      exact U_S_conj_V_op A h r s a
  · intro r s
    simp [rowAct_one]
  · intro p₁ p₂ _ _ ih₁ ih₂ r s
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, _root_.mul_inv_rev, rowAct_mul]
    calc
      p₁.2.val * p₂.2.val * V_op A h r s a * (p₂.2⁻¹.val * p₁.2⁻¹.val)
          = p₁.2.val * (p₂.2.val * V_op A h r s a * p₂.2⁻¹.val) * p₁.2⁻¹.val := by
            simp [Matrix.mul_assoc]
      _ = p₁.2.val * V_op A h (rowAct p₂.1 (r, s)).1 (rowAct p₂.1 (r, s)).2 a * p₁.2⁻¹.val := by
            rw [ih₂ r s]
      _ = V_op A h (rowAct p₁.1 (rowAct p₂.1 (r, s))).1 (rowAct p₁.1 (rowAct p₂.1 (r, s))).2 a := by
            rw [ih₁]
  · intro p _ ih r s
    simp only [Prod.fst_inv, Prod.snd_inv, inv_inv]
    let v := rowAct p.1⁻¹ (r, s)
    have hv : rowAct p.1 v = (r, s) := by
      rw [← rowAct_mul, mul_inv_cancel, rowAct_one]
    have hstep := ih v.1 v.2
    rw [hv] at hstep
    calc
      p.2⁻¹.val * V_op A h r s a * p.2.val
          = p.2⁻¹.val * (p.2.val * V_op A h v.1 v.2 a * p.2⁻¹.val) * p.2.val := by
            rw [hstep]
      _ = (p.2⁻¹.val * p.2.val) * V_op A h v.1 v.2 a * (p.2⁻¹.val * p.2.val) := by
            simp [Matrix.mul_assoc]
      _ = V_op A h v.1 v.2 a := by simp

/-- Any matrix in `weilSubgroup A h` over `Γ(N₀)` is a nonzero scalar multiple of the identity. -/
lemma weilSubgroup_Gamma_scalar (A h : ℕ) {M : SL(2, ℤ)} {U : (Matrix (D A h) (D A h) ℂ)ˣ}
    (hMU : (M, U) ∈ weilSubgroup A h) (hM : M ∈ CongruenceSubgroup.Gamma (N0 A)) :
    ∃ c : ℂ, c ≠ 0 ∧ U.val = c • (1 : Matrix (D A h) (D A h) ℂ) := by
  have hMinv : M⁻¹ ∈ CongruenceSubgroup.Gamma (N0 A) := (CongruenceSubgroup.Gamma (N0 A)).inv_mem hM
  rw [CongruenceSubgroup.Gamma_mem] at hMinv
  have hcomm : ∀ r s : ℤ, ∀ a : D A h, U.val * V_op A h r s a = V_op A h r s a * U.val := by
    intro r s a
    have hconj := weilSubgroup_conj_V_op A h hMU r s a
    have hV : V_op A h (rowAct M (r, s)).1 (rowAct M (r, s)).2 a = V_op A h r s a := by
      apply V_op_congr A h
      · simp only [rowAct, Int.cast_add, Int.cast_mul]
        rw [hMinv.1, hMinv.2.2.1]
        simp
      · simp only [rowAct, Int.cast_add, Int.cast_mul]
        rw [hMinv.2.1, hMinv.2.2.2]
        simp
    rw [hV] at hconj
    calc
      U.val * V_op A h r s a = U.val * V_op A h r s a * (U⁻¹.val * U.val) := by simp
      _ = (U.val * V_op A h r s a * U⁻¹.val) * U.val := by simp [Matrix.mul_assoc]
      _ = V_op A h r s a * U.val := by rw [hconj]
  have hcommZ : ∀ a : D A h, U.val * Z_op A h a = Z_op A h a * U.val := by
    intro a
    have h0 := hcomm 0 1 a
    have hX0 : X_op A h 0 = 1 := by
      ext δ γ; simp [X_op, Matrix.one_apply, eq_comm]
    simp only [V_op, Int.cast_zero, neg_zero, zero_mul, e_zero, one_smul, zero_smul,
      hX0, Matrix.one_mul] at h0
    exact h0
  have hcommX : ∀ a : D A h, U.val * X_op A h a = X_op A h a * U.val := by
    intro a
    have h0 := hcomm 1 0 a
    have hZ0 : Z_op A h 0 = 1 := by
      ext δ γ
      simp only [Z_op, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      · simp [beta, beta1, beta1Int, e_zero]
      · rfl
    simp only [V_op, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, e_zero, one_smul,
      zero_smul, hZ0, Matrix.mul_one] at h0
    exact h0
  have hdiag : ∀ δ γ : D A h, δ ≠ γ → U.val δ γ = 0 := by
    intro δ γ hne
    have hex : ∃ a : D A h, e (beta A h a (γ - δ)) ≠ 1 := by
      by_contra hall
      push Not at hall
      have h0 : γ - δ = 0 := beta_nondegenerate A h (γ - δ) fun a => by
        rw [beta_symm]; exact hall a
      exact hne (sub_eq_zero.mp h0).symm
    obtain ⟨a, ha⟩ := hex
    have hEq := congrFun (congrFun (hcommZ a) δ) γ
    simp only [Z_op, Matrix.mul_diagonal, Matrix.diagonal_mul] at hEq
    have hsub : U.val δ γ * (e (beta A h a γ) - e (beta A h a δ)) = 0 := by
      rw [mul_sub, hEq, mul_comm (e (beta A h a δ)), sub_self]
    have hdiff : e (beta A h a γ) - e (beta A h a δ) ≠ 0 := by
      intro h0
      have hEq' : e (beta A h a γ) = e (beta A h a δ) := sub_eq_zero.mp h0
      apply ha
      rw [e_beta_sub_right, hEq', mul_inv_cancel₀ (e_ne_zero _)]
    exact (mul_eq_zero.mp hsub).resolve_right hdiff
  have hconst : ∀ δ : D A h, U.val δ δ = U.val 0 0 := by
    intro δ
    have hEq := congrFun (congrFun (hcommX δ) 0) δ
    simp only [X_op, Matrix.mul_apply, Matrix.of_apply] at hEq
    have hL : ∑ x : D A h, U.val 0 x * (if δ = x + δ then 1 else 0) = U.val 0 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro x _ hx
        have : δ ≠ x + δ := fun h => hx (by simpa using h.symm)
        simp [this]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have hR : ∑ x : D A h, (if x = 0 + δ then 1 else 0) * U.val x δ = U.val δ δ := by
      rw [Finset.sum_eq_single δ]
      · simp
      · intro x _ hx; simp [hx]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    rw [hL, hR] at hEq
    exact hEq.symm
  refine ⟨U.val 0 0, ?_, ?_⟩
  · intro h0
    have hUzero : U.val = 0 := by
      ext δ γ
      by_cases hEq : δ = γ
      · subst hEq; rw [hconst δ, h0]; rfl
      · exact hdiag δ γ hEq
    have h1 : (1 : Matrix (D A h) (D A h) ℂ) = 0 := by
      calc (1 : Matrix (D A h) (D A h) ℂ) = U.val * U⁻¹.val := by simp
        _ = 0 := by rw [hUzero, Matrix.zero_mul]
    have h10 := congrFun (congrFun h1 0) 0
    simp at h10
  · ext δ γ
    by_cases hEq : δ = γ
    · subst hEq; simp [hconst δ]
    · simp [hdiag δ γ hEq, hEq]

/-- Every matrix in `weilSubgroup A h` over `Γ₁(N₀)` acts on all integral cosets `deltaZ A h z`
by the same nonzero scalar `c`. -/
lemma weilSubgroup_Gamma1_common_scalar (A h : ℕ) {M : SL(2, ℤ)}
    {U : (Matrix (D A h) (D A h) ℂ)ˣ}
    (hMU : (M, U) ∈ weilSubgroup A h) (hM : M ∈ CongruenceSubgroup.Gamma1 (N0 A)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : Fin h → ZMod (Bval A), ∀ γ : D A h,
      U.val (deltaZ A h z) γ = if γ = deltaZ A h z then c else 0 := by
  let b : ℤ := M 0 1
  have hM' : M * ModularGroup.T ^ (-b) ∈ CongruenceSubgroup.Gamma (N0 A) := by
    rw [CongruenceSubgroup.Gamma1_mem] at hM
    rw [CongruenceSubgroup.Gamma_mem]
    have hTpow : ∀ i j, (ModularGroup.T ^ (-b) : SL(2, ℤ)) i j = !![1, -b; 0, 1] i j := by
      intro i j
      simp [ModularGroup.coe_T_zpow]
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hTpow, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_zero, Int.cast_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hM.1]
    · simp [hM.1, b]
    · simp [hM.2.2]
    · simp [hM.2.2, hM.2.1]
  have hMU' : (M * ModularGroup.T ^ (-b), U * U_T_unit A h ^ (-b)) ∈ weilSubgroup A h := by
    have hTpow : (ModularGroup.T ^ (-b), U_T_unit A h ^ (-b)) ∈ weilSubgroup A h := by
      change (ModularGroup.T, U_T_unit A h) ^ (-b) ∈ weilSubgroup A h
      exact (weilSubgroup A h).zpow_mem (T_mem_weilSubgroup A h) (-b)
    exact (weilSubgroup A h).mul_mem hMU hTpow
  obtain ⟨c, hc0, hc⟩ := weilSubgroup_Gamma_scalar A h hMU' hM'
  have hUeq : U.val = c • (U_T_unit A h ^ b).val := by
    calc U.val = (U * U_T_unit A h ^ (-b) * U_T_unit A h ^ b).val := by simp [mul_assoc]
      _ = (U * U_T_unit A h ^ (-b)).val * (U_T_unit A h ^ b).val := rfl
      _ = (c • (1 : Matrix (D A h) (D A h) ℂ)) * (U_T_unit A h ^ b).val := by rw [hc]
      _ = c • (U_T_unit A h ^ b).val := by simp
  have hUTzpow : ∀ n : ℤ, (U_T_unit A h ^ n).val =
      Matrix.diagonal (fun δ => (e (Q A h δ)) ^ n) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      ext δ γ; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | succ k ih =>
      rw [_root_.zpow_add_one, Units.val_mul, ih]
      change Matrix.diagonal (fun δ => e (Q A h δ) ^ (k : ℤ)) * U_T A h = _
      rw [U_T, Matrix.diagonal_mul_diagonal]
      congr 1
    | pred k ih =>
      rw [_root_.zpow_sub_one, Units.val_mul, ih]
      change Matrix.diagonal (fun δ => e (Q A h δ) ^ (-(k : ℤ))) * U_T_inv A h = _
      rw [U_T_inv, Matrix.diagonal_mul_diagonal]
      congr 1; funext δ
      rw [e_neg]
      exact (zpow_sub_one₀ (e_ne_zero _) (-(k : ℤ))).symm
  refine ⟨c, hc0, fun z γ => ?_⟩
  rw [hUeq, hUTzpow b]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, e_Q_deltaZ, _root_.one_zpow, Matrix.one_zpow]
  by_cases hEq : γ = deltaZ A h z
  · subst hEq; simp
  · simp [hEq, Ne.symm hEq]

end Sqrt12.Weil
