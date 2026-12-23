import ECSolve.ScalarDomain
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Recovering a quadratic from its values inside a translated box

Ordered second differences recover twice the polynomial, including
integer-valued polynomials with half-integral monomial coefficients.
Differences at missing sites on short sides have zero weight.
-/

namespace ECSolve.Scalar

open Finset MvPolynomial

variable {d : ℕ} {σ : Type*}

namespace Newton

abbrev Data (d : ℕ) := (Fin d → ℤ) → ℚ

def weight (x : Fin d → ℤ) (i j : Fin d) : ℚ :=
  (x i : ℚ) * ((x j : ℚ) - step i j)

/-- Twice the error of the degree-two Newton formula. -/
def error (x : Fin d → ℤ) : Data d →+ ℚ where
  toFun f := 2 * (f x - f 0) - (∑ i, 2 * (x i : ℚ) * (f (step i) - f 0)) -
    ∑ i, ∑ j, weight x i j * (f (step i + step j) + f 0 - f (step i) - f (step j))
  map_zero' := by simp
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring

theorem const (x : Fin d → ℤ) (c : ℚ) : error x (fun _ => c) = 0 := by
  simp [error]

theorem linear (x : Fin d → ℤ) (c : ℚ) (a : Fin d) :
    error x (fun y => c * y a) = 0 := by
  have h (i j : Fin d) : c * ↑((step i + step j) a) - c * step i a - c * step j a = 0 := by
    rw [Pi.add_apply, Int.cast_add]
    ring
  simp only [error, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, Int.cast_zero,
    mul_zero, add_zero, h]
  simp [step, mul_ite]
  ring

theorem cross (x : Fin d → ℤ) (c : ℚ) (a b : Fin d) :
    error x (fun y => c * y a * y b) = 0 := by
  have h (i j : Fin d) :
      c * ↑((step i + step j) a) * ↑((step i + step j) b) -
        c * step i a * step i b - c * step j a * step j b =
          c * step i a * step j b + c * step i b * step j a := by
    simp only [Pi.add_apply, Int.cast_add]
    ring
  simp only [error, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, Int.cast_zero,
    mul_zero, add_zero, h]
  simp [mul_add, sum_add_distrib, step, mul_ite]
  by_cases he : a = b
  · subst b
    simp [weight, step]
    ring
  · simp [weight, step, he, Ne.symm he]
    ring

theorem affine (x : Fin d → ℤ) (c r : ℚ) (a : Fin d) :
    error x (fun y => c * (r + y a)) = 0 := by
  have h : (fun y : Fin d → ℤ => c * (r + y a)) =
      (fun _ => c * r) + (fun y : Fin d → ℤ => c * y a) := by
    ext y
    exact mul_add _ _ _
  rw [h, map_add, const, linear, add_zero]

theorem product (x : Fin d → ℤ) (c r s : ℚ) (a b : Fin d) :
    error x (fun y => c * (r + y a) * (s + y b)) = 0 := by
  have h : (fun y : Fin d → ℤ => c * (r + y a) * (s + y b)) =
      (fun y : Fin d → ℤ => c*s * (r + y a)) + (fun y : Fin d → ℤ => c*r * y b) +
      (fun y : Fin d → ℤ => c * y a * y b) := by
    ext y
    simp only [Pi.add_apply]
    ring
  rw [h, map_add, map_add, affine, linear, cross, add_zero, add_zero]

private def Shape (p : MvPolynomial σ ℚ) : Prop :=
  (p.totalDegree ≤ 1 → (∃ c, p = C c) ∨ (∃ c i, p = C c * X i)) ∧
  (p.totalDegree ≤ 2 → (∃ c, p = C c) ∨ (∃ c i, p = C c * X i) ∨
    (∃ c i j, p = C c * X i * X j))

private theorem shape (s : σ →₀ ℕ) (c : ℚ) : Shape (monomial s c) := by
  refine induction_on_monomial (motive := Shape) ?_ ?_ s c
  · intro a
    exact ⟨fun _ => .inl ⟨a,rfl⟩, fun _ => .inl ⟨a,rfl⟩⟩
  · intro p i ih
    by_cases hp : p = 0
    · rw [hp, zero_mul]
      exact ⟨fun _ => .inl ⟨0,map_zero C |>.symm⟩, fun _ => .inl ⟨0,map_zero C |>.symm⟩⟩
    unfold Shape
    rw [totalDegree_mul_of_isDomain hp (X_ne_zero i), totalDegree_X]
    constructor
    · intro h
      exact .inr ⟨_,i,congrArg (· * X i) (totalDegree_eq_zero_iff_eq_C.mp (by omega))⟩
    · intro h
      rcases ih.1 (by omega) with ⟨a,rfl⟩|⟨a,j,rfl⟩
      · exact .inr (.inl ⟨a,i,rfl⟩)
      · exact .inr (.inr ⟨a,j,i,rfl⟩)

theorem interpolate (B : Domain σ d) (x : Fin d → ℤ) {p : MvPolynomial σ ℚ}
    (hp : p.totalDegree ≤ 2) :
    error x (fun y => ECIdentity.Joint.evalInt (B.point y) p) = 0 := by
  let E : MvPolynomial σ ℚ →+ Data d :=
    { toFun := fun q y => ECIdentity.Joint.evalInt (B.point y) q
      map_zero' := by ext y; simp [ECIdentity.Joint.evalInt]
      map_add' := by intros; ext y; simp [ECIdentity.Joint.evalInt] }
  change error x (E p) = _
  rw [p.as_sum, map_sum, map_sum]
  apply sum_eq_zero
  intro s hs
  have h := (shape s (p.coeff s)).2 ((totalDegree_monomial_le _ _).trans
    ((le_totalDegree hs).trans hp))
  rcases h with ⟨c,he⟩ | ⟨c,a,he⟩ | ⟨c,a,b,he⟩
  · rw [he]
    simpa only [E, ECIdentity.Joint.evalInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      eval_C] using const x c
  · rw [he]
    simpa only [E, ECIdentity.Joint.evalInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      eval_mul, eval_C, eval_X, Domain.point, Int.cast_add] using affine x c (B.lo a) (B.axis a)
  · rw [he]
    simpa only [E, ECIdentity.Joint.evalInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      eval_mul, eval_C, eval_X, Domain.point, Int.cast_add]
      using product x c (B.lo a) (B.lo b) (B.axis a) (B.axis b)

end Newton
end ECSolve.Scalar
