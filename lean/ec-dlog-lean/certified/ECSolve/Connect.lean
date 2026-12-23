import ECSolve.Branch
import ECSolve.AtOne

/-!
# A rational path connecting one marked point and the anchor

In rank two one coefficient of the equation may be solved for rationally.
The chosen interpolation has nonzero denominator both at T = 0 and at T = 1.
The higher coefficients of the theta parameter are obtained by the
three-variable lifting procedure of Chart.
-/

noncomputable section
namespace ECSolve.Chart

open PowerSeries ECIdentity ECIdentity.NodalDet ECIdentity.Uniqueness

variable {K : Type*} [Field K]

def line (x y : K) : K⟦X⟧ := C x + X * C (y-x)

theorem line_at_zero (x y : K) : constantCoeff (line x y) = x := by simp [line]

theorem line_at_one (x y : K) : AtOne (line x y) y := by
  have h := (AtOne.fixed x).add (AtOne.param.mul (AtOne.fixed (y-x)))
  simpa only [line, one_mul, add_sub_cancel] using h

def solveS (a r x y : K⟦X⟧) :=
  (y^2+(r*x+a)*y-x^3) * (unit x)⁻¹.val^2

theorem solveS_eq {x₀ : K} (h : x₀ ≠ 0) (a r x y : K⟦X⟧) (hx : constantCoeff x = x₀) :
    solveS a r x y * x^2 = y^2+(r*x+a)*y-x^3 := by
  have hc : (unit x)⁻¹.val*x = 1 := by
    exact (by simpa only [unit_ok h hx] using Units.inv_mul (unit x))
  rw [solveS, mul_assoc,← mul_pow,hc,one_pow,mul_one]

theorem solveS_curve {x₀ : K} (h : x₀ ≠ 0) (a r x y : K⟦X⟧) (hx : constantCoeff x = x₀) :
    cubic a r (solveS a r x y) x y = 0 := by
  unfold cubic
  rw [solveS_eq h a r x y hx]
  ring

theorem solveS_zero {a₀ r₀ s₀ x₀ y₀ : K} (h : x₀ ≠ 0)
    (he : cubic a₀ r₀ s₀ x₀ y₀ = 0) (a r x y : K⟦X⟧)
    (ha : constantCoeff a = a₀) (hr : constantCoeff r = r₀)
    (hx : constantCoeff x = x₀) (hy : constantCoeff y = y₀) :
    constantCoeff (solveS a r x y) = s₀ := by
  have ht := congrArg constantCoeff (solveS_eq h a r x y hx)
  simp only [map_add,map_sub,map_pow,map_mul,ha,hr,hx,hy] at ht
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  unfold cubic at he
  linear_combination ht + he

theorem solveS_one {a₁ r₁ s₁ x₀ x₁ y₁ : K} (h : x₀ ≠ 0) (h' : x₁ ≠ 0)
    (he : cubic a₁ r₁ s₁ x₁ y₁ = 0) (a r x y : K⟦X⟧)
    (ha : AtOne a a₁) (hr : AtOne r r₁) (hx : constantCoeff x = x₀)
    (hx' : AtOne x x₁) (hy : AtOne y y₁) :
    AtOne (solveS a r x y) s₁ := by
  have ht := ((hy.pow 2).add (((hr.mul hx').add ha).mul hy)).sub (hx'.pow 3)
  apply AtOne.of_eq_mul (hx'.pow 2) (pow_ne_zero 2 h') ht (solveS_eq h a r x y hx)
  unfold cubic at he
  linear_combination -he

/-- A point in coordinates adapted to the distinguished base. -/
structure Input (K : Type*) [Field K] where
  a : K
  r : K
  s : K
  x : K
  y : K
  ha : a ≠ 0
  hs : s ≠ 0
  hx : x ≠ 0
  onCurve : cubic a r s x y = 0

namespace Input

variable (B : Input K) {z : Fin 2 → K} (h : Seeds z 0)

def X₀ (z : Fin 2 → K) := nodalX (z 1)-nodalX (z 0)
def Y₀ := y₀ h (i := 1) (by decide)

theorem x_start (h : Seeds z 0) : X₀ z ≠ 0 :=
  sub_ne_zero.mpr (h.sep 1 0 (by decide))

def path : Path z 0 where
  a := line (a₀ (z 0)) B.a
  r := line (r₀ (z 0)) B.r
  s := solveS (line (a₀ (z 0)) B.a) (line (r₀ (z 0)) B.r)
    (line (X₀ z) B.x) (line (Y₀ h) B.y)
  ξ := ![0,line (X₀ z) B.x]
  ha := line_at_zero _ _
  hr := line_at_zero _ _
  hs := solveS_zero (x_start h) (nodal_equation h (i := 1) (by decide)) _ _ _ _
    (line_at_zero ..) (line_at_zero ..) (line_at_zero ..) (line_at_zero ..)
  hξ i := by
    fin_cases i
    · exact (map_zero _).trans (sub_self _).symm
    · exact line_at_zero _ _
  origin := rfl

abbrev first : Fin 2 → ℤ := axis 0
abbrev second : Fin 2 → ℤ := axis 1

def lifted := (B.path h).frame h

theorem anchor : (B.lifted h).e = first := rfl

theorem eva : AtOne (B.lifted h).a B.a := line_at_one _ _
theorem evr : AtOne (B.lifted h).r B.r := line_at_one _ _
theorem evs : AtOne (B.lifted h).s B.s :=
  solveS_one (x_start h) B.hx B.onCurve _ _ _ _ (line_at_one ..) (line_at_one ..)
    (line_at_zero ..) (line_at_one ..) (line_at_one ..)

theorem marked : (B.lifted h).Mark second (line (X₀ z) B.x) (line (Y₀ h) B.y) :=
  (B.path h).specified h (i := 1) (by decide) _ (line_at_zero ..)
    (solveS_curve (x_start h) _ _ _ _ (line_at_zero ..))

end Input
end ECSolve.Chart
