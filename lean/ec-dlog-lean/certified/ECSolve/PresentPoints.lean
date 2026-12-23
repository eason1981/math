import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Transporting Weierstrass points across a field isomorphism

The equation is mapped coefficient by coefficient. The map on points
sends infinity to infinity and applies the field map to each affine
coordinate. The chord and tangent formulas show that it is additive.
-/

namespace ECSolve.Present
open WeierstrassCurve WeierstrassCurve.Affine

variable {K L : Type*} [Field K] [Field L] {W : Affine K}

def push (f : K →+* L) : W.Point → (W.map f).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (f x) (f y) ((map_nonsingular _ f.injective x y).mpr h)

theorem smooth (f : K →+* L) (hd : W.Δ ≠ 0) : (W.map f).Δ ≠ 0 := by
  rw [map_Δ]
  exact (map_ne_zero_iff f f.injective).mpr hd

theorem hom_apply (e : K ≃+* L) (x : K) : e.toRingHom x = e x := rfl

theorem preimage (e : K ≃+* L) {x y : L}
    (h : (W.map e.toRingHom).toAffine.Nonsingular x y) :
    W.Nonsingular (e.symm x) (e.symm y) := by
  apply (map_nonsingular _ e.toRingHom.injective _ _).mp
  simpa only [hom_apply,RingEquiv.apply_symm_apply] using h

def pull (e : K ≃+* L) : (W.map e.toRingHom).toAffine.Point → W.Point
  | .zero => .zero
  | .some x y h => .some (e.symm x) (e.symm y) (preimage e h)

theorem pull_push (e : K ≃+* L) (P : W.Point) :
    pull e (push e.toRingHom P) = P := by
  cases P with
  | zero => rfl
  | some x y h => simp only [pull,push,hom_apply,RingEquiv.symm_apply_apply]

theorem push_pull (e : K ≃+* L) (P : (W.map e.toRingHom).toAffine.Point) :
    push e.toRingHom (pull e P) = P := by
  cases P with
  | zero => rfl
  | some x y h => simp only [pull,push,hom_apply,RingEquiv.apply_symm_apply]

variable [DecidableEq K] [DecidableEq L]

theorem push_add (f : K →+* L) (P Q : W.Point) : push f (P+Q) = push f P + push f Q := by
  rcases P with _ | ⟨x₁,y₁,h₁⟩
  · simp only [← Point.zero_def,zero_add,show push f (0 : W.Point) = 0 by rfl]
  rcases Q with _ | ⟨x₂,y₂,h₂⟩
  · simp only [← Point.zero_def,add_zero,show push f (0 : W.Point) = 0 by rfl]
  by_cases hv : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · have hy : f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂) := by rw [hv.2,map_negY]
    rw [Point.add_of_Y_eq hv.1 hv.2,push,push,Point.add_of_Y_eq (congrArg f hv.1) hy]
    rfl
  have hn : ¬ (f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := by
    rw [map_negY,f.injective.eq_iff,f.injective.eq_iff]
    exact hv
  simp only [Point.add_some hv,push,Point.add_some hn,map_slope,map_addX,map_addY]

/-- The actual coordinate maps constitute a two-sided group equivalence. -/
def points (W : Affine K) (e : K ≃+* L) :
    W.Point ≃+ (W.map e.toRingHom).toAffine.Point where
  toFun := push e.toRingHom
  invFun := pull e
  left_inv := pull_push e
  right_inv := push_pull e
  map_add' := push_add e.toRingHom

theorem points_affine (e : K ≃+* L) {x y : K} (h : W.Nonsingular x y) :
    points W e (.some x y h) =
      .some (e x) (e y) ((map_nonsingular _ e.toRingHom.injective x y).mpr h) := rfl

theorem points_symm_affine (e : K ≃+* L) {x y : L}
    (h : (W.map e.toRingHom).toAffine.Nonsingular x y) :
    (points W e).symm (.some x y h) = .some (e.symm x) (e.symm y) (preimage e h) := rfl

end ECSolve.Present
