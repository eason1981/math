import ECSolve.PrimaryLeading
import ECSolve.PrimaryGenerator
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Nonvanishing of the characteristic-p coordinate

If f = A + BV generates the pth power of a finite point ideal, its norm is
a scalar times (X - x)^p. Differentiation and coprimality imply B divides
A'. The polynomial A cannot be constant. Otherwise evaluation at two
different roots of the two-torsion cubic would violate injectivity of
Frobenius. As deg(A) < p, we deduce deg(A) = deg(B) + 1. These are exactly
the two leading terms used by the logarithm.
-/

noncomputable section
namespace ECSolve.Primary

open Polynomial WeierstrassCurve Affine CoordinateRing

variable {K : Type*} [Field K] {W : Affine K} {p : ℕ} {A B : K[X]} {x y c : K}

theorem derivative_ne_zero_small [CharP K p] (hA : A.natDegree ≠ 0)
    (hlt : A.natDegree < p) : derivative A ≠ 0 := by
  have hn : (A.natDegree : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) h)
  have ha : A ≠ 0 := fun e => hA (by rw [e,natDegree_zero])
  intro e
  have hd := coeff_derivative A (A.natDegree-1)
  rw [e,coeff_zero,← Nat.cast_add_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero hA),
    ← leadingCoeff] at hd
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr ha) hn hd.symm

variable [NeZero (2 : K)] [CharP K p]

theorem odd_char (K : Type*) [Field K] [NeZero (2:K)] [CharP K p] (hp : p.Prime) :
    Odd p := by
  apply hp.odd_of_ne_two
  intro e
  exact NeZero.ne (2:K) (by simpa [e] using CharP.cast_eq_zero K p)

theorem norm_derivative (hN : A^2 - cubic W*B^2 = C c * (X-C x)^p)
    (hAB : IsCoprime A B) : B ∣ derivative A := by
  have h := congrArg derivative hN
  rw [derivative_sub,derivative_sq,derivative_mul,derivative_sq,derivative_mul,
    derivative_C,derivative_pow,CharP.cast_eq_zero K p,map_zero,zero_mul,
    zero_mul,zero_mul,mul_zero,add_zero] at h
  have htwo : IsCoprime B (C 2) :=
    ⟨0,C (2:K)⁻¹,by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ (NeZero.ne (2:K)),map_one]⟩
  apply (htwo.mul_right hAB.symm).dvd_of_dvd_mul_left
  refine ⟨derivative (cubic W)*B + cubic W*C 2*derivative B,?_⟩
  linear_combination h

theorem nonconstant_of_norm (hp : p.Prime) (hΔ : W.Δ ≠ 0) (hc : c ≠ 0)
    (hN : A^2 - cubic W*B^2 = C c * (X-C x)^p) : A.natDegree ≠ 0 := by
  intro h0
  rw [eq_C_of_natDegree_eq_zero h0] at hN
  letI : Fact p.Prime := ⟨hp⟩
  let L := W.twoTorsionPolynomial.toPoly.SplittingField
  let j : K →+* L := algebraMap K L
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2^2 by ring]
    exact pow_ne_zero _ (NeZero.ne (2:K))
  have ha : W.twoTorsionPolynomial.a ≠ 0 := h4
  obtain ⟨u,v,w,hroots⟩ := (Cubic.splits_iff_roots_eq_three (φ := j) ha).mp
    (SplittingField.splits W.twoTorsionPolynomial.toPoly)
  have hne := ((Cubic.discr_ne_zero_iff_roots_ne ha hroots).mp
    (W.twoTorsionPolynomial_discr_ne_zero (isUnit_iff_ne_zero.mpr (NeZero.ne (2:K)))
      (isUnit_iff_ne_zero.mpr hΔ))).1
  have hfac := Cubic.eq_prod_three_roots ha hroots
  have hmap := congrArg (fun D : K[X] => D.map j) (four_cubic W)
  rw [Cubic.map_toPoly,← hmap,Polynomial.map_mul,Polynomial.map_ofNat] at hfac
  have h4' : (4:L) ≠ 0 := by simpa only [map_ofNat,map_zero] using j.injective.ne h4
  have he (t : L) (ht : t = u ∨ t = v) :
      (j (A.coeff 0))^2 = j c * (t - j x)^p := by
    have hz : eval t ((cubic W).map j) = 0 := by
      have e := congrArg (eval t) hfac
      simp only [eval_mul,eval_sub,eval_ofNat,eval_X,eval_C] at e
      apply (mul_eq_zero.mp (show 4 * eval t ((cubic W).map j) = 0 from ?_)).resolve_left h4'
      rw [e]
      rcases ht with rfl | rfl <;> simp
    have ev := congrArg (fun F : K[X] => eval t (F.map j)) hN
    simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,
      eval_pow,eval_C,eval_sub,eval_mul,eval_X,hz,zero_mul,sub_zero] using ev
  have hh := (he u (.inl rfl)).symm.trans (he v (.inr rfl))
  have eqp : (u - j x)^p = (v - j x)^p := mul_left_cancel₀ ((_root_.map_ne_zero j).mpr hc) hh
  exact hne (sub_left_inj.mp (show u - j x = v - j x from frobenius_inj L p eqp))

omit [NeZero (2:K)] in
private theorem topPoly_next (h : A.natDegree = B.natDegree+1) (hb : B ≠ 0) :
    (topPoly A B).nextCoeff = A.leadingCoeff := by
  have he : (topPoly A B).natDegree = A.natDegree*2+1 := by
    rw [degree_topPoly _ hb]
    omega
  rw [nextCoeff_of_natDegree_pos (by omega),he,Nat.add_sub_cancel,topPoly,coeff_add,
    coeff_expand_mul (by decide : 0 < 2),coeff_mul_X_pow']
  split
  · rw [coeff_expand (by decide : 0 < 2),if_neg (by omega),add_zero]
    rfl
  rw [add_zero]
  rfl

theorem ratio_generator_ne_zero (hp : p.Prime) (hΔ : W.Δ ≠ 0) (h : W.Nonsingular x y)
    (hy : y ≠ W.negY x y) (hf : part W A B ≠ 0)
    (hgen : XYIdeal W x (C y)^p = Ideal.span {part W A B}) : ratio (part W A B) ≠ 0 := by
  obtain ⟨c,hc,hN⟩ := norm_generator h hgen
  have ha := nonconstant_of_norm hp hΔ hc hN
  have hd := expansion_degree_norm hf
  rw [expansion_part,hN,natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_C,natDegree_pow,natDegree_X_sub_C,mul_one,zero_add] at hd
  obtain ⟨m,hm⟩ := odd_char K hp
  have hb : B ≠ 0 := by
    intro e
    rw [topPoly,e,map_zero,zero_mul,add_zero,natDegree_expand] at hd
    omega
  rw [degree_topPoly _ hb] at hd
  have hd' := norm_derivative hN (coprime_generator h hy hp.pos hgen)
  have hn := natDegree_le_of_dvd hd' (derivative_ne_zero_small ha (show A.natDegree < p by omega))
  have hl := natDegree_derivative_lt ha
  have e : A.natDegree = B.natDegree + 1 := by omega
  rw [ratio]
  refine div_ne_zero ?_ (leadingCoeff_ne_zero.mpr (expansion_ne_zero hf))
  rw [expansion_part,topPoly_next e hb]
  exact leadingCoeff_ne_zero.mpr (fun a => ha (by rw [a,natDegree_zero]))

theorem ratio_ne_zero [DecidableEq K] (hp : p.Prime) (hΔ : W.Δ ≠ 0)
    {P : W.Point} (hne : P ≠ 0) (hk : p • P = 0)
    {f : W.CoordinateRing} (hf : f ≠ 0) (hgen : pointIdeal P^p = Ideal.span {f}) : ratio f ≠ 0 := by
  cases P with
  | zero => exact (hne rfl).elim
  | some a b h =>
    obtain ⟨A,B,rfl⟩ := exists_part f
    exact ratio_generator_ne_zero hp hΔ h (odd_y_ne h (odd_char K hp) hk) hf hgen

end ECSolve.Primary
