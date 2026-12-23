import ECSolve.Connect

/-!
# The two ordinates over a nodal abscissa

Polarization of the theta scale gives the constant term at the index
consisting of one marked column and twice the anchor. Its value determines
the ordinate without dividing by two. Inverting the marked parameter
interchanges the two distinct roots in every characteristic.
-/

noncomputable section
namespace ECSolve.Family

open PowerSeries Chart ECIdentity ECIdentity.TateAddition ECIdentity.Uniqueness
  ECIdentity.Scales ECIdentity.NodalDet

variable {ι K : Type*} [Field K]

theorem inverse_abscissa {z : K} (hz : z ≠ 0) (hu : 1-z ≠ 0) :
    nodalX z⁻¹ = nodalX z := by
  have h : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr (sub_ne_zero.mp hu).symm).symm
  rw [← sub_eq_zero,nodalX_difference _ _ (sub_ne_zero.mp hu).symm (sub_ne_zero.mp h).symm,
    mul_inv_cancel₀ hz,sub_self,mul_zero,zero_div]

/-- Initial net value at the index of the marked point plus twice the anchor. -/
def nodalPlus (x z : K) := x * (1-z) * (1-z*x^2) / ((1-x)^2 * (1-z*x)^2)

/-- Initial ordinate in the normalized coordinates of the anchor. -/
def nodalOrd (x z : K) :=
  nodalPlus x z * (nodalX z - nodalX x)^2 / a₀ x

theorem plus_den {x z : K} (hx : 1-x ≠ 0) (hz : 1-z ≠ 0)
    (hsep : nodalX z ≠ nodalX x) : (1-x)^2 * (1-z*x)^2 ≠ 0 := by
  have h := sub_ne_zero.mpr hsep
  rw [nodalX_difference _ _ (sub_ne_zero.mp hx).symm (sub_ne_zero.mp hz).symm,
    mul_comm x z] at h
  have hh : 1-z*x ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_div] at h
    contradiction
  exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hh)

theorem opposite_plus {x z : K} (hx : Seed x) (hz : z ≠ 0) (hu : 1-z ≠ 0)
    (hn : 1+z ≠ 0) (hsep : nodalX z ≠ nodalX x) :
    nodalPlus x z ≠ nodalPlus x z⁻¹ := by
  have hv : 1-z⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr (sub_ne_zero.mp hu).symm).symm
  have hp : nodalPlus x z * ((1-x)^2 * (1-z*x)^2) = x * (1-z) * (1-z*x^2) :=
    div_mul_cancel₀ _ (plus_den hx.unit hu hsep)
  have hq : nodalPlus x z⁻¹ * ((1-x)^2 * (1-z⁻¹*x)^2) = x * (1-z⁻¹) * (1-z⁻¹*x^2) :=
    div_mul_cancel₀ _ (plus_den hx.unit hv (by rwa [inverse_abscissa hz hu]))
  intro he
  have hs : nodalPlus x z * ((1-x)^2 * (z-x)^2) = x * (z-1) * (z-x^2) := by
    rw [he]
    convert congrArg (fun t => t * z^2) hq using 1 <;> field_simp
  have h : x * (1-z) * z * (1-x)^3 * (x+1) * (1+z) = 0 := by
    linear_combination -(z-x)^2 * hp + (1-z*x)^2 * hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx.live hu) hz)
    (pow_ne_zero _ hx.unit)) hx.second) hn h

theorem opposite_ord {x z : K} (hx : Seed x) (hz : z ≠ 0) (hu : 1-z ≠ 0)
    (hn : 1+z ≠ 0) (hsep : nodalX z ≠ nodalX x) :
    nodalOrd x z ≠ nodalOrd x z⁻¹ := by
  rw [nodalOrd,nodalOrd,inverse_abscissa hz hu]
  intro h
  apply opposite_plus hx hz hu hn hsep
  apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hsep))
  simpa only [div_mul_cancel₀ _ hx.a_ne] using congrArg (fun t => t * a₀ x) h

section Scale
variable [Fintype ι] [LinearOrder ι] {z : ι → K} {o : ι}
    (P : Path z o) (h : Seeds z o)

private def σ (v : ι → ℤ) : K :=
  constantCoeff (thetaScale v (P.main h).g (P.arg h) (P.single h) (P.pair h)).val

private theorem σ_step (i : ι) :
    σ P h (axis i+axis o+axis o) * σ P h (axis i) =
      (σ P h (axis i+axis o))^2 * (σ P h (axis o) * (z o * σ P h (axis o))) := by
  have ht := scale_pair (axis i + axis o) (axis o) (P.main h).g
    (P.arg h) (P.single h) (P.pair h)
  rw [add_sub_cancel_right,← quotient_mul,quotient_neg,axis_eq o,basis_argument] at ht
  have he := congrArg (fun u : K⟦X⟧ˣ => constantCoeff u.val) ht
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,P.arg_start,
    (P.main h).hg,mul_one] at he
  rw [σ,σ,σ,σ,axis_eq o]
  exact he

private theorem start (v : ι → ℤ) :
    constantCoeff (P.net h v) =
      σ P h v * (1 - constantCoeff (argument v (P.arg h)).val) := by
  rw [Path.net,seriesNet,value,map_mul,theta_constant (P.main h).ht]
  rfl

private theorem arg_axis (i : ι) : argument (axis i) (P.arg h) = P.arg h i := by
  rw [axis_eq,basis_argument]

private theorem σ_one (i : ι) : σ P h (axis i) * (1-z i) = 1 := by
  have ht := start P h (axis i)
  rwa [P.one,map_one,arg_axis,P.arg_start,eq_comm] at ht

private theorem σ_pair {i : ι} (hi : i ≠ o) : σ P h (axis i+axis o) * (1-z i*z o) = 1 := by
  have ht := start P h (axis i+axis o)
  rwa [P.two_axes h hi,map_one,argument_add,arg_axis,arg_axis,Units.val_mul,map_mul,
    P.arg_start,P.arg_start,eq_comm] at ht

theorem start_plus {i : ι} (hi : i ≠ o) :
    constantCoeff (P.net h (axis i+axis o+axis o)) = nodalPlus (z o) (z i) := by
  have hh : σ P h (axis i+axis o+axis o) =
      (σ P h (axis i+axis o))^2 * (σ P h (axis o) * (z o * σ P h (axis o))) * (1-z i) := by
    rw [← σ_step,mul_assoc,σ_one,mul_one]
  rw [start,argument_add,argument_add,arg_axis,arg_axis,Units.val_mul,Units.val_mul,
    map_mul,map_mul,P.arg_start,P.arg_start,hh,nodalPlus,
    eq_div_iff (plus_den (h.unit o) (h.unit i) (h.sep _ _ hi))]
  calc
    _ = (σ P h (axis o) * (1-z o))^2 * (σ P h (axis i+axis o) * (1-z i*z o))^2 *
        (z o * (1-z i) * (1-z i*(z o)^2)) := by ring
    _ = _ := by rw [σ_one,σ_pair P h hi,one_pow,one_mul,one_mul]

theorem start_ordinate {i : ι} (hi : i ≠ o) :
    constantCoeff (P.ordinate h hi) = nodalOrd (z o) (z i) := by
  have he := congrArg constantCoeff (P.mark h hi).plus_two
  change constantCoeff (P.net h (axis i+axis o+axis o) * P.ξ i ^ 2) =
    constantCoeff (P.a * P.ordinate h hi) at he
  rw [map_mul,map_pow,P.hξ,map_mul,P.ha,start_plus P h hi] at he
  rw [nodalOrd,eq_div_iff h.anchor.a_ne,mul_comm]
  exact he.symm

end Scale
end ECSolve.Family
