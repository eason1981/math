import ECSolve.QuotientField
import ECIdentity.SeriesTransport
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Comparison between the two regular quotients

For a net with no relations we can cancel the common net value away
from the zero index. Polynomial evaluation and the regular theta ratio
both commute with arbitrary coefficient maps. This allows specialization
even when a nonzero index becomes a relation.
-/

noncomputable section
namespace ECSolve.Quotient

open PowerSeries ECIdentity ECIdentity.Scales ECIdentity.TateAddition
  ECIdentity.Flatten ECIdentity.Joint ECIdentity.Uniqueness

variable {ι R S : Type*} [Fintype ι] [LinearOrder ι] [CommRing R] [CommRing S] {a b : ℕ}

/-- The net attached to a set of summation bases. -/
abbrev net (t : R⟦X⟧) (A : Bases R⟦X⟧ ι a) := seriesNet t A.g A.U A.x A.y

theorem map_net (f : R →+* S) (t : R⟦X⟧) (A : Bases R⟦X⟧ ι a) :
    map f ∘ net t A = net (map f t) (mapBases (map f) A) := by
  funext v
  rw [Function.comp_apply,net,seriesNet,value,map_mul,← unitMap_val,scale_map,
    SeriesTransport.theta_map,argument_map]
  rfl

theorem map_quotient (f : R →+* S) (t : R⟦X⟧) (A : Bases R⟦X⟧ ι a) (b : ℕ) (v : ι → ℤ) :
    map f (quotientSeries t A b v) = quotientSeries (map f t) (mapBases (map f) A) b v := by
  rw [quotientSeries,quotientSeries,map_mul,SeriesTransport.ratio_map,argument_map,
    ← unitMap_val,quotient_eq,quotient_eq,map_mul,map_inv,scale_map,scale_map]
  rfl

theorem quotient_mul_net {t : R⟦X⟧} (ht : constantCoeff t = 0)
    (A : Bases R⟦X⟧ ι a) (b : ℕ) (v : ι → ℤ) :
    quotientSeries t A b v * net t A v = net t A (b • v) := by
  have hv : b • v = dilate (b : ℤ) v := by funext i; simp [dilate]
  rw [hv]
  exact theta_quotient b v A.g A.U A.x A.y (thetaSeries t) (fun z => ratio t z b)
    (by intro z; rw [zpow_natCast,ratio_mul_theta ht])

theorem regular_free [IsDomain R] {t : R⟦X⟧} (ht : constantCoeff t = 0)
    (A : Bases R⟦X⟧ ι a) (F : Frame (ι → ℤ) R⟦X⟧)
    (hW : F.W = net t A) (free : ∀ v, v ≠ 0 → net t A v ≠ 0)
    (hb : Odd b) (v : ι → ℤ) :
    Division.regular F.curve F.W F.e 0 b v = quotientSeries t A b v := by
  by_cases hv : v = 0
  · subst v
    rw [Division.regular_at_zero _ _ _ hb F.origin]
    simp only [zero_add,zero_sub,F.odd,F.one,mul_neg,mul_one,neg_neg,one_pow,mul_one]
    exact (at_zero b A.g A.U A.x A.y
      (fun z => ratio t z b) (by simp only [ratio_at_one ht,Int.cast_natCast])).symm
  have h : ∀ w, w ≠ 0 → F.W w ≠ 0 := hW.symm ▸ free
  apply mul_left_cancel₀ (h v hv)
  rw [← mul_odd_domain F h hb v,hW,mul_comm,quotient_mul_net ht]

/-- Descend the quotient formula from any family with independent
arguments that has the specified net as its specialization. -/
theorem regular_of_lift [IsDomain R] [IsDomain S] (f : R →+* S)
    {t : R⟦X⟧} (ht : constantCoeff t = 0) (A : Bases R⟦X⟧ ι a)
    (free : ∀ v, v ≠ 0 → net t A v ≠ 0)
    (F : Frame (ι → ℤ) S⟦X⟧) (hW : map f ∘ net t A = F.W)
    (h₁ : net t A F.e = 1)
    (h₂ : IsUnit (net t A (F.e+F.e)))
    (h₃ : IsUnit (net t A (F.e+F.e+F.e))) (hb : Odd b) (v : ι → ℤ) :
    Division.regular F.curve F.W F.e 0 b v =
      quotientSeries (map f t) (mapBases (map f) A) b v := by
  obtain ⟨G,hG,he⟩ := exists_frame (net t A) F.e (series_full ht _ _ _ _)
    (series_zero ht _ _ _ _) (series_odd ht _ _ _ _) h₁ h₂ h₃
  have hW' : map f ∘ G.W = F.W := by rw [hG,hW]
  have h := congrArg (map f) (regular_free ht A G hG free hb v)
  rw [Division.map_regular,map_zero] at h
  simp only [curve_map G F _ hW' he] at h
  rw [hW',he,map_quotient] at h
  exact h

end ECSolve.Quotient
