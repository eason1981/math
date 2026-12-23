import ECSolve.Division
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Odd multiplication on a free net over a domain

The first four entries at the anchor determine the curve over the base
ring when its second and third entries are units. We can pass to a
fraction field for the tangent calculation and descend the polynomial
identity with no extra invertibility requirements.
-/

noncomputable section
namespace ECSolve.Quotient

open ECIdentity ECIdentity.Uniqueness

variable {A R S K : Type*} [AddCommGroup A] [CommRing R] [CommRing S] [Field K]

/-- Construct a frame by dividing only by the indicated units. -/
theorem exists_frame [Nontrivial R] (W : A → R) (e : A) (law : FullIdentity W)
    (origin : W 0 = 0) (odd : ∀ v, W (-v) = -W v) (one : W e = 1)
    (ha : IsUnit (W (e+e))) (hb : IsUnit (W (e+e+e))) :
    ∃ F : Frame A R, F.W = W ∧ F.e = e := by
  obtain ⟨s,hs⟩ := (ha.pow 2).dvd (a := W (e+e+e))
  have hu : IsUnit s := isUnit_of_mul_isUnit_right (hs ▸ hb)
  obtain ⟨u,hu'⟩ := (ha.pow 4).dvd (a := W (e+e+e+e))
  obtain ⟨r,hr⟩ := hu.dvd (a := u + W (e+e))
  refine ⟨⟨W,e,_,r,s,ha.ne_zero,hu.ne_zero,law,origin,odd,one,rfl,?_,?_⟩,rfl,rfl⟩
  · exact hs.trans (mul_comm _ _)
  · rw [hu',mul_comm r s,← hr,add_sub_cancel_right]

/-- Two frames with corresponding entries have corresponding equations.
The map can kill any other entries of the source net. -/
theorem curve_map [IsDomain S] (F : Frame A R) (G : Frame A S) (f : R →+* S)
    (hW : f ∘ F.W = G.W) (he : F.e = G.e) :
    F.curve.map f = G.curve := by
  have ha : f F.a = G.a := by
    rw [← F.two,← G.two,← hW,← he,Function.comp_apply]
  have hs : f F.s = G.s := by
    apply mul_right_cancel₀ (pow_ne_zero 2 G.ha)
    rw [← G.three,← hW,← he,Function.comp_apply,F.three,map_mul,map_pow,ha]
  have hr : f F.r = G.r := by
    have h := congrArg f F.four
    rw [← Function.comp_apply (f := ⇑f) (g := F.W),hW,he,G.four,map_mul,map_pow,map_sub,
      map_mul,ha,hs] at h
    exact mul_right_cancel₀ G.hs (sub_left_inj.mp (mul_left_cancel₀
      (pow_ne_zero 4 G.ha) h.symm))
  simp only [Frame.curve,WeierstrassCurve.map,ha,hs,hr,map_zero]

variable [IsAddTorsionFree A]

theorem mul_odd_field (F : Frame A K) (free : ∀ v, v ≠ 0 → F.W v ≠ 0)
    {b : ℕ} (hb : Odd b) (v : A) : F.W (b • v) = F.W v * F.C b v := by
  classical
  have hd (w : A) (hw : F.W w ≠ 0) : F.W (2 • w) ≠ 0 := by
    apply free
    intro he
    rw [(nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp he,F.origin] at hw
    exact hw rfl
  have reg := F.regular_of_double (by simpa only [two_nsmul] using hd)
  have sp : F.Spans := by
    apply top_unique
    intro w _
    by_cases hz : w = 0
    · rw [hz]
      exact AddSubgroup.zero_mem _
    exact AddSubgroup.subset_closure (free w hz)
  have long : Long F.base := by
    refine F.long_of_entries (fun i hi _ => free _ ?_) reg sp
    exact mt (nsmul_eq_zero_iff_right hi.ne').mp F.e_ne_zero
  exact F.mul_odd reg sp long (hd v) hb

theorem mul_odd_domain [IsDomain R] (F : Frame A R) (free : ∀ v, v ≠ 0 → F.W v ≠ 0)
    {b : ℕ} (hb : Odd b) (v : A) :
    F.W (b • v) = F.W v * Division.regular F.curve F.W F.e 0 b v := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let G : Frame A (FractionRing R) :=
    { W := f ∘ F.W
      e := F.e
      a := f F.a
      r := f F.r
      s := f F.s
      ha := (map_ne_zero_iff f hf).mpr F.ha
      hs := (map_ne_zero_iff f hf).mpr F.hs
      law := F.law.map f
      origin := by rw [Function.comp_apply,F.origin,map_zero]
      odd := by intros; rw [Function.comp_apply,Function.comp_apply,F.odd,map_neg]
      one := by rw [Function.comp_apply,F.one,map_one]
      two := by rw [Function.comp_apply,F.two]
      three := by rw [Function.comp_apply,F.three,map_mul,map_pow]
      four := by rw [Function.comp_apply,F.four,map_mul,map_pow,map_sub,map_mul] }
  apply hf
  rw [map_mul,Division.map_regular,map_zero, show WeierstrassCurve.map F.curve f = F.curve.map f from rfl, curve_map F G f rfl rfl]
  exact mul_odd_field G (fun w hw => (map_ne_zero_iff f hf).mpr (free w hw)) hb v

end ECSolve.Quotient
