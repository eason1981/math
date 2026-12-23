import ThetaMoment

/-!
# Raw arithmetic data for a Gaussian moment

The rational approximation to π and the Taylor order are fixed by P. The
readout supplies one centered Gaussian integer with the prescribed modular
value. The integral comparison, uniqueness of recovery, and the local
structure of the transfer follow from the input bounds and the moment
theorems.
-/

noncomputable section
namespace BinaryEC.ThetaPoisson

open Matrix Complex BinaryEC.Moment MvPolynomial Finset
open scoped BigOperators Real

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Arithmetic witnesses for the scaled quadratic, the common integer
denominator and the single centered readout of the residue computation. -/
def RawCertificate (f : (α → ℝ) → ℂ) (P : ℕ) (y : ℂ) : Prop :=
  ∃ (Q : Matrix α α GaussianQ) (u : α → GaussianQ) (c : GaussianQ)
    (hs : ∀ i j, Q i j = Q j i),
    let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
    (∀ x, ((piApprox P : ℝ) : ℂ) * f x = atReal p x) ∧
    ∃ d : ℕ, 0 < d ∧ (∀ e, (d:ℂ) * p.coeff e ∈ GaussianInt.toComplex.range) ∧
      let N := 2^22*P
      let s := Fintype.card α
      let M := edges Q u c hs N
      let V := vertexVector Q u c N
      let h := commonScale M V
      let D := denominator s d N
      let k := bits s h D
      let L := residueBlocks k h M
      let W := residueVector k h V
      ∃ z : GaussianInt,
        Centered k z ∧ reduce k z = (D:Residue k) * pathTotal N L W ∧
        y = GaussianInt.toComplex z / (amplitude s h D : ℂ)

variable {f : (α → ℝ) → ℂ} {P : ℕ} {y : ℂ}

/-- Discard the analytic bounds from a certificate, keeping its witnesses. -/
theorem Certificate.raw
    (h : Certificate f (piApprox P) P (2^22*P) (1/2^(50*P)) y) :
    RawCertificate f P y := by
  obtain ⟨Q,u,c,hs,hp,d,hd,hcoeff,_,z,hz,hy,_⟩ := h
  obtain ⟨hcenter,hres⟩ := (hz z).mpr rfl
  exact ⟨Q,u,c,hs,hp,d,hd,hcoeff,z,hcenter,hres,hy⟩

/-- Reconstruct the full certificate for the actual arithmetic output. -/
theorem RawCertificate.certify (h : RawCertificate f P y)
    (hf : GaussianQuadratic f)
    (hb : ∀ x ∈ Set.Icc (0 : α → ℝ) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ)) :
    Certificate f (piApprox P) P (2^22*P) (1/2^(50*P)) y := by
  obtain ⟨Q,u,c,hs,hp,d,hd,hcoeff,z,hcenter,hres,hy⟩ := h
  let N := 2^22*P
  let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
  obtain ⟨hr,hu,he⟩ := piApprox_spec P
  have hscl (x : α → ℝ) (hx : x ∈ Set.Icc 0 1) :
      (atReal p x).re ≤ 0 ∧ ‖atReal p x‖ ≤ 80000*(P:ℝ) := by
    rw [show atReal p x = ((piApprox P:ℝ):ℂ) * f x from (hp x).symm]
    exact scale_bound hr hu (hb x hx)
  have hN : 2^22*P ≤ N := le_rfl
  have hi : ‖integrateTaylor (Q.map embed) (embed ∘ u) (embed c)
      (map_symmetric embed Q hs) N‖ ≤ 2 := by
    apply norm_integrateTaylor_le
    intro x hx
    have ht := taylor_norm_two hN (atReal p x) (hscl x hx).1 (hscl x hx).2
    simpa only [p,atReal,eval_quadratic] using ht
  obtain ⟨hL,z',hdiv,hunique⟩ := Moment.recover Q u c hs N d hd hcoeff hi
  have hz : z = z' := (hunique z).mp ⟨hcenter,hres⟩
  subst z'
  rw [integrateTaylor_formula] at hdiv
  have hcube : y = cube (∑ j ∈ range (N+1), term p j) := hy.trans hdiv
  have htail : ‖expIntegral p - y‖ ≤ 1 / (2:ℝ)^(20*P) := by
    rw [hcube]
    exact expIntegral_error hN p (fun x hx => (hscl x hx).2)
  refine ⟨Q,u,c,hs,hp,d,hd,hcoeff,hL,z,hunique,hy,hcube,htail,?_⟩
  have htriangle := dist_triangle (trueIntegral f) (expIntegral p) y
  simp only [dist_eq_norm_sub] at htriangle
  apply htriangle.trans
  exact add_le_add (replacement_error hr he.le hf hb hp) htail

/-- For a bounded input the arithmetic witnesses suffice for the usual
dyadic accuracy estimate. -/
theorem RawCertificate.dyadic_error (h : RawCertificate f P y)
    (hf : GaussianQuadratic f)
    (hb : ∀ x ∈ Set.Icc (0 : α → ℝ) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ))
    (hp : 0 < P) :
    ‖trueIntegral f - y‖ ≤ 1/(2:ℝ)^(19*P) :=
  (h.certify hf hb).dyadic_error hp

/-- The exact value of a full certificate is determined by the scaled
function and the Taylor order alone. -/
theorem Certificate.taylor_value {r : ℚ} {N : ℕ} {δ : ℝ}
    (h : Certificate f r P N δ y) :
    y = ∫ x in Set.Icc (0 : α → ℝ) 1,
      ∑ j ∈ range (N+1), (((r:ℝ):ℂ)*f x)^j / (j.factorial : ℂ) := by
  obtain ⟨Q,u,c,hs,hp,d,hd,hcoeff,hL,z,hunique,hy,hcube,_⟩ := h
  rw [hcube,cube_eq_integral]
  simp only [map_sum,hp,atReal]
  congr 1
  funext x
  exact sum_congr rfl (fun j _ => Moment.eval_term _ _ j)

/-- The recovered value is unique even when two arithmetic witnesses
choose different quadratic presentations or denominators. -/
theorem GaussianQuadratic.raw_existsUnique (hf : GaussianQuadratic f)
    (hb : ∀ x ∈ Set.Icc (0 : α → ℝ) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ)) :
    ∃! y, RawCertificate f P y := by
  obtain ⟨hr,hu,he⟩ := piApprox_spec P
  obtain ⟨y,hy⟩ := hf.certified hr hu he.le le_rfl hb
  refine ⟨y,hy.raw,fun z hz => ?_⟩
  exact (hz.certify hf hb).taylor_value.trans hy.taylor_value.symm

#print axioms Certificate.raw
#print axioms RawCertificate.certify
#print axioms RawCertificate.dyadic_error
#print axioms GaussianQuadratic.raw_existsUnique

end BinaryEC.ThetaPoisson
