import ThetaPoisson
import PiSeries
import Moment
import Mathlib.Data.Finsupp.Weight

/-!
# From a retained theta summand to the modular moment calculation

`GaussianQuadratic.isForm` constructs a symmetric Gaussian-rational
quadratic presentation for any pair of rational polynomials of total
degree at most two. `GaussianQuadratic.certified` invokes the actual
`Moment.certified_cube` and compares the recovered value with the
integral of the original exponential, including the substitution for π.

`Transport.region` derives the data for a whole region from a chain,
the affine coordinate functions, a squared initial displacement bound
of 33² P, and a fine-coordinate bound of 1024 P. For any lattice point
retained in the reference ellipsoid, `Region.retained_certificate` and
`Region.retained_error` give the modular certificate and the integrated
error bound 2^(-19P), for P > 0 and Taylor order at least 2^22 P.
The constant piApprox uses two finite rational arctangent sums.
PiSeries proves the approximation and a numerator/denominator bound.
-/

noncomputable section

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Moment
open scoped BigOperators Real

/-! ## Recover symmetric Gaussian-rational coefficients for the moment recursion -/

variable {α : Type*}

/-- A total degree at most two permits exactly three shapes of monomial,
including squares among the products. This covers the empty set of axes. -/
lemma degree_cases (m : α →₀ ℕ) (h : m.degree ≤ 2) :
    m = 0 ∨ (∃ i, m = Finsupp.single i 1) ∨
      ∃ i j, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hs (d : α →₀ ℕ) (hd : d.degree = 1) : ∃ i, d = Finsupp.single i 1 := by
    have : d ∈ Set.range (fun i => Finsupp.single i 1) := by
      rw [Finsupp.range_single_one]
      exact hd
    exact this.imp fun i hi => hi.symm
  rcases (show m.degree = 0 ∨ m.degree = 1 ∨ m.degree = 2 by omega) with hm|hm|hm
  · exact Or.inl ((Finsupp.degree_eq_zero_iff m).mp hm)
  · exact Or.inr (Or.inl (hs m hm))
  · obtain ⟨f,hf,h₁⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
    obtain ⟨g,rfl⟩ := le_iff_exists_add.mp hf
    rw [map_add] at hm
    obtain ⟨i,rfl⟩ := hs f h₁
    obtain ⟨j,rfl⟩ := hs g (by omega)
    exact Or.inr (Or.inr ⟨i,j,rfl⟩)

variable [Fintype α]

/-- This representation uses the actual coefficient field and polynomial
constructor of `Moment.certified_cube`. -/
def IsForm (f : (α → ℝ) → ℂ) : Prop :=
  ∃ (Q : Matrix α α GaussianQ) (u : α → GaussianQ) (c : GaussianQ),
    (∀ i j, Q i j = Q j i) ∧
    ∀ x, f x = atReal (quadratic (Q.map embed) (embed ∘ u) (embed c)) x

namespace IsForm

variable {f g : (α → ℝ) → ℂ}

lemma add (hf : IsForm f) (hg : IsForm g) :
    IsForm (fun x => f x + g x) := by
  obtain ⟨Q,u,c,hs,hf⟩ := hf
  obtain ⟨R,v,d,ht,hg⟩ := hg
  refine ⟨Q+R,u+v,c+d,fun i j => by simp [hs i j,ht i j],fun x => ?_⟩
  have hv : embed ∘ (u+v) = embed ∘ u + embed ∘ v := by ext i; simp
  dsimp only
  rw [hf,hg,hv,Matrix.map_add _ (map_add embed),map_add]
  simp only [atReal, eval_quadratic,add_mulVec,dotProduct_add,add_dotProduct]
  ring

lemma const (c : GaussianQ) : IsForm (fun _ : α → ℝ => embed c) := by
  refine ⟨0,0,c,fun _ _ => rfl,fun x => ?_⟩
  simp [atReal,eval_quadratic, Matrix.map_zero, Function.comp_def,dotProduct,mulVec]

lemma sum {β : Type*} (s : Finset β) {u : β → (α → ℝ) → ℂ}
    (hu : ∀ i ∈ s, IsForm (u i)) : IsForm (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (α:=α) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

variable [DecidableEq α]

lemma linear (c : GaussianQ) (i : α) :
    IsForm (fun x : α → ℝ => embed c * x i) := by
  refine ⟨0,Pi.single i c,0,fun _ _ => rfl,fun x => ?_⟩
  have hv : embed ∘ Pi.single i c = Pi.single i (embed c) := by
    funext j
    by_cases h : j=i <;> simp [Pi.single_apply,h]
  rw [hv,atReal,eval_quadratic,single_dotProduct]
  simp [Matrix.map_zero]

lemma product (c : GaussianQ) (i j : α) :
    IsForm (fun x : α → ℝ => embed c * x i * x j) := by
  let Q := Matrix.single i j (c/2) + Matrix.single j i (c/2)
  have hs : Qᵀ = Q := by simp [Q,add_comm]
  refine ⟨Q,0,0,fun k l => congrArg (fun A => A l k) hs,fun x => ?_⟩
  have hv : embed ∘ (0 : α → GaussianQ) = 0 := by funext; simp
  have he (a b : α) (z : ℂ) (v : α → ℂ) :
      v ⬝ᵥ Matrix.single a b z *ᵥ v = v a * (z * v b) := by
    rw [Matrix.single_mulVec]
    exact dotProduct_single v _ _
  rw [hv,atReal,eval_quadratic,zero_dotProduct,map_zero,add_zero,add_zero]
  simp only [Q,Matrix.map_add _ (map_add embed),Matrix.map_single,add_mulVec,
    dotProduct_add, he,map_div₀,map_ofNat]
  ring

end IsForm

open MvPolynomial

lemma QFn.isForm {f : (α → ℝ) → ℝ} (hf : QFn 2 f) (u : GaussianQ) :
    IsForm (fun x => (f x : ℂ) * embed u) := by
  classical
  obtain ⟨p,hp,he⟩ := hf
  have hc (a : ℚ) : embed ((a:GaussianQ)*u) = (↑((algebraMap ℚ ℝ) a):ℂ)*embed u := by
    rw [map_mul,map_ratCast]
    change _ = (↑(a:ℝ):ℂ)*_
    simp
  have hm (i : α) (a : ℚ) : monomial (Finsupp.single i 1) a = C a * X i := by
    simpa only [zero_add,monomial_zero',pow_one] using
      (monomial_add_single (a:=a) (n:=i) (s:=0) (e:=1))
  have he' (x : α → ℝ) : f x = aeval x (∑ m ∈ p.support, monomial m (p.coeff m)) :=
    (he x).symm.trans (congrArg (aeval x) p.as_sum)
  simp_rw [he',map_sum,Complex.ofReal_sum,Finset.sum_mul]
  apply IsForm.sum (u:=fun m x => (aeval x (monomial m (p.coeff m)) : ℝ) * embed u)
  intro m hm'
  have h : m.degree ≤ 2 := (le_totalDegree hm').trans hp
  rcases degree_cases m h with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
  · simp only [monomial_zero',aeval_C,← hc]
    exact IsForm.const _
  · simp only [hm,map_mul,aeval_C,aeval_X,Complex.ofReal_mul]
    convert IsForm.linear ((↑(p.coeff (Finsupp.single i 1) : ℚ):GaussianQ)*u) i using 1
    funext x
    rw [hc]
    ring
  · simp only [monomial_add_single,hm,pow_one,map_mul,aeval_C,aeval_X,Complex.ofReal_mul]
    convert IsForm.product
      ((↑(p.coeff (Finsupp.single i 1 + Finsupp.single j 1) : ℚ):GaussianQ)*u) i j using 1
    funext x
    rw [hc]
    ring

/-- Both real and imaginary rational polynomial representatives can be
placed in one symmetric matrix over the explicit Gaussian-rational field. -/
theorem GaussianQuadratic.isForm {f : (α → ℝ) → ℂ} (hf : GaussianQuadratic f) :
    IsForm f := by
  have hi : I ∈ gaussianRationals := by
    refine ⟨1,by decide,⟨0,1⟩,?_⟩
    change ((⟨0,1⟩ : GaussianInt) : ℂ) = _
    simp [GaussianInt.toComplex_def']
  have h := (hf.1.isForm 1).add (hf.2.isForm ⟨I,hi⟩)
  have he : embed ⟨I,hi⟩ = I := rfl
  simpa only [map_one,he,mul_one,Complex.re_add_im] using h

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Moment MvPolynomial Finset MeasureTheory
open scoped BigOperators Real

/-! ## Rational substitution and certified integration of the true exponential -/

variable {α : Type*} [Fintype α] {f : (α → ℝ) → ℂ}

lemma IsForm.continuous (h : IsForm f) : Continuous f := by
  obtain ⟨Q,u,c,_,he⟩ := h
  rw [funext he]
  exact (continuous_eval _).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

/-- Unit-cube integral before replacing π or truncating the exponential. -/
def trueIntegral (f : (α → ℝ) → ℂ) : ℂ :=
  ∫ x in Set.Icc (0:α → ℝ) 1, Complex.exp (π * f x)

theorem replacement_error {P δ : ℝ} {r : ℚ} (hr : 0 < (r:ℝ)) (he : |π-r| ≤ δ)
    (hf : GaussianQuadratic f)
    (hb : ∀ x ∈ Set.Icc (0:α → ℝ) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*P)
    {p : MvPolynomial α ℂ} (hp : ∀ x, ((r:ℝ):ℂ) * f x = atReal p x) :
    ‖trueIntegral f - expIntegral p‖ ≤ 20000*P*δ := by
  have h₁ : IntegrableOn (fun x => Complex.exp (π * f x)) (Set.Icc (0:α → ℝ) 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul hf.isForm.continuous)).integrableOn_Icc
  have hc : Continuous (fun x : α → ℝ => fun i => (x i:ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have h₂ : IntegrableOn (fun x => Complex.exp (atReal p x)) (Set.Icc (0:α → ℝ) 1) :=
    (Complex.continuous_exp.comp ((continuous_eval p).comp hc)).integrableOn_Icc
  rw [trueIntegral,expIntegral,← integral_sub h₁ h₂]
  have hv : volume (Set.Icc (0:α → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  have hm : volume (Set.Icc (0:α → ℝ) 1) < ⊤ := by simp [hv]
  have hk (x : α → ℝ) (hx : x ∈ Set.Icc 0 1) :
      ‖Complex.exp (π*f x) - Complex.exp (atReal p x)‖ ≤ 20000*P*δ := by
    rw [← hp x]
    exact replace_pi (hb x hx).1 (hb x hx).2 hr he
  simpa only [Measure.real,hv,ENNReal.toReal_one,mul_one] using
    norm_setIntegral_le_of_norm_le_const hm hk

variable [DecidableEq α]

/-- Explicit data for a single call to the modular moment recursion.
The resulting complex value is the recovered Gaussian integer divided by
the prescribed amplitude. Both error bounds refer to this same value. -/
def Certificate (f : (α → ℝ) → ℂ) (r : ℚ) (P N : ℕ) (δ : ℝ) (y : ℂ) : Prop :=
  ∃ (Q : Matrix α α GaussianQ) (u : α → GaussianQ) (c : GaussianQ)
    (hs : ∀ i j, Q i j = Q j i),
    let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
    (∀ x, ((r:ℝ):ℂ) * f x = atReal p x) ∧
    ∃ d : ℕ, 0 < d ∧ (∀ e, (d:ℂ) * p.coeff e ∈ GaussianInt.toComplex.range) ∧
      let s := Fintype.card α
      let M := edges Q u c hs N
      let V := vertexVector Q u c N
      let h := commonScale M V
      let D := denominator s d N
      let k := bits s h D
      let L := residueBlocks k h M
      let W := residueVector k h V
      Local L ∧ ∃ z : GaussianInt,
        (∀ w : GaussianInt, (Centered k w ∧ reduce k w =
          (D:Residue k) * pathTotal N L W) ↔ w = z) ∧
        y = GaussianInt.toComplex z / (amplitude s h D : ℂ) ∧
        y = cube (∑ j ∈ range (N+1), term p j) ∧
        ‖expIntegral p - y‖ ≤ 1 / (2:ℝ)^(20*P) ∧
        ‖trueIntegral f - y‖ ≤ 20000*(P:ℝ)*δ + 1 / (2:ℝ)^(20*P)

omit [DecidableEq α] in
lemma scale_bound {P r : ℝ} {z : ℂ}
    (hr : 0 < r) (hu : r < 4)
    (hb : z.re ≤ 0 ∧ ‖z‖ ≤ 20000*P) :
    ((r:ℂ)*z).re ≤ 0 ∧ ‖(r:ℂ)*z‖ ≤ 80000*P := by
  rw [Complex.re_ofReal_mul,norm_mul,Complex.norm_of_nonneg hr.le]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hr.le hb.1,?_⟩
  calc
    _ ≤ 4*(20000*P) := mul_le_mul hu.le hb.2 (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem GaussianQuadratic.certified {P N : ℕ} {δ : ℝ} {r : ℚ}
    (hf : GaussianQuadratic f) (hr : 0 < (r:ℝ)) (hu : (r:ℝ) < 4) (he : |π-r| ≤ δ)
    (hN : 2^22*P ≤ N)
    (hb : ∀ x ∈ Set.Icc (0:α → ℝ) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ)) :
    ∃ y, Certificate f r P N δ y := by
  obtain ⟨Q,u,c,hs,hp⟩ := (hf.mul_rat r).isForm
  let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
  have hscl (x : α → ℝ) (hx : x ∈ Set.Icc 0 1) :
      (atReal p x).re ≤ 0 ∧ ‖atReal p x‖ ≤ 80000*(P:ℝ) := by
    rw [show atReal p x = ((r:ℝ):ℂ) * f x from (hp x).symm]
    exact scale_bound hr hu (hb x hx)
  obtain ⟨d,hd,hcoeff,hL,z,hz,hcube,htail⟩ := certified_cube Q u c hs hN hscl
  refine ⟨_,Q,u,c,hs,hp,d,hd,hcoeff,hL,z,hz,rfl,hcube,htail,?_⟩
  simp only [← dist_eq_norm_sub]
  apply (dist_triangle _ (expIntegral p) _).trans
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact add_le_add (replacement_error hr he hf hb hp) htail

theorem Certificate.error {P N : ℕ} {δ : ℝ} {r : ℚ} {y : ℂ}
    (h : Certificate f r P N δ y) :
    ‖trueIntegral f - y‖ ≤ 20000*(P:ℝ)*δ + 1 / (2:ℝ)^(20*P) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := h
  exact he

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex
open scoped BigOperators Real

/-! ## A common rational approximation for all the cubes -/

/-- A finite rational formula with 25P+3 summands per arctangent. -/
def piApprox (P : ℕ) : ℚ := PiSeries.approx P

theorem piApprox_spec (P : ℕ) :
    0 < (piApprox P:ℝ) ∧ (piApprox P:ℝ) < 4 ∧
      |π - (piApprox P:ℝ)| < 1/(2:ℝ)^(50*P) := PiSeries.spec P

theorem piApprox_bits (P : ℕ) :
    (piApprox P).num.natAbs < 2^(6*(25*P+3)^2+2) ∧
    (piApprox P).den < 2^(6*(25*P+3)^2+2) := PiSeries.size_bound P

theorem total_error {P : ℕ} (hp : 0 < P) :
    20000*(P:ℝ)*(1/(2:ℝ)^(50*P)) + 1/(2:ℝ)^(20*P) ≤ 1/(2:ℝ)^(19*P) := by
  have hl : 20000*(P:ℝ) ≤ (2:ℝ)^(30*P) := by
    have h₁ : (P:ℝ) ≤ (2:ℝ)^P := by exact_mod_cast (Nat.lt_two_pow_self (n:=P)).le
    have h₂ : (20000:ℝ) ≤ (2:ℝ)^15 := by norm_num
    calc
      _ ≤ (2:ℝ)^15 * 2^P := mul_le_mul h₂ h₁ (Nat.cast_nonneg P) (by norm_num)
      _ = (2:ℝ)^(15+P) := (pow_add ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hu : (2:ℝ)^(19*P)*2 ≤ (2:ℝ)^(20*P) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^(30*P)*(1/2^(50*P)) + 1/2^(20*P) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hl (by positivity)) _
    _ = 2/(2:ℝ)^(20*P) := by
      rw [show 50*P=30*P+20*P by omega,pow_add]
      field_simp
      norm_num
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)

theorem Certificate.dyadic_error {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℝ) → ℂ} {P N : ℕ} {y : ℂ}
    (h : Certificate f (piApprox P) P N (1/2^(50*P)) y) (hp : 0 < P) :
    ‖trueIntegral f - y‖ ≤ 1/(2:ℝ)^(19*P) := h.error.trans (total_error hp)

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson MeasureTheory
open scoped BigOperators Real

/-! ## From a common reference center to a certified retained point -/

variable {ι α ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ξ]

def site (T : Matrix ι ι ℂ) (p : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) (y : ι → ℤ) (x : α → ℝ) : ℂ :=
  (Real.exp (-π*fine (t x) (u x)) : ℂ) * pointValue T (p x) y

def siteExponent (T : Matrix ι ι ℂ) (p : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) (y : ι → ℤ) (x : α → ℝ) : ℂ :=
  exponent T (p 0) (p x) y (fine (t x) (u x))

omit [DecidableEq ι] in
lemma site_factor (T : Matrix ι ι ℂ) (p : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) (y : ι → ℤ) (x : α → ℝ) :
    site T p t u y x =
      E (angle T (p 0) y) * Complex.exp (π*siteExponent T p t u y x) :=
  exponent_factor T (p 0) (p x) y _

variable [Fintype α]

omit [DecidableEq ι] in
lemma continuous_site {T : Matrix ι ι ℂ} {p : (α → ℝ) → State ι}
    {t u : (α → ℝ) → ξ → ℝ} {y : ι → ℤ}
    (h : GaussianQuadratic (siteExponent T p t u y)) : Continuous (site T p t u y) := by
  simp_rw [show site T p t u y = _ from funext (site_factor T p t u y)]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul h.isForm.continuous))

omit [DecidableEq ι] in
lemma integral_site (T : Matrix ι ι ℂ) (p : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) (y : ι → ℤ) :
    (∫ x in Set.Icc (0:α → ℝ) 1, site T p t u y x) =
      E (angle T (p 0) y) * trueIntegral (siteExponent T p t u y) := by
  simp_rw [site_factor]
  exact MeasureTheory.integral_const_mul (E (angle T (p 0) y)) (fun x =>
    Complex.exp (π*siteExponent T p t u y x))

/-- Common data for the retained sites in one normalized integral.
The displacement condition is measured against the chosen reference p₀.
The bound on the fine variables is an input from the rectangle cutoff. -/
structure Region (T : Matrix ι ι ℂ) (p : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) (P : ℕ) : Prop where
  symm : Tᵀ = T
  pos : Pos T
  rational : QPeriod T
  family : Family p
  affine_t : QVec 1 t
  affine_u : QVec 1 u
  displacement : ∀ x ∈ Set.Icc (0:α → ℝ) 1, ∃ D : ℝ,
    Linked T (p 0) (p x) D ∧ D ≤ 33^2*(P:ℝ)
  fine_bound : ∀ x ∈ Set.Icc (0:α → ℝ) 1,
    ∑ i, (t x i ^ 2 + u x i ^ 2) ≤ 1024*(P:ℝ)

omit [Fintype α] in
theorem Transport.region {T₀ T M N : Full ι} {C : ℂ} {F : State (Axis ι) → State (Axis ι)}
    (h : Transport T₀ T M N C F) {k P : ℕ} (chain : Chain T₀ k T M N)
    (hs : T₀ᵀ=T₀) (hp : Pos T₀) (hr : QPeriod T₀)
    {l : Axis ι → ℝ} (hl : ∀ i, QReal (l i))
    {a : (α → ℝ) → Axis ι → ℝ} (ha : QVec 1 a)
    {t u : (α → ℝ) → ξ → ℝ} (ht : QVec 1 t) (hu : QVec 1 u)
    (hd : ∀ x ∈ Set.Icc (0:α → ℝ) 1, qform (imPart T₀) (a x-a 0) ≤ 33^2*(P:ℝ))
    (hf : ∀ x ∈ Set.Icc (0:α → ℝ) 1, ∑ i, (t x i ^ 2 + u x i ^ 2) ≤ 1024*(P:ℝ)) :
    Region T (fun x => F (startState T₀ l (a x))) t u P := by
  refine ⟨h.symm,h.pos,rational_periods chain hr,h.generated.family
    (Family.start hr hl ha),ht,hu,?_,hf⟩
  intro x hx
  have hi := start_linked hs hp l (a 0) (a x-a 0)
  rw [add_sub_cancel] at hi
  exact ⟨_,h.linked _ _ _ hi,hd x hx⟩

namespace Region

variable {T : Matrix ι ι ℂ} {p : (α → ℝ) → State ι}
    {t u : (α → ℝ) → ξ → ℝ} {P N : ℕ}

omit [Fintype α] in
lemma form (h : Region T p t u P) (y : ι → ℤ) :
    GaussianQuadratic (siteExponent T p t u y) :=
  h.family.exponent h.rational y h.affine_t h.affine_u

omit [Fintype α] in
lemma retained (h : Region T p t u P) {y : ι → ℤ}
    (hy : ell T (p 0) y ≤ 70^2*(P:ℝ)) (x : α → ℝ) (hx : x ∈ Set.Icc 0 1) :
    (siteExponent T p t u y x).re ≤ 0 ∧ ‖siteExponent T p t u y x‖ ≤ 20000*(P:ℝ) := by
  obtain ⟨D,hD,hd⟩ := h.displacement x hx
  exact hD.exponent_bound h.symm h.pos (Nat.cast_nonneg P) hd hy (h.fine_bound x hx)

omit [Fintype α] in
lemma discarded (h : Region T p t u P) {y : ι → ℤ}
    (hy : 70^2*(P:ℝ) < ell T (p 0) y) (x : α → ℝ) (hx : x ∈ Set.Icc 0 1) :
    37^2*(P:ℝ) < ell T (p x) y := by
  obtain ⟨D,hD,hd⟩ := h.displacement x hx
  exact (hD.window h.symm h.pos (Nat.cast_nonneg P) hd y).2.2 hy

variable [DecidableEq α]

theorem retained_certificate (h : Region T p t u P) {y : ι → ℤ}
    (hy : ell T (p 0) y ≤ 70^2*(P:ℝ)) (hN : 2^22*P ≤ N) :
    ∃ z, Certificate (siteExponent T p t u y) (piApprox P) P N (1/2^(50*P)) z := by
  obtain ⟨hr,hu,he⟩ := piApprox_spec P
  exact (h.form y).certified hr hu he.le hN (h.retained hy)

omit [DecidableEq ι] in
theorem retained_error {y : ι → ℤ} {z : ℂ}
    (hc : Certificate (siteExponent T p t u y) (piApprox P) P N (1/2^(50*P)) z)
    (hp : 0 < P) :
    ‖(∫ x in Set.Icc (0:α → ℝ) 1, site T p t u y x) - E (angle T (p 0) y) * z‖ ≤
      1/(2:ℝ)^(19*P) := by
  rw [integral_site,← mul_sub,norm_mul,E_real,Duplication.wave_norm,one_mul]
  exact hc.dyadic_error hp

end Region
end BinaryEC.ThetaPoisson
