import ThetaSearchBits

/-!
# Polynomial heights of the retained quadratic exponents

`site_grid` derives the joint denominator of the unscaled exponent on
the integer interpolation points from the matrix and state heights.
`Represents.polarization` is used twice. A step of one gives the common
denominator of the symmetric matrix. A step of one half keeps every
sample in the unit cube, where the independent norm estimate applies.
These arguments include diagonal entries and pairs of distinct axes.
`quadratic_bits` controls the matrix, linear part, constant and actual
multivariate polynomial coefficients, all with the same denominator.

`Cell.moment` and `Data.moment` apply the estimates to each retained
site, before and after multiplication by the rational approximation
to π. The new modulus and the integer readout use a small denominator
obtained from the coefficient bounds. `small_readout` proves that the
recovered Taylor integral is precisely the value in the original cell.
`runs_with_moments` chooses common runs independently of the subsequent
choice of cells.

`exponentBits` bounds the logarithm of the common sample denominator.
The scaled coefficient exponent is
`coefficientBits s P (piDenBits P + exponentBits r P I)` where s = 2r.
All exponents are polynomials in r, P and the input exponent I.
The height of the separate moment transfer scale and a running time
analysis of its linear-system solvers are outside these estimates.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## The Gaussian-rational grid of the unscaled exponent -/

def ComplexGrid (d : ℕ) (z : ℂ) : Prop := Grid d z.re ∧ Grid d z.im

namespace ComplexGrid

variable {d e : ℕ} {x y : ℂ}

lemma gaussian (h : ComplexGrid d x) : Gaussian ((d:ℂ)*x) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  exact ⟨a,b,by simpa [Complex.mul_re] using ha,by simpa [Complex.mul_im] using hb⟩

lemma integral (h : ComplexGrid d x) : (d:ℂ)*x ∈ GaussianInt.toComplex.range := by
  obtain ⟨a,b,ha,hb⟩ := h.gaussian
  refine ⟨⟨a,b⟩,?_⟩
  change ((⟨a,b⟩ : GaussianInt) : ℂ) = _
  apply Complex.ext <;> simp [ha,hb]

lemma enlarge (h : ComplexGrid d x) (hd : d ∣ e) : ComplexGrid e x :=
  ⟨h.1.enlarge hd,h.2.enlarge hd⟩

lemma add (hx : ComplexGrid d x) (hy : ComplexGrid d y) : ComplexGrid d (x+y) :=
  ⟨hx.1.add hy.1,hx.2.add hy.2⟩

lemma sub (hx : ComplexGrid d x) (hy : ComplexGrid d y) : ComplexGrid d (x-y) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

lemma halve (hx : ComplexGrid d x) : ComplexGrid (2*d) (x/2) := by
  have he : x/2 = x/((2:ℝ):ℂ) := by norm_num
  rw [he,ComplexGrid,Complex.div_ofReal_re,Complex.div_ofReal_im]
  exact ⟨hx.1.halve,hx.2.halve⟩

lemma scale {r : ℝ} (hx : ComplexGrid d x) (hr : Grid e r) :
    ComplexGrid (e*d) ((r:ℂ)*x) := by
  rw [ComplexGrid,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨hr.mul hx.1,hr.mul hx.2⟩

end ComplexGrid

variable {ι : Type*} {K : ι → ℕ} {c : Plan K} {v : Indices ι}

lemma fine_axis_grid {Δ : ℝ} (hΔ : Grid 1 Δ) {x : Input ι}
    (hx : Sample x) (i : ι) (j : Bool) : Grid 1 (fineAxis Δ c v j x i) := by
  unfold fineAxis
  split
  · exact (hΔ.mul ((Grid.natural 1 _).sub (Grid.one 1))).add (hΔ.mul (hx.grid _))
  · exact Grid.zero _

variable [Fintype ι]

lemma fine_grid {Δ : ℝ} (hΔ : Grid 1 Δ) {x : Input ι}
    (hx : Sample x) :
    Grid 3 (ThetaPoisson.fine (fineAxis Δ c v true x) (fineAxis Δ c v false x)) := by
  let f := fun i => fineAxis Δ c v true x i + fineAxis Δ c v false x i
  have h (i : ι) : Grid 1 (f i) :=
    (fine_axis_grid hΔ hx i true).add (fine_axis_grid hΔ hx i false)
  have hs : Grid 1 (∑ i, f i^2) :=
    Grid.sum (fun i => by rw [pow_two]; exact (h i).mul (h i))
  obtain ⟨z,hz⟩ := hs
  rw [Nat.cast_one,one_mul] at hz
  refine ⟨z,?_⟩
  change (↑(3:ℕ):ℝ) * ((∑ i, f i^2)/3) = _
  rw [hz]
  push_cast
  ring

lemma Grid.quadratic {D W : ℕ} {V : Matrix ι ι ℝ} {u : ι → ℝ}
    (hV : ∀ i j, Grid W (V i j)) (hu : ∀ i, Grid D (u i)) :
    Grid (D*(W*D)) (qform V u) :=
  Grid.dot hu (fun i => Grid.dot (hV i) hu)

def phaseDen (D W : ℕ) := 2*(D*(W*D))
def siteDen (D W : ℕ) := 3*phaseDen D W

lemma StateGrid.angle {D W : ℕ} {p : State ι} (h : StateGrid D p)
    {T : Matrix ι ι ℂ} (ht : ∀ i j, ComplexGrid W (T i j)) (y : ι → ℤ) :
    Grid (phaseDen D W) (ThetaPoisson.angle T p y) := by
  have hv : ∀ i, Grid D ((realIndex y-p.a) i) :=
    fun i => (Grid.integer D (y i)).sub (h.center i)
  have h₁ : 2*(D*D) ∣ phaseDen D W := ⟨W,by unfold phaseDen;ring⟩
  have h₂ : D*D ∣ phaseDen D W := ⟨2*W,by unfold phaseDen;ring⟩
  have h₃ := Grid.quadratic (V:=T.map Complex.re) (fun i j => (ht i j).1) hv
  exact (h.phase.enlarge h₁).add (h₃.halve.add ((Grid.dot h.frequency hv).enlarge h₂))

lemma exponent_grid {D W : ℕ} {p₀ p : State ι} (h₀ : StateGrid D p₀) (h : StateGrid D p)
    {T : Matrix ι ι ℂ} (ht : ∀ i j, ComplexGrid W (T i j)) (y : ι → ℤ)
    {g : ℝ} (hg : Grid 3 g) :
    ComplexGrid (siteDen D W) (exponent T p₀ p y g) := by
  rw [ComplexGrid,exponent_re,exponent_im]
  have hv : ∀ i, Grid D ((realIndex y-p.a) i) :=
    fun i => (Grid.integer D (y i)).sub (h.center i)
  have hd : D*(W*D) ∣ siteDen D W := ⟨6,by unfold siteDen phaseDen;ring⟩
  have he : Grid (siteDen D W) (ell T p y) :=
    (Grid.quadratic (V:=imPart T) (fun i j => (ht i j).2) hv).enlarge hd
  have hi := ((h.angle ht y).sub (h₀.angle ht y)).enlarge (dvd_mul_left _ 3)
  rw [two_mul]
  exact ⟨he.neg.sub (hg.enlarge (dvd_mul_right _ _)),hi.add hi⟩

omit [Fintype ι] in
lemma Shared.grid {T : Matrix ι ι ℂ} {H : ℕ} (h : Shared T H) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 2^H ∧ ∀ i j, ComplexGrid w (T i j) := by
  obtain ⟨w,hw,hW,h⟩ := h
  refine ⟨w,hw,hW,fun i j => ?_⟩
  obtain ⟨a,b,ha,hb⟩ := (h i j).1
  exact ⟨⟨a,by simpa [Complex.mul_re] using ha⟩,⟨b,by simpa [Complex.mul_im] using hb⟩⟩

def siteDenBits (D W : ℕ) := 2+(1+(D+(W+D)))

lemma site_den_bound {D W a b : ℕ} (hd : D ≤ 2^a) (hw : W ≤ 2^b) :
    siteDen D W ≤ 2^(siteDenBits a b) := by
  have ht : 3 ≤ (2:ℕ)^2 := by norm_num
  simp only [siteDen,phaseDen,siteDenBits,pow_add,pow_one]
  exact Nat.mul_le_mul ht (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.mul_le_mul hw hd)))

theorem site_grid {T : Matrix ι ι ℂ} {q : Input ι → State ι} {Δ : ℝ}
    {D W a : ℕ} (h : Shared T W) (hd : 0 < D) (hD : D ≤ 2^a)
    (hs : ∀ x, Sample x → StateGrid D (q x)) (hΔ : Grid 1 Δ)
    (c : Plan K) (v : Indices ι) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(siteDenBits a W) ∧ ∀ y x, Sample x →
      ComplexGrid d (siteExponent T q (fineAxis Δ c v true) (fineAxis Δ c v false) y x) := by
  obtain ⟨w,hw,hW,hT⟩ := h.grid
  exact ⟨siteDen D w,by unfold siteDen phaseDen;positivity,site_den_bound hD hW,
    fun y x hx => exponent_grid (hs _ Sample.zero) (hs x hx) hT y (fine_grid hΔ hx)⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## The integer and half-step polarization formulas -/

variable {α ι : Type*} [DecidableEq α]

def probe (i : α) (t : ℝ) : α → ℝ := Pi.single i t

def difference (f : (α → ℝ) → ℂ) (i j : α) (t : ℝ) : ℂ :=
  f (probe i t + probe j t) - f (probe i t) - f (probe j t) + f 0

lemma lift_probe (i : α) (t : ℝ) : liftVec (probe i t) = Pi.single i (t:ℂ) := by
  funext j
  by_cases h : j=i <;> simp [liftVec,probe,Pi.single_apply,h]

omit [DecidableEq α] in
lemma lift_plus (x y : α → ℝ) : liftVec (x+y) = liftVec x + liftVec y :=
  funext fun _ => Complex.ofReal_add _ _

lemma probe_mem (i : α) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    probe i t ∈ Set.Icc 0 1 := by
  constructor <;> intro j <;> by_cases h : j=i <;> simp [probe,Pi.single_apply,h,hl,hu]

lemma half_probe_mem (i j : α) :
    probe i (1/2) + probe j (1/2) ∈ Set.Icc 0 1 := by
  constructor <;> intro k <;> simp only [probe,Pi.add_apply,Pi.single_apply,Pi.zero_apply,Pi.one_apply] <;>
    split <;> split <;> norm_num

lemma probe_norm {f : (α → ℝ) → ℂ} {B : ℝ}
    (hf : ∀ x ∈ Set.Icc (0:α → ℝ) 1, ‖f x‖ ≤ B) (i j : α) :
    ‖difference f i j (1/2)‖ ≤ 4*B := by
  have hi := hf _ (probe_mem i (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  have hj := hf _ (probe_mem j (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  have hk := hf _ (half_probe_mem i j)
  have h₀ := hf 0 ⟨le_rfl,zero_le_one⟩
  unfold difference
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add hk hi)) hj)) h₀).trans (by linarith))

variable [Fintype α]

/-- Equality of functions on all real arguments, before restricting to
the cube of integration. -/
def Represents (f : (α → ℝ) → ℂ) (Q : Matrix α α ℂ) (u : α → ℂ) (c : ℂ) : Prop :=
  (∀ i j, Q i j = Q j i) ∧
  ∀ x, f x = Moment.atReal (Moment.quadratic Q u c) x

namespace Represents
variable {f : (α → ℝ) → ℂ} {Q : Matrix α α ℂ} {u : α → ℂ} {c : ℂ}

omit [DecidableEq α] in
lemma value (h : Represents f Q u c) (x : α → ℝ) :
    f x = liftVec x ⬝ᵥ Q *ᵥ liftVec x + u ⬝ᵥ liftVec x + c := by
  rw [h.2,Moment.atReal,Moment.eval_quadratic]
  rfl

omit [DecidableEq α] in
lemma constant (h : Represents f Q u c) : f 0 = c := by
  rw [h.value,show liftVec (0:α → ℝ) = 0 by funext; simp [liftVec]]
  simp

lemma linear (h : Represents f Q u c) (i : α) :
    u i = f (probe i 1) - c - Q i i := by
  rw [h.value,lift_probe,Complex.ofReal_one,mulVec_single_one,single_dotProduct,
    dotProduct_single,col_apply]
  ring

lemma polarization (h : Represents f Q u c) (i j : α) (t : ℝ) :
    difference f i j t = 2*(t:ℂ)^2*Q i j := by
  rw [difference,h.constant,h.value,h.value (probe i t),h.value (probe j t),
    lift_plus,lift_probe,lift_probe,mulVec_add]
  simp only [add_dotProduct,dotProduct_add,single_dotProduct,mulVec_single,
    Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,col_apply,h.1 j i]
  ring

lemma half_step (h : Represents f Q u c) (i j : α) :
    Q i j = 2 * difference f i j (1/2) := by
  rw [h.polarization]
  push_cast
  ring

lemma whole_step (h : Represents f Q u c) (i j : α) :
    Q i j = difference f i j 1 / 2 := by
  rw [h.polarization,Complex.ofReal_one]
  ring

lemma norms (h : Represents f Q u c) {B : ℝ}
    (hf : ∀ x ∈ Set.Icc (0:α → ℝ) 1, ‖f x‖ ≤ B) :
    (∀ i j, ‖Q i j‖ ≤ 8*B) ∧ (∀ i, ‖u i‖ ≤ 10*B) ∧ ‖c‖ ≤ B := by
  have hc : ‖c‖ ≤ B := h.constant ▸ hf 0 ⟨le_rfl,zero_le_one⟩
  have hq (i j : α) : ‖Q i j‖ ≤ 8*B := by
    rw [h.half_step,norm_mul,Complex.norm_ofNat]
    linarith [probe_norm hf i j]
  refine ⟨hq,fun i => ?_,hc⟩
  rw [h.linear]
  have hi := hf _ (probe_mem i zero_le_one le_rfl)
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add hi hc)) (hq i i)).trans (by linarith))

end Represents

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma sample_probe (i : ι × Bool) : Sample (probe i 1) := by
  constructor
  · intro j
    rw [probe,Pi.single_apply]
    split
    · exact Grid.one _
    · exact Grid.zero _
  · intro j
    rw [probe,Pi.single_apply]
    split <;> norm_num

omit [Fintype ι] in
lemma sample_add (i j : ι × Bool) : Sample (probe i 1 + probe j 1) := by
  refine ⟨fun k => ((sample_probe i).grid k).add ((sample_probe j).grid k),?_⟩
  intro k
  rw [Pi.add_apply,probe,probe,Pi.single_apply,Pi.single_apply]
  split <;> split <;> norm_num

theorem polarized_grid {f : Input ι → ℂ} {Q : Matrix (ι × Bool) (ι × Bool) ℂ}
    {u : ι × Bool → ℂ} {c : ℂ} (h : Represents f Q u c)
    {D : ℕ} (hf : ∀ x, Sample x → ComplexGrid D (f x)) :
    (∀ i j, ComplexGrid (2*D) (Q i j)) ∧
    (∀ i, ComplexGrid (2*D) (u i)) ∧ ComplexGrid (2*D) c := by
  have hq (i j : ι × Bool) : ComplexGrid (2*D) (Q i j) := by
    rw [h.whole_step]
    exact ((((hf _ (sample_add i j)).sub (hf _ (sample_probe i))).sub
      (hf _ (sample_probe j))).add (hf _ Sample.zero)).halve
  have hc : ComplexGrid (2*D) c := by
    rw [← h.constant]
    exact (hf _ Sample.zero).enlarge (dvd_mul_left _ _)
  refine ⟨hq,fun i => ?_,hc⟩
  rw [h.linear]
  exact (((hf _ (sample_probe i)).enlarge (dvd_mul_left _ _)).sub hc).sub (hq i i)

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson MvPolynomial
open scoped BigOperators Real

/-! ## A common denominator for the matrix and polynomial coefficients -/

def GridNorm (d : ℕ) (B : ℝ) (z : ℂ) : Prop := ComplexGrid d z ∧ ‖z‖ ≤ B

/-- The actual Gaussian integer obtained after clearing d is bounded
in complex absolute value, hence in each of its two integer coordinates. -/
def ClearedEntry (d H : ℕ) (z : ℂ) : Prop :=
  (d:ℂ)*z ∈ GaussianInt.toComplex.range ∧ ‖(d:ℂ)*z‖ ≤ (2:ℝ)^H

namespace GridNorm

variable {d D H : ℕ} {B B' : ℝ} {z w : ℂ}

lemma zero (d : ℕ) (hb : 0 ≤ B) : GridNorm d B 0 :=
  ⟨⟨Grid.zero _,Grid.zero _⟩,by rw [norm_zero];exact hb⟩

lemma add (hz : GridNorm d B z) (hw : GridNorm d B' w) : GridNorm d (B+B') (z+w) :=
  ⟨hz.1.add hw.1,(norm_add_le _ _).trans (add_le_add hz.2 hw.2)⟩

lemma mono (hz : GridNorm d B z) (h : B ≤ B') : GridNorm d B' z := ⟨hz.1,hz.2.trans h⟩

lemma sum {α : Type*} [Fintype α] {f : α → ℂ} (hf : ∀ i, GridNorm d B (f i)) :
    GridNorm d ((Fintype.card α:ℝ)*B) (∑ i, f i) := by
  constructor
  · rw [ComplexGrid,Complex.re_sum,Complex.im_sum]
    exact ⟨Grid.sum (fun i => (hf i).1.1),Grid.sum (fun i => (hf i).1.2)⟩
  · apply (norm_sum_le _ _).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hf i).2)

lemma cleared (hz : GridNorm d B z) (hd : d ≤ 2^D) (hb : Fits B H) :
    ClearedEntry d (D+H) z := by
  refine ⟨hz.1.integral,?_⟩
  rw [norm_mul,Complex.norm_natCast,pow_add]
  exact mul_le_mul (by exact_mod_cast hd) (hz.2.trans hb.2) (norm_nonneg _) (by positivity)

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
lemma constant (hz : GridNorm d B z) (hn : 0 ≤ B) (e : α →₀ ℕ) :
    GridNorm d B ((C z).coeff e) := by
  rw [coeff_C]
  split
  · exact hz
  · exact zero _ hn

lemma linear {u : α → ℂ} (hu : ∀ i, GridNorm d B (u i)) (hn : 0 ≤ B) (e : α →₀ ℕ) :
    GridNorm d ((Fintype.card α:ℝ)*B) ((Moment.lin u).coeff e) := by
  rw [Moment.lin,coeff_sum]
  apply sum
  intro i
  rw [coeff_mul_X']
  split
  · exact (hu i).constant hn _
  · exact zero _ hn

lemma quadratic {Q : Matrix α α ℂ} {u : α → ℂ} {c : ℂ}
    (hq : ∀ i j, GridNorm d B (Q i j)) (hu : ∀ i, GridNorm d B (u i))
    (hc : GridNorm d B c) (hn : 0 ≤ B) (e : α →₀ ℕ) :
    GridNorm d (((Fintype.card α:ℝ)+1)^2*B)
      ((Moment.quadratic Q u c).coeff e) := by
  let r := (Fintype.card α:ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hh : GridNorm d (r*(r*B)) ((∑ i, X i * Moment.lin (Q i)).coeff e) := by
    rw [coeff_sum]
    apply sum
    intro i
    rw [coeff_X_mul']
    split
    · exact linear (hq i) hn _
    · exact zero _ (mul_nonneg hr hn)
  rw [Moment.quadratic,MvPolynomial.coeff_add,MvPolynomial.coeff_add]
  apply ((hh.add (linear hu hn _)).add (constant hc hn _)).mono
  change r*(r*B) + r*B + B ≤ (r+1)^2*B
  linarith [mul_nonneg hr hn]

end GridNorm

variable {α : Type*} [Fintype α]

structure Coefficients (Q : Matrix α α ℂ) (u : α → ℂ) (c : ℂ) (d H : ℕ) : Prop where
  positive : 0 < d
  denom : d ≤ 2^H
  matrix : ∀ i j, ClearedEntry d H (Q i j)
  vector : ∀ i, ClearedEntry d H (u i)
  constant : ClearedEntry d H c
  polynomial : ∀ e, ClearedEntry d H ((Moment.quadratic Q u c).coeff e)

/-- s is the cube dimension and D bounds the logarithm of a common
denominator of the input sample values. -/
def coefficientBits (s P D : ℕ) := 1+D+((s+0+1)*2+(20+P))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : Input ι → ℂ} {Q : Matrix (ι × Bool) (ι × Bool) ℂ}
  {u : ι × Bool → ℂ} {c : ℂ} {P d D : ℕ}

theorem quadratic_bits (hr : Represents f Q u c) (hd : 0 < d) (hD : d ≤ 2^D)
    (hg : ∀ x, Sample x → ComplexGrid d (f x))
    (hb : ∀ x ∈ Set.Icc (0:Input ι) 1, ‖f x‖ ≤ 80000*(P:ℝ)) :
    Coefficients Q u c (2*d) (coefficientBits (Fintype.card (ι × Bool)) P D) := by
  obtain ⟨hq,hv,hc⟩ := polarized_grid hr hg
  obtain ⟨hq',hv',hc'⟩ := hr.norms hb
  let s := Fintype.card (ι × Bool)
  let B := 800000*(P:ℝ)
  have hn : 0 ≤ B := by unfold B;positivity
  have hr' : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  have hs : B ≤ ((s:ℝ)+1)^2*B :=
    le_mul_of_one_le_left hn (one_le_pow₀ (by linarith))
  have hQ (i j) : GridNorm (2*d) B (Q i j) :=
    ⟨hq i j,by unfold B;linarith [hq' i j,Nat.cast_nonneg (α:=ℝ) P]⟩
  have hU (i) : GridNorm (2*d) B (u i) :=
    ⟨hv i,by unfold B;linarith [hv' i]⟩
  have hC : GridNorm (2*d) B c :=
    ⟨hc,by unfold B;linarith [Nat.cast_nonneg (α:=ℝ) P]⟩
  have h₁ : Fits 800000 20 := by constructor <;> norm_num
  have h₂ := (((Fits.nat s).add Fits.one).pow 2).mul (h₁.mul (Fits.nat P))
  have h₃ : 2*d ≤ 2^(1+D) := by rw [pow_add,pow_one]; exact Nat.mul_le_mul_left _ hD
  exact ⟨by positivity,h₃.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
    fun i j => ((hQ i j).mono hs).cleared h₃ h₂,
    fun i => ((hU i).mono hs).cleared h₃ h₂,
    (hC.mono hs).cleared h₃ h₂,
    fun e => (GridNorm.quadratic hQ hU hC hn e).cleared h₃ h₂⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## Scaling the exponent and recovering the same integral with the small denominator -/

variable {ι : Type*} [Fintype ι]

/-- Existence of a Gaussian-rational quadratic presentation and a uniform
bound valid for every symmetric presentation on real inputs. -/
structure CoefficientBound (f : Input ι → ℂ) (d H : ℕ) : Prop where
  exists_form : IsForm f
  all : ∀ (Q : Matrix (ι × Bool) (ι × Bool) ℂ) (u : ι × Bool → ℂ) (c : ℂ),
    Represents f Q u c → Coefficients Q u c d H

def scaleFunction (r : ℚ) (f : Input ι → ℂ) (x : Input ι) : ℂ := ((r:ℝ):ℂ)*f x

lemma rational_grid (r : ℚ) : Grid r.den (r:ℝ) := by
  refine ⟨r.num,?_⟩
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Rat.den_mul_eq_num r)
  simpa only [Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast] using h

variable [DecidableEq ι] {f : Input ι → ℂ} {P d D J : ℕ}

theorem unscaled_bound (h : GaussianQuadratic f) (hd : 0 < d) (hD : d ≤ 2^D)
    (hg : ∀ x, Sample x → ComplexGrid d (f x))
    (hb : ∀ x ∈ Set.Icc (0:Input ι) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ)) :
    CoefficientBound f (2*d) (coefficientBits (Fintype.card (ι × Bool)) P D) := by
  refine ⟨h.isForm,fun _ _ _ hr => quadratic_bits hr hd hD hg ?_⟩
  intro x hx
  linarith [(hb x hx).2,Nat.cast_nonneg (α:=ℝ) P]

theorem scaled_bound (h : GaussianQuadratic f) (hd : 0 < d) (hD : d ≤ 2^D)
    (hg : ∀ x, Sample x → ComplexGrid d (f x))
    (hb : ∀ x ∈ Set.Icc (0:Input ι) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ))
    {r : ℚ} (h₁ : 0 < (r:ℝ)) (h₂ : (r:ℝ) < 4) (hr : r.den ≤ 2^J) :
    CoefficientBound (scaleFunction r f) (2*(r.den*d))
      (coefficientBits (Fintype.card (ι × Bool)) P (J+D)) := by
  have hp : 0 < r.den*d := Nat.mul_pos r.den_pos hd
  have hu : r.den*d ≤ 2^(J+D) := by rw [pow_add]; exact Nat.mul_le_mul hr hD
  exact ⟨(h.mul_rat r).isForm,fun _ _ _ he =>
    quadratic_bits he hp hu (fun x hx => (hg x hx).scale (rational_grid r))
      (fun x hx => (scale_bound h₁ h₂ (hb x hx)).2)⟩

open BinaryEC.Moment MvPolynomial in
/-- Explicit modular readout with the prescribed denominator d. The
polynomial identities, denominator and the same recovered value y are
all part of this assertion. No upper bound on commonScale is assumed. -/
def SmallReadout (f : Input ι → ℂ) (P d H : ℕ) (y : ℂ) : Prop :=
  ∃ (Q : Matrix (ι × Bool) (ι × Bool) GaussianQ) (u : ι × Bool → GaussianQ) (c : GaussianQ)
    (hs : ∀ i j, Q i j = Q j i),
    let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
    (∀ x, scaleFunction (piApprox P) f x = atReal p x) ∧
    Coefficients (Q.map embed) (embed ∘ u) (embed c) d H ∧
      let N := 2^22*P
      let s := Fintype.card (ι × Bool)
      let M := edges Q u c hs N
      let V := vertexVector Q u c N
      let h := commonScale M V
      let D := denominator s d N
      let k := bits s h D
      let L := residueBlocks k h M
      let W := residueVector k h V
      Local L ∧ ∃ z : GaussianInt,
        (∀ w : GaussianInt, (Centered k w ∧ reduce k w =
          (D:Residue k)*pathTotal N L W) ↔ w = z) ∧
        y = GaussianInt.toComplex z / (amplitude s h D:ℂ) ∧
        y = cube (∑ j ∈ Finset.range (N+1), term p j)

open BinaryEC.Moment in
theorem small_readout {y : ℂ} {H : ℕ}
    (hc : Certificate f (piApprox P) P (2^22*P) (1/2^(50*P)) y)
    (hy : ‖y‖ ≤ 2)
    (hf : CoefficientBound (scaleFunction (piApprox P) f) d H) :
    SmallReadout f P d H y := by
  obtain ⟨Q,u,c,hs,he,_,_,_,_,_,_,_,hval,_⟩ := hc
  have hq := hf.all _ _ _ ⟨map_symmetric embed Q hs,he⟩
  have hInt : integrateTaylor (Q.map embed) (embed ∘ u) (embed c)
      (map_symmetric embed Q hs) (2^22*P) = y := by
    rw [integrateTaylor_formula]
    exact hval.symm
  obtain ⟨hl,z,hz,hu⟩ := Moment.recover Q u c hs (2^22*P) d hq.positive
    (fun e => (hq.polynomial e).1) (hInt.symm ▸ hy)
  exact ⟨Q,u,c,hs,he,hq,hl,z,hu,(hz.trans hInt).symm,hval⟩

def piDenBits (P : ℕ) := 6*(25*P+3)^2+2

/-- Combined outcome for one site exponent q. H controls the common
denominator of its integer samples. The bounds after multiplication by
π' use the actual denominator of the rational approximation. -/
def MomentBits (f : Input ι → ℂ) (P H : ℕ) (y : ℂ) : Prop :=
  let s := Fintype.card (ι × Bool)
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^H ∧ (∀ x, Sample x → ComplexGrid d (f x)) ∧
    CoefficientBound f (2*d) (coefficientBits s P H) ∧
    CoefficientBound (scaleFunction (piApprox P) f) (2*((piApprox P).den*d))
      (coefficientBits s P (piDenBits P + H)) ∧
    SmallReadout f P (2*((piApprox P).den*d))
      (coefficientBits s P (piDenBits P + H)) y

theorem moment_bits {y : ℂ} (h : GaussianQuadratic f)
    (hd : 0 < d) (hD : d ≤ 2^D) (hg : ∀ x, Sample x → ComplexGrid d (f x))
    (hb : ∀ x ∈ Set.Icc (0:Input ι) 1, (f x).re ≤ 0 ∧ ‖f x‖ ≤ 20000*(P:ℝ))
    (hc : Certificate f (piApprox P) P (2^22*P) (1/2^(50*P)) y) (hy : ‖y‖ ≤ 2) :
    MomentBits f P D y := by
  obtain ⟨h₁,h₂,_⟩ := piApprox_spec P
  have hh := scaled_bound h hd hD hg hb h₁ h₂ (piApprox_bits P).2.le
  exact ⟨d,hd,hD,hg,unscaled_bound h hd hD hg hb,hh,small_readout hc hy hh⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Specialization to the sites in a chosen cell -/

def exponentBits (r P I : ℕ) := siteDenBits (stateDenBits P I) (periodBits r P I)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {n p B m P I d : ℕ} {A : Matrix (Axis ι) (Axis ι) ℤ}
  {a : Axis ι → ℤ} {b : Axis ι → ℕ} {l : Axis ι → ℝ}
  {c : Plan (depth P b)} {v : Indices (Axis ι)} {R : FinalBasis A m b c} {u : Run R}

def Cell.exponent (_s : Cell u n p P B a l v) (y : Axis ι → ℤ) : Input (Axis ι) → ℂ :=
  let Δ := spacing P (Fintype.card (Axis ι))
  siteExponent R.T (u.states a l Δ v) (fineAxis Δ c v true) (fineAxis Δ c v false) y

/-- No constraint on the chosen integer-search or moment witnesses beyond
the original certificate in the cell is needed. In particular the new
common denominator need not be the one in that certificate. -/
theorem Cell.moment (s : Cell u n p P B a l v)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hx : BoundedInput A a l I d)
    (hv : v ∈ rectangles P c)
    (ht : Shared R.T (periodBits (Fintype.card (Axis ι)) P I))
    (hg : ∀ x, Sample x → StateGrid (stateDen P m d)
      (u.states a l (spacing P (Fintype.card (Axis ι))) v x))
    {y : Axis ι → ℤ} (hy : y ∈ s.sites) :
    MomentBits (s.exponent y) P (exponentBits (Fintype.card (Axis ι)) P I) (s.z y) := by
  have hm : 0 < m := by exact_mod_cast h.denom
  have hh := u.region a hs hb (fun i => (hx.grid i).rational hx.denom_pos) h hv
  have hΔ : Grid 1 (spacing P (Fintype.card (Axis ι))) := Grid.natural _ _
  obtain ⟨D,hd,hD,hgrid⟩ := site_grid ht (stateDen_pos _ hm hx.denom_pos)
    (stateDen_le h hx.denom_size) hg hΔ c v
  exact moment_bits (hh.form y) hd hD (hgrid y) (hh.retained (s.retained y hy))
    (s.modular y hy) (s.z_norm h.pos hy)

variable {D : ∀ c : Plan (depth P b), FinalBasis A m b c}

theorem Data.moment (w : Data n p P B a l D)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hx : BoundedInput A a l I d)
    (ht : ∀ c, Shared (D c).T (periodBits (Fintype.card (Axis ι)) P I))
    (hg : ∀ c (v : ↥(rectangles P c)) x, Sample x →
      StateGrid (stateDen P m d) ((w.run c).states a l (spacing P (Fintype.card (Axis ι))) v.1 x))
    (c : Plan (depth P b)) (v : ↥(rectangles P c)) (y : Axis ι → ℤ)
    (hy : y ∈ (w.cell c v).sites) :
    MomentBits ((w.cell c v).exponent y) P (exponentBits (Fintype.card (Axis ι)) P I)
      ((w.cell c v).z y) :=
  (w.cell c v).moment h hs hb hx v.2 (ht c) (hg c v) hy

/-- The matrix, sample, search, and quadratic coefficient bounds can
be enforced together before selecting any of the cells. -/
theorem runs_with_moments (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (l : Axis ι → ℝ) (hx : BoundedInput A a l I d) :
    let r := Fintype.card (Axis ι)
    let P := precision n p r B m
    let Δ := spacing P r
    ∃ (D : ∀ c : Plan (depth P b), FinalBasis A m b c) (runs : ∀ c, Run (D c)),
      (∀ c, let F := D c
        Visit (initial A m b (codes c)) .framed F.k F.T F.M F.N ∧
        F.k ≤ 4*P ∧
        MatrixData F.T F.M F.N (operandBits r P I) (columnBits r P I) (scaleBits r P) (4*P)) ∧
      (∀ c v, v ∈ rectangles P c → ∀ x, Sample x →
        StateGrid (stateDen P m d) ((runs c).states a l Δ v x) ∧
        StateBound ((2:ℝ)^(stateBits r P I)) ((runs c).states a l Δ v x)) ∧
      (∀ w : Data n p P B a l D, w.run = runs →
        ∀ c v, SearchBits (D c).T ((w.run c).states a l Δ v.1 0)
          n p B m P (w.cell c v).sites (searchBits r P I)) ∧
      (∀ w : Data n p P B a l D, w.run = runs →
        ∀ c v y, y ∈ (w.cell c v).sites →
        MomentBits ((w.cell c v).exponent y) P (exponentBits r P I) ((w.cell c v).z y)) := by
  intro r P Δ
  have h := precision_spec hn hp (Fintype.card_pos (α:=Axis ι)) hB hm
  obtain ⟨D,runs,hD,hstates,hsearch⟩ := runs_with_states hn hp hB hm a b hb hb' A hs l hx
  refine ⟨D,runs,hD,hstates,hsearch,fun w hw => ?_⟩
  rw [← hw] at hstates
  exact w.moment h hs hb hx (fun c => (hD c).2.2.shared)
    (fun c v x hx => (hstates c v.1 v.2 x hx).1)

end BinaryEC.ThetaBox
