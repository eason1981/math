import ThetaBits

/-!
# Denominators and magnitudes of the varying theta parameters

`BoundedInput A a l I d` bounds the phase numerator, interval offsets,
and linear coefficients by 2^I in absolute value. The supplied common
denominator d of l is positive and bounded by 2^I.

`StateGrid D` records denominator D for both the center and frequency,
and 2D² for the scalar phase. All three updates preserve this grid when
D is even. `StateBound B` records absolute value bounds B for the vector
coordinates and B² for the scalar. `Visit.controlled` proves the estimates
for the same scalar and parameter transformation that preserve the
absolutely convergent complex theta series.

For a rectangle the state denominator is D = 2·2^P·m·d. Its exponent
`stateDenBits` and the magnitude exponent `stateBits` are polynomials
in r, P, and I. `runs_with_samples` chooses a single family of reductions
and runs with these bounds at every integer input of magnitude at most
two. In particular this applies at zero, the common reference used by
the integer search. The magnitude bound on the sample arguments is
separate from the unit-cube condition in the analytic error estimate.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## A common denominator for all center and frequency coordinates -/

def Grid (d : ℕ) (x : ℝ) := ∃ z : ℤ, (d:ℝ)*x = z

namespace Grid
variable {d e : ℕ} {x y : ℝ}

lemma rational (hx : Grid d x) (hd : 0 < d) : QReal x := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨(z:ℚ)/d,?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,div_eq_iff (by positivity),mul_comm,hz]

lemma integer (d : ℕ) (z : ℤ) : Grid d (z:ℝ) :=
  ⟨d*z,by push_cast; rfl⟩

lemma natural (d : ℕ) (n : ℕ) : Grid d (n:ℝ) := ⟨(d*n:ℕ),by push_cast; rfl⟩

lemma zero (d : ℕ) : Grid d 0 := ⟨0,by simp⟩
lemma one (d : ℕ) : Grid d 1 := ⟨d,by simp⟩

lemma enlarge (hx : Grid d x) (he : d ∣ e) : Grid e x := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨a,ha⟩ := he
  refine ⟨z*a,?_⟩
  rw [ha,Nat.cast_mul,mul_right_comm,hz,Int.cast_mul,Int.cast_natCast]

lemma add (hx : Grid d x) (hy : Grid d y) : Grid d (x+y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z+w,by rw [mul_add,hz,hw,Int.cast_add]⟩

lemma sub (hx : Grid d x) (hy : Grid d y) : Grid d (x-y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z-w,by rw [mul_sub,hz,hw,Int.cast_sub]⟩

lemma neg (hx : Grid d x) : Grid d (-x) := by
  obtain ⟨z,hz⟩ := hx
  exact ⟨-z,by rw [mul_neg,hz,Int.cast_neg]⟩

lemma mul (hx : Grid d x) (hy : Grid e y) : Grid (d*e) (x*y) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z*w,by rw [Nat.cast_mul,mul_mul_mul_comm,hz,hw,Int.cast_mul]⟩

lemma int_mul (z : ℤ) (hx : Grid d x) : Grid d ((z:ℝ)*x) := by
  simpa only [one_mul] using (integer 1 z).mul hx

lemma halve (hx : Grid d x) : Grid (2*d) (x/2) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,?_⟩
  push_cast
  rw [← hz]
  ring

lemma divide (z : ℤ) (hd : 0 < d) : Grid d ((z:ℝ)/d) :=
  ⟨z,by field_simp⟩

lemma sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, Grid d (f i)) :
    Grid d (∑ i, f i) := by
  choose z hz using hf
  exact ⟨∑ i, z i,by rw [Finset.mul_sum,Int.cast_sum];exact Finset.sum_congr rfl (fun i _ => hz i)⟩

lemma dot {ι : Type*} [Fintype ι] {u v : ι → ℝ} (hu : ∀ i, Grid d (u i))
    (hv : ∀ i, Grid e (v i)) : Grid (d*e) (u ⬝ᵥ v) :=
  sum (fun i => (hu i).mul (hv i))

lemma matrix {ι : Type*} [Fintype ι] (U : Matrix ι ι ℤ) {v : ι → ℝ}
    (hv : ∀ i, Grid d (v i)) (i : ι) : Grid d ((realMat U *ᵥ v) i) :=
  sum (fun j => int_mul _ (hv j))

end Grid

variable {ι : Type*}

structure StateGrid (d : ℕ) (p : State ι) : Prop where
  center : ∀ i, Grid d (p.a i)
  frequency : ∀ i, Grid d (p.w i)
  phase : Grid (2*(d*d)) p.φ

variable {d : ℕ} {p : State ι}

theorem StateGrid.turn {q : State (Axis ι)} (h : StateGrid d q) :
    StateGrid d (ThetaPoisson.turn q) := by
  constructor
  · intro i
    cases i with
    | inl => exact h.frequency (.inl ())
    | inr j => exact h.center (.inr j)
  · intro i
    cases i with
    | inl => exact (h.center (.inl ())).neg
    | inr j => exact h.frequency (.inr j)
  · exact h.phase.sub (((h.center _).mul (h.frequency _)).enlarge (dvd_mul_left _ _))

variable [Fintype ι]

theorem StateGrid.shift (h : StateGrid d p) (he : 2 ∣ d) (H : Matrix ι ι ℤ) :
    StateGrid d (moveShift H p) := by
  have hz := Grid.matrix H h.center
  constructor
  · exact h.center
  · intro i
    have hh : Grid d ((2:ℝ)⁻¹ * (realMat H).diag i) := by
      rw [mul_comm,← div_eq_mul_inv]
      exact ((Grid.integer 1 (H i i)).halve).enlarge (by simpa)
    exact ((h.frequency i).add hh).sub (hz i)
  · have ht : ∀ i, Grid d ((realMat H).diag i) := fun i => Grid.integer _ _
    exact h.phase.add ((Grid.dot ht h.center).sub (Grid.dot h.center hz)).halve

variable [DecidableEq ι]

theorem StateGrid.basis (h : StateGrid d p) (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    StateGrid d (moveBasis U p) := by
  constructor
  · simp only [moveBasis,real_inverse U hu]
    exact Grid.matrix U⁻¹ h.center
  · exact Grid.matrix Uᵀ h.frequency
  · exact h.phase

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## Uniform magnitudes of the elementary parameter updates -/

variable {ι : Type*} {B Q : ℝ}

def gain (r : ℕ) (Q : ℝ) := 2 + Q + r*Q + r*(r*Q)

lemma gain_lower (r : ℕ) (hQ : 0 ≤ Q) : 2 ≤ gain r Q := by
  have hr := Nat.cast_nonneg (α:=ℝ) r
  unfold gain
  linarith [mul_nonneg hr hQ,mul_nonneg hr (mul_nonneg hr hQ)]

lemma gain_one (r : ℕ) (hQ : 0 ≤ Q) : 1 ≤ gain r Q :=
  le_trans (by norm_num) (gain_lower _ hQ)

structure StateBound (B : ℝ) (p : State ι) : Prop where
  one : 1 ≤ B
  center : ∀ i, |p.a i| ≤ B
  frequency : ∀ i, |p.w i| ≤ B
  phase : |p.φ| ≤ B^2

variable {p : State ι}

lemma StateBound.mono (h : StateBound B p) (he : B ≤ Q) : StateBound Q p :=
  ⟨h.one.trans he,fun i => (h.center i).trans he,fun i => (h.frequency i).trans he,
    h.phase.trans (pow_le_pow_left₀ (zero_le_one.trans h.one) he _)⟩

theorem StateBound.turn {q : State (Axis ι)} (h : StateBound B q) {C : ℝ} (hc : 2 ≤ C) :
    StateBound (B*C) (ThetaPoisson.turn q) := by
  let i : Axis ι := .inl ()
  have hb := zero_le_one.trans h.one
  have hn : B ≤ B*C := le_mul_of_one_le_right hb (by linarith)
  refine ⟨h.one.trans hn,?_,?_,?_⟩
  · intro j
    cases j with
    | inl => exact (h.frequency i).trans hn
    | inr j => exact (h.center (.inr j)).trans hn
  · intro j
    cases j with
    | inl => exact (abs_neg (q.a i)).trans_le ((h.center i).trans hn)
    | inr j => exact (h.frequency (.inr j)).trans hn
  · apply (abs_sub q.φ (q.a i * q.w i)).trans
    rw [abs_mul,mul_pow]
    have hh := mul_le_mul (h.center i) (h.frequency i) (abs_nonneg _) hb
    have h₂ : 2 ≤ C^2 := by nlinarith
    linarith [h.phase,mul_le_mul_of_nonneg_left h₂ (sq_nonneg B)]

variable [Fintype ι]

lemma absolute_dot {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ Q) (hy : ∀ i, |y i| ≤ B) :
    |x ⬝ᵥ y| ≤ (Fintype.card ι:ℝ)*Q*B := by
  apply (Finset.abs_sum_le_sum_abs (fun i => x i*y i) _).trans
  calc
    _ ≤ ∑ _i : ι, Q*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
lemma real_bound {U : Matrix ι ι ℤ} (h : Within (complexMat U) Q) (i j : ι) :
    |realMat U i j| ≤ Q := by
  have hc := h i j
  rw [complex_entry,Complex.norm_intCast] at hc
  exact hc

lemma shifted_bound (h : StateBound B p) (hQ : 0 ≤ Q) {H : Matrix ι ι ℤ}
    (hH : Within (complexMat H) Q) (i : ι) :
    |shifted H p.a p.w i| ≤ B * gain (Fintype.card ι) Q := by
  let r : ℝ := Fintype.card ι
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb := zero_le_one.trans h.one
  have hi : |((2:ℝ)⁻¹ • (realMat H).diag) i| ≤ Q := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
    change _ * |realMat H i i| ≤ Q
    linarith [real_bound hH i i]
  have hv : |(realMat H *ᵥ p.a) i| ≤ r * Q * B := absolute_dot (real_bound hH i) h.center
  have hh : |(p.w + (2:ℝ)⁻¹ • (realMat H).diag) i| ≤ B+Q :=
    (abs_add_le _ _).trans (add_le_add (h.frequency i) hi)
  apply (abs_sub _ _).trans
  apply (add_le_add hh hv).trans
  change B+Q+r*Q*B ≤ B*(2+Q+r*Q+r*(r*Q))
  linarith [mul_le_mul_of_nonneg_right h.one hQ,
    mul_nonneg hb (mul_nonneg hr (mul_nonneg hr hQ))]

lemma offset_bound (h : StateBound B p) (hQ : 0 ≤ Q) {H : Matrix ι ι ℤ}
    (hH : Within (complexMat H) Q) :
    |p.φ + offset H p.a| ≤ (B * gain (Fintype.card ι) Q)^2 := by
  let r : ℝ := Fintype.card ι
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hh := absolute_dot (x:=(realMat H).diag) (fun i => real_bound hH i i) h.center
  have hv : ∀ i, |(realMat H *ᵥ p.a) i| ≤ r*Q*B :=
    fun i => absolute_dot (real_bound hH i) h.center
  have hu := absolute_dot h.center hv
  have hsub := (abs_sub _ _).trans (add_le_add hh hu)
  apply (abs_add_le _ _).trans
  rw [offset,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),mul_pow]
  have he : 1+r*Q+r*(r*Q) ≤ gain (Fintype.card ι) Q ^ 2 := by
    have h₁ := gain_lower (Fintype.card ι) hQ
    have h₂ : 1+r*Q+r*(r*Q) ≤ gain (Fintype.card ι) Q := by
      unfold gain r
      linarith
    nlinarith
  have hk := mul_le_mul_of_nonneg_left he (sq_nonneg B)
  have hm : B ≤ B^2 := by nlinarith [h.one]
  have hl := mul_le_mul_of_nonneg_left hm (mul_nonneg hr hQ)
  have hn := mul_nonneg (mul_nonneg hr (mul_nonneg hr hQ)) (sq_nonneg B)
  have hb := mul_nonneg (mul_nonneg hr hQ) (sq_nonneg B)
  unfold r at *
  linarith [h.phase]

theorem StateBound.shift (h : StateBound B p) (hQ : 0 ≤ Q) {H : Matrix ι ι ℤ}
    (hH : Within (complexMat H) Q) :
    StateBound (B * gain (Fintype.card ι) Q) (moveShift H p) :=
  ⟨one_le_mul_of_one_le_of_one_le h.one (gain_one _ hQ),
    fun i => (h.center i).trans (le_mul_of_one_le_right (zero_le_one.trans h.one) (gain_one _ hQ)),
    shifted_bound h hQ hH,offset_bound h hQ hH⟩

variable [DecidableEq ι]

lemma complex_inverse (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    (complexMat U)⁻¹ = complexMat U⁻¹ := by
  apply Matrix.inv_eq_right_inv
  change ((Int.castRingHom ℂ).mapMatrix U) * ((Int.castRingHom ℂ).mapMatrix U⁻¹) = 1
  rw [← map_mul,mul_nonsing_inv _ hu,map_one]

theorem StateBound.basis (h : StateBound B p) (hQ : 0 ≤ Q) {U : Matrix ι ι ℤ}
    (hu : IsUnit U.det) (hU : Within (complexMat U) Q) (hI : Within (complexMat U)⁻¹ Q) :
    StateBound (B * gain (Fintype.card ι) Q) (moveBasis U p) := by
  have hb := zero_le_one.trans h.one
  have hh : (Fintype.card ι:ℝ)*Q*B ≤ B * gain (Fintype.card ι) Q := by
    rw [mul_comm _ B]
    apply mul_le_mul_of_nonneg_left _ hb
    unfold gain
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) hQ)]
  rw [complex_inverse U hu] at hI
  refine ⟨one_le_mul_of_one_le_of_one_le h.one (gain_one _ hQ),?_,?_,?_⟩
  · intro i
    simp only [moveBasis,real_inverse U hu]
    exact (absolute_dot (real_bound hI i) h.center).trans hh
  · intro i
    exact (absolute_dot (x:=(realMat U)ᵀ i) (fun j => real_bound hU j i) h.frequency).trans hh
  · exact (h.mono (le_mul_of_one_le_right hb (gain_one _ hQ))).phase

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## Compatibility with the exact transport of the complex series -/

def moves (k : ℕ) : Stage → ℕ
  | .ready => 3*k
  | .framed => 3*k+1
  | .centered => 3*k+2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Controlled (Q : ℝ) (j : ℕ) (F : State (Axis ι) → State (Axis ι)) : Prop :=
  ∀ p d B, 2 ∣ d → StateGrid d p → StateBound B p →
    StateGrid d (F p) ∧ StateBound (B * gain (Fintype.card (Axis ι)) Q ^ j) (F p)

variable {T₀ T M N : Full ι} {stage : Stage} {k : ℕ} {R L : ℝ}

theorem Visit.controlled (hv : Visit T₀ stage k T M N)
    (h₀ : Seed T₀ R) (hp : Pos T₀) (hi : Within T₀ L) :
    ∃ C F, Transport T₀ T M N C F ∧
      Controlled (envelope (Fintype.card (Axis ι)) R L) (moves k stage) F := by
  let r := Fintype.card (Axis ι)
  let Q := envelope r R L
  have hQ : 0 ≤ Q := zero_le_one.trans (envelope_one _ h₀.one _)
  induction hv with
  | start =>
    refine ⟨1,id,⟨h₀.symm,hp,Matrix.mul_one _,Amplitude.start,Generated.start,
      fun p => (one_mul _).symm,fun _ _ _ h => h⟩,?_⟩
    intro p d B _ hg hb
    simp only [moves,mul_zero,pow_zero,mul_one,id_eq]
    exact ⟨hg,hb⟩
  | @basis k T M N prev U hu hf ih =>
    obtain ⟨C,F,h,hF⟩ := ih
    obtain ⟨hU,hI⟩ := prev.both_bases h₀ hp hi hu hf
    have hu' := det_unit_complex U hu
    refine ⟨C,moveBasis U ∘ F,⟨basis_symm _ _ h.symm,h.pos.basis U hu,?_,
      h.amplitude.basis hu' (fun _ _ => Gaussian.intCast _)
        (by rw [complex_inverse _ hu]; exact fun _ _ => Gaussian.intCast _),
      .basis U hu h.generated,?_,?_⟩,?_⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (complexMat U),mul_nonsing_inv _ hu',
        Matrix.one_mul,Matrix.mul_assoc,h.represented]
    · intro p
      rw [h.values p,eval_basis T U hu]
      rfl
    · intro p q D hl
      exact (h.linked p q D hl).basis U hu
    · intro p d B he hg hb
      obtain ⟨hg',hb'⟩ := hF p d B he hg hb
      simp only [moves,pow_succ,← mul_assoc]
      exact ⟨hg'.basis U hu,hb'.basis hQ hu hU hI⟩
  | @shift k T M N prev hs _ ih =>
    obtain ⟨C,F,h,hF⟩ := ih
    have hh := center_symm hs
    have hH := prev.shift_bound h₀ hp hi
    refine ⟨C,moveShift (centerMatrix T) ∘ F,⟨?_,h.pos.shift _,?_,h.amplitude,
      .shift _ hh h.generated,?_,?_⟩,?_⟩
    · rw [recenter,transpose_sub,h.symm,complexMat_symmetric.mpr hh]
    · rw [recenter,Matrix.sub_mul,h.represented]
    · intro p
      rw [h.values p,eval_shift T _ hh]
      rfl
    · intro p q D hl
      exact (h.linked p q D hl).shift _ hh
    · intro p d B he hg hb
      obtain ⟨hg',hb'⟩ := hF p d B he hg hb
      rw [show moves k .centered = moves k .framed + 1 from rfl,pow_succ,← mul_assoc]
      exact ⟨hg'.shift he _,hb'.shift hQ hH⟩
  | @poisson k M N z t W _ hy ih =>
    obtain ⟨C,F,h,hF⟩ := ih
    have hw : Wᵀ = W := by
      ext i j
      exact congrArg (fun A : Full ι => A (.inr i) (.inr j)) h.symm
    have hz := positive_im_ne_zero hy
    refine ⟨C/root z,turn ∘ F,⟨after_symmetric z t hw,h.pos.after_step,
      (row_change hz t W M N h.represented).2.1,
      h.amplitude.poisson hz t W h.represented (root_sq z),.poisson h.generated,
      fun p => (h.values p).trans (eval_poisson h.pos C (F p)),?_⟩,?_⟩
    · intro p q D hl
      exact (h.linked p q D hl).poisson hz hw
    · intro p d B he hg hb
      obtain ⟨hg',hb'⟩ := hF p d B he hg hb
      rw [show moves (k+1) .ready = moves k .centered + 1 by simp only [moves];omega,
        pow_succ,← mul_assoc]
      exact ⟨hg'.turn,hb'.turn (gain_lower _ hQ)⟩

/-- Each of the parameter denominators is unchanged throughout a visit.
This is the same choice of C and F as in the complex series identity. -/
theorem run_controlled {m : ℕ} {A : Matrix (Axis ι) (Axis ι) ℤ}
    {b K : Axis ι → ℕ} {c : Smoothing.Plan K} {D : FinalBasis A m b c}
    (hv : Visit (initial A m b (codes c)) .framed D.k D.T D.M D.N)
    (hs : Aᵀ=A) (hm : 0 < m) (hb : ∀ i, 0 < b i) (hA : ∀ i j, |(A i j:ℝ)| ≤ L) :
    let R := initialScale m b (codes c)
    ∃ r : Run D, Controlled (envelope (Fintype.card (Axis ι)) R (L+R))
      (moves D.k .framed) r.F := by
  have h₀ := seed_initial A hs hm hb (codes_pos c)
  obtain ⟨C,F,h,hf⟩ := hv.controlled h₀ (initial_pos _ _ _ _ hb (codes_pos c))
    (initial_within _ hA hm hb (codes_pos c))
  have hd : 0 < (imPart (initial A m b (codes c))).det := by
    rw [initial_im,det_diagonal]
    exact Finset.prod_pos (fun i _ => pow_pos
      (div_pos (by exact_mod_cast codes_pos c i) (by exact_mod_cast hb i)) _)
  have hvalid := D.chain.valid h₀.symm (initial_cleared _ _ _ _ hm hb) hd
  refine ⟨⟨C,F,h,h.amplitude.bound (fun i => Nat.mul_pos hm (pow_pos (hb i) _)) hvalid.den,
    initial_step_count A hs m b _ hm hb (codes_pos c) D.chain⟩,hf⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Initial centers at small integer arguments of a cube -/

def argDen (P : ℕ) := 2 * 2^P
def stateDen (P m d : ℕ) := argDen P * m * d

variable {P m d I : ℕ}
variable {ι : Type*} {b : ι → ℕ}

/-- The zero input suffices for enumeration. Integer sample points of
magnitude ≤ 2 also include the interpolation points of a quadratic. -/
structure Sample (x : Input ι) : Prop where
  grid : ∀ i, Grid 1 (x i)
  size : ∀ i, |x i| ≤ 2

lemma Sample.zero : Sample (0:Input ι) :=
  ⟨fun _ => Grid.zero _,fun _ => by norm_num⟩

lemma code_dvd {J : ℕ} (c : Tag J) (hj : J ≤ P) : widthCode c ∣ 2^P := by
  cases c with
  | none => exact one_dvd _
  | some z => rcases z with ⟨k,i,j⟩;exact pow_dvd_pow _ (k.isLt.trans_le hj)

lemma center_grid (a : ι → ℤ) (b : ι → ℕ) {Δ : ℝ} (hΔ : Grid 1 Δ) {K : ι → ℕ}
    (c : Plan K) (v : Indices ι) (hk : ∀ i, K i ≤ P)
    {x : Input ι} (hx : Sample x) (i : ι) :
    Grid (argDen P) (centers a b Δ c v x i) := by
  have hleft : Grid (argDen P) (left a i) := by
    have hf : Grid (argDen P) (1/2) := ((Grid.one 1).halve).enlarge
      (by rw [mul_one];exact dvd_mul_right _ _)
    exact (Grid.integer _ (a i)).add hf
  have hlen : Grid (argDen P) (lengthReal b i) := Grid.natural _ _
  unfold centers param
  cases hc : c i with
  | none =>
    have hb := hlen.mul (hx.grid (i,true))
    rw [mul_one] at hb
    exact hleft.add hb
  | some z =>
    rcases z with ⟨k,s,j⟩
    have he : Grid (argDen P) (endpoint (left a i) (left a i+lengthReal b i) s) := by
      cases s
      · exact hleft.add hlen
      · exact hleft
    have hs : Grid 1 (sign j) := by
      cases j
      · exact (Grid.one 1).neg
      · exact Grid.one 1
    have ht : Grid 1 (stretch Δ (v (i,true)) (x (i,true))) :=
      (hΔ.mul ((Grid.natural 1 _).sub (Grid.one 1))).add (hΔ.mul (hx.grid _))
    let U := 2^(k.val+1)
    have hw : Grid U (width (lengthReal b i) (k.val+1)) := by
      have hu : (0:ℕ) < U := by unfold U; positivity
      simpa only [U,width,lengthReal,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using
        (Grid.divide (b i:ℤ) hu)
    have hv := (hs.mul hw).mul ht
    rw [one_mul,mul_one] at hv
    exact he.add (hv.enlarge ((pow_dvd_pow _ (k.isLt.trans_le (hk i))).trans (dvd_mul_left _ _)))

variable [Fintype ι] [DecidableEq ι]

theorem start_grid {A : Matrix ι ι ℤ} {l a : ι → ℝ} (hm : 0 < m)
    (hl : ∀ i, Grid d (l i)) (ha : ∀ i, Grid (argDen P) (a i))
    (b u : ι → ℕ) :
    StateGrid (stateDen P m d) (startState (initial A m b u) l a) := by
  let D := stateDen P m d
  have hw : ∀ i, Grid D (a i) := fun i =>
    (ha i).enlarge ((dvd_mul_right _ m).trans (dvd_mul_right _ d))
  have hL : ∀ i, Grid D (l i) := fun i => (hl i).enlarge (dvd_mul_left _ _)
  let M := (initial A m b u).map Complex.re
  have hM (i j : ι) : Grid m (M i j) := by
    rw [show M i j = _ from (initial_entry A m b u i j).1]
    exact Grid.divide _ hm
  have ht (i : ι) : Grid D ((M *ᵥ a) i) :=
    (Grid.dot (hM i) ha).enlarge (by rw [Nat.mul_comm m];exact dvd_mul_right _ _)
  refine ⟨hw,fun i => (hL i).add (ht i),?_⟩
  exact (Grid.dot hw ht).halve.add ((Grid.dot hL hw).enlarge (dvd_mul_left _ _))

def geomWidth (r P : ℕ) : ℝ := 2 + (P:ℝ)*(91*r + 1 + 2)
def centerMagnitude (r P I : ℕ) : ℝ :=
  (2:ℝ)^I + 1 + (2:ℝ)^P + (2:ℝ)^P * geomWidth r P

omit [DecidableEq ι] in
lemma width_two (r P : ℕ) : 2 ≤ geomWidth r P :=
  le_add_of_nonneg_right (by positivity)

omit [DecidableEq ι] in
lemma spacing_le (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P) :
    spacing P (Fintype.card ι) ≤ (P:ℝ) := by
  have hr' : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hP' : (1:ℝ) ≤ P := by exact_mod_cast hr.trans_le hP
  have ht := (le_mul_of_one_le_left (sq_nonneg _) hr').trans (spacing_upper P hr)
  nlinarith

lemma index_le {K : ι → ℕ} {c : Plan K} {v : Indices ι} (hv : v ∈ rectangles P c)
    (j : ι × Bool) : (v j:ℝ) ≤ 91 * Fintype.card ι := by
  have hm := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 j
  unfold choices at hm
  split at hm
  · exact_mod_cast (Finset.mem_Icc.mp hm).2
  · rw [Finset.mem_singleton.mp hm,Nat.cast_zero]
    positivity

lemma stretched_bound (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    {K : ι → ℕ} {c : Plan K} {v : Indices ι} (hv : v ∈ rectangles P c)
    {x : Input ι} (hx : Sample x) (j : ι × Bool) :
    |stretch (spacing P (Fintype.card ι)) (v j) (x j)| ≤ geomWidth (Fintype.card ι) P := by
  let Δ := spacing P (Fintype.card ι)
  have hd := spacing_pos hr hP
  have hl : |(v j:ℝ)-1+x j| ≤ 91 * Fintype.card ι + 1 + 2 := by
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_sub _ _).trans ?_) (hx.size j)
    rw [abs_of_nonneg (Nat.cast_nonneg _),abs_one]
    exact add_le_add_left (index_le hv j) _
  rw [stretch,← mul_add,abs_mul,abs_of_pos hd]
  exact (mul_le_mul (spacing_le hr hP) hl (abs_nonneg _) (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left (by norm_num))

lemma centers_bound (a : ι → ℤ) (ha : ∀ i, |(a i:ℝ)| ≤ (2:ℝ)^I)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, (b i:ℝ) ≤ (2:ℝ)^P)
    (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    {K : ι → ℕ} {c : Plan K} {v : Indices ι} (hv : v ∈ rectangles P c)
    {x : Input ι} (hx : Sample x) (i : ι) :
    |centers a b (spacing P (Fintype.card ι)) c v x i| ≤
      centerMagnitude (Fintype.card ι) P I := by
  have hleft : |left a i| ≤ (2:ℝ)^I + 1 :=
    (abs_add_le _ _).trans (add_le_add (ha i) (by norm_num))
  have hlen : |lengthReal b i| ≤ (2:ℝ)^P := by
    rw [lengthReal,abs_of_nonneg (by positivity)]
    exact hB i
  have hb' : 0 < lengthReal b i := by unfold lengthReal; exact_mod_cast hb i
  unfold centers param
  cases hc : c i with
  | none =>
    have hxa := (hx.size (i,true)).trans (width_two (Fintype.card ι) P)
    have hh := mul_le_mul hlen hxa (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hh
    exact (abs_add_le _ _).trans (add_le_add
      (hleft.trans (le_add_of_nonneg_right (by positivity))) hh)
  | some z =>
    rcases z with ⟨k,s,j⟩
    have he : |endpoint (left a i) (left a i+lengthReal b i) s| ≤
        (2:ℝ)^I+1+(2:ℝ)^P := by
      cases s
      · exact (abs_add_le _ _).trans (add_le_add hleft hlen)
      · exact hleft.trans (le_add_of_nonneg_right (by positivity))
    have hw : |sign j * width (lengthReal b i) (k.val+1)| ≤ (2:ℝ)^P := by
      rw [abs_mul,show |sign j|=1 by cases j <;> norm_num [sign],one_mul,
        abs_of_pos (width_pos hb' _),width]
      exact (div_le_self hb'.le (one_le_pow₀ (by norm_num))).trans (hB i)
    have hh := mul_le_mul hw (stretched_bound hr hP hv hx (i,true)) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hh
    exact (abs_add_le _ _).trans (add_le_add he hh)

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Integer input sizes and explicit state exponents -/

variable {ι : Type*} {I d m P : ℕ}

structure BoundedInput (A : Matrix ι ι ℤ) (a : ι → ℤ) (l : ι → ℝ) (I d : ℕ) : Prop where
  denom_pos : 0 < d
  denom_size : d ≤ 2^I
  numerator : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I
  left : ∀ i, |(a i:ℝ)| ≤ (2:ℝ)^I
  grid : ∀ i, Grid d (l i)
  linear : ∀ i, |l i| ≤ (2:ℝ)^I

def startMagnitude (r P I : ℕ) : ℝ :=
  1 + centerMagnitude r P I + ((2:ℝ)^I + r * (2:ℝ)^I * centerMagnitude r P I)

lemma center_nonneg (r P I : ℕ) : 0 ≤ centerMagnitude r P I := by
  unfold centerMagnitude geomWidth
  positivity

variable [Fintype ι] [DecidableEq ι]

theorem start_bound {A : Matrix ι ι ℤ} {l a : ι → ℝ} (hm : 0 < m)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I) (hl : ∀ i, |l i| ≤ (2:ℝ)^I)
    (ha : ∀ i, |a i| ≤ centerMagnitude (Fintype.card ι) P I) (b u : ι → ℕ) :
    StateBound (startMagnitude (Fintype.card ι) P I)
      (startState (initial A m b u) l a) := by
  let r := Fintype.card ι
  let G := centerMagnitude r P I
  let E := (2:ℝ)^I
  let W := E + r*E*G
  let V := (initial A m b u).map Complex.re
  have hE : 1 ≤ E := one_le_pow₀ (by norm_num)
  have hG : 0 ≤ G := center_nonneg _ _ _
  have hW : 0 ≤ W := by unfold W E; positivity
  have hV (i j : ι) : |V i j| ≤ E := by
    rw [show V i j = _ from (initial_entry A m b u i j).1,abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hm : (1:ℝ)≤m)).trans (hA i j)
  have ht (i : ι) : |(V *ᵥ a) i| ≤ r*E*G := absolute_dot (hV i) ha
  have h₁ : W ≤ startMagnitude r P I := le_add_of_nonneg_left (by positivity)
  have h₂ : (r:ℝ)*G ≤ W := by
    have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (Nat.cast_nonneg (α:=ℝ) r) hE) hG
    exact h.trans (le_add_of_nonneg_left (zero_le_one.trans hE))
  refine ⟨?_,?_,?_,?_⟩
  · change 1 ≤ 1+G+W
    linarith
  · intro i
    exact (ha i).trans (show G ≤ 1+G+W by linarith)
  · intro i
    exact ((abs_add_le (l i) _).trans (add_le_add (hl i) (ht i))).trans h₁
  · have hx := absolute_dot ha ht
    have hy := absolute_dot hl ha
    change |a ⬝ᵥ V *ᵥ a / 2 + l ⬝ᵥ a| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh : |a ⬝ᵥ V *ᵥ a| / 2 + |l ⬝ᵥ a| ≤ r*G*W := by
      have hh' : |a ⬝ᵥ V *ᵥ a| ≤ r*G*(r*E*G) := hx
      have hy' : |l ⬝ᵥ a| ≤ r*E*G := hy
      unfold W
      linarith [abs_nonneg (a ⬝ᵥ V *ᵥ a)]
    exact hh.trans ((mul_le_mul h₂ le_rfl hW hW).trans
      (by rw [← pow_two];exact pow_le_pow_left₀ hW h₁ 2))

def startBits (r P I : ℕ) :=
  let width := 1+(P+((7+r+0+1)+1+1))+1
  let center := (I+0+1+P+1)+(P+width)+1
  0+center+1+(I+(r+I+center)+1)+1

def gainBits (r q : ℕ) :=
  1+q+1+(r+q)+1+(r+(r+q))+1

def stateBits (r P I : ℕ) :=
  startBits r P I + gainBits r (operandBits r P I) * (12*P+2)

def stateDenBits (P I : ℕ) := 1+P+P+I

lemma start_fits (r P I : ℕ) : Fits (startMagnitude r P I) (startBits r P I) := by
  have ht : Fits 2 1 := by constructor <;> norm_num
  have h₉ : Fits 91 7 := by constructor <;> norm_num
  have hr := Fits.nat r
  have hP := Fits.pow_two P
  have hI := Fits.pow_two I
  have hw := ht.add ((Fits.nat P).mul (((h₉.mul hr).add Fits.one).add ht))
  have hc := ((hI.add Fits.one).add hP).add (hP.mul hw)
  exact (Fits.one.add hc).add (hI.add ((hr.mul hI).mul hc))

lemma gain_fits (r : ℕ) {Q : ℝ} {q : ℕ} (hQ : Fits Q q) :
    Fits (gain r Q) (gainBits r q) := by
  have ht : Fits 2 1 := by constructor <;> norm_num
  have hr := Fits.nat r
  exact ((ht.add hQ).add (hr.mul hQ)).add (hr.mul (hr.mul hQ))

variable {n p B r : ℕ}

lemma side_den_bound (h : Budget n p r B m P) :
    (B:ℝ) ≤ (2:ℝ)^P ∧ (m:ℝ) ≤ (2:ℝ)^P := by
  let x := ((B:ℝ)+2)*((m:ℝ)+2)
  have hx : (B:ℝ)+2 ≤ x := le_mul_of_one_le_right (by positivity) (by linarith [h.denom])
  have hy : (m:ℝ)+2 ≤ x := le_mul_of_one_le_left (by positivity) (by linarith [h.sides])
  have hx' : 1 ≤ x := by linarith [h.sides]
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.dim
  have hh := (le_mul_of_one_le_left (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hx') hr).trans
    (log_size h (zero_lt_one.trans_le hx') le_rfl)
  have hu : x ≤ (2:ℝ)^P := by
    rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (zero_lt_one.trans_le hx')]
    linarith [Nat.cast_nonneg (α:=ℝ) P]
  constructor <;> linarith

lemma stateDen_even (P m d : ℕ) : 2 ∣ stateDen P m d :=
  ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)

lemma stateDen_pos (P : ℕ) (hm : 0 < m) (hd : 0 < d) : 0 < stateDen P m d := by
  unfold stateDen argDen
  positivity

lemma stateDen_le (h : Budget n p r B m P) (hd : d ≤ 2^I) :
    stateDen P m d ≤ 2^(stateDenBits P I) := by
  have hm : m ≤ 2^P := by exact_mod_cast (side_den_bound h).2
  rw [stateDen,stateDenBits,pow_add,pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hd

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## A single choice of runs with bounded sample data -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {n p B m P I d : ℕ} {A : Matrix (Axis ι) (Axis ι) ℤ}
  {a : Axis ι → ℤ} {b : Axis ι → ℕ} {l : Axis ι → ℝ} {c : Plan (depth P b)}
  {D : FinalBasis A m b c}

theorem initial_samples (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) (hx : BoundedInput A a l I d)
    {v : Indices (Axis ι)} (hv : v ∈ rectangles P c)
    {x : Input (Axis ι)} (hs : Sample x) :
    let r := Fintype.card (Axis ι)
    let z := centers a b (spacing P r) c v x
    let q := startState (initial A m b (codes c)) l z
    StateGrid (stateDen P m d) q ∧ StateBound (startMagnitude r P I) q := by
  have hm : 0 < m := by exact_mod_cast h.denom
  have hB' : 0 < B := by
    have h' : 2 ≤ B := by exact_mod_cast h.sides
    omega
  have hk := maxLevel_le_precision h.dim h.lower.1 hB' h.log (log_side h) b hB
  have hlen (i : Axis ι) : (b i:ℝ) ≤ (2:ℝ)^P :=
    (show (b i:ℝ) ≤ B by exact_mod_cast hB i).trans (side_den_bound h).1
  have hgrid : Grid 1 (spacing P (Fintype.card (Axis ι))) := Grid.natural _ _
  exact ⟨start_grid hm hx.grid (center_grid a b hgrid c v
    (fun i => (levels_le_max _ _ _).trans hk) hs) _ _,
    start_bound hm hx.numerator hx.linear (centers_bound a hx.left hb hlen h.dim h.big hv hs) _ _⟩

theorem run_with_states
    (hv : Visit (initial A m b (codes c)) .framed D.k D.T D.M D.N)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hx : BoundedInput A a l I d) :
    let r := Fintype.card (Axis ι)
    let Δ := spacing P r
    ∃ w : Run D, ∀ v ∈ rectangles P c, ∀ x, Sample x →
      StateGrid (stateDen P m d) (w.states a l Δ v x) ∧
      StateBound ((2:ℝ)^(stateBits r P I)) (w.states a l Δ v x) := by
  let r := Fintype.card (Axis ι)
  have hm : 0 < m := by exact_mod_cast h.denom
  obtain ⟨w,hw⟩ := run_controlled hv hs hm hb hx.numerator
  refine ⟨w,fun v hv' x hs' => ?_⟩
  obtain ⟨hg,hb'⟩ := initial_samples h hb hB hx hv' hs'
  obtain ⟨hs₁,hs₂⟩ := hw _ _ _ (stateDen_even _ _ _) hg hb'
  have hr := scale_fits h hB c
  have hQ := envelope_fits r hr ((Fits.pow_two I).add hr)
  have hj : moves D.k .framed ≤ 12*P+2 := by
    have hk := steps_polynomial h hs hb hB hv.chain
    simp only [moves]
    omega
  have hmoves := ((gain_fits r hQ).pow (moves D.k .framed)).mono (Nat.mul_le_mul_left _ hj)
  exact ⟨hs₁,hs₂.mono ((start_fits r P I).mul hmoves).2⟩

/-- Matrix and parameter bounds hold simultaneously before choosing the
finite search output or the modular moment certificates. -/
theorem runs_with_samples (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hx : BoundedInput A a l I d) :
    let r := Fintype.card (Axis ι)
    let Δ := spacing P r
    ∃ (D : ∀ c : Plan (depth P b), FinalBasis A m b c) (runs : ∀ c, Run (D c)),
      (∀ c, let F := D c
        Visit (initial A m b (codes c)) .framed F.k F.T F.M F.N ∧
        F.k ≤ 4*P ∧
        MatrixData F.T F.M F.N (operandBits r P I) (columnBits r P I) (scaleBits r P) (4*P)) ∧
      (∀ c v, v ∈ rectangles P c → ∀ x, Sample x →
        StateGrid (stateDen P m d) ((runs c).states a l Δ v x) ∧
        StateBound ((2:ℝ)^(stateBits r P I)) ((runs c).states a l Δ v x)) := by
  have hm : 0 < m := by exact_mod_cast h.denom
  choose D hd using fun c : Plan (depth P b) => sized_final_exists A hs hm hb c
  choose runs hr using fun c => run_with_states (hd c).1 h hs hb hB hx
  exact ⟨D,runs,fun c => ⟨(hd c).1,(hd c).1.heights h hs hx.numerator hb hB⟩,hr⟩

end BinaryEC.ThetaBox
