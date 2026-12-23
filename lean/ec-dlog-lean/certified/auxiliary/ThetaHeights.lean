import ThetaSize

/-!
# Uniform size estimates along size-reduced theta chains

`Visit` records prefixes in the order used for lattice reduction. Each
ready period is transformed to a size-reduced frame, real parts are
centered if necessary, and a Poisson step advances to a new ready
period. `Visit.chain` is a chain of the earlier kind. The existence
theorem `sized_final_exists` produces an actual `FinalBasis` for the
box calculation with a visit of this form.

For an initial scale R ≥ 1 specified by `Seed`, every visit satisfies
1/R ≤ det V ≤ R³ and every nonzero integral vector has squared length
at least 1/R³. `seed_initial` takes R to be the product of the original
column denominators and the squares of the width codes. `Visit.frame_bound`
then controls the Gram entries independently of the reduction history.
An entry bound L for the initial complex period is a separate input.

The explicit `envelope` bounds the entries of each complex period, each
inverse imaginary part, the basis and inverse basis, and the integer
shift. `Visit.accumulated` bounds the columns in M and N. Each completed
round introduces two factors 1+rQ where Q is the envelope. The splice
operation only selects and possibly negates rows.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Reachable periods for the actual reduction order -/

inductive Stage
  | ready
  | framed
  | centered

variable {ι : Type*} [Fintype ι]
def recenter (T : Full ι) := T - complexMat (centerMatrix T)

omit [Fintype ι] in
theorem recenter_im (T : Full ι) : imPart (recenter T) = imPart T :=
  Matrix.ext (center_im T)

lemma recenter_shortest {T : Full ι} (h : SizedFrame T) :
    LowerBound (imPart (recenter T)) (pivot (recenter T)) := by
  rw [recenter_im,show pivot (recenter T) = pivot T from center_im T _ _]
  exact h.shortest

variable [DecidableEq ι]

/-- At a ready period one chooses a size-reduced frame. A small pivot
permits a real symmetric translation followed by one Poisson step.
The ordering excludes unrestricted strings of changes of basis. -/
inductive Visit (T₀ : Full ι) : Stage → ℕ → Full ι → Full ι → Full ι → Prop
  | start : Visit T₀ .ready 0 T₀ T₀ 1
  | basis {k : ℕ} {T M N : Full ι} (prev : Visit T₀ .ready k T M N)
      (U : Matrix (Axis ι) (Axis ι) ℤ) (hu : IsUnit U.det)
      (hf : SizedFrame ((complexMat U)ᵀ * T * complexMat U)) :
      Visit T₀ .framed k ((complexMat U)ᵀ * T * complexMat U)
        ((complexMat U)ᵀ * M) ((complexMat U)⁻¹ * N)
  | shift {k : ℕ} {T M N : Full ι} (prev : Visit T₀ .framed k T M N)
      (hs : Tᵀ=T) (ht : pivot T < 1/2) :
      Visit T₀ .centered k (recenter T) (M - complexMat (centerMatrix T)*N) N
  | poisson {k : ℕ} {M N : Full ι} {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
      (prev : Visit T₀ .centered k (period z t W) M N) (hy : 0 < z.im) :
      Visit T₀ .ready (k+1) (after z t W) (splice (-N) M) (splice M N)

namespace Visit
variable {T₀ T M N : Full ι} {k : ℕ} {stage : Stage}

lemma frame (h : Visit T₀ .framed k T M N) : SizedFrame T := by
  cases h
  assumption

lemma small (h : Visit T₀ .centered k T M N) :
    pivot T < 1/2 ∧ |(T (.inl ()) (.inl ())).re| ≤ 1/2 ∧
    LowerBound (imPart T) (pivot T) := by
  cases h with
  | @shift k T M N prev _ ht =>
    exact ⟨(show pivot (recenter T) = pivot T from center_im T _ _).trans_lt ht,
      centered T _ _,recenter_shortest prev.frame⟩

theorem chain (h : Visit T₀ stage k T M N) : Chain T₀ k T M N := by
  induction h with
  | start => exact .start
  | basis _ U hu _ ih => exact integral_basis_step ih U hu
  | @shift k T M N _ hs _ ih =>
    have hh := complexMat_symmetric.mpr (center_symm hs)
    exact Chain.shift _ ih hh ((complexMat_real _).trans hh) (fun _ _ => Gaussian.intCast _)
  | poisson prev hy ih => exact .poisson _ _ _ ih hy prev.small.1 prev.small.2.1

theorem lower (h : Visit T₀ stage k T M N) {L : ℝ} (hl : LowerBound (imPart T₀) L) :
    LowerBound (imPart T) (L/2^k) := by
  induction h with
  | start => simpa only [pow_zero,div_one] using hl
  | basis _ U hu _ ih =>
    rw [im_congruence]
    exact lower_congruence ih hu
  | shift _ _ _ ih => rw [recenter_im]; exact ih
  | @poisson k M N z t W prev hy ih =>
    have hp : L/2^k ≤ z.im := by
      let e := pair 1 (0:ι → ℤ)
      have hn : e ≠ 0 := fun he => one_ne_zero (α:=ℤ) (congrFun he (.inl ()))
      have hh := ih e hn
      unfold e at hh
      rw [im_period,length_pair hy] at hh
      simpa [lengthSq] using hh
    have hs := poisson_minimum t W hy prev.small.1 prev.small.2.1 prev.small.2.2
    intro x hx
    apply le_trans _ (hs x hx)
    rw [pow_succ,← div_div]
    linarith

theorem extend (h : Visit T₀ .framed k T M N) (hs : Tᵀ=T)
    (hp : Pos T) (ht : pivot T < 1/2) :
    ∃ T' M' N', Visit T₀ .ready (k+1) T' M' N' := by
  have hc := h.shift hs ht
  have hu : Pos (recenter T) := hp.shift _
  have hh : (recenter T)ᵀ = recenter T := by
    rw [recenter,transpose_sub,hs,complexMat_symmetric.mpr (center_symm hs)]
  obtain ⟨z,t,W,he⟩ := decompose hh
  rw [he] at hc hu
  exact ⟨_,_,_,Visit.poisson hc (pivot_positive hu)⟩

end Visit

/-- The exact sequence of prescribed stages reaches a frame that can
serve as the final basis used in the certified box calculation. -/
theorem sized_final_exists (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    {m : ℕ} (hm : 0 < m) {b : Axis ι → ℕ} (hb : ∀ i, 0 < b i)
    {K : Axis ι → ℕ} (c : Smoothing.Plan K) :
    ∃ D : FinalBasis A m b c,
      Visit (initial A m b (codes c)) .framed D.k D.T D.M D.N ∧ 1/2 ≤ pivot D.T := by
  let cap := Nat.log 2 ((∏ i, m*b i^2)^2)
  let T₀ := initial A m b (codes c)
  have limited {k : ℕ} {T M N : Full ι} (hc : Chain T₀ k T M N) : k ≤ cap :=
    Nat.le_log_of_pow_le (by decide)
      (initial_step_count A hs m b (codes c) hm hb (codes_pos c) hc)
  have aux (L : ℕ) : ∀ k T M N, cap < k+L → Visit T₀ .ready k T M N →
      ∃ D : FinalBasis A m b c, Visit T₀ .framed D.k D.T D.M D.N ∧ 1/2 ≤ pivot D.T := by
    induction L with
    | zero =>
      intro k T M N hk hc
      have := limited hc.chain
      omega
    | succ L ih =>
      intro k T M N hk hc
      obtain ⟨_,_,hv⟩ := transport hc.chain (initial_symm _ hs _ _ _)
        (initial_pos _ _ _ _ hb (codes_pos c))
      obtain ⟨U,hu,hf⟩ := sized_basis hv.symm hv.pos
      let W := (complexMat U)ᵀ * T * complexMat U
      have hn := hc.basis U hu hf
      by_cases ht : 1/2 ≤ pivot W
      · exact ⟨⟨k,W,_,_,hn.chain,hf.stop ht⟩,hn,ht⟩
      · obtain ⟨S,R,Q,h₁⟩ := hn.extend (basis_symm _ _ hv.symm)
          (hv.pos.basis U hu) (lt_of_not_ge ht)
        exact ih (k+1) S R Q (by omega) h₁
  exact aux (cap+1) 0 T₀ T₀ 1 (by omega) .start

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Uniform determinant and first-length bounds -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A simultaneous scale R for the initial determinant, reciprocal
determinant, reciprocal minimum, and product of column denominators. -/
structure Seed (T₀ : Full ι) (R : ℝ) : Prop where
  one : 1 ≤ R
  symm : T₀ᵀ=T₀
  lower : 1/R ≤ (imPart T₀).det
  upper : (imPart T₀).det ≤ R
  minimum : LowerBound (imPart T₀) (1/R)
  columns : ∃ d : Axis ι → ℕ, (∀ j, 0 < d j) ∧ Cleared d T₀ ∧
    ((∏ j, d j : ℕ):ℝ) ≤ R

def initialScale (m : ℕ) (b u : ι → ℕ) : ℝ :=
  ((∏ i, m*b i^2 : ℕ):ℝ) * ((∏ i, u i^2 : ℕ):ℝ)

omit [Fintype ι] [DecidableEq ι] in
lemma diagonal_inequalities {m b u : ℕ} (hm : 0 < m) (hb : 0 < b) (hu : 0 < u) :
    1 ≤ ((u:ℝ)/b)^2 * (↑(m*b^2 : ℕ):ℝ) ∧ ((u:ℝ)/b)^2 ≤ (↑(u^2 : ℕ):ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hb₀ : (b:ℝ) ≠ 0 := (zero_lt_one.trans_le hb').ne'
  push_cast
  constructor
  · rw [show ((u:ℝ)/b)^2 * ((m:ℝ)*b^2) = (u:ℝ)^2 * m by field_simp]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu') hm'
  · exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hb') _

lemma seed_initial (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    {m : ℕ} (hm : 0 < m) {b u : Axis ι → ℕ} (hb : ∀ i, 0 < b i) (hu : ∀ i, 0 < u i) :
    Seed (initial A m b u) (initialScale m b u) := by
  let d := fun i => m*b i^2
  let D : ℝ := ((∏ i, d i : ℕ):ℝ)
  let F : ℝ := ((∏ i, u i^2 : ℕ):ℝ)
  have hd (i : Axis ι) : 0 < d i := Nat.mul_pos hm (pow_pos (hb i) _)
  have hd' : 1 ≤ D := by unfold D; exact_mod_cast (show 1 ≤ ∏ i, d i from Finset.prod_pos (fun i _ => hd i))
  have hf : 1 ≤ F := by
    unfold F; exact_mod_cast (show 1 ≤ ∏ i, u i^2 from Finset.prod_pos (fun i _ => pow_pos (hu i) _))
  have hR : 1 ≤ initialScale m b u := one_le_mul_of_one_le_of_one_le hd' hf
  have hD : D ≤ initialScale m b u := le_mul_of_one_le_right (zero_le_one.trans hd') hf
  have hF : F ≤ initialScale m b u := le_mul_of_one_le_left (zero_le_one.trans hf) hd'
  have h₀ := zero_lt_one.trans_le hR
  have ha (i : Axis ι) := diagonal_inequalities hm (hb i) (hu i)
  refine ⟨hR,initial_symm _ hs _ _ _,?_,?_,?_,d,hd,initial_cleared _ _ _ _ hm hb,hD⟩
  · rw [initial_im,det_diagonal,div_le_iff₀ h₀]
    apply le_trans _ (mul_le_mul_of_nonneg_left hD (Finset.prod_nonneg (fun i _ => sq_nonneg _)))
    unfold D
    rw [Nat.cast_prod,← Finset.prod_mul_distrib]
    exact Finset.one_le_prod₀ (fun i _ => (ha i).1)
  · rw [initial_im,det_diagonal]
    apply le_trans _ hF
    unfold F
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => (ha i).2)
  · intro x hx
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hn
      exact hx (funext fun i => not_not.mp (fun h => hn ⟨i,h⟩))
    have hxi : 1 ≤ (x i:ℝ)^2 := by
      exact_mod_cast (show 1 ≤ x i ^ 2 by have := sq_pos_of_ne_zero hi; omega)
    have hd'' : (d i:ℝ) ≤ D := by
      unfold D
      rw [Nat.cast_prod]
      calc
        _ = ∏ j ∈ ({i}:Finset (Axis ι)), (d j:ℝ) := (Finset.prod_singleton _ _).symm
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun _ _ => by positivity) (fun j _ _ => by exact_mod_cast hd j)
    have hmin : 1/initialScale m b u ≤ ((u i:ℝ)/b i)^2 :=
      (div_le_iff₀ h₀).mpr ((ha i).1.trans (mul_le_mul_of_nonneg_left
        (hd''.trans hD) (sq_nonneg _)))
    change _ ≤ qform (imPart (initial A m b u)) (realIndex x)
    rw [start_length]
    apply le_trans _ (Finset.single_le_sum (f:=fun j => ((u j:ℝ)/b j * realIndex x j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [mul_pow]
    exact hmin.trans (le_mul_of_one_le_right (sq_nonneg _) hxi)

variable {T₀ T M N : Full ι} {k : ℕ} {R : ℝ} {stage : Stage}

theorem Seed.determinant (h : Seed T₀ R) (hc : Chain T₀ k T M N) :
    (2:ℝ)^k ≤ R^2 ∧ 1/R ≤ (imPart T).det ∧ (imPart T).det ≤ R^3 := by
  obtain ⟨d,hd,hu,hD⟩ := h.columns
  have hr := zero_lt_one.trans_le h.one
  have hp : 0 < (imPart T₀).det := lt_of_lt_of_le (by positivity) h.lower
  have hv := hc.valid h.symm hu hp
  have he := gram_determinant T T₀ M N hv.represented hv.skew_eq
  rw [imPart_det h.symm,imPart_det hv.symm,← Complex.ofReal_mul,Complex.ofReal_inj] at he
  have hn : N.det ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul] at he
    exact hp.ne' he
  have hb := cleared_det_lower d hd N hv.den hn
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2
  have h₃ := hv.growth
  have hdet := (le_mul_of_one_le_left hp.le
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k))).trans h₃
  refine ⟨(show (2:ℝ)^k ≤ (↑(∏ i, d i : ℕ):ℝ)^2 by exact_mod_cast hc.cap h.symm hu hd hp).trans h₂,
    h.lower.trans hdet,?_⟩
  calc
    _ ≤ Complex.normSq N.det * ((∏ j, d j : ℕ):ℝ)^2 * (imPart T).det :=
      le_mul_of_one_le_left (hp.le.trans hdet) hb
    _ = (imPart T₀).det * ((∏ i, d i : ℕ):ℝ)^2 := by rw [he]; ring
    _ ≤ R * R^2 := mul_le_mul h.upper h₂ (sq_nonneg _) hr.le
    _ = R^3 := by ring

lemma Visit.minimum (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R) :
    LowerBound (imPart T) (1/R^3) := by
  have hr := zero_lt_one.trans_le h₀.one
  intro x hx
  apply le_trans _ (h.lower h₀.minimum x hx)
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show R^3 = R*R^2 by ring]
  exact mul_le_mul_of_nonneg_left (h₀.determinant h.chain).1 hr.le

lemma Visit.pivot_lower (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R) :
    1/R^3 ≤ pivot T := by
  let e : Axis ι → ℤ := Pi.single (.inl ()) 1
  have he : e ≠ 0 := fun he => one_ne_zero (α:=ℤ) (by simpa [e] using congrFun he (.inl ()))
  have hm := h.minimum h₀ e he
  have he' : realIndex e = Pi.single (.inl ()) 1 := by
    funext i
    simp [e,realIndex,Pi.single_apply]
  change _ ≤ realIndex e ⬝ᵥ imPart T *ᵥ realIndex e at hm
  rw [he',mulVec_single_one,single_dotProduct,one_mul] at hm
  exact hm

theorem Visit.frame_bound (h : Visit T₀ .framed k T M N) (h₀ : Seed T₀ R) (i j : Axis ι) :
    |(T i j).im| ≤ (Fintype.card (Axis ι):ℝ) * gramHeight (Fintype.card (Axis ι)) (R^3) :=
  h.frame.im_upper (one_le_pow₀ h₀.one) (h.pivot_lower h₀) (h₀.determinant h.chain).2.2 i j

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Every centered period and every post-Poisson period is bounded -/

def frameHeight (r : ℕ) (R : ℝ) := (r:ℝ)*gramHeight r (R^3)

def centeredHeight (r : ℕ) (R : ℝ) := 1 + frameHeight r R

def stepHeight (r : ℕ) (R : ℝ) := centeredHeight r R + centeredHeight r R ^ 2 * R^3

lemma frame_nonneg (r : ℕ) {R : ℝ} (hr : 1 ≤ R) : 0 ≤ frameHeight r R :=
  mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (height_one r (one_le_pow₀ hr)))

lemma centered_one (r : ℕ) {R : ℝ} (hr : 1 ≤ R) : 1 ≤ centeredHeight r R :=
  le_add_of_nonneg_right (frame_nonneg _ hr)

lemma step_one (r : ℕ) {R : ℝ} (hr : 1 ≤ R) : 1 ≤ stepHeight r R :=
  (centered_one r hr).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (pow_nonneg (zero_le_one.trans hr) _)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T₀ T M N : Full ι} {k : ℕ} {R : ℝ}

theorem Visit.centered_bound (h : Visit T₀ .centered k T M N) (h₀ : Seed T₀ R)
    (i j : Axis ι) : ‖T i j‖ ≤ centeredHeight (Fintype.card (Axis ι)) R := by
  cases h with
  | @shift k T M N prev hs ht =>
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    unfold recenter centeredHeight frameHeight
    rw [center_im]
    exact add_le_add ((centered T i j).trans (by norm_num)) (prev.frame_bound h₀ i j)

omit [Fintype ι] [DecidableEq ι] in
lemma after_bound {a D : ℝ} (ha : 1 ≤ a) (hD : 1 ≤ D)
    {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ} (hz : 1/D ≤ z.im)
    (ht : ∀ i j, ‖period z t W i j‖ ≤ a)
    (i j : Axis ι) : ‖after z t W i j‖ ≤ a + a^2*D := by
  have hd := zero_lt_one.trans_le hD
  have hx : 1/D ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hx
  have hu : ‖z‖⁻¹ ≤ D := by
    rw [← one_div,div_le_iff₀ hn,mul_comm]
    exact (div_le_iff₀ hd).mp hx
  have h₁ (i : ι) : ‖t i‖ ≤ a := ht (.inr i) (.inl ())
  have h₂ : 0 ≤ a := zero_le_one.trans ha
  have h₃ : a ≤ a^2 := by nlinarith
  have hv (i : ι) : ‖t i / z‖ ≤ a + a^2*D := by
    rw [norm_div,div_eq_mul_inv]
    exact (mul_le_mul ((h₁ i).trans h₃) hu (by positivity) (sq_nonneg _)).trans
      (le_add_of_nonneg_left h₂)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change ‖(-1:ℂ)/z‖ ≤ _
      rw [norm_div,norm_neg,norm_one,one_div]
      exact hu.trans ((le_mul_of_one_le_left hd.le (one_le_pow₀ ha)).trans
        (le_add_of_nonneg_left h₂))
    | inr j => exact hv j
  | inr i =>
    cases j with
    | inl j => exact hv i
    | inr j =>
      change ‖W i j-t i*t j/z‖ ≤ _
      apply (norm_sub_le _ _).trans
      refine add_le_add (ht (.inr i) (.inr j)) ?_
      rw [norm_div,norm_mul,div_eq_mul_inv,sq]
      exact mul_le_mul (mul_le_mul (h₁ i) (h₁ j) (norm_nonneg _) h₂)
        hu (by positivity) (by positivity)

theorem Visit.ready_bound (h : Visit T₀ .ready k T M N) (h₀ : Seed T₀ R)
    {L : ℝ} (hstart : ∀ i j, ‖T₀ i j‖ ≤ L)
    (i j : Axis ι) : ‖T i j‖ ≤ max L (stepHeight (Fintype.card (Axis ι)) R) := by
  cases h with
  | start => exact (hstart i j).trans (le_max_left _ _)
  | poisson prev hy =>
    exact (after_bound (centered_one _ h₀.one) (one_le_pow₀ h₀.one)
      (prev.pivot_lower h₀) (prev.centered_bound h₀) i j).trans (le_max_right _ _)

theorem initial_norm (A : Matrix (Axis ι) (Axis ι) ℤ) {L : ℝ}
    (hA : ∀ i j, |(A i j:ℝ)| ≤ L) {m : ℕ} (hm : 0 < m)
    {b u : Axis ι → ℕ} (hb : ∀ i, 0 < b i) (hu : ∀ i, 0 < u i)
    (i j : Axis ι) :
    ‖initial A m b u i j‖ ≤ L + initialScale m b u := by
  have h₁ : (1:ℝ) ≤ ((∏ i, m*b i^2 : ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ ∏ i, m*b i^2 from Finset.prod_pos
      (fun i _ => Nat.mul_pos hm (pow_pos (hb i) _)))
  have h₂ : (↑(u j^2 : ℕ):ℝ) ≤ (↑(∏ i, u i^2 : ℕ):ℝ) := by
    rw [Nat.cast_prod]
    calc
      _ = ∏ i ∈ ({j}:Finset (Axis ι)), (↑(u i^2 : ℕ):ℝ) := (Finset.prod_singleton _ _).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun _ _ => by positivity) (fun i _ _ => by exact_mod_cast
          (show 1 ≤ u i ^ 2 from pow_pos (hu i) _))
  have hf : (↑(u j^2 : ℕ):ℝ) ≤ initialScale m b u :=
    h₂.trans (le_mul_of_one_le_left (by positivity) h₁)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [(initial_entry _ _ _ _ i j).1,(initial_entry _ _ _ _ i j).2,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  refine add_le_add ((div_le_self (abs_nonneg _) (by exact_mod_cast hm : (1:ℝ)≤m)).trans
    (hA i j)) ?_
  split
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact (diagonal_inequalities hm (hb j) (hu j)).2.trans hf
  · rw [abs_zero]
    exact (Nat.cast_nonneg _).trans hf

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## Entrywise estimates for products, minors, inverses and basis changes -/

variable {ι 𝕜 : Type*} [NormedField 𝕜]

def Within (A : Matrix ι ι 𝕜) (C : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ C

def detHeight (r : ℕ) (K : ℝ) : ℝ := (r.factorial:ℝ) * K^r

namespace Within
variable {A B : Matrix ι ι 𝕜} {K H : ℝ}

lemma mono (h : Within A K) (hle : K ≤ H) : Within A H :=
  fun i j => (h i j).trans hle

lemma transpose (h : Within A K) : Within Aᵀ K := fun i j => h j i

lemma neg (h : Within A K) : Within (-A) K :=
  fun i j => by rw [Matrix.neg_apply,norm_neg];exact h i j

lemma sub (hA : Within A K) (hB : Within B H) : Within (A-B) (K+H) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (hA i j) (hB i j))

lemma scalar (h : Within A K) (c : 𝕜) : Within (c • A) (‖c‖*K) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

variable [Fintype ι]

lemma mul (hA : Within A K) (hB : Within B H) :
    Within (A*B) ((Fintype.card ι:ℝ)*K*H) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  have he : (∑ _k : ι, K*H) = (Fintype.card ι:ℝ)*K*H := by simp [mul_assoc]
  rw [← he]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))

variable [DecidableEq ι]

omit [Fintype ι] in
lemma one (hK : 1 ≤ K) : Within (1 : Matrix ι ι 𝕜) K := by
  intro i j
  by_cases h : i = j
  · subst j; rw [Matrix.one_apply_eq,norm_one]; exact hK
  · simpa [Matrix.one_apply,h] using zero_le_one.trans hK

theorem det (h : Within A K) : ‖A.det‖ ≤ detHeight (Fintype.card ι) K := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  have he : (∑ _ : Equiv.Perm ι, K ^ Fintype.card ι) = detHeight (Fintype.card ι) K := by
    simp [Fintype.card_perm,detHeight]
  rw [← he]
  apply Finset.sum_le_sum
  intro σ _
  have hs : ‖(((Equiv.Perm.sign σ : ℤˣ):ℤ):𝕜)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [norm_mul,hs,one_mul,norm_prod]
  simpa only [Finset.prod_const,Finset.card_univ] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg (A (σ i) i))
      (fun i _ => h (σ i) i)

lemma adjugate (h : Within A K) (hK : 1 ≤ K) :
    Within A.adjugate (detHeight (Fintype.card ι) K) := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply Within.det
  intro k l
  by_cases hk : k=j
  · subst k
    rw [Matrix.updateRow_self,Pi.single_apply]
    split
    · rw [norm_one];exact hK
    · rw [norm_zero];exact zero_le_one.trans hK
  · rw [Matrix.updateRow_ne hk]
    exact h k l

lemma inverse (h : Within A K) (hK : 1 ≤ K) (hdet : ‖A.det‖⁻¹ ≤ H) :
    Within A⁻¹ (H * detHeight (Fintype.card ι) K) := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  apply ((h.adjugate hK).scalar _).mono
  rw [norm_inv]
  exact mul_le_mul_of_nonneg_right hdet (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans hK) _))

end Within

variable [Fintype ι] [DecidableEq ι]

lemma coordinate_bound {V : Matrix ι ι ℝ} (hs : Vᵀ=V) (hp : ∀ y, 0 ≤ qform V y)
    (hu : IsUnit V.det) (x : ι → ℝ) (i : ι) :
    |x i| ≤ qform V x + |V⁻¹ i i| := by
  let e : ι → ℝ := Pi.single i 1
  have h₁ := hp ((1:ℝ) • x + (1:ℝ) • (V⁻¹ *ᵥ e))
  have h₂ := hp ((1:ℝ) • x + (-1:ℝ) • (V⁻¹ *ᵥ e))
  have he : qform V⁻¹ e = V⁻¹ i i := by
    rw [qform,show e=Pi.single i 1 from rfl,mulVec_single_one,single_dotProduct,one_mul]
    rfl
  rw [qform_linear _ hs,qform_inverse _ hu,mulVec_mulVec,mul_nonsing_inv _ hu,
    one_mulVec,he,show x ⬝ᵥ e = x i by rw [show e=Pi.single i 1 from rfl,
      dotProduct_single,mul_one]] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_abs_self (V⁻¹ i i),abs_nonneg (V⁻¹ i i),hp x]

lemma basis_bound {V : Matrix ι ι ℝ} (hs : Vᵀ=V) (hp : ∀ y, 0 ≤ qform V y)
    (hu : IsUnit V.det) {U : Matrix ι ι ℤ} {G H : ℝ}
    (hG : ∀ j, congruence V U j j ≤ G) (hH : Within V⁻¹ H) :
    Within (complexMat U) (G+H) := by
  intro i j
  rw [complex_entry,Complex.norm_intCast]
  have he := hG j
  rw [congruence_diag] at he
  have hi := hH i i
  rw [Real.norm_eq_abs] at hi
  exact (coordinate_bound hs hp hu (realIndex (U.col j)) i).trans (add_le_add he hi)

lemma basis_inverse_bound {U : Matrix ι ι ℤ} (hu : IsUnit U.det)
    {B : ℝ} (hB : 1 ≤ B) (h : Within (complexMat U) B) :
    Within (complexMat U)⁻¹ (detHeight (Fintype.card ι) B) := by
  have he : ‖(complexMat U).det‖⁻¹ ≤ 1 := by
    change ‖((Int.castRingHom ℂ).mapMatrix U).det‖⁻¹ ≤ 1
    rw [← RingHom.map_det]
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  simpa only [one_mul] using h.inverse hB he

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## Uniform entry bounds before and after an integral basis change -/

def readyHeight (r : ℕ) (R L : ℝ) := max L (stepHeight r R)
def inverseHeight (r : ℕ) (R L : ℝ) := R * detHeight r (readyHeight r R L)
def changeHeight (r : ℕ) (R L : ℝ) := 1 + frameHeight r R + inverseHeight r R L
def changedHeight (r : ℕ) (R L : ℝ) :=
  (r:ℝ) * (r * changeHeight r R L * readyHeight r R L) * changeHeight r R L

/-- One bound for the period, inverse imaginary part, unimodular basis,
inverse basis, and integral real shift at any stage. -/
def envelope (r : ℕ) (R L : ℝ) :=
  max (readyHeight r R L) (max (inverseHeight r R L)
    (max (changeHeight r R L)
      (max (detHeight r (changeHeight r R L)) (1+changedHeight r R L))))

variable {r : ℕ} {R L : ℝ}

lemma frame_le_ready (r : ℕ) (h : 1 ≤ R) (L : ℝ) :
    frameHeight r R ≤ readyHeight r R L := by
  have hn := zero_le_one.trans h
  apply le_trans _ (le_max_right _ _)
  unfold stepHeight
  exact le_trans (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pow_nonneg hn _)))

lemma center_le_ready (r : ℕ) (h : 1 ≤ R) (L : ℝ) :
    centeredHeight r R ≤ readyHeight r R L :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (pow_nonneg (zero_le_one.trans h) _))) (le_max_right _ _)

lemma ready_one (r : ℕ) (h : 1 ≤ R) (L : ℝ) : 1 ≤ readyHeight r R L :=
  (step_one r h).trans (le_max_right _ _)

lemma change_one (r : ℕ) (h : 1 ≤ R) (L : ℝ) : 1 ≤ changeHeight r R L := by
  have hp := zero_lt_one.trans_le (ready_one r h L)
  have hr := zero_lt_one.trans_le h
  exact (centered_one r h).trans (le_add_of_nonneg_right
    (show 0 ≤ inverseHeight r R L by unfold inverseHeight detHeight; positivity))

lemma ready_le (r : ℕ) (R L : ℝ) : readyHeight r R L ≤ envelope r R L := le_max_left _ _

lemma inverse_le (r : ℕ) (R L : ℝ) : inverseHeight r R L ≤ envelope r R L :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma change_le (r : ℕ) (R L : ℝ) : changeHeight r R L ≤ envelope r R L :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma inv_change_le (r : ℕ) (R L : ℝ) : detHeight r (changeHeight r R L) ≤ envelope r R L :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma shift_le (r : ℕ) (R L : ℝ) : 1 + changedHeight r R L ≤ envelope r R L :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma envelope_one (r : ℕ) (h : 1 ≤ R) (L : ℝ) : 1 ≤ envelope r R L :=
  (ready_one _ h _).trans (ready_le _ _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T₀ T M N : Full ι} {k : ℕ} {stage : Stage}

theorem Visit.im_bound (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R)
    (hi : Within T₀ L) :
    Within (imPart T) (readyHeight (Fintype.card (Axis ι)) R L) := by
  intro i j
  rw [Real.norm_eq_abs]
  cases stage with
  | ready => exact (Complex.abs_im_le_norm _).trans (h.ready_bound h₀ hi i j)
  | framed => exact (h.frame_bound h₀ i j).trans (frame_le_ready _ h₀.one _)
  | centered =>
    exact (Complex.abs_im_le_norm _).trans
      ((h.centered_bound h₀ i j).trans (center_le_ready _ h₀.one _))

theorem Visit.inverse_bound (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R)
    (hi : Within T₀ L) :
    Within (imPart T)⁻¹ (inverseHeight (Fintype.card (Axis ι)) R L) := by
  have hdet := (h₀.determinant h.chain).2.1
  have hr := zero_lt_one.trans_le h₀.one
  have hp : 0 < (imPart T).det := lt_of_lt_of_le (by positivity) hdet
  apply (h.im_bound h₀ hi).inverse (ready_one _ h₀.one _)
  rw [Real.norm_eq_abs,abs_of_pos hp,← one_div,div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ hr).mp hdet

theorem Visit.change_bound (h : Visit T₀ .ready k T M N) (h₀ : Seed T₀ R)
    (hp : Pos T₀) (hi : Within T₀ L)
    {U : Matrix (Axis ι) (Axis ι) ℤ} (hu : IsUnit U.det)
    (hf : SizedFrame ((complexMat U)ᵀ * T * complexMat U)) :
    Within (complexMat U) (changeHeight (Fintype.card (Axis ι)) R L) := by
  obtain ⟨_,_,hv⟩ := transport h.chain h₀.symm hp
  have hs : (imPart T)ᵀ=imPart T := by rw [imPart,← Matrix.transpose_map,hv.symm]
  refine basis_bound hs hv.pos.nonneg hv.pos.unit_det ?_ (h.inverse_bound h₀ hi)
  intro j
  rw [congruence,← im_congruence]
  exact (le_abs_self _).trans (((h.basis U hu hf).frame_bound h₀ j j).trans
    (le_add_of_nonneg_left zero_le_one))

theorem Visit.both_bases (h : Visit T₀ .ready k T M N) (h₀ : Seed T₀ R)
    (hp : Pos T₀) (hi : Within T₀ L)
    {U : Matrix (Axis ι) (Axis ι) ℤ} (hu : IsUnit U.det)
    (hf : SizedFrame ((complexMat U)ᵀ * T * complexMat U)) :
    let r := Fintype.card (Axis ι)
    Within (complexMat U) (envelope r R L) ∧ Within (complexMat U)⁻¹ (envelope r R L) := by
  have hc := h.change_bound h₀ hp hi hu hf
  exact ⟨hc.mono (change_le _ _ _),
    (basis_inverse_bound hu (change_one _ h₀.one _) hc).mono (inv_change_le _ _ _)⟩

theorem Visit.changed_bound (h : Visit T₀ .framed k T M N) (h₀ : Seed T₀ R)
    (hp : Pos T₀) (hi : Within T₀ L) :
    Within T (changedHeight (Fintype.card (Axis ι)) R L) := by
  cases h with
  | basis prev U hu hf =>
    have hc := prev.change_bound h₀ hp hi hu hf
    exact (hc.transpose.mul (prev.ready_bound h₀ hi)).mul hc

theorem Visit.shift_bound (h : Visit T₀ .framed k T M N) (h₀ : Seed T₀ R)
    (hp : Pos T₀) (hi : Within T₀ L) :
    Within (complexMat (centerMatrix T)) (envelope (Fintype.card (Axis ι)) R L) := by
  intro i j
  rw [complex_entry,Complex.norm_intCast,centerMatrix,Matrix.of_apply]
  apply le_trans _ (shift_le _ _ _)
  have hc := h.changed_bound h₀ hp hi i j
  have hh := (Complex.abs_re_le_norm _).trans hc
  have hr := abs_sub_round (T i j).re
  rw [abs_le] at hh hr ⊢
  constructor <;> linarith

theorem Visit.period_bound (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R)
    (hp : Pos T₀) (hi : Within T₀ L) :
    Within T (envelope (Fintype.card (Axis ι)) R L) := by
  cases stage with
  | ready => exact Within.mono (h.ready_bound h₀ hi) (ready_le _ _ _)
  | framed =>
    exact (h.changed_bound h₀ hp hi).mono
      ((le_add_of_nonneg_left zero_le_one).trans (shift_le _ _ _))
  | centered =>
    exact Within.mono (h.centered_bound h₀)
      ((center_le_ready _ h₀.one _).trans (ready_le _ _ _))

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real

/-! ## Accumulated integral row operations on M and N -/

def updates (k : ℕ) : Stage → ℕ
  | .ready => 2*k
  | .framed => 2*k+1
  | .centered => 2*k+2

def accumulation (r : ℕ) (Q : ℝ) (j : ℕ) : ℝ :=
  Q * (1+(r:ℝ)*Q)^j

lemma accumulation_next (r : ℕ) (Q : ℝ) (j : ℕ) :
    accumulation r Q (j+1) = accumulation r Q j + r*Q*accumulation r Q j := by
  rw [accumulation,accumulation,pow_succ]
  ring

lemma accumulation_pos (r : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) (j : ℕ) :
    0 ≤ accumulation r Q j := by
  have := zero_lt_one.trans_le hQ
  unfold accumulation
  positivity

lemma accumulation_mono (r : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Monotone (accumulation r Q) := by
  have h := zero_lt_one.trans_le hQ
  intro i j hij
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.le)) hij) h.le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T₀ T M N : Full ι} {k : ℕ} {R L Q : ℝ} {stage : Stage}

omit [Fintype ι] [DecidableEq ι] in
lemma Within.splice (hM : Within M Q) (hN : Within N Q) : Within (Poisson.splice M N) Q := by
  intro i j
  cases i with
  | inl => exact hM (.inl ()) j
  | inr i => exact hN (.inr i) j

omit [DecidableEq ι] in
lemma Within.product_step (hQ : 1 ≤ Q) {W : Full ι} {j : ℕ}
    (hW : Within W Q) (hM : Within M (accumulation (Fintype.card (Axis ι)) Q j)) :
    Within (W*M) (accumulation (Fintype.card (Axis ι)) Q (j+1)) := by
  rw [accumulation_next]
  exact (hW.mul hM).mono (le_add_of_nonneg_left (accumulation_pos _ hQ _))

theorem Visit.accumulated (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R)
    (hp : Pos T₀) (hi : Within T₀ L) :
    let r := Fintype.card (Axis ι)
    let Q := envelope r R L
    Within M (accumulation r Q (updates k stage)) ∧
    Within N (accumulation r Q (updates k stage)) := by
  let r := Fintype.card (Axis ι)
  let Q := envelope r R L
  have hQ : 1 ≤ Q := envelope_one _ h₀.one _
  induction h with
  | start =>
    simp only [updates,mul_zero,accumulation,pow_zero,mul_one]
    exact ⟨hi.mono ((le_max_left _ _).trans (ready_le _ _ _)),Within.one hQ⟩
  | basis prev U hu hf ih =>
    obtain ⟨hU,hI⟩ := prev.both_bases h₀ hp hi hu hf
    exact ⟨Within.product_step hQ hU.transpose ih.1,Within.product_step hQ hI ih.2⟩
  | @shift k T M N prev hs ht ih =>
    have hH := prev.shift_bound h₀ hp hi
    have he : accumulation r Q (updates k .centered) =
        accumulation r Q (updates k .framed) + r*Q*accumulation r Q (updates k .framed) :=
      accumulation_next r Q (updates k .framed)
    constructor
    · exact (ih.1.sub (hH.mul ih.2)).mono he.ge
    · exact ih.2.mono (accumulation_mono r hQ (Nat.le_succ (2*k+1)))
  | @poisson k M N z t W prev hy ih =>
    have he : updates (k+1) .ready = updates k .centered := by simp only [updates]; omega
    rw [he]
    exact ⟨ih.2.neg.splice ih.1,ih.1.splice ih.2⟩

/-- The input period itself has bounded real part whenever the integral
phase numerator does. -/
theorem initial_within (A : Matrix (Axis ι) (Axis ι) ℤ) {L : ℝ}
    (hA : ∀ i j, |(A i j:ℝ)| ≤ L) {m : ℕ} (hm : 0 < m)
    {b u : Axis ι → ℕ} (hb : ∀ i, 0 < b i) (hu : ∀ i, 0 < u i) :
    Within (initial A m b u) (L + initialScale m b u) :=
  initial_norm A hA hm hb hu

end BinaryEC.ThetaBox
