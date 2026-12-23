import ThetaMoment
import Enumeration

/-!
# Integer enumeration and moment certificates for a normalized theta integral

`Region.enumerate` applies `Enumeration.integer_enumeration` to the actual
rational imaginary part of the final period and the rational reference
center. Its single integer search works for all points of the cube.
`Region.integral_tail` integrates the error estimate, using measurability
of the absolutely convergent site series. `Region.certified` combines this
tail estimate and the modular moment certificates. Its error before outer
weights is at most 2·2^(-P).

`Reduced` is an explicit geometric assumption on the final period, requiring
a row Gram representation satisfying `Enumeration.ReducedRows`. The integer
height statement in `Search` is relative to any height bound on the actual
rational inputs. It does not assert an a priori polynomial bound on them.
The outside phase and amplitude factors are evaluated as exact numbers.
-/

noncomputable section

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson BinaryEC.Enumeration MeasureTheory
open scoped BigOperators Real

/-! ## Reindexing the final form for integer enumeration -/

variable {ι : Type*} [Fintype ι] {r : ℕ}

lemma form_pull (e : Fin r ≃ ι) (T : Matrix ι ι ℂ) (v : ι → ℝ) :
    Enumeration.form ((imPart T).submatrix e e) (v ∘ e) = qform (imPart T) v := by
  rw [Enumeration.form,mul_pull,dot_pull,qform]

omit [Fintype ι] in
lemma index_pull (e : Fin r ≃ ι) (x : Point r) :
    realIndex (indexEquiv e x) ∘ e = realIndex x := by
  funext i
  simp [realIndex,indexEquiv]

lemma length_pull (e : Fin r ≃ ι) (T : Matrix ι ι ℂ) (p : State ι) (x : Point r) :
    Enumeration.form ((imPart T).submatrix e e) (realIndex x - p.a ∘ e) =
      ell T p (indexEquiv e x) := by
  rw [ell,← form_pull e]
  rw [show (realIndex (indexEquiv e x) - p.a) ∘ e =
    realIndex (indexEquiv e x) ∘ e - p.a ∘ e from rfl,index_pull]

lemma point_pull (e : Fin r ≃ ι) (T : Matrix ι ι ℂ) (p : State ι) (x : Point r) :
    Complex.exp ((↑(-π * Enumeration.form ((imPart T).submatrix e e)
      (realIndex x - p.a ∘ e)) : ℂ) +
        I * ((2*π * angle T p (indexEquiv e x) : ℝ) : ℂ)) =
      pointValue T p (indexEquiv e x) := by
  rw [length_pull,pointValue,E,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The reduction hypothesis is given on the final period. An ordering
identifies its axes with Fin r. A is the lower triangular row matrix in
orthonormal Gram-Schmidt coordinates, with all the `ReducedRows` conditions. -/
def Reduced (T : Matrix ι ι ℂ) : Prop :=
  ∃ (e : Fin (Fintype.card ι) ≃ ι) (A : ℕ → ℕ → ℝ),
    ReducedRows (Fintype.card ι) A ∧
    (imPart T).submatrix e e = rows A (Fintype.card ι) * (rows A (Fintype.card ι))ᵀ

/-- The finite set is the output of the specified integer recursion on
the actual rational form, center and radius. The height bound is relative
to the supplied bit sizes of these data. -/
def Search (T : Matrix ι ι ℂ) (p₀ : State ι) (n p : ℕ) (B m : ℝ)
    (P : ℕ) (K : Finset (ι → ℤ)) : Prop :=
  let r := Fintype.card ι
  ∃ (e : Fin r ≃ ι) (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ),
    V.map (fun z => (z:ℝ)) = (imPart T).submatrix e e ∧
    (fun i => (c i:ℝ)) = p₀.a ∘ e ∧
    let M := radiusCode n p r B m
    let data := IntData.fromRationals V c M
    K = (data.search r).map (indexEquiv e).toEmbedding ∧
    K.card ≤ data.visits ∧
    (data.visits:ℝ) ≤ ((2:ℝ)^15)^r * (P:ℝ)^((r:ℝ)/2) ∧
    (data.visits:ℝ) < (2:ℝ)^((P:ℝ)/20) ∧
    ∀ E : ℕ, IntData.inputBound V c M E → data.SmallBranches (IntData.inputHeight r E)

theorem Search.count {T : Matrix ι ι ℂ} {p₀ : State ι} {n p P : ℕ} {B m : ℝ}
    {K : Finset (ι → ℤ)} (h : Search T p₀ n p B m P K) :
    (K.card:ℝ) < (2:ℝ)^((P:ℝ)/20) := by
  obtain ⟨_,_,_,_,_,_,hc,_,hv,_⟩ := h
  exact lt_of_le_of_lt (Nat.cast_le.mpr hc) hv

/-- Shared numerical assumptions in the smoothing, enumeration and
precision theorems. -/
structure Budget (n p r : ℕ) (B m : ℝ) (P : ℕ) : Prop where
  dim : 0 < r
  n_pos : 1 ≤ n
  p_pos : 1 ≤ p
  sides : 2 ≤ B
  denom : 1 ≤ m
  value : (P:ℝ) = budget n p r B m

namespace Budget

variable {n p P : ℕ} {B m : ℝ}

lemma lower (h : Budget n p r B m P) :
    600*(r:ℝ) ≤ P ∧ (r:ℝ)*Real.logb 2 (r+2:ℝ) ≤ P/100 ∧ 100*((p:ℝ)+1) ≤ P := by
  rw [h.value]
  exact budget_lower (by exact_mod_cast h.n_pos) (by exact_mod_cast h.p_pos)
    (by exact_mod_cast h.dim) h.sides h.denom

lemma big (h : Budget n p r B m P) : r ≤ P := by
  exact_mod_cast (show (r:ℝ) ≤ P by linarith [h.lower.1,Nat.cast_nonneg (α:=ℝ) r])

lemma pos (h : Budget n p r B m P) : 0 < P := h.dim.trans_le h.big

lemma log (h : Budget n p r B m P) :
    (r:ℝ)*Real.logb 2 ((P:ℝ)+1) ≤ 3*P/100 :=
  log_budget (by exact_mod_cast h.dim) h.lower.1 h.lower.2.1

end Budget

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson BinaryEC.Enumeration MeasureTheory
open scoped BigOperators Real

/-! ## One and the same finite search for all centers in the cube -/

variable {ι α ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ξ]
  {T : Matrix ι ι ℂ} {q : (α → ℝ) → State ι}
  {t u : (α → ℝ) → ξ → ℝ} {P n p : ℕ} {B m : ℝ}

omit [Fintype ι] [DecidableEq ι] [Fintype ξ] in
lemma rational_data {r : ℕ} (e : Fin r ≃ ι) (hr : QPeriod T) (h : Family q) :
    ∃ (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ),
      V.map (fun z => (z:ℝ)) = (imPart T).submatrix e e ∧
      (fun i => (c i:ℝ)) = (q 0).a ∘ e := by
  choose A hA using fun i j => (hr (e i) (e j)).2
  choose c hc using fun i => (h.center (e i)).at_zero
  exact ⟨Matrix.of A,c,Matrix.ext hA,funext hc⟩

theorem Region.movement (h : Region T q t u P) (x : α → ℝ) (hx : x ∈ Set.Icc 0 1) :
    Real.sqrt (qform (imPart T) ((q x).a - (q 0).a)) ≤ 33 * Real.sqrt P := by
  obtain ⟨D,hD,hd⟩ := h.displacement x hx
  have hmove := (hD.window h.symm h.pos (Nat.cast_nonneg P) hd 0).1
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact ⟨by positivity,hmove⟩

theorem Region.enumerate (h : Region T q t u P) (hr : Reduced T)
    (hb : Budget n p (Fintype.card ι) B m P) :
    ∃ K : Finset (ι → ℤ), Search T (q 0) n p B m P K ∧
      (∀ y ∈ K, ell T (q 0) y ≤ 70^2*(P:ℝ)) ∧
      (∀ x ∈ Set.Icc (0:α → ℝ) 1, ‖(∑' y, site T q t u y x) -
        ∑ y ∈ K, site T q t u y x‖ ≤ (2:ℝ)^(-(P:ℝ))) := by
  obtain ⟨e,A,hA,hG⟩ := hr
  let r := Fintype.card ι
  obtain ⟨V,c,hV,hc⟩ := rational_data e h.rational h.family
  let M := radiusCode n p r B m
  let data := IntData.fromRationals V c M
  obtain ⟨H,hH⟩ := IntData.inputBound_exists V c M
  have hen := integer_enumeration hA (hV.trans hG) hb.dim hb.n_pos hb.p_pos hb.sides hb.denom hH
  rw [← hb.value] at hen
  obtain ⟨hmem,hcard,hcount,hvis,_,htail⟩ := hen
  let K := (data.search r).map (indexEquiv e).toEmbedding
  have hm : (70 * Real.sqrt (P:ℝ))^2 = 70^2*(P:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨K,⟨e,V,c,hV,hc,rfl,?_,hcount,hvis,?_⟩,?_,?_⟩
  · rw [show K.card = (data.search r).card from Finset.card_map _]
    exact hcard
  · intro E hE
    exact (integer_enumeration hA (hV.trans hG) hb.dim hb.n_pos hb.p_pos hb.sides
      hb.denom hE).2.2.2.2.1
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    have hv' := (hmem v).mp hv
    rw [hm,hV,hc] at hv'
    exact (length_pull e T (q 0) v) ▸ hv'
  · intro x hx
    have ht := htail ((q x).a ∘ e)
    rw [hc,hV] at ht
    have hd : Real.sqrt (Enumeration.form ((imPart T).submatrix e e)
        ((q x).a ∘ e - (q 0).a ∘ e)) ≤ 33 * Real.sqrt (P:ℝ) := by
      change Real.sqrt (Enumeration.form ((imPart T).submatrix e e)
        (((q x).a - (q 0).a) ∘ e)) ≤ _
      rw [form_pull]
      exact h.movement x hx
    have ha := (ht hd (fun v => 2*π*angle T (q x) (indexEquiv e v))).2.2
    have he (v : Point r) := point_pull e T (q x) v
    unfold realIndex at he
    simp only [he] at ha
    have hw : ‖(Real.exp (-π*fine (t x) (u x)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (fine_nonneg _ _)
    simp only [site,tsum_mul_left,← Finset.mul_sum,← mul_sub,norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hw)
    rw [← (indexEquiv e).tsum_eq]
    unfold K
    rw [Finset.sum_map]
    exact ha

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson BinaryEC.Enumeration MeasureTheory
open scoped BigOperators Real

/-! ## Integrating the truncation bound -/

variable {ι α ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ξ] [Fintype α]
  {T : Matrix ι ι ℂ} {q : (α → ℝ) → State ι}
  {t u : (α → ℝ) → ξ → ℝ} {P n p N : ℕ} {B m : ℝ}

def regionSum (T : Matrix ι ι ℂ) (q : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) (x : α → ℝ) : ℂ :=
  ∑' y, site T q t u y x

def regionIntegral (T : Matrix ι ι ℂ) (q : (α → ℝ) → State ι)
    (t u : (α → ℝ) → ξ → ℝ) : ℂ :=
  ∫ x in Set.Icc (0:α → ℝ) 1, regionSum T q t u x

lemma Region.measurable (h : Region T q t u P) (μ : Measure (α → ℝ)) :
    AEStronglyMeasurable (regionSum T q t u) μ := by
  have hf (s : Finset (ι → ℤ)) : AEStronglyMeasurable
      (fun x => ∑ y ∈ s, site T q t u y x) μ :=
    (s.measurable_sum fun i _ => (continuous_site (h.form i)).measurable).aestronglyMeasurable
  apply aestronglyMeasurable_of_tendsto_ae Filter.atTop hf
  apply ae_of_all
  intro x
  have hs : Summable (fun y => site T q t u y x) :=
    (h.pos.point_abs (q x)).of_norm.mul_left _
  exact hs.hasSum

theorem Region.integral_tail (h : Region T q t u P) {K : Finset (ι → ℤ)}
    (ht : ∀ x ∈ Set.Icc (0:α → ℝ) 1, ‖(∑' y, site T q t u y x) -
        ∑ y ∈ K, site T q t u y x‖ ≤ (2:ℝ)^(-(P:ℝ))) :
    ‖regionIntegral T q t u -
        ∑ y ∈ K, (∫ x in Set.Icc (0:α → ℝ) 1, site T q t u y x)‖ ≤ (2:ℝ)^(-(P:ℝ)) := by
  let S := Set.Icc (0:α → ℝ) 1
  let μ := (volume : Measure (α → ℝ)).restrict S
  let f := regionSum T q t u
  let g := fun x => ∑ y ∈ K, site T q t u y x
  have hv : volume S = 1 := by simp [S,Real.volume_Icc_pi]
  have hm : volume S < ⊤ := by simp [hv]
  have hg (y : ι → ℤ) (_ : y ∈ K) : Integrable (site T q t u y) μ :=
    (continuous_site (h.form y)).integrableOn_Icc
  have hi : Integrable g μ := integrable_finsetSum K hg
  have hd : Integrable (f-g) μ := by
    have hc : Integrable (fun _ => (2:ℝ)^(-(P:ℝ))) μ :=
      integrableOn_const (μ:=volume) (s:=S) hm.ne
    exact hc.mono' ((h.measurable μ).sub hi.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono ht)
  have he : Integrable f μ := by simpa only [sub_add_cancel] using hd.add hi
  rw [regionIntegral,← integral_finsetSum K hg,← integral_sub' he hi]
  have ht' (x : α → ℝ) (hx : x ∈ S) : ‖(f-g) x‖ ≤ (2:ℝ)^(-(P:ℝ)) := ht x hx
  simpa only [Measure.real,hv,ENNReal.toReal_one,mul_one] using
    norm_setIntegral_le_of_norm_le_const hm ht'

/-- The integral approximant with the recovered coefficients at the
retained lattice sites. The reference phases are still exact. -/
def recovered (T : Matrix ι ι ℂ) (q₀ : State ι) (K : Finset (ι → ℤ))
    (z : (ι → ℤ) → ℂ) : ℂ :=
  ∑ y ∈ K, E (angle T q₀ y) * z y

variable [DecidableEq α]

omit [DecidableEq ι] in
theorem retained_total {K : Finset (ι → ℤ)} {z : (ι → ℤ) → ℂ}
    (hz : ∀ y ∈ K, Certificate (siteExponent T q t u y) (piApprox P) P N (1/2^(50*P)) (z y))
    (hp : 0 < P) (hc : (K.card:ℝ) < (2:ℝ)^((P:ℝ)/20)) :
    ‖(∑ y ∈ K, ∫ x in Set.Icc (0:α → ℝ) 1, site T q t u y x) -
      recovered T (q 0) K z‖ ≤ (2:ℝ)^(-(P:ℝ)) := by
  rw [recovered,← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _ ∈ K, (1:ℝ)/2^(19*P) := Finset.sum_le_sum
      (fun y hy => Region.retained_error (hz y hy) hp)
    _ = (K.card:ℝ) / (2:ℝ)^((19:ℝ)*P) := by
      rw [Finset.sum_const,nsmul_eq_mul,← Real.rpow_natCast 2 (19*P)]
      push_cast
      ring
    _ ≤ (2:ℝ)^((P:ℝ)/20) / (2:ℝ)^((19:ℝ)*P) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α:=ℝ) P])

/-- One normalized region with actual integer search data, moments and
truncation error. The statement quantifies over every supplied reduced
row representation of the final imaginary part. -/
theorem Region.certified (h : Region T q t u P) (hr : Reduced T)
    (hb : Budget n p (Fintype.card ι) B m P) (hN : 2^22*P ≤ N) :
    ∃ (K : Finset (ι → ℤ)) (z : (ι → ℤ) → ℂ), Search T (q 0) n p B m P K ∧
      (∀ y ∈ K, ell T (q 0) y ≤ 70^2*(P:ℝ) ∧
       Certificate (siteExponent T q t u y) (piApprox P) P N (1/2^(50*P)) (z y)) ∧
      ‖regionIntegral T q t u - recovered T (q 0) K z‖ ≤ 2*(2:ℝ)^(-(P:ℝ)) := by
  obtain ⟨K,hK,hmem,ht⟩ := h.enumerate hr hb
  have hex (y : ι → ℤ) : ∃ z, y ∈ K →
      Certificate (siteExponent T q t u y) (piApprox P) P N (1/2^(50*P)) z := by
    by_cases hy : y ∈ K
    · obtain ⟨z,hz⟩ := h.retained_certificate (hmem y hy) hN
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hm => False.elim (hy hm)⟩
  choose z hz using hex
  refine ⟨K,z,hK,fun y hy => ⟨hmem y hy,hz y hy⟩,?_⟩
  have h₁ := h.integral_tail ht
  have h₂ := retained_total hz hb.pos hK.count
  rw [two_mul,← dist_eq_norm_sub]
  rw [← dist_eq_norm_sub] at h₁ h₂
  exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

end BinaryEC.ThetaPoisson
