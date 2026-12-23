import ThetaMoment
import Smoothing

/-!
# Exact normalizations for the Gaussian rectangles of `Smoothing`

The input space has two scalar coordinates per axis. For a coarse axis
the second one is sent to zero, so it carries unit Dirac mass. On each
fine axis there are two ordinary affine maps of the unit interval. The
change of measure `rectangle_measure` includes both Jacobian factors.
`rectangle_integral` applies it to complex integrable functions.

`centers_affine` and `fine_affine` give the rational coordinate maps.
The reference for the common search in a rectangle is its lower corner.
The displacement bound `start_movement` is at most P in squared norm,
and `fine_bound` follows directly from the retained upper endpoints.

`theta_start` identifies the complete series in `Smoothing.kept` with
the initial theta sum for an integral symmetric phase numerator A and
a positive integral denominator m. The identity itself also holds for
other A and m. The constant term is kept outside the transformations.
`amplitude_eq` separates the integral density into the fine penalty
and a constant factor per fine axis.
-/

noncomputable section

namespace BinaryEC.ThetaPoisson
open BinaryEC.Smoothing MeasureTheory Set
open scoped ENNReal BigOperators Real

/-! ## Converting a mixed-measure rectangle into a unit cube -/

abbrev unitMeasure := (volume : Measure ℝ).restrict (Icc 0 1)
abbrev pairMeasure := unitMeasure.prod unitMeasure
abbrev Input (ι : Type*) := ι × Bool → ℝ

def pack {ι : Type*} (x : Input ι) (i : ι) : Pair := (x (i,true), x (i,false))

def unpack {ι : Type*} (x : ι → Pair) (i : ι × Bool) : ℝ := component (x i.1) i.2

lemma pack_measurable (ι : Type*) : Measurable (pack (ι:=ι)) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).prodMk (measurable_pi_apply _)

lemma unpack_measurable (ι : Type*) : Measurable (unpack (ι:=ι)) := by
  apply measurable_pi_lambda
  rintro ⟨i,b⟩
  cases b
  · exact (measurable_pi_apply i).snd
  · exact (measurable_pi_apply i).fst

variable {ι : Type*} [Fintype ι]

lemma map_unpack :
    Measure.map (unpack (ι:=ι)) (Measure.pi fun _ => pairMeasure) =
      Measure.pi (fun _ => unitMeasure) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (unpack_measurable ι) (MeasurableSet.univ_pi hs)]
  have he : unpack ⁻¹' (univ.pi s) =
      univ.pi (fun i => s (i,true) ×ˢ s (i,false)) := by
    ext p
    simp [Set.mem_pi,unpack,component,Bool.forall_bool,and_comm]
  rw [he,Measure.pi_pi,Fintype.prod_prod_type]
  simp only [pairMeasure,Measure.prod_prod,Fintype.prod_bool]

lemma map_pack :
    Measure.map (pack (ι:=ι)) (volume.restrict (Icc 0 1)) =
      Measure.pi (fun _ => pairMeasure) := by
  have hu : Icc (0:Input ι) 1 = univ.pi (fun _ => Icc 0 1) := by
    ext x
    simp [Set.mem_Icc,Pi.le_def,forall_and]
  have he : pack ∘ (unpack (ι:=ι)) = id := by funext x i; rfl
  rw [hu,volume_pi,Measure.restrict_pi_pi,← map_unpack,
    Measure.map_map (pack_measurable ι) (unpack_measurable ι),he,Measure.map_id]

def interval (Δ : ℝ) (n : ℕ) := Ico (Δ * ((n:ℝ)-1)) (Δ * (n:ℝ))

def stretch (Δ : ℝ) (n : ℕ) (x : ℝ) := Δ * ((n:ℝ)-1) + Δ*x

lemma stretch_measurable (Δ : ℝ) (n : ℕ) : Measurable (stretch Δ n) :=
  measurable_const.add (measurable_const.mul measurable_id)

lemma map_stretch {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    (volume : Measure ℝ).restrict (interval Δ n) =
      ENNReal.ofReal Δ • Measure.map (stretch Δ n) unitMeasure := by
  let a := Δ * ((n:ℝ)-1)
  let b := Δ * (n:ℝ)
  have hpre : stretch Δ n ⁻¹' Icc a b = Icc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Icc,stretch,a,b]
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨le_of_mul_le_mul_left (by linarith) hΔ,le_of_mul_le_mul_left (by linarith) hΔ⟩
    · rintro ⟨hl,hu⟩
      constructor <;> linarith [mul_le_mul_of_nonneg_left hl hΔ.le,
        mul_le_mul_of_nonneg_left hu hΔ.le]
  have he : Measure.map (stretch Δ n) volume = ENNReal.ofReal Δ⁻¹ • volume := by
    change Measure.map ((fun x => a+x) ∘ (fun x => Δ*x)) volume = _
    rw [← Measure.map_map (show Measurable (fun x : ℝ => a+x) by fun_prop)
      (show Measurable (fun x : ℝ => Δ*x) by fun_prop),Real.map_volume_mul_left hΔ.ne',
      Measure.map_smul _ (by fun_prop),map_add_left_eq_self,abs_of_pos (inv_pos.mpr hΔ)]
  rw [interval,restrict_Ico_eq_restrict_Icc,unitMeasure,← hpre,
    ← Measure.restrict_map (stretch_measurable _ _) measurableSet_Icc,he,Measure.restrict_smul,
    smul_smul,← ENNReal.ofReal_mul hΔ.le,mul_inv_cancel₀ hΔ.ne',ENNReal.ofReal_one,one_smul]

variable {J : ℕ}

def pairMap (Δ : ℝ) (j k : ℕ) : Tag J → Pair → Pair
  | none => Prod.map id (fun _ => 0)
  | some _ => Prod.map (stretch Δ j) (stretch Δ k)

def pairDomain (Δ : ℝ) (j k : ℕ) : Tag J → Set Pair
  | none => Icc 0 1 ×ˢ ({0}:Set ℝ)
  | some _ => interval Δ j ×ˢ interval Δ k

def jac (Δ : ℝ) : Tag J → ℝ
  | none => 1
  | some _ => Δ^2

lemma jac_pos {Δ : ℝ} (hΔ : 0 < Δ) (c : Tag J) : 0 < jac Δ c := by
  cases c <;> simp only [jac] <;> positivity

lemma pairMap_measurable (Δ : ℝ) (j k : ℕ) (c : Tag J) :
    Measurable (pairMap Δ j k c) := by
  cases c
  · exact measurable_id.prodMap measurable_const
  · exact (stretch_measurable _ _).prodMap (stretch_measurable _ _)

lemma pair_restrict {Δ : ℝ} (hΔ : 0 < Δ) {j k : ℕ} (c : Tag J)
    (hj : c.isSome → 1 ≤ j) (hk : c.isSome → 1 ≤ k) :
    (law c).restrict (pairDomain Δ j k c) =
      ENNReal.ofReal (jac Δ c) • Measure.map (pairMap Δ j k c) pairMeasure := by
  cases c with
  | none =>
    have h : (law (none : Tag J)).restrict (pairDomain Δ j k (none : Tag J)) = coarseMeasure :=
      Measure.restrict_eq_self_of_ae_mem (supported_ae (none : Tag J))
    rw [h,jac,ENNReal.ofReal_one,one_smul,pairMap,pairMeasure,
      ← Measure.map_prod_map unitMeasure unitMeasure measurable_id measurable_const,
      Measure.map_id,Measure.map_const]
    simp [unitMeasure,Real.volume_Icc,coarseMeasure]
  | some c =>
    have hs : pairDomain Δ j k (some c : Tag J) ⊆ Ici (0:ℝ) ×ˢ Ici 0 := by
      intro p hp
      have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj rfl
      have h₂ : 1 ≤ (k:ℝ) := by exact_mod_cast hk rfl
      exact ⟨(mul_nonneg hΔ.le (sub_nonneg.mpr h₁)).trans hp.1.1,
        (mul_nonneg hΔ.le (sub_nonneg.mpr h₂)).trans hp.2.1⟩
    rw [law,quadrant,Measure.prod_restrict,Measure.restrict_restrict_of_subset hs,
      pairDomain,← Measure.prod_restrict,map_stretch hΔ,map_stretch hΔ,Measure.prod_smul_left,
      Measure.prod_smul_right,smul_smul,Measure.map_prod_map unitMeasure unitMeasure
        (stretch_measurable _ _) (stretch_measurable _ _),jac,
      ENNReal.ofReal_pow hΔ.le,pow_two]
    rfl

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open BinaryEC.Smoothing MeasureTheory Set
open scoped ENNReal BigOperators Real

variable {ι : Type*} [Fintype ι] {K : ι → ℕ}

def Valid (c : Plan K) (v : Indices ι) : Prop :=
  ∀ i b, (c i).isSome → 1 ≤ v (i,b)

lemma valid_of_mem [DecidableEq ι] {P : ℕ} {c : Plan K} {v : Indices ι}
    (hv : v ∈ rectangles P c) : Valid c v := by
  intro i b h
  have hm := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 (i,b)
  simp only [choices,active,h,if_true,Finset.mem_Icc] at hm
  exact hm.1

def param (Δ : ℝ) (c : Plan K) (v : Indices ι) (x : Input ι) (i : ι) : Pair :=
  pairMap Δ (v (i,true)) (v (i,false)) (c i) (pack x i)

def volumeFactor (Δ : ℝ) (c : Plan K) : ℝ := ∏ i, jac Δ (c i)

lemma volumeFactor_pos {Δ : ℝ} (hΔ : 0 < Δ) (c : Plan K) : 0 < volumeFactor Δ c :=
  Finset.prod_pos (fun _ _ => jac_pos hΔ _)

omit [Fintype ι] in
lemma param_measurable (Δ : ℝ) (c : Plan K) (v : Indices ι) :
    Measurable (param Δ c v) :=
  Measurable.of_eval fun i => (pairMap_measurable _ _ _ _).comp
    ((measurable_pi_apply i).comp (pack_measurable ι))

omit [Fintype ι] in
lemma rectangle_pi {Δ : ℝ} (hΔ : 0 < Δ) {c : Plan K} {v : Indices ι}
    (hv : Valid c v) :
    rectangle Δ c v = univ.pi (fun i => pairDomain Δ (v (i,true)) (v (i,false)) (c i)) := by
  ext p
  constructor
  · rintro ⟨hs,hm⟩ i _
    have hi := hs i
    dsimp only
    cases hc : c i with
    | none =>
      rw [hc] at hi
      exact hi
    | some z =>
      exact ⟨hm (i,true) (by simp [active,hc]),hm (i,false) (by simp [active,hc])⟩
  · intro h
    constructor
    · intro i
      have hi := h i (mem_univ i)
      dsimp only at hi
      cases hc : c i with
      | none => rw [hc] at hi; exact hi
      | some z =>
        rw [hc] at hi
        have hlo (b : Bool) : 0 ≤ Δ * ((v (i,b):ℝ) - 1) := by
          have hb := hv i b (by rw [hc]; rfl)
          exact mul_nonneg hΔ.le (sub_nonneg.mpr (by exact_mod_cast hb))
        exact ⟨(hlo true).trans hi.1.1,(hlo false).trans hi.2.1⟩
    · rintro ⟨i,b⟩ ha
      have hi := h i (mem_univ i)
      dsimp only at hi
      cases hc : c i with
      | none => simp [active,hc] at ha
      | some z =>
        rw [hc] at hi
        cases b
        · exact hi.2
        · exact hi.1

/-- Push forward the scalar cube of dimension 2r. On every coarse axis
the second variable maps to zero and carries total mass one. -/
theorem rectangle_measure {Δ : ℝ} (hΔ : 0 < Δ) {c : Plan K} {v : Indices ι}
    (hv : Valid c v) :
    (lawPi c).restrict (rectangle Δ c v) =
      ENNReal.ofReal (volumeFactor Δ c) •
        Measure.map (param Δ c v) (volume.restrict (Icc 0 1)) := by
  let g (i : ι) := pairMap Δ (v (i,true)) (v (i,false)) (c i)
  let f (p : ι → Pair) (i : ι) := g i (p i)
  have hm (i : ι) : Measurable (g i) := pairMap_measurable _ _ _ _
  have hm' : Measurable f := Measurable.of_eval fun i =>
    (hm i).comp (measurable_pi_apply i)
  have he : param Δ c v = f ∘ pack := rfl
  rw [rectangle_pi hΔ hv,lawPi,Measure.restrict_pi_pi,he,
    ← Measure.map_map hm' (pack_measurable ι),map_pack]
  unfold f
  rw [Measure.pi_map_pi (μ:=fun _ => pairMeasure) (fun i => (hm i).aemeasurable)]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,volumeFactor,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (jac_pos hΔ (c i)).le),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [pair_restrict hΔ (c i) (hv i true) (hv i false),Measure.smul_apply,smul_eq_mul]

theorem rectangle_integral {Δ : ℝ} (hΔ : 0 < Δ) {c : Plan K} {v : Indices ι}
    (hv : Valid c v) {f : (ι → Pair) → ℂ} (hf : Integrable f (lawPi c)) :
    (∫ p in rectangle Δ c v, f p ∂lawPi c) = (volumeFactor Δ c:ℂ) *
      ∫ x in Icc (0:Input ι) 1, f (param Δ c v x) := by
  have hpos := volumeFactor_pos hΔ c
  have h := hf.mono_measure (Measure.restrict_le_self (s:=rectangle Δ c v))
  rw [rectangle_measure hΔ hv,integrable_smul_measure (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top] at h
  rw [rectangle_measure hΔ hv,integral_smul_measure,
    integral_map (param_measurable _ _ _).aemeasurable h.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpos.le]
  exact Complex.real_smul

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix BinaryEC.Smoothing BinaryEC.Poisson
open scoped BigOperators Real

/-! ## The affine input maps and their displacement and fine-axis bounds -/

variable {J : ℕ} {ι : Type*} {K : ι → ℕ}

def widthCode : Tag J → ℕ
  | none => 1
  | some (k,_,_) => 2^(k.val+1)

def codes (c : Plan K) (i : ι) : ℕ := widthCode (c i)

lemma codes_pos (c : Plan K) (i : ι) : 0 < codes c i := by
  unfold codes
  cases c i with
  | none => exact Nat.one_pos
  | some z => exact Nat.pow_pos (by decide)

lemma scale_code (b : ℕ) (c : Tag J) :
    scale b c = (b:ℝ)/widthCode c := by
  cases c with
  | none => simp [scale,widthCode]
  | some z => rcases z with ⟨k,i,j⟩; simp [scale,width,widthCode]

def centers (a : ι → ℤ) (b : ι → ℕ) (Δ : ℝ) (c : Plan K) (v : Indices ι)
    (x : Input ι) (i : ι) : ℝ :=
  centre (left a i) (lengthReal b i) (c i) (param Δ c v x i)

def fineAxis (Δ : ℝ) (c : Plan K) (v : Indices ι) (d : Bool) (x : Input ι) (i : ι) : ℝ :=
  if (c i).isSome then stretch Δ (v (i,d)) (x (i,d)) else 0

lemma stretch_affine {Δ : ℝ} (hΔ : QReal Δ) (j : ι × Bool) (n : ℕ) :
    QFn 1 (fun x : Input ι => stretch Δ n (x j)) :=
  (QFn.const (hΔ.mul ((QReal.nat n).sub ⟨1,by norm_num⟩))).add
    (QFn.const_mul hΔ (QFn.coord j))

lemma fine_affine {Δ : ℝ} (hΔ : QReal Δ) (c : Plan K) (v : Indices ι) (d : Bool) :
    QVec 1 (fineAxis Δ c v d) := by
  intro i
  by_cases h : (c i).isSome
  · simp only [fineAxis,h,if_true]
    exact stretch_affine hΔ (i,d) _
  · simp only [fineAxis,h]
    exact QFn.const QReal.zero

lemma centers_affine (a : ι → ℤ) (b : ι → ℕ) {Δ : ℝ} (hΔ : QReal Δ)
    (c : Plan K) (v : Indices ι) : QVec 1 (centers a b Δ c v) := by
  intro i
  have ha : QReal (left a i) := (QReal.int (a i)).add ⟨1/2,by norm_num⟩
  have hb : QReal (lengthReal b i) := QReal.nat (b i)
  unfold centers param
  cases hc : c i with
  | none => exact (QFn.const ha).add (QFn.const_mul hb (QFn.coord (i,true)))
  | some z =>
    rcases z with ⟨k,s,d⟩
    have he : QReal (endpoint (left a i) (left a i+lengthReal b i) s) := by
      cases s
      · exact ha.add hb
      · exact ha
    have hs : QReal (sign d) := by
      cases d
      · exact ⟨-1,by norm_num [sign]⟩
      · exact ⟨1,by norm_num [sign]⟩
    have hw : QReal (width (lengthReal b i) (k.val+1)) :=
      hb.div ⟨(2:ℚ)^(k.val+1),by norm_num⟩
    exact (QFn.const he).add (QFn.const_mul (hs.mul hw) (stretch_affine hΔ (i,true) _))

lemma stretch_bounds {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ stretch Δ n x ∧ stretch Δ n x ≤ Δ * (n:ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold stretch
  exact ⟨add_nonneg (mul_nonneg hΔ.le (sub_nonneg.mpr h)) (mul_nonneg hΔ.le hx),
    by linarith [mul_le_mul_of_nonneg_left hx' hΔ.le]⟩

lemma fine_axis_bound {Δ : ℝ} (hΔ : 0 < Δ) {c : Plan K} {v : Indices ι}
    (hv : Valid c v) {x : Input ι} (hx : x ∈ Set.Icc 0 1) (i : ι) (d : Bool) :
    (fineAxis Δ c v d x i)^2 ≤ (Δ * (v (i,d):ℝ))^2 := by
  unfold fineAxis
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := stretch_bounds hΔ (hv i d h) (hx.1 (i,d)) (hx.2 (i,d))
    exact pow_le_pow_left₀ hl hu _
  · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (Δ * (v (i,d):ℝ))

lemma axis_movement (a : ι → ℤ) {b : ι → ℕ} (hb : ∀ i, 0 < b i) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    (c : Plan K) (v : Indices ι) {x : Input ι} (hx : x ∈ Set.Icc 0 1) (i : ι) :
    ((codes c i:ℝ) / b i * (centers a b Δ c v x i - centers a b Δ c v 0 i))^2 ≤ Δ^2 := by
  have hb' : (0:ℝ) < b i := by exact_mod_cast hb i
  have hx₀ : 0 ≤ x (i,true) := hx.1 _
  have hx₁ : x (i,true) ≤ 1 := hx.2 _
  unfold centers param codes
  cases hc : c i with
  | none =>
    have he : (1:ℝ)/b i * (left a i + (b i:ℝ)*x (i,true) -
        (left a i + (b i:ℝ)*0)) = x (i,true) := by field_simp; ring
    simp only [widthCode,Nat.cast_one,centre,lengthReal,pairMap,Prod.map_fst,id_eq,
      pack,Pi.zero_apply,he]
    exact pow_le_pow_left₀ hx₀ (hx₁.trans hΔ) _
  | some z =>
    rcases z with ⟨k,s,d⟩
    have hs : (sign d)^2 = 1 := by cases d <;> norm_num [sign]
    have he : ((2:ℝ)^(k.val+1))/b i *
        (endpoint (left a i) (left a i + b i) s +
          sign d * (b i / (2:ℝ)^(k.val+1)) * stretch Δ (v (i,true)) (x (i,true)) -
         (endpoint (left a i) (left a i + b i) s +
          sign d * (b i / (2:ℝ)^(k.val+1)) * stretch Δ (v (i,true)) 0)) =
         sign d * (Δ*x (i,true)) := by
      unfold stretch
      field_simp
      ring
    simp only [widthCode,Nat.cast_pow,Nat.cast_ofNat,centre,lengthReal,width,pairMap,
      Prod.map_fst,pack,Pi.zero_apply,he,mul_pow,hs,one_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hx₀ hx₁)

variable [Fintype ι] [DecidableEq ι]

lemma fine_bound {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    {c : Plan K} {v : Indices ι} (hv : v ∈ rectangles P c) {x : Input ι}
    (hx : x ∈ Set.Icc 0 1) :
    let Δ := spacing P (Fintype.card ι)
    ∑ i, ((fineAxis Δ c v true x i)^2 + (fineAxis Δ c v false x i)^2) ≤ 1024*(P:ℝ) := by
  have h := (Finset.mem_filter.mp hv).2
  rw [upperSq,Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_bool] at h
  have haxis := fine_axis_bound (spacing_pos hr hP) (valid_of_mem hv) hx
  exact le_trans (Finset.sum_le_sum (fun i _ => add_le_add (haxis i true) (haxis i false))) h

lemma start_length (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ) (v : ι → ℝ) :
    qform (imPart (initial A m b u)) v = ∑ i, ((u i:ℝ) / b i * v i)^2 := by
  rw [initial_im,qform,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

lemma start_movement (A : Matrix ι ι ℤ) (m : ℕ) (a : ι → ℤ)
    {b : ι → ℕ} (hb : ∀ i, 0 < b i) {P : ℕ} (hr : 0 < Fintype.card ι)
    (hP : Fintype.card ι ≤ P) (c : Plan K) (v : Indices ι)
    {x : Input ι} (hx : x ∈ Set.Icc 0 1) :
    let Δ := spacing P (Fintype.card ι)
    let g := centers a b Δ c v
    qform (imPart (initial A m b (codes c))) (g x-g 0) ≤ (P:ℝ) := by
  have hΔ : 1 ≤ spacing P (Fintype.card ι) := by
    have h := spacing_pos hr hP
    unfold spacing at *
    exact_mod_cast (show 1 ≤ ⌊√((P:ℝ)/Fintype.card ι)⌋₊ by exact_mod_cast h)
  dsimp only
  rw [start_length]
  apply le_trans (Finset.sum_le_sum (fun i _ => axis_movement a hb hΔ c v hx i))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact spacing_upper P hr

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix BinaryEC.Poisson BinaryEC.Smoothing MeasureTheory
open scoped BigOperators Real

/-! ## Equality with the smoothed Gaussian sums -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → ℕ}

def phaseMatrix (A : Matrix ι ι ℤ) (m : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (A i j:ℝ)/m

/-- Additive character of the original quadratic phase including its
constant term. Only the nonconstant coefficients enter the theta chain. -/
def character (A : Matrix ι ι ℤ) (m : ℕ) (l : ι → ℝ) (d : ℝ) (y : ι → ℤ) : ℂ :=
  E ((phase (phaseMatrix A m) l (realIndex y) + d : ℝ) : ℂ)

omit [DecidableEq ι] in
theorem character_norm (A : Matrix ι ι ℤ) (m : ℕ) (l : ι → ℝ) (d : ℝ) (y : ι → ℤ) :
    ‖character A m l d y‖ = 1 := by
  rw [character,E_real,Duplication.wave_norm]

omit [Fintype ι] in
lemma phaseMatrix_eq (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ) :
    (initial A m b u).map Complex.re = phaseMatrix A m :=
  Matrix.ext (fun i j => (initial_entry A m b u i j).1)

lemma sample_weight (A : Matrix ι ι ℤ) (m : ℕ) (a : ι → ℤ) (b : ι → ℕ)
    (Δ : ℝ) (c : Plan K) (v : Indices ι) (x : Input ι) (y : ι → ℤ) :
    weight (sample (left a) (lengthReal b) c (param Δ c v x)) y =
      Real.exp (-π*qform (imPart (initial A m b (codes c)))
        (realIndex y - centers a b Δ c v x)) := by
  rw [start_length,Finset.mul_sum,Real.exp_sum,weight]
  apply Finset.prod_congr rfl
  intro i _
  rw [sample,G,g,lengthReal,scale_code,codes,Pi.sub_apply,realIndex,centers,lengthReal]
  rw [div_div_eq_mul_div,div_eq_mul_inv,div_eq_mul_inv]
  ring_nf

theorem theta_start (A : Matrix ι ι ℤ) (m : ℕ) (a : ι → ℤ) (b : ι → ℕ)
    (l : ι → ℝ) (d Δ : ℝ) (c : Plan K) (v : Indices ι) (x : Input ι) :
    Smoothing.theta (left a) (lengthReal b) c (character A m l d) (param Δ c v x) =
      E d * initialSum (initial A m b (codes c)) l (centers a b Δ c v x) := by
  rw [Smoothing.theta,initialSum,← tsum_mul_left]
  apply tsum_congr
  intro y
  rw [sample_weight A m,phaseMatrix_eq,character,Complex.ofReal_add,E_add]
  ring

def axisFactor {J : ℕ} : Tag J → ℝ
  | none => 1
  | some _ => (Real.sqrt 3)⁻¹

def densityFactor (c : Plan K) : ℝ := ∏ i, axisFactor (c i)

omit [DecidableEq ι] in
theorem densityFactor_bounds (c : Plan K) : 0 < densityFactor c ∧ densityFactor c ≤ 1 := by
  have ht (i : ι) : 0 < axisFactor (c i) ∧ axisFactor (c i) ≤ 1 := by
    cases c i
    · exact ⟨one_pos,le_rfl⟩
    · have h : 1 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      exact ⟨inv_pos.mpr (zero_lt_one.trans_le h),inv_le_one_of_one_le₀ h⟩
  exact ⟨Finset.prod_pos (fun i _ => (ht i).1),Finset.prod_le_one₀
    (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)⟩

omit [DecidableEq ι] in
lemma amplitude_eq (Δ : ℝ) (c : Plan K) (v : Indices ι) (x : Input ι) :
    amplitude c (param Δ c v x) = densityFactor c *
      Real.exp (-π * fine (fineAxis Δ c v true x) (fineAxis Δ c v false x)) := by
  rw [fine,← mul_div_assoc,Finset.mul_sum,Finset.sum_div,Real.exp_sum,densityFactor,
    ← Finset.prod_mul_distrib,amplitude]
  apply Finset.prod_congr rfl
  intro i _
  unfold param fineAxis
  cases c i
  · simp [amp,axisFactor]
  · rfl

def outer (Δ : ℝ) (c : Plan K) (d : ℝ) (C : ℂ) : ℂ :=
  (orientation c:ℂ) * (volumeFactor Δ c:ℂ) * (densityFactor c:ℂ) * E d * C

omit [DecidableEq ι] in
lemma outer_norm {Δ : ℝ} (hΔ : 0 < Δ) (c : Plan K) (d : ℝ) (C : ℂ) :
    ‖outer Δ c d C‖ ≤ volumeFactor Δ c * ‖C‖ := by
  simp only [outer,norm_mul,E_real,Duplication.wave_norm,Complex.norm_real,Real.norm_eq_abs,
    orientation_abs,abs_of_pos (volumeFactor_pos hΔ c),abs_of_pos (densityFactor_bounds c).1,
    one_mul,mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (volumeFactor_pos hΔ c).le (densityFactor_bounds c).2) (norm_nonneg _)

end BinaryEC.ThetaPoisson
