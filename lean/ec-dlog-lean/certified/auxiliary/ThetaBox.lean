import ThetaEnumeration
import ThetaSmoothing

/-!
# A certified finite approximation to the quadratic exponential sum

The main theorems `BinaryEC.ThetaBox.certified_box` and `dyadic_box` take
a box with positive integral side lengths bᵢ ≤ B and endpoints encoded
as in `Smoothing.box`. The phase is xᵀAx/(2m) + lᵀx + d, with an integral
symmetric numerator matrix A, positive integer m, rational entries of l
and arbitrary real d. The coordinate type `Axis ι = Unit ⊕ ι` is nonempty.
The precision parameter P is exactly the natural-number budget in the paper.

The caller supplies `FinalBasis` for each plan of scales and signs. This
is a chain from the actual diagonal-width initial period and a reduced
Gram decomposition of its final imaginary part, as specified by `Reduced`.
The proof constructs the shared analytic transport for each plan. For each
retained rectangle, `Cell.search` specifies the integer search, its cost
in visited nodes and height bounds relative to the rational search data.
`Cell.modular` certifies each term by the modular moment calculation with
Taylor order 2^22 P. The proof uses genuine complex series and integrals
before passing to the finite sums.

* `certified_box` gives absolute error < 2^(-p-4) for exact outer factors.
* `dyadic_box` allows independent outer coefficient errors ≤ 2^(-P-1)
  and rounds each product with a further error ≤ 2^(-P). Its output is
  a Gaussian integer divided by 2^(P+1), with error < 2^(-p-3). The sum
  of norms of all Gaussian integer contributions is at most 2^(2P+3).
  The same transport and moment data work simultaneously for all d.

`roundFactors` supplies one possible choice by floors. The error
bounds allow any approximate factors within the stated tolerances.
This file proves accuracy under the stated coefficient tolerances. It
does not implement basis reduction or elementary function evaluation,
prove polynomial input heights throughout reduction, or bound bit time
and workspace for the overall algorithm.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Cost parameters and absolute outer factors -/

def precision (n p r B m : ℕ) : ℕ :=
  100*(n+p+1+r*⌈Real.logb 2 (((B:ℝ)+2)*((m:ℝ)+2)*((n:ℝ)+2)*((r:ℝ)+2))⌉₊)

variable {n p r P B m : ℕ}

lemma precision_spec (hn : 1 ≤ n) (hp : 1 ≤ p) (hr : 0 < r)
    (hB : 2 ≤ B) (hm : 1 ≤ m) : Budget n p r B m (precision n p r B m) := by
  refine ⟨hr,hn,hp,by exact_mod_cast hB,by exact_mod_cast hm,?_⟩
  simp [precision,Enumeration.budget]

lemma log_size (h : Budget n p r B m P) {x : ℝ} (hx : 0 < x)
    (hu : x ≤ ((B:ℝ)+2)*((m:ℝ)+2)) :
    (r:ℝ)*Real.logb 2 x ≤ (P:ℝ)/100 := by
  let L := ((B:ℝ)+2)*((m:ℝ)+2)*((n:ℝ)+2)*((r:ℝ)+2)
  have hL : x ≤ L := by
    apply le_trans hu
    unfold L
    exact le_trans (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
      (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
  have hl := (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hx hL).trans (Nat.le_ceil _)
  have he := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)
  rw [h.value,Enumeration.budget]
  unfold L at he
  linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) p]

lemma log_side (h : Budget n p r B m P) :
    (r:ℝ)*Real.logb 2 ((B:ℝ)+2) ≤ (P:ℝ)/100 :=
  log_size h (by positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith [h.denom]))

variable {ι : Type*} [Fintype ι] {K : ι → ℕ}

lemma volume_bound (h : Budget n p (Fintype.card ι) B m P) (c : Plan K) :
    volumeFactor (spacing P (Fintype.card ι)) c ≤ (2:ℝ)^(3*P/100:ℝ) := by
  let r := Fintype.card ι
  let Δ := spacing P r
  have hd : Δ^2 ≤ P := by
    have hr : (1:ℝ) ≤ r := by exact_mod_cast h.dim
    exact (le_mul_of_one_le_left (sq_nonneg _) hr).trans (spacing_upper P h.dim)
  have hu (i : ι) : jac Δ (c i) ≤ (P:ℝ)+1 := by
    cases c i <;> simp only [jac] <;> linarith [Nat.cast_nonneg (α:=ℝ) P]
  have hΔ : 0 < Δ := spacing_pos h.dim h.big
  calc
    _ ≤ ∏ _i : ι, ((P:ℝ)+1) := Finset.prod_le_prod₀ (fun i _ => (jac_pos hΔ (c i)).le)
      (fun i _ => hu i)
    _ = ((P:ℝ)+1)^r := by rw [Finset.prod_const,Finset.card_univ]
    _ ≤ _ := by
      rw [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity),Real.logb_pow]
      exact h.log

lemma scalar_bound (h : Budget n p (Fintype.card ι) B m P)
    {b : ι → ℕ} (hb : ∀ i, b i ≤ B) :
    Real.sqrt ((∏ i, m*b i^2 : ℕ) : ℝ) ≤ (2:ℝ)^((P:ℝ)/100) := by
  let x := ((B:ℝ)+2)*((m:ℝ)+2)
  have hx : 0 < x := by unfold x; positivity
  have hu (i : ι) : (m:ℝ)*(b i:ℝ)^2 ≤ x^2 := by
    have hm : (m:ℝ) ≤ ((m:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    have hb' : (b i:ℝ) ≤ (B:ℝ)+2 := by
      linarith [show (b i:ℝ) ≤ B by exact_mod_cast hb i]
    unfold x
    rw [mul_pow,mul_comm _ (((m:ℝ)+2)^2)]
    exact mul_le_mul hm (pow_le_pow_left₀ (by positivity) hb' _) (by positivity) (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  push_cast
  calc
    _ ≤ ∏ _i : ι, x^2 := Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hu i)
    _ = (x^(Fintype.card ι))^2 := by rw [Finset.prod_const,Finset.card_univ,← pow_mul,
      Nat.mul_comm,pow_mul]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity),Real.logb_pow]
      exact log_size h hx le_rfl

lemma factor_bound (h : Budget n p (Fintype.card ι) B m P)
    {b : ι → ℕ} (hb : ∀ i, b i ≤ B) {C : ℂ}
    (hc : ‖C‖ ≤ Real.sqrt ((∏ i, m*b i^2 : ℕ) : ℝ)) (c : Plan K) (d : ℝ) :
    ‖outer (spacing P (Fintype.card ι)) c d C‖ ≤ (2:ℝ)^((P:ℝ)/20) := by
  refine (outer_norm (spacing_pos h.dim h.big) c d C).trans ?_
  apply le_trans (mul_le_mul (volume_bound h c) (hc.trans (scalar_bound h hb))
    (norm_nonneg _) (by positivity))
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) P])

def allowance (P : ℕ) := (2:ℝ)^((P:ℝ)/20) * (2 * (2:ℝ)^(-(P:ℝ)))

lemma total_allowance (h : Budget n p r B m P) :
    (2:ℝ)^((P:ℝ)/5) * allowance P < (2:ℝ)^(-(p:ℝ)-5) := by
  have ht : (0:ℝ)<2 := by norm_num
  rw [allowance,show 2 * (2:ℝ)^(-(P:ℝ)) = (2:ℝ)^(1 + -(P:ℝ)) by
    rw [Real.rpow_add ht,Real.rpow_one],← Real.rpow_add ht,← Real.rpow_add ht]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    (by linarith [h.lower.2.2,Nat.cast_nonneg (α:=ℝ) p])

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing MeasureTheory
open scoped BigOperators Real

/-! ## The complete chain for one fixed plan -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Supplied reduction data. The only lattice hypothesis beyond an actual
chain of elementary steps is a reduced triangular Gram representation of
the imaginary part of its final period. -/
structure FinalBasis (A : Matrix (Axis ι) (Axis ι) ℤ) (m : ℕ) (b : Axis ι → ℕ)
    {K : Axis ι → ℕ} (c : Plan K) where
  k : ℕ
  T : Full ι
  M : Full ι
  N : Full ι
  chain : Chain (initial A m b (codes c)) k T M N
  reduced : Reduced T

variable {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
  {a : Axis ι → ℤ} {b K : Axis ι → ℕ} {c : Plan K} {l : Axis ι → ℝ}

structure Run (R : FinalBasis A m b c) where
  C : ℂ
  F : State (Axis ι) → State (Axis ι)
  valid : Transport (initial A m b (codes c)) R.T R.M R.N C F
  norm : ‖C‖ ≤ Real.sqrt ((∏ i, m*b i^2 : ℕ) : ℝ)
  steps : 2^R.k ≤ (∏ i, m*b i^2)^2

theorem run_exists (R : FinalBasis A m b c) (hs : Aᵀ=A) (hm : 0 < m)
    (hb : ∀ i, 0 < b i) : Nonempty (Run R) := by
  obtain ⟨C,F,h,hc,hk⟩ := initial_transport A hs m b (codes c) hm hb (codes_pos c) R.chain
  exact ⟨⟨C,F,h,hc,hk⟩⟩

namespace Run
variable {R : FinalBasis A m b c}

/-- One parameter map and one scalar act on every rectangle for this plan. -/
def states (r : Run R) (a : Axis ι → ℤ) (l : Axis ι → ℝ) (Δ : ℝ)
    (v : Indices (Axis ι)) (x : Input (Axis ι)) : State (Axis ι) :=
  r.F (startState (initial A m b (codes c)) l (centers a b Δ c v x))

theorem region (r : Run R) (a : Axis ι → ℤ) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    {v : Indices (Axis ι)} (hv : v ∈ rectangles P c) :
    let Δ := spacing P (Fintype.card (Axis ι))
    Region R.T (r.states a l Δ v) (fineAxis Δ c v true) (fineAxis Δ c v false) P := by
  let Δ := spacing P (Fintype.card (Axis ι))
  have hΔ : QReal Δ := QReal.nat _
  apply r.valid.region R.chain (initial_symm _ hs _ _ _) (initial_pos _ _ _ _ hb (codes_pos c))
    (initial_rational _ _ _ _) hl (centers_affine a b hΔ c v) (fine_affine hΔ c v true)
    (fine_affine hΔ c v false)
  · intro x hx
    exact le_trans (start_movement A m a hb h.dim h.big c v hx)
      (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  · intro x hx
    exact fine_bound h.dim h.big hv hx

theorem pointwise (r : Run R) (hs : Aᵀ=A) (a : Axis ι → ℤ) (l : Axis ι → ℝ)
    (d Δ : ℝ) (v : Indices (Axis ι)) (x : Input (Axis ι)) :
    (amplitude c (param Δ c v x):ℂ) *
      Smoothing.theta (left a) (lengthReal b) c (character A m l d) (param Δ c v x) =
      ((densityFactor c:ℂ) * ThetaPoisson.E d * r.C) *
      regionSum R.T (r.states a l Δ v) (fineAxis Δ c v true) (fineAxis Δ c v false) x := by
  rw [amplitude_eq,Complex.ofReal_mul,theta_start,r.valid.series (initial_symm _ hs _ _ _)]
  simp only [regionSum,site,tsum_mul_left,states]
  ring

theorem kept_eq (r : Run R) (hs : Aᵀ=A) (a : Axis ι → ℤ)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (l : Axis ι → ℝ) (d : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {v : Indices (Axis ι)} (hv : Valid c v) :
    kept (left a) (lengthReal b) c (character A m l d) (rectangle Δ c v) =
      outer Δ c d r.C *
      regionIntegral R.T (r.states a l Δ v) (fineAxis Δ c v true) (fineAxis Δ c v false) := by
  have hi := theta_integrable (left a) (lengthReal b) c (character A m l d) (B:=(B:ℝ))
    (fun i => by unfold lengthReal; exact_mod_cast hb i)
    (fun i => by unfold lengthReal; exact_mod_cast hB i)
    (fun y => (character_norm _ _ _ _ _).le)
  rw [kept,rectangle_integral hΔ hv hi]
  simp_rw [r.pointwise hs]
  have he := integral_const_mul (μ:=volume.restrict (Set.Icc (0:Input (Axis ι)) 1))
    ((densityFactor c:ℂ) * ThetaPoisson.E d * r.C)
    (regionSum R.T (r.states a l Δ v) (fineAxis Δ c v true) (fineAxis Δ c v false))
  erw [he]
  rw [regionIntegral,outer]
  simp only [mul_assoc]

end Run
end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## A finite output for every retained rectangle -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
  {a : Axis ι → ℤ} {b K : Axis ι → ℕ} {c : Plan K} {l : Axis ι → ℝ}
  {R : FinalBasis A m b c} {v : Indices (Axis ι)}

/-- Data for one rectangle. Each scalar is certified by modular recovery.
Only values on the finite search set enter the result. -/
structure Cell (r : Run R) (n p P B : ℕ) (a : Axis ι → ℤ) (l : Axis ι → ℝ)
    (v : Indices (Axis ι)) where
  sites : Finset (Axis ι → ℤ)
  z : (Axis ι → ℤ) → ℂ
  search : let Δ := spacing P (Fintype.card (Axis ι))
           Search R.T (r.states a l Δ v 0) n p B m P sites
  retained : let Δ := spacing P (Fintype.card (Axis ι))
             ∀ y ∈ sites, ell R.T (r.states a l Δ v 0) y ≤ 70^2*(P:ℝ)
  modular : let Δ := spacing P (Fintype.card (Axis ι))
            ∀ y ∈ sites, Certificate (siteExponent R.T (r.states a l Δ v)
              (fineAxis Δ c v true) (fineAxis Δ c v false) y)
              (piApprox P) P (2^22*P) (1/2^(50*P)) (z y)

variable {r : Run R}

def Cell.value (s : Cell r n p P B a l v) (d : ℝ) : ℂ :=
  let Δ := spacing P (Fintype.card (Axis ι))
  outer Δ c d r.C * recovered R.T (r.states a l Δ v 0) s.sites s.z

def exactCell (P : ℕ) (A : Matrix (Axis ι) (Axis ι) ℤ) (m : ℕ)
    (a : Axis ι → ℤ) (b : Axis ι → ℕ) (l : Axis ι → ℝ)
    (d : ℝ) (c : Plan K) (v : Indices (Axis ι)) : ℂ :=
  kept (left a) (lengthReal b) c (character A m l d)
    (rectangle (spacing P (Fintype.card (Axis ι))) c v)

theorem Run.cell (r : Run R) (a : Axis ι → ℤ) (hs : Aᵀ=A)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (hv : v ∈ rectangles P c) :
    ∃ s : Cell r n p P B a l v, ∀ d : ℝ,
      ‖exactCell P A m a b l d c v - s.value d‖ ≤ allowance P := by
  obtain ⟨S,z,hS,hz,he⟩ :=
    (r.region a hs hb hl h hv).certified R.reduced h (N:=2^22*P) le_rfl
  refine ⟨⟨S,z,hS,fun y hy => (hz y hy).1,fun y hy => (hz y hy).2⟩,fun d => ?_⟩
  rw [exactCell,r.kept_eq hs a hb hB l d (spacing_pos h.dim h.big) (valid_of_mem hv)]
  dsimp only [Cell.value]
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (factor_bound h hB r.norm c d) he (norm_nonneg _) (by positivity)

/-- The list of runs and cells, with a single transformation map shared
across every retained rectangle of a plan. -/
structure Data (n p P B : ℕ) (a : Axis ι → ℤ) (l : Axis ι → ℝ)
    (D : ∀ c : Plan (depth P b), FinalBasis A m b c) where
  run : ∀ c, Run (D c)
  cell : ∀ (c : Plan (depth P b)) (v : ↥(rectangles P c)),
    Cell (run c) n p P B a l v.1

variable {D : ∀ c : Plan (depth P b), FinalBasis A m b c}

def Data.value (w : Data n p P B a l D) (d : ℝ) : ℂ :=
  ∑ c : Plan (depth P b), ∑ v ∈ (rectangles P c).attach, (w.cell c v).value d

def Data.Accurate (w : Data n p P B a l D) : Prop :=
  ∀ (c : Plan (depth P b)) (v : ↥(rectangles P c)) (d : ℝ),
    ‖exactCell P A m a b l d c v.1 - (w.cell c v).value d‖ ≤ allowance P

theorem build (D : ∀ c : Plan (depth P b), FinalBasis A m b c)
    (a : Axis ι → ℤ) (hs : Aᵀ=A) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, b i ≤ B) (hl : ∀ i, QReal (l i))
    (h : Budget n p (Fintype.card (Axis ι)) B m P) :
    ∃ w : Data n p P B a l D, w.Accurate := by
  have hm : 0 < m := by exact_mod_cast h.denom
  let runs := fun c => Classical.choice (run_exists (D c) hs hm hb)
  choose cells hc using fun (c : Plan (depth P b)) (v : ↥(rectangles P c)) =>
    (runs c).cell a hs hb hB hl h v.2
  exact ⟨⟨runs,cells⟩,hc⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Reassembling the original finite box -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
  {a : Axis ι → ℤ} {b : Axis ι → ℕ} {l : Axis ι → ℝ}
  {D : ∀ c : Plan (depth P b), FinalBasis A m b c}

def groups (P : ℕ) (b : Axis ι → ℕ) :=
  ∑ c : Plan (depth P b), (rectangles P c).card

omit [Fintype ι] [DecidableEq ι] in
lemma sum_error {α : Type*} (S : Finset α) (f g : α → ℂ) (C : ℝ)
    (h : ∀ i ∈ S, ‖f i - g i‖ ≤ C) :
    ‖(∑ i ∈ S, f i) - ∑ i ∈ S, g i‖ ≤ (S.card:ℝ)*C := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

theorem Data.integral_error {w : Data n p P B a l D} (hw : w.Accurate) (d : ℝ) :
    ‖approximation P a b (character A m l d) - w.value d‖ ≤ (groups P b:ℝ)*allowance P := by
  have hc (c : Plan (depth P b)) :
      ‖(∑ v ∈ rectangles P c, exactCell P A m a b l d c v) -
        ∑ v ∈ (rectangles P c).attach, (w.cell c v).value d‖ ≤
      ((rectangles P c).card:ℝ)*allowance P := by
    have h := sum_error (rectangles P c).attach
      (fun v => exactCell P A m a b l d c v.1) (fun v => (w.cell c v).value d)
      (allowance P) (fun v _ => hw c v d)
    rw [Finset.sum_attach,Finset.card_attach] at h
    exact h
  rw [approximation,Data.value,← Finset.sum_sub_distrib,groups,Nat.cast_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => hc c))

theorem error_budget (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (a : Axis ι → ℤ) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (l : Axis ι → ℝ) (d : ℝ) :
    (groups P b:ℝ) < (2:ℝ)^((P:ℝ)/5) ∧
    ‖(∑ y ∈ box a b, character A m l d y) - approximation P a b (character A m l d)‖ <
      (2:ℝ)^(-(p:ℝ)-5) := by
  have hB' : 0 < B := by
    have : 2 ≤ B := by exact_mod_cast h.sides
    omega
  exact box_precision h.dim (by exact_mod_cast h.p_pos) h.lower.2.2 h.lower.1 hB'
    h.log (log_side h) a b hb hB _ (fun y => (character_norm _ _ _ _ y).le)

theorem Data.box_error {w : Data n p P B a l D} (hw : w.Accurate)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) (d : ℝ) :
    ‖(∑ y ∈ box a b, character A m l d y) - w.value d‖ < (2:ℝ)^(-(p:ℝ)-4) := by
  obtain ⟨hg,hs⟩ := error_budget h a hb hB A l d
  have ht := (Data.integral_error hw d).trans_lt
    ((mul_le_mul_of_nonneg_right hg.le (show 0 ≤ allowance P by unfold allowance; positivity))
      |>.trans_lt (total_allowance h))
  rw [← dist_eq_norm_sub] at hs ht ⊢
  apply (dist_triangle _ _ _).trans_lt
  have hh : (2:ℝ)^(-(p:ℝ)-5) + 2^(-(p:ℝ)-5) = (2:ℝ)^(-(p:ℝ)-4) := by
    rw [← two_mul,show -(p:ℝ)-4=1+(-(p:ℝ)-5) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_one]
  exact (add_lt_add hs ht).trans_eq hh

/-- The original finite integral-box sum, including a free additive constant
phase. The output after all smoothing, Poisson, enumeration and moment
steps has error less than 2^(-p-4). It uses exact outer scalar factors. -/
theorem certified_box {n p B m : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (l : Axis ι → ℝ) (hl : ∀ i, QReal (l i)) :
    let r := Fintype.card (Axis ι)
    let P := precision n p r B m
    ∀ D : ∀ c : Plan (depth P b), FinalBasis A m b c,
    (groups P b:ℝ) < (2:ℝ)^((P:ℝ)/5) ∧
    ∃ w : Data n p P B a l D, w.Accurate ∧
      ∀ d : ℝ, ‖(∑ y ∈ box a b, character A m l d y) - w.value d‖ < (2:ℝ)^(-(p:ℝ)-4) := by
  have hr : 0 < Fintype.card (Axis ι) := Fintype.card_pos
  have h := precision_spec hn hp hr hB hm
  intro r P D
  obtain ⟨w,hw⟩ := build D a hs hb hb' hl h
  exact ⟨(error_budget h a hb hb' A l 0).1,w,hw,Data.box_error hw h hb hb'⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing MeasureTheory
open scoped BigOperators Real

/-! ## Error from approximating the exterior factors and rounding products -/

/-- Mathematical specification of dyadic encoding, with one extra bit
for passing from coordinatewise to complex absolute error. -/
def encode (P : ℕ) (z : ℂ) : GaussianInt :=
  ⟨⌊(2:ℝ)^(P+1)*z.re⌋,⌊(2:ℝ)^(P+1)*z.im⌋⟩

def decode (P : ℕ) (z : GaussianInt) : ℂ :=
  GaussianInt.toComplex z / (2:ℂ)^(P+1)

def rounded (P : ℕ) (z : ℂ) : ℂ := decode P (encode P z)

lemma decode_sum {α : Type*} (P : ℕ) (s : Finset α) (f : α → GaussianInt) :
    decode P (∑ i ∈ s, f i) = ∑ i ∈ s, decode P (f i) := by
  simp only [decode,map_sum,Finset.sum_div]

lemma encode_error (P : ℕ) (z : ℂ) :
    ‖z - rounded P z‖ ≤ (2:ℝ)^(-(P:ℝ)) := by
  let t := (2:ℝ)^(P+1)
  have ht : 0 < t := by unfold t; positivity
  have h (r : ℝ) : |r - (⌊t*r⌋:ℝ)/t| ≤ 1/t := by
    have hl := (div_le_iff₀ ht).mpr
      (show (⌊t*r⌋:ℝ) ≤ r*t by simpa [mul_comm] using Int.floor_le (t*r))
    rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add,← add_div,le_div_iff₀ ht]
    linarith [Int.lt_floor_add_one (t*r)]
  have hz : rounded P z = ((⌊t*z.re⌋:ℝ)/t:ℝ) + ((⌊t*z.im⌋:ℝ)/t:ℝ) * Complex.I := by
    change ((⟨⌊t*z.re⌋,⌊t*z.im⌋⟩ : GaussianInt) : ℂ) / (2:ℂ)^(P+1) = _
    rw [GaussianInt.toComplex_def']
    simp only [t,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    ring
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hz,Complex.sub_re,Complex.sub_im]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    Complex.add_im,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  apply le_trans (add_le_add (h z.re) (h z.im))
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,← add_div]
  unfold t
  rw [pow_succ]
  exact le_of_eq (by field_simp; ring)

theorem certified_gaussian {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → ℝ) → ℂ} {P N : ℕ} {y : ℂ} {r : ℚ} {δ : ℝ}
    (h : Certificate f r P N δ y) : y ∈ Moment.gaussianRationals := by
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_,rfl,_,_,_⟩ := h
  exact Moment.gaussianRationals.div_mem
    (show GaussianInt.toComplex w ∈ Moment.gaussianRationals from ⟨1,by decide,w,by simp⟩)
    (natCast_mem _ _)

lemma integral_bound {ι α ξ : Type*} [Fintype ι] [Fintype α] [Fintype ξ]
    {T : Matrix ι ι ℂ} (hp : Pos T)
    (q : (α → ℝ) → State ι) (t u : (α → ℝ) → ξ → ℝ) (y : ι → ℤ) :
    ‖trueIntegral (siteExponent T q t u y)‖ ≤ 1 := by
  have hv : volume (Set.Icc (0:α → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  have hm : volume (Set.Icc (0:α → ℝ) 1) < ⊤ := by simp [hv]
  have hb (x : α → ℝ) (_ : x ∈ Set.Icc 0 1) :
      ‖Complex.exp (π * siteExponent T q t u y x)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.re_ofReal_mul,
      siteExponent,exponent_re]
    apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
    have hl : 0 ≤ ell T (q x) y := hp.nonneg _
    linarith [fine_nonneg (t x) (u x)]
  simpa only [trueIntegral,Measure.real,hv,ENNReal.toReal_one,mul_one] using
    norm_setIntegral_le_of_norm_le_const hm hb

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

lemma scaled_error {P : ℕ} {x y z : ℂ}
    (hy : ‖x-y‖ ≤ (2:ℝ)^(-((P+1:ℕ):ℝ))) (hz : ‖z‖ ≤ 2) :
    ‖x*z - rounded P (y*z)‖ ≤ 2*(2:ℝ)^(-(P:ℝ)) := by
  have h₁ : ‖x*z - y*z‖ ≤ (2:ℝ)^(-(P:ℝ)) := by
    rw [← sub_mul,norm_mul]
    apply (mul_le_mul hy hz (norm_nonneg _) (by positivity)).trans
    rw [Nat.cast_add,Nat.cast_one,neg_add,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_neg_one, mul_assoc]
    norm_num
  have h₂ := encode_error P (y*z)
  rw [← dist_eq_norm_sub] at h₁ h₂ ⊢
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add h₁ h₂)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
  {a : Axis ι → ℤ} {b K : Axis ι → ℕ} {c : Plan K} {l : Axis ι → ℝ}
  {R : FinalBasis A m b c} {v : Indices (Axis ι)} {r : Run R}

namespace Cell

theorem z_norm (s : Cell r n p P B a l v) (hp : 0 < P)
    {y : Axis ι → ℤ} (hy : y ∈ s.sites) : ‖s.z y‖ ≤ 2 := by
  have h₁ := (s.modular y hy).dyadic_error hp
  have h₂ : (1:ℝ)/2^(19*P) ≤ 1 :=
    (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have h₃ := h₁.trans h₂
  let Δ := spacing P (Fintype.card (Axis ι))
  have h₄ := integral_bound r.valid.pos (r.states a l Δ v)
    (fineAxis Δ c v true) (fineAxis Δ c v false) y
  rw [norm_sub_rev] at h₃
  apply (norm_le_norm_sub_add _ _).trans
  exact (add_le_add h₃ h₄).trans (by norm_num)

def coefficient (_s : Cell r n p P B a l v) (d : ℝ) (y : Axis ι → ℤ) : ℂ :=
  let Δ := spacing P (Fintype.card (Axis ι))
  outer Δ c d r.C * ThetaPoisson.E (angle R.T (r.states a l Δ v 0) y)

theorem coefficient_norm (s : Cell r n p P B a l v)
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (hb : ∀ i, b i ≤ B)
    (d : ℝ) (y : Axis ι → ℤ) : ‖s.coefficient d y‖ ≤ (2:ℝ)^((P:ℝ)/20) := by
  dsimp only [coefficient]
  rw [norm_mul,E_real,Duplication.wave_norm,mul_one]
  exact factor_bound h hb r.norm c d

def ValidFactors (s : Cell r n p P B a l v) (d : ℝ) (f : (Axis ι → ℤ) → ℂ) : Prop :=
  ∀ y ∈ s.sites, ‖s.coefficient d y - f y‖ ≤ (2:ℝ)^(-((P+1:ℕ):ℝ))

/-- Retain a common power-of-two denominator in the final summation. -/
def numerator (s : Cell r n p P B a l v) (f : (Axis ι → ℤ) → ℂ) : GaussianInt :=
  ∑ y ∈ s.sites, encode P (f y * s.z y)

theorem error (s : Cell r n p P B a l v) (hp : 0 < P)
    {d : ℝ} {f : (Axis ι → ℤ) → ℂ} (hf : s.ValidFactors d f) :
    ‖s.value d - decode P (s.numerator f)‖ ≤ allowance P := by
  have he : s.value d = ∑ y ∈ s.sites, s.coefficient d y * s.z y := by
    simp only [value,recovered,coefficient,Finset.mul_sum,mul_assoc]
  rw [he,numerator,decode_sum]
  apply le_trans (sum_error _ _ _ (2*(2:ℝ)^(-(P:ℝ)))
    (fun y hy => scaled_error (hf y hy) (s.z_norm hp hy)))
  exact mul_le_mul_of_nonneg_right s.search.count.le (by positivity)

end Cell

abbrev Factors (P : ℕ) (b : Axis ι → ℕ) := ∀ c : Plan (depth P b),
  ↥(rectangles P c) → (Axis ι → ℤ) → ℂ

variable {D : ∀ c : Plan (depth P b), FinalBasis A m b c}

namespace Data

def ValidFactors (w : Data n p P B a l D) (d : ℝ) (f : Factors P b) : Prop :=
  ∀ c v, (w.cell c v).ValidFactors d (f c v)

def roundFactors (w : Data n p P B a l D) (d : ℝ) : Factors P b :=
  fun c v y => rounded (P+1) ((w.cell c v).coefficient d y)

lemma roundFactors_valid (w : Data n p P B a l D) (d : ℝ) :
    w.ValidFactors d (w.roundFactors d) := fun _ _ _ _ => encode_error _ _

def numerator (w : Data n p P B a l D) (f : Factors P b) : GaussianInt :=
  ∑ c : Plan (depth P b), ∑ v ∈ (rectangles P c).attach, (w.cell c v).numerator (f c v)

theorem rounded_error {w : Data n p P B a l D} (hp : 0 < P)
    {d : ℝ} {f : Factors P b} (hf : w.ValidFactors d f) :
    ‖w.value d - decode P (w.numerator f)‖ ≤ (groups P b:ℝ)*allowance P := by
  have he (c : Plan (depth P b)) := sum_error (rectangles P c).attach
    (fun v => (w.cell c v).value d)
    (fun v => decode P ((w.cell c v).numerator (f c v))) (allowance P)
    (fun v _ => (w.cell c v).error hp (hf c v))
  simp_rw [Finset.card_attach] at he
  simp only [value,numerator,decode_sum]
  rw [← Finset.sum_sub_distrib,groups,Nat.cast_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => he c))

theorem full_error {w : Data n p P B a l D} (hw : w.Accurate)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) {d : ℝ} {f : Factors P b}
    (hf : w.ValidFactors d f) :
    ‖(∑ y ∈ box a b, character A m l d y) - decode P (w.numerator f)‖ <
      (2:ℝ)^(-(p:ℝ)-3) := by
  have h₁ := Data.box_error hw h hb hB d
  have hg := (error_budget h a hb hB A l d).1
  have h₂ := (rounded_error h.pos hf).trans_lt ((mul_le_mul_of_nonneg_right hg.le
    (show 0 ≤ allowance P by unfold allowance; positivity)) |>.trans_lt (total_allowance h))
  have h₃ := h₂.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (by linarith : -(p:ℝ)-5 ≤ -(p:ℝ)-4))
  rw [← dist_eq_norm_sub] at h₁ h₃ ⊢
  apply (dist_triangle _ _ _).trans_lt
  have hh : (2:ℝ)^(-(p:ℝ)-4) + 2^(-(p:ℝ)-4) = (2:ℝ)^(-(p:ℝ)-3) := by
    rw [← two_mul,show -(p:ℝ)-3=1+(-(p:ℝ)-4) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_one]
  exact (add_lt_add h₁ h₃).trans_eq hh

end Data
end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Size of the power-of-two accumulator -/

lemma code_norm {P : ℕ} {w : GaussianInt} {B : ℝ} (h : ‖decode P w‖ ≤ B) :
    ‖GaussianInt.toComplex w‖ ≤ B * (2:ℝ)^(P+1) := by
  rw [decode,norm_div,norm_pow,Complex.norm_ofNat] at h
  exact (div_le_iff₀ (by positivity)).mp h

lemma code_bound {P : ℕ} {x y z : ℂ}
    (hx : ‖x‖ ≤ (2:ℝ)^((P:ℝ)/20))
    (hy : ‖x-y‖ ≤ (2:ℝ)^(-((P+1:ℕ):ℝ))) (hz : ‖z‖ ≤ 2) :
    ‖GaussianInt.toComplex (encode P (y*z))‖ ≤
      4 * (2:ℝ)^((P:ℝ)/20) * (2:ℝ)^(P+1) := by
  apply code_norm
  have h := scaled_error hy hz
  rw [norm_sub_rev] at h
  have hs : (2:ℝ)^(-(P:ℝ)) ≤ (2:ℝ)^((P:ℝ)/20) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  have hp : ‖x*z‖ ≤ (2:ℝ)^((P:ℝ)/20) * 2 := by
    rw [norm_mul]
    exact mul_le_mul hx hz (norm_nonneg _) (by positivity)
  exact (norm_le_norm_sub_add _ (x*z)).trans ((add_le_add h hp).trans (by linarith))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix (Axis ι) (Axis ι) ℤ} {m n p P B : ℕ}
  {a : Axis ι → ℤ} {b K : Axis ι → ℕ} {c : Plan K} {l : Axis ι → ℝ}
  {R : FinalBasis A m b c} {v : Indices (Axis ι)} {r : Run R}

def Cell.totalNorm (s : Cell r n p P B a l v) (f : (Axis ι → ℤ) → ℂ) : ℝ :=
  ∑ y ∈ s.sites, ‖GaussianInt.toComplex (encode P (f y * s.z y))‖

lemma Cell.totalNorm_bound (s : Cell r n p P B a l v)
    (h : Budget n p (Fintype.card (Axis ι)) B m P) (hb : ∀ i, b i ≤ B)
    {d : ℝ} {f : (Axis ι → ℤ) → ℂ} (hf : s.ValidFactors d f) :
    s.totalNorm f ≤ (2:ℝ)^((P:ℝ)/20) * (4 * (2:ℝ)^((P:ℝ)/20) * (2:ℝ)^(P+1)) := by
  apply le_trans (Finset.sum_le_sum (fun y hy =>
    code_bound (s.coefficient_norm h hb d y) (hf y hy) (s.z_norm h.pos hy)))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right s.search.count.le (by positivity)

variable {D : ∀ c : Plan (depth P b), FinalBasis A m b c}

namespace Data

/-- Sum of absolute values of all integer contributions. It bounds every
partial sum, independently of the traversal order. -/
def totalNorm (w : Data n p P B a l D) (f : Factors P b) : ℝ :=
  ∑ c : Plan (depth P b), ∑ v ∈ (rectangles P c).attach, (w.cell c v).totalNorm (f c v)

lemma numerator_norm (w : Data n p P B a l D) (f : Factors P b) :
    ‖GaussianInt.toComplex (w.numerator f)‖ ≤ w.totalNorm f := by
  simp only [numerator,Cell.numerator,map_sum,totalNorm,Cell.totalNorm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => norm_sum_le _ _))

theorem totalNorm_bound {w : Data n p P B a l D}
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) {d : ℝ} {f : Factors P b}
    (hf : w.ValidFactors d f) : w.totalNorm f ≤ (2:ℝ)^(2*P+3) := by
  let L := (2:ℝ)^((P:ℝ)/20) * (4 * (2:ℝ)^((P:ℝ)/20) * (2:ℝ)^(P+1))
  have hsum : w.totalNorm f ≤ (groups P b:ℝ)*L := by
    rw [totalNorm,groups,Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro c _
    apply (Finset.sum_le_sum (fun v _ =>
      (w.cell c v).totalNorm_bound h hB (hf c v))).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_attach]
  have hg := (error_budget h a hb hB A l d).1
  apply hsum.trans
  apply le_trans (mul_le_mul_of_nonneg_right hg.le (show 0 ≤ L by unfold L; positivity))
  have ht : (0:ℝ)<2 := by norm_num
  unfold L
  rw [← Real.rpow_natCast 2 (P+1),← Real.rpow_natCast 2 (2*P+3),
    show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,
    ← Real.rpow_add ht,← Real.rpow_add ht,← Real.rpow_add ht,← Real.rpow_add ht]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) P]

end Data

/-- Complete analytic error statement with a dyadic output. A single set
of transformations and moment coefficients works for all constant terms.
The outer approximations can come from any source satisfying the displayed
accuracy condition. The last conjunct gives one mathematical choice. -/
theorem dyadic_box {n p B m : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (l : Axis ι → ℝ) (hl : ∀ i, QReal (l i)) :
    let r := Fintype.card (Axis ι)
    let P := precision n p r B m
    ∀ D : ∀ c : Plan (depth P b), FinalBasis A m b c,
    (groups P b:ℝ) < (2:ℝ)^((P:ℝ)/5) ∧
    ∃ w : Data n p P B a l D, w.Accurate ∧
      (∀ (d : ℝ) (f : Factors P b), w.ValidFactors d f →
        w.totalNorm f ≤ (2:ℝ)^(2*P+3) ∧
        ‖(∑ y ∈ box a b, character A m l d y) - decode P (w.numerator f)‖ <
          (2:ℝ)^(-(p:ℝ)-3)) ∧
      (∀ d, w.ValidFactors d (w.roundFactors d)) := by
  intro r P D
  have h := precision_spec hn hp (Fintype.card_pos (α:=Axis ι)) hB hm
  obtain ⟨hg,w,hw,_⟩ := certified_box hn hp hB hm a b hb hb' A hs l hl D
  exact ⟨hg,w,hw,fun _ _ hf => ⟨Data.totalNorm_bound h hb hb' hf,
    Data.full_error hw h hb hb' hf⟩,w.roundFactors_valid⟩

end BinaryEC.ThetaBox
