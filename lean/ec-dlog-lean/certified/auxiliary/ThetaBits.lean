import ThetaHeights

/-!
# Polynomial bit bounds for the matrices of the theta reduction

The exponents `operandBits`, `columnBits`, and `periodBits` are built from
natural constants, addition and multiplication in r, P and I. Here r is
the dimension, P the precision budget and 2^I bounds the absolute values
of the integral phase numerator entries. The inequalities include their
endpoints, so an extra bit may be needed to store a power of two itself.

* `Visit.heights`, `Visit.basis_bits` and `Visit.shift_bits` apply to every
  prefix of the prescribed reduction order from `ThetaHeights`.
* `MatrixData.integral` controls M and N after clearing their common
  column denominators. `MatrixData.shared` reconstructs T using the
  adjugate and the squared norm of the cleared determinant. It bounds
  a simultaneous positive denominator and all Gaussian numerators.
  `Shared.real` and `Shared.imag` bound the reduced fractions as well.
* `dyadic_box_with_heights` supplies a single choice of reductions
  satisfying the geometric estimates, the integer search and moment
  certificates, and the dyadic error bound.

These are mathematical height bounds for reduction matrices. They do
not count the operations of an HKZ algorithm, or establish the running
time and space of the whole box procedure.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Explicit exponents for powers of two -/

/-- The real nonnegative quantity fits the supplied binary magnitude bound.
Here the endpoint 2^H is included. -/
def Fits (x : ℝ) (H : ℕ) : Prop := 0 ≤ x ∧ x ≤ (2:ℝ)^H

namespace Fits
variable {x y : ℝ} {a b : ℕ}

lemma one : Fits 1 0 := ⟨zero_le_one,by norm_num⟩
lemma pow_two (j : ℕ) : Fits ((2:ℝ)^j) j := ⟨by positivity,le_rfl⟩
lemma nat (n : ℕ) : Fits (n:ℝ) n :=
  ⟨Nat.cast_nonneg _,by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le⟩

lemma mono (hx : Fits x a) (he : a ≤ b) : Fits x b :=
  ⟨hx.1,hx.2.trans (pow_le_pow_right₀ (by norm_num) he)⟩

lemma smaller (hx : Fits x a) (hy : 0 ≤ y) (h : y ≤ x) : Fits y a := ⟨hy,h.trans hx.2⟩

lemma mul (hx : Fits x a) (hy : Fits y b) : Fits (x*y) (a+b) :=
  ⟨mul_nonneg hx.1 hy.1,by rw [pow_add]; exact mul_le_mul hx.2 hy.2 hy.1 (by positivity)⟩

lemma pow (hx : Fits x a) (j : ℕ) : Fits (x^j) (a*j) :=
  ⟨pow_nonneg hx.1 _,by rw [pow_mul];exact pow_le_pow_left₀ hx.1 hx.2 _⟩

lemma maximum (hx : Fits x a) (hy : Fits y b) : Fits (max x y) (a+b) :=
  ⟨hx.1.trans (le_max_left _ _),max_le (hx.mono (Nat.le_add_right _ _)).2
    (hy.mono (Nat.le_add_left _ _)).2⟩

lemma add (hx : Fits x a) (hy : Fits y b) : Fits (x+y) (a+b+1) := by
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [pow_succ]
  have h := (hx.maximum hy).2
  linarith [(le_max_left x y).trans h,(le_max_right x y).trans h]

lemma factorial (r : ℕ) : Fits (r.factorial:ℝ) (r*r) :=
  ((nat r).pow r).smaller (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le_pow r)

lemma determinant (r : ℕ) (hx : Fits x a) :
    Fits (detHeight r x) (r*r+a*r) := (factorial r).mul (hx.pow r)

end Fits

/-- Expanded through named subexpressions, this is a polynomial in r,
the initial scale exponent h, and the initial period exponent s. -/
def envelopeBits (r h s : ℕ) : ℕ :=
  let frame := r + (h*3 + (r+h*3)*r)
  let center := 0+frame+1
  let step := center+(center*2+h*3)+1
  let ready := s+step
  let inv := h+(r*r+ready*r)
  let change := center+inv+1
  let changed := r+(r+change+ready)+change
  ready+(inv+(change+((r*r+change*r)+(0+changed+1))))

theorem envelope_fits (r : ℕ) {R L : ℝ} {H S : ℕ} (hR : Fits R H) (hL : Fits L S) :
    Fits (envelope r R L) (envelopeBits r H S) := by
  have hr := Fits.nat r
  have hB := hR.pow 3
  have hh := (Fits.pow_two r).mul hB
  have hf := hr.mul (hB.mul (hh.pow r))
  have hc := Fits.one.add hf
  have hs := hc.add ((hc.pow 2).mul hB)
  have hu := hL.maximum hs
  have hi := hR.mul (hu.determinant r)
  have hv := hc.add hi
  have hw := (hr.mul ((hr.mul hv).mul hu)).mul hv
  exact hu.maximum (hi.maximum (hv.maximum ((hv.determinant r).maximum (Fits.one.add hw))))

theorem accumulation_fits (r : ℕ) {Q : ℝ} {q j k : ℕ} (hq : Fits Q q) (hj : j ≤ k) :
    Fits (accumulation r Q j) (q+(0+(r+q)+1)*k) := by
  have he := Fits.one.add ((Fits.nat r).mul hq)
  exact (hq.mul (he.pow j)).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)

variable {ι : Type*} [Fintype ι] {P n p B m : ℕ} {b : ι → ℕ}

omit [Fintype ι] in
lemma code_le {J : ℕ} (c : Tag J) : widthCode c ≤ 2^J := by
  cases c with
  | none => exact Nat.one_le_pow J 2 (by decide)
  | some z =>
    rcases z with ⟨k,i,j⟩
    exact Nat.pow_le_pow_right (by decide) k.isLt

lemma codes_le (h : Budget n p (Fintype.card ι) B m P) (hb : ∀ i, b i ≤ B)
    (c : Plan (depth P b)) (i : ι) : codes c i ≤ 2^P := by
  have hB : 0 < B := by
    have h' : 2 ≤ B := by exact_mod_cast h.sides
    omega
  have hj := maxLevel_le_precision h.dim h.lower.1 hB h.log (log_side h) b hb
  exact (code_le (c i)).trans (Nat.pow_le_pow_right (by decide) ((levels_le_max P b i).trans hj))

lemma denominator_fits (h : Budget n p (Fintype.card ι) B m P) (hb : ∀ i, b i ≤ B) :
    Fits ((∏ i, m*b i^2 : ℕ):ℝ) (P*2) := by
  have hh := scalar_bound h hb
  have hu : (2:ℝ)^((P:ℝ)/100) ≤ (2:ℝ)^P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [pow_mul]
  exact (Real.sqrt_le_iff.mp (hh.trans hu)).2

def scaleBits (r P : ℕ) := P*2+(P*2)*r

lemma scale_fits (h : Budget n p (Fintype.card ι) B m P) (hb : ∀ i, b i ≤ B)
    (c : Plan (depth P b)) :
    Fits (initialScale m b (codes c)) (scaleBits (Fintype.card ι) P) := by
  apply (denominator_fits h hb).mul
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [Nat.cast_prod,pow_mul,pow_mul]
  have he (i : ι) : ((codes c i^2:ℕ):ℝ) ≤ ((2:ℝ)^P)^2 := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast codes_le h hb c i) _
  simpa only [Finset.prod_const,Finset.card_univ] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Nat.cast_nonneg _) (fun i _ => he i)

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson
open scoped BigOperators Real ComplexConjugate

/-! ## Clearing the shared column denominators and reconstructing T -/

variable {ι : Type*}

/-- Every entry has the same positive denominator. Both the denominator
and the absolute values of the Gaussian integer numerators are ≤ 2^H. -/
def Shared (V : Matrix ι ι ℂ) (H : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^H ∧ ∀ i j,
    Gaussian ((d:ℂ)*V i j) ∧ ‖(d:ℂ)*V i j‖ ≤ (2:ℝ)^H

def IntegralMatrix (V : Matrix ι ι ℂ) : Prop := ∀ i j, Gaussian (V i j)

lemma gaussian_conj {z : ℂ} (h : Gaussian z) : Gaussian (conj z) := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a,-b,by rw [Complex.conj_re,ha],by rw [Complex.conj_im,hb,Int.cast_neg]⟩

lemma gaussian_normSq {z : ℂ} (h : Gaussian z) : ∃ d : ℕ, Complex.normSq z = (d:ℝ) := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a.natAbs^2+b.natAbs^2,?_⟩
  rw [Complex.normSq_apply,ha,hb]
  push_cast
  simp only [← Int.cast_natCast (R:=ℝ) a.natAbs,← Int.cast_natCast (R:=ℝ) b.natAbs,
    Int.natCast_natAbs,Int.cast_abs,sq_abs]
  ring

variable [Fintype ι] [DecidableEq ι] {M N T : Matrix ι ι ℂ}

omit [DecidableEq ι] in
lemma IntegralMatrix.mul (hm : IntegralMatrix M) (hn : IntegralMatrix N) :
    IntegralMatrix (M*N) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Gaussian.sum _ _ (fun k => (hm i k).mul (hn k j))

lemma IntegralMatrix.adjugate (hm : IntegralMatrix M) : IntegralMatrix M.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply Gaussian.det
  intro k l
  by_cases hk : k=j
  · subst k
    rw [Matrix.updateRow_self,Pi.single_apply]
    split
    · exact Gaussian.one
    · exact Gaussian.zero
  · rw [Matrix.updateRow_ne hk]
    exact hm k l

lemma multiply_adjugate (he : T*N=M) (hm : IntegralMatrix M) (hn : IntegralMatrix N) :
    IntegralMatrix ((Complex.normSq N.det:ℂ) • T) := by
  have hi := hm.mul hn.adjugate
  have hdet := gaussian_conj (Gaussian.det hn)
  have hh : N.det • T = M * N.adjugate := by
    rw [← he,Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [← Complex.mul_conj,mul_comm, SemigroupAction.mul_smul,hh]
  intro i j
  exact hdet.mul (hi i j)

def inverseBits (r J q : ℕ) := (r*r+J*r)*2+q

theorem recover_shared {J q : ℕ} (he : T*N=M)
    (hm : IntegralMatrix M) (hn : IntegralMatrix N) (hd : N.det ≠ 0)
    (hN : Within N ((2:ℝ)^J)) (hT : Within T ((2:ℝ)^q)) :
    Shared T (inverseBits (Fintype.card ι) J q) := by
  obtain ⟨d,h⟩ := gaussian_normSq (Gaussian.det hn)
  have hpos : 0 < (d:ℝ) := h ▸ Complex.normSq_pos.mpr hd
  have hD := ((Fits.pow_two J).determinant (Fintype.card ι)).smaller (norm_nonneg _) hN.det
  have hb := (hD.pow 2)
  rw [← Complex.normSq_eq_norm_sq,h] at hb
  have hi := multiply_adjugate he hm hn
  rw [h,Complex.ofReal_natCast] at hi
  refine ⟨d,by exact_mod_cast hpos,?_,fun i j => ⟨hi i j,?_⟩⟩
  · exact_mod_cast (hb.mono (Nat.le_add_right _ q)).2
  · rw [norm_mul,Complex.norm_natCast]
    exact (hb.mul ((Fits.pow_two q).smaller (norm_nonneg _) (hT i j))).2

def clear (M : Matrix ι ι ℂ) (d : ι → ℕ) := M * diagonal (fun j => (d j:ℂ))

lemma clear_integral {d : ι → ℕ} (h : Cleared d M) : IntegralMatrix (clear M d) := by
  intro i j
  rw [clear,mul_diagonal]
  exact h i j

lemma clear_height {d : ι → ℕ} (hd : ∀ j, 0 < d j) {K : ℝ}
    (hM : Within M K) :
    Within (clear M d) (K * (↑(∏ i, d i : ℕ):ℝ)) := by
  intro i j
  rw [clear,mul_diagonal,norm_mul,Complex.norm_natCast]
  have hd' : d j ≤ ∏ i, d i := by
    calc
      _ = ∏ i ∈ ({j}:Finset ι), d i := (Finset.prod_singleton _ _).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun i _ => Nat.zero_le _) (fun i _ _ => hd i)
  exact mul_le_mul (hM i j) (by exact_mod_cast hd') (Nat.cast_nonneg _)
    ((norm_nonneg _).trans (hM i j))

theorem cleared_shared {d : ι → ℕ} (hd : ∀ j, 0 < d j)
    {K : ℝ} {I J q : ℕ} (hD : Fits (↑(∏ i, d i : ℕ):ℝ) I)
    (he : T*N=M) (hm : Cleared d M) (hn : Cleared d N) (hdet : N.det ≠ 0)
    (hK : Fits K J) (hN : Within N K) (hT : Within T ((2:ℝ)^q)) :
    Shared T (inverseBits (Fintype.card ι) (J+I) q) := by
  have he' : T * clear N d = clear M d := by rw [clear,clear,← Matrix.mul_assoc,he]
  have hdet' : (clear N d).det ≠ 0 := by
    rw [clear,det_mul,det_diagonal]
    exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr
      (fun i _ => Nat.cast_ne_zero.mpr (hd i).ne'))
  exact recover_shared he' (clear_integral hm) (clear_integral hn) hdet'
    ((clear_height hd hN).mono (hK.mul hD).2) hT

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Polynomial height parameters for every reachable matrix -/

def updateBits (r q W : ℕ) : ℕ := q + (0+(r+q)+1)*(2*W+2)

def operandBits (r P I : ℕ) : ℕ :=
  envelopeBits r (scaleBits r P) (I+scaleBits r P+1)

def columnBits (r P I : ℕ) : ℕ :=
  updateBits r (operandBits r P I) (4*P) + scaleBits r P

def periodBits (r P I : ℕ) : ℕ :=
  inverseBits r (columnBits r P I) (operandBits r P I)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T₀ T M N : Full ι} {stage : Stage} {k : ℕ} {R L : ℝ}

/-- Norm bounds on all stored matrices, plus bounds for the actual
column-cleared operands and the reconstructed period. -/
structure MatrixData (T M N : Full ι) (q j h W : ℕ) : Prop where
  period : Within T ((2:ℝ)^q)
  inverse : Within (imPart T)⁻¹ ((2:ℝ)^q)
  numerator : Within M ((2:ℝ)^(updateBits (Fintype.card (Axis ι)) q W))
  denominator : Within N ((2:ℝ)^(updateBits (Fintype.card (Axis ι)) q W))
  integral : ∃ d : Axis ι → ℕ, (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ) ≤ 2^h) ∧
    IntegralMatrix (clear M d) ∧ IntegralMatrix (clear N d) ∧
    Within (clear M d) ((2:ℝ)^j) ∧ Within (clear N d) ((2:ℝ)^j)
  shared : Shared T (inverseBits (Fintype.card (Axis ι)) j q)

lemma Seed.represents (h₀ : Seed T₀ R) (hc : Chain T₀ k T M N) :
    ∃ d : Axis ι → ℕ, (∀ i, 0 < d i) ∧ ((∏ i, d i : ℕ):ℝ) ≤ R ∧
      Cleared d M ∧ Cleared d N ∧ T*N=M ∧ N.det ≠ 0 := by
  obtain ⟨d,hd,hc₀,hD⟩ := h₀.columns
  have hr := zero_lt_one.trans_le h₀.one
  have hp : 0 < (imPart T₀).det := lt_of_lt_of_le (by positivity) h₀.lower
  have hv := hc.valid h₀.symm hc₀ hp
  have he := gram_determinant T T₀ M N hv.represented hv.skew_eq
  rw [imPart_det h₀.symm,imPart_det hv.symm,← Complex.ofReal_mul,Complex.ofReal_inj] at he
  refine ⟨d,hd,hD,hv.num,hv.den,hv.represented,fun hz => ?_⟩
  rw [hz,map_zero,zero_mul] at he
  exact hp.ne' he

theorem Visit.encode (h : Visit T₀ stage k T M N) (h₀ : Seed T₀ R) (hp : Pos T₀)
    (hi : Within T₀ L) {H S W : ℕ} (hr : Fits R H) (hl : Fits L S) (hk : k ≤ W) :
    let r := Fintype.card (Axis ι)
    let q := envelopeBits r H S
    MatrixData T M N q (updateBits r q W + H) H W := by
  let r := Fintype.card (Axis ι)
  let q := envelopeBits r H S
  let Q := envelope r R L
  let K := accumulation r Q (updates k stage)
  have hQ : Fits Q q := envelope_fits r hr hl
  have hj : updates k stage ≤ 2*W+2 := by cases stage <;> simp only [updates] <;> omega
  have hK : Fits K (updateBits r q W) := accumulation_fits r hQ hj
  obtain ⟨d,hd,hD,hm,hn,he,hdet⟩ := h₀.represents h.chain
  have hD' := hr.smaller (Nat.cast_nonneg _) hD
  obtain ⟨hM,hN⟩ := h.accumulated h₀ hp hi
  have hT := (h.period_bound h₀ hp hi).mono hQ.2
  exact ⟨hT,(h.inverse_bound h₀ hi).mono ((inverse_le _ _ _).trans hQ.2),
    hM.mono hK.2,hN.mono hK.2,
    ⟨d,hd,by exact_mod_cast hD'.2,clear_integral hm,clear_integral hn,
      (clear_height hd hM).mono (hK.mul hD').2,(clear_height hd hN).mono (hK.mul hD').2⟩,
    cleared_shared hd hD' he hm hn hdet hK hN hT⟩

variable {n p B m I P : ℕ}
    {A : Matrix (Axis ι) (Axis ι) ℤ} {b : Axis ι → ℕ}
    {c : Plan (depth P b)}

lemma steps_polynomial (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (hc : Chain (initial A m b (codes c)) k T M N) : k ≤ 4*P := by
  have hm : 0 < m := by exact_mod_cast h.denom
  have hu := initial_step_count A hs m b (codes c) hm hb (codes_pos c) hc
  have he := ((denominator_fits h hB).pow 2).2
  have hf : (2:ℝ)^k ≤ ((↑(∏ i, m*b i^2 : ℕ):ℝ))^2 := by exact_mod_cast hu
  have hg := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hf.trans he)
  omega

/-- Uniform polynomial bit bounds for every stage of the reduction,
including intermediate matrices before and after recentering.
I is any exponent bounding the integral numerator of the input phase. -/
theorem Visit.heights
    (hv : Visit (initial A m b (codes c)) stage k T M N)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) :
    let r := Fintype.card (Axis ι)
    k ≤ 4*P ∧ MatrixData T M N (operandBits r P I) (columnBits r P I) (scaleBits r P) (4*P) := by
  have hm : 0 < m := by exact_mod_cast h.denom
  have hr := scale_fits h hB c
  have hk := steps_polynomial h hs hb hB hv.chain
  exact ⟨hk,hv.encode (seed_initial A hs hm hb (codes_pos c))
    (initial_pos _ _ _ _ hb (codes_pos c)) (initial_within _ hA hm hb (codes_pos c))
    hr ((Fits.pow_two I).add hr) hk⟩

theorem Visit.basis_bits
    (hv : Visit (initial A m b (codes c)) .ready k T M N)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    {U : Matrix (Axis ι) (Axis ι) ℤ} (hu : IsUnit U.det)
    (hf : SizedFrame ((complexMat U)ᵀ * T * complexMat U)) :
    let q := operandBits (Fintype.card (Axis ι)) P I
    Within (complexMat U) ((2:ℝ)^q) ∧ Within (complexMat U)⁻¹ ((2:ℝ)^q) := by
  have hm : 0 < m := by exact_mod_cast h.denom
  have hr := scale_fits h hB c
  have hQ := envelope_fits (Fintype.card (Axis ι)) hr ((Fits.pow_two I).add hr)
  obtain ⟨hU,hI⟩ := hv.both_bases (seed_initial A hs hm hb (codes_pos c))
    (initial_pos _ _ _ _ hb (codes_pos c)) (initial_within _ hA hm hb (codes_pos c)) hu hf
  exact ⟨hU.mono hQ.2,hI.mono hQ.2⟩

theorem Visit.shift_bits
    (hv : Visit (initial A m b (codes c)) .framed k T M N)
    (h : Budget n p (Fintype.card (Axis ι)) B m P)
    (hs : Aᵀ=A) (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I)
    (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) :
    Within (complexMat (centerMatrix T)) ((2:ℝ)^(operandBits (Fintype.card (Axis ι)) P I)) := by
  have hm : 0 < m := by exact_mod_cast h.denom
  have hr := scale_fits h hB c
  have hQ := envelope_fits (Fintype.card (Axis ι)) hr ((Fits.pow_two I).add hr)
  exact (hv.shift_bound (seed_initial A hs hm hb (codes_pos c))
    (initial_pos _ _ _ _ hb (codes_pos c)) (initial_within _ hA hm hb (codes_pos c))).mono hQ.2

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Reduced rational fractions and the actual box output -/

def FractionBits (x : ℚ) (H : ℕ) : Prop := |x.num| ≤ (2:ℤ)^H ∧ x.den ≤ 2^H

lemma fraction_bits {q : ℚ} {H d : ℕ} {z : ℤ} (hd : 0 < d) (hD : d ≤ 2^H)
    (he : (d:ℝ) * (q:ℝ) = z) (hz : |(z:ℝ)| ≤ (2:ℝ)^H) : FractionBits q H := by
  have hq : q = Rat.divInt z d := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_divInt,Int.cast_natCast,eq_div_iff (by positivity),mul_comm,he]
  have hl : q.den ≤ d := by
    have h := Rat.den_dvd z d
    rw [← hq] at h
    exact Nat.le_of_dvd hd (by exact_mod_cast h)
  have hc : (q.num:ℝ) = (q.den:ℝ) * (q:ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Rat.den_mul_eq_num q)
    simpa only [Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast] using h.symm
  have hs : |(q.num:ℝ)| ≤ (2:ℝ)^H := by
    rw [hc,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hz
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (abs_nonneg _)).trans hz
  exact ⟨by exact_mod_cast hs,hl.trans hD⟩

variable {ι : Type*} {X : Matrix ι ι ℂ} {H : ℕ}

lemma Shared.imag (h : Shared X H) (i j : ι) {x : ℚ} (hx : (x:ℝ) = (X i j).im) :
    FractionBits x H := by
  obtain ⟨d,hd,hD,h⟩ := h
  obtain ⟨⟨a,b,ha,hb⟩,hu⟩ := h i j
  apply fraction_bits (z:=b) hd hD
  · rw [hx]
    simpa [Complex.mul_im] using hb
  · rw [← hb]
    exact (Complex.abs_im_le_norm _).trans hu

lemma Shared.real (h : Shared X H) (i j : ι) {x : ℚ} (hx : (x:ℝ) = (X i j).re) :
    FractionBits x H := by
  obtain ⟨d,hd,hD,h⟩ := h
  obtain ⟨⟨a,b,ha,hb⟩,hu⟩ := h i j
  apply fraction_bits (z:=a) hd hD
  · rw [hx]
    simpa [Complex.mul_re] using ha
  · rw [← ha]
    exact (Complex.abs_re_le_norm _).trans hu

variable [Fintype ι] [DecidableEq ι]

/-- The reductions used for the dyadic output can all be selected
to satisfy the polynomial matrix-height bounds simultaneously.
`Visit.heights` also applies to every intermediate visit. -/
theorem dyadic_box_with_heights {n p B m I : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (hA : ∀ i j, |(A i j:ℝ)| ≤ (2:ℝ)^I)
    (l : Axis ι → ℝ) (hl : ∀ i, QReal (l i)) :
    let r := Fintype.card (Axis ι)
    let P := precision n p r B m
    (groups P b:ℝ) < (2:ℝ)^((P:ℝ)/5) ∧
    ∃ (D : ∀ c : Plan (depth P b), FinalBasis A m b c) (w : Data n p P B a l D),
      (∀ c, let F := D c
        Visit (initial A m b (codes c)) .framed F.k F.T F.M F.N ∧
        F.k ≤ 4*P ∧
        MatrixData F.T F.M F.N (operandBits r P I) (columnBits r P I) (scaleBits r P) (4*P)) ∧
      w.Accurate ∧ (∀ (d : ℝ) (f : Factors P b), w.ValidFactors d f →
        w.totalNorm f ≤ (2:ℝ)^(2*P+3) ∧
        ‖(∑ y ∈ box a b, character A m l d y) - decode P (w.numerator f)‖ <
          (2:ℝ)^(-(p:ℝ)-3)) ∧
      (∀ d, w.ValidFactors d (w.roundFactors d)) := by
  intro r P
  have h := precision_spec hn hp (Fintype.card_pos (α:=Axis ι)) hB hm
  choose D hd using fun c : Plan (depth P b) => sized_final_exists A hs hm hb c
  obtain ⟨hg,w,hw⟩ := dyadic_box hn hp hB hm a b hb hb' A hs l hl D
  exact ⟨hg,D,w,fun c => ⟨(hd c).1,(hd c).1.heights h hs hA hb hb'⟩,hw⟩

end BinaryEC.ThetaBox
