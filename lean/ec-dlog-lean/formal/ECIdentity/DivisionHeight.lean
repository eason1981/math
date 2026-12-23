import ECIdentity.JetHeight
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Tactic.Linarith

/-!
# Weight and integral mass of the universal division polynomials

We use the actual mathlib recurrence for the univariate polynomials
`preΨ' b`, including even indices. The variable X has weight 2. In the
coefficient ring we use JetHeight.degWeight and JetHeight.mass, so the
result also gives bounds compatible with reduction of ordinate squares.

The mass estimate keeps all four child indices separately. The exponent
`b^2 - 3` (natural subtraction) absorbs the two summands and the possible
factor `Ψ₂Sq ^ 2`. No rounding of a recursive maximum is necessary.
-/

noncomputable section

namespace ECIdentity.DivisionHeight

open ECIdentity.JetHeight
open Polynomial Finset

variable {ι : Type*}

abbrev Poly (ι : Type*) := Polynomial (Ground ι)

def totalMass (p : Poly ι) := ∑ j ∈ p.support, mass (p.coeff j)

/-- An aggregate bound for an entire polynomial in X. -/
structure PolyBound (p : Poly ι) (d n : ℕ) : Prop where
  deg : ∀ j ∈ p.support, ∀ v ∈ (p.coeff j).support, degWeight v + 2*j ≤ d
  size : totalMass p ≤ n

theorem mass_zero : mass (0 : Ground ι) = 0 := by
  simp [mass]

theorem mass_over (p : Poly ι) {s : Finset ℕ} (hs : p.support ⊆ s) :
    totalMass p = ∑ j ∈ s, mass (p.coeff j) := by
  refine sum_subset hs fun j _ hj => ?_
  rw [not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hj), mass_zero]

theorem mass_add (p q : Poly ι) :
    totalMass (p+q) ≤ totalMass p + totalMass q := by
  rw [mass_over (p+q) Polynomial.support_add,
    mass_over p (subset_union_left (s₂ := q.support)),
    mass_over q (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [coeff_add]
  exact mass_add_le _ _

namespace PolyBound

variable {p q : Poly ι} {d e n m : ℕ}

theorem mono (hp : PolyBound p d n) (hd : d ≤ e) (hn : n ≤ m) :
    PolyBound p e m := ⟨fun j hj v hv => (hp.deg j hj v hv).trans hd, hp.size.trans hn⟩

theorem coeff_mass (hp : PolyBound p d n) (j : ℕ) : mass (p.coeff j) ≤ n := by
  by_cases hj : j ∈ p.support
  · exact (single_le_sum (f := fun i => mass (p.coeff i))
      (fun _ _ => Nat.zero_le _) hj).trans hp.size
  · rw [not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hj), mass_zero]
    exact Nat.zero_le _

theorem coeff (hp : PolyBound p d n) (j : ℕ) : Bound (p.coeff j) (d-2*j) n := by
  by_cases hj : j ∈ p.support
  · refine ⟨fun v hv => ?_, hp.coeff_mass j⟩
    have := hp.deg j hj v hv
    omega
  · rw [not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr hj)]
    exact Bound.zero _ _

theorem add (hp : PolyBound p d n) (hq : PolyBound q e m) :
    PolyBound (p+q) (max d e) (n+m) := by
  classical
  refine ⟨fun j _ v hv => ?_, (mass_add p q).trans (Nat.add_le_add hp.size hq.size)⟩
  rw [coeff_add] at hv
  rcases mem_union.mp (MvPolynomial.support_add hv) with hv | hv
  · have hj : j ∈ p.support := by
      rw [Polynomial.mem_support_iff]
      intro hz
      simp [hz] at hv
    exact le_max_of_le_left (hp.deg j hj v hv)
  · have hj : j ∈ q.support := by
      rw [Polynomial.mem_support_iff]
      intro hz
      simp [hz] at hv
    exact le_max_of_le_right (hq.deg j hj v hv)

theorem neg (hp : PolyBound p d n) : PolyBound (-p) d n := by
  constructor
  · simpa only [Polynomial.support_neg, Polynomial.coeff_neg, MvPolynomial.support_neg] using
      (show ∀ j ∈ p.support, ∀ v ∈ (p.coeff j).support, degWeight v + 2*j ≤ d from hp.deg)
  · simpa only [totalMass, Polynomial.support_neg, Polynomial.coeff_neg, mass_neg] using hp.size

theorem sub (hp : PolyBound p d n) (hq : PolyBound q e m) :
    PolyBound (p-q) (max d e) (n+m) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem zero (d n : ℕ) : PolyBound (0 : Poly ι) d n := by
  constructor <;> simp [totalMass]

theorem monoTerm {a : Ground ι} (ha : Bound a d n) (j : ℕ) :
    PolyBound (monomial j a) (d+2*j) n := by
  constructor
  · intro i hi
    rw [mem_singleton.mp (Polynomial.support_monomial' j a hi), coeff_monomial_same]
    exact fun v hv => Nat.add_le_add_right (ha.deg v hv) _
  · rw [mass_over _ (Polynomial.support_monomial' j a), sum_singleton, coeff_monomial_same]
    exact ha.size

theorem const {a : Ground ι} (ha : Bound a d n) : PolyBound (C a) d n := by
  simpa only [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, mul_zero, add_zero] using
    monoTerm ha 0

theorem one : PolyBound (1 : Poly ι) 0 1 := by
  simpa using const (Bound.one (ι := ι))

theorem indet : PolyBound (X : Poly ι) 2 1 := by
  simpa only [← C_mul_X_pow_eq_monomial, pow_one, map_one, one_mul] using
    monoTerm (Bound.one (ι := ι)) 1

theorem natural (k : ℕ) : PolyBound (k : Poly ι) 0 k := by
  simpa using const (Bound.natural (ι := ι) k)

theorem sum {α : Type*} (s : Finset α) (p : α → Poly ι) (n : α → ℕ)
    (h : ∀ i ∈ s, PolyBound (p i) d (n i)) :
    PolyBound (∑ i ∈ s, p i) d (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    simpa using (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem mul (hp : PolyBound p d n) (hq : PolyBound q e m) :
    PolyBound (p*q) (d+e) (n*m) := by
  suffices h : PolyBound (p*q) (d+e) (totalMass p * totalMass q) from
    h.mono le_rfl (Nat.mul_le_mul hp.size hq.size)
  conv => arg 1; rw [p.as_sum_support, q.as_sum_support]
  unfold totalMass
  rw [sum_mul, sum_mul]
  apply PolyBound.sum
  intro i hi
  rw [mul_sum, mul_sum]
  apply PolyBound.sum
  intro j hj
  rw [monomial_mul_monomial]
  have hpd : 2*i ≤ d := by
    obtain ⟨v,hv⟩ := (MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hi))
    have := hp.deg i hi v hv
    omega
  have hqd : 2*j ≤ e := by
    obtain ⟨v,hv⟩ := (MvPolynomial.support_nonempty.mpr (Polynomial.mem_support_iff.mp hj))
    have := hq.deg j hj v hv
    omega
  have hp' : Bound (p.coeff i) (d-2*i) (mass (p.coeff i)) := ⟨(hp.coeff i).deg, le_rfl⟩
  have hq' : Bound (q.coeff j) (e-2*j) (mass (q.coeff j)) := ⟨(hq.coeff j).deg, le_rfl⟩
  exact (monoTerm (hp'.mul hq') (i+j)).mono (by omega) le_rfl

theorem pow (hp : PolyBound p d n) (k : ℕ) : PolyBound (p^k) (d*k) (n^k) := by
  induction k with
  | zero => simpa using (one (ι := ι))
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ, pow_succ]
    exact ih.mul hp

end PolyBound


/-! ## The initial polynomials -/

theorem b₂_bound (ι : Type*) : Bound (genericCurve ι).b₂ 2 5 := by
  have h4 : Bound (4 : Ground ι) 0 4 := by simpa using (Bound.natural (ι := ι) 4)
  exact ((Bound.atom .a₁).pow 2).add (h4.mul (Bound.atom .a₂))

theorem b₄_bound (ι : Type*) : Bound (genericCurve ι).b₄ 2 3 := by
  have h2 : Bound (2 : Ground ι) 0 2 := by simpa using (Bound.natural (ι := ι) 2)
  exact (h2.mul (Bound.atom .a₄)).add ((Bound.atom .a₁).mul (Bound.atom .a₃))

theorem b₆_bound (ι : Type*) : Bound (genericCurve ι).b₆ 2 5 := by
  have h4 : Bound (4 : Ground ι) 0 4 := by simpa using (Bound.natural (ι := ι) 4)
  exact ((Bound.atom .a₃).pow 2).add (h4.mul (Bound.atom .a₆))

theorem b₈_bound (ι : Type*) : Bound (genericCurve ι).b₈ 3 8 := by
  have h4 : Bound (4 : Ground ι) 0 4 := by simpa using (Bound.natural (ι := ι) 4)
  have h1 := ((Bound.atom (ι := ι) .a₁).pow 2).mul (Bound.atom .a₆)
  have h2 := (h4.mul (Bound.atom .a₂)).mul (Bound.atom .a₆)
  have h3 := ((Bound.atom (ι := ι) .a₁).mul (Bound.atom .a₃)).mul (Bound.atom .a₄)
  have h5 := (Bound.atom (ι := ι) .a₂).mul ((Bound.atom .a₃).pow 2)
  exact ((((h1.add h2).sub h3).add h5).sub ((Bound.atom .a₄).pow 2))

theorem double_bound (ι : Type*) : PolyBound (genericCurve ι).Ψ₂Sq 6 20 := by
  have h4 : Bound (4 : Ground ι) 0 4 := by simpa using (Bound.natural (ι := ι) 4)
  have h2 : Bound (2 : Ground ι) 0 2 := by simpa using (Bound.natural (ι := ι) 2)
  have hx := PolyBound.indet (ι := ι)
  have q3 := (PolyBound.const h4).mul (hx.pow 3)
  have q2 := (PolyBound.const (b₂_bound ι)).mul (hx.pow 2)
  have q1 := (PolyBound.const (h2.mul (b₄_bound ι))).mul hx
  exact ((q3.add q2).add q1).add (PolyBound.const (b₆_bound ι))

theorem triple_bound (ι : Type*) : PolyBound (genericCurve ι).Ψ₃ 8 40 := by
  have h3 : PolyBound (3 : Poly ι) 0 3 := by simpa using (PolyBound.natural (ι := ι) 3)
  have hx := PolyBound.indet (ι := ι)
  have q4 := h3.mul (hx.pow 4)
  have q3 := (PolyBound.const (b₂_bound ι)).mul (hx.pow 3)
  have q2 := (h3.mul (PolyBound.const (b₄_bound ι))).mul (hx.pow 2)
  have q1 := (h3.mul (PolyBound.const (b₆_bound ι))).mul hx
  exact (((q4.add q3).add q2).add q1).add (PolyBound.const (b₈_bound ι))

theorem quadruple_bound (ι : Type*) : PolyBound (genericCurve ι).preΨ₄ 12 256 := by
  have h2 : PolyBound (2 : Poly ι) 0 2 := by simpa using (PolyBound.natural (ι := ι) 2)
  have h5 : PolyBound (5 : Poly ι) 0 5 := by simpa using (PolyBound.natural (ι := ι) 5)
  have h10 : PolyBound (10 : Poly ι) 0 10 := by simpa using (PolyBound.natural (ι := ι) 10)
  have hx := PolyBound.indet (ι := ι)
  have q6 := h2.mul (hx.pow 6)
  have q5 := (PolyBound.const (b₂_bound ι)).mul (hx.pow 5)
  have q4 := (h5.mul (PolyBound.const (b₄_bound ι))).mul (hx.pow 4)
  have q3 := (h10.mul (PolyBound.const (b₆_bound ι))).mul (hx.pow 3)
  have q2 := (h10.mul (PolyBound.const (b₈_bound ι))).mul (hx.pow 2)
  have q1 := (PolyBound.const (((b₂_bound ι).mul (b₈_bound ι)).sub
    ((b₄_bound ι).mul (b₆_bound ι)))).mul hx
  have q0 := PolyBound.const (((b₄_bound ι).mul (b₈_bound ι)).sub ((b₆_bound ι).pow 2))
  exact (((((q6.add q5).add q4).add q3).add q2).add q1).add q0

/-! ## Accounting for degree and mass in the two recurrences -/

def weight (b : ℕ) := b^2 - (if Even b then 4 else 1)

def exponent (b : ℕ) := b^2 - 3

theorem weight_cast {b : ℕ} (hb : 0 < b) :
    (weight b : ℤ) = (b:ℤ)^2 - (if Even b then 4 else 1) := by
  have h : (if Even b then 4 else 1) ≤ b^2 := by
    split
    · next h =>
      have h2 : 2 ≤ b := by
        rw [Nat.even_iff] at h
        omega
      exact Nat.pow_le_pow_left h2 2
    · exact Nat.one_le_pow _ _ hb
  rw [weight, Nat.cast_sub h]
  push_cast
  rfl

theorem weight_rec (m : ℕ) :
    ((weight (m+2)*2 + weight (m+3) + weight (m+5) = weight (2*(m+3))) ∧
      (weight (m+1) + weight (m+3) + weight (m+4)*2 = weight (2*(m+3)))) ∧
    ((weight (m+4) + weight (m+2)*3 + (if Even m then 12 else 0) =
        weight (2*(m+2)+1)) ∧
      (weight (m+1) + weight (m+3)*3 + (if Even m then 0 else 12) =
        weight (2*(m+2)+1))) := by
  push_cast [← @Nat.cast_inj ℤ]
  repeat rw [weight_cast (by omega)]
  push_cast [Nat.even_add_one, ite_not, even_two_mul]
  constructor <;> constructor <;> split_ifs <;> ring


/-- The two sums of squares in the even recurrence are both b²+6.
In the odd recurrence both are b²+3. Only the m+1 child may equal one,
where truncating `1^2 - 3` loses two units of saving. -/
theorem exponent_rec (m : ℕ) :
    ((exponent (m+2)*2 + exponent (m+3) + exponent (m+5) + 1 ≤
        exponent (2*(m+3))) ∧
      (exponent (m+1) + exponent (m+3) + exponent (m+4)*2 + 1 ≤
        exponent (2*(m+3)))) ∧
    ((exponent (m+4) + exponent (m+2)*3 + 4 ≤ exponent (2*(m+2)+1)) ∧
      (exponent (m+1) + exponent (m+3)*3 + 4 ≤ exponent (2*(m+2)+1))) := by
  have h1 : exponent (m+1)+1 ≤ (m+1)^2 := by
    have : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (by omega)
    unfold exponent
    omega
  have hc (n : ℕ) (h : 2 ≤ n) : exponent n + 3 = n^2 := by
    exact Nat.sub_add_cancel ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left h 2))
  have h2 := hc (m+2) (by omega)
  have h3 := hc (m+3) (by omega)
  have h4 := hc (m+4) (by omega)
  have h5 := hc (m+5) (by omega)
  have he := hc (2*(m+3)) (by omega)
  have ho := hc (2*(m+2)+1) (by omega)
  constructor <;> constructor <;> linarith only [h1,h2,h3,h4,h5,he,ho]

lemma add_powers {i j k : ℕ} (hi : i+1 ≤ k) (hj : j+1 ≤ k) :
    8^i + 8^j ≤ (8:ℕ)^k := by
  have h : max i j + 1 ≤ k := by omega
  refine le_trans (Nat.add_le_add (eight_mono (le_max_left i j))
    (eight_mono (le_max_right i j))) (le_trans ?_ (eight_mono h))
  rw [pow_succ]
  omega

lemma double_left (ι : Type*) (m : ℕ) :
    PolyBound (if Even m then (genericCurve ι).Ψ₂Sq ^ 2 else 1)
      (if Even m then 12 else 0) (8^3) := by
  split
  · exact ((double_bound ι).pow 2).mono le_rfl (by decide)
  · exact PolyBound.one.mono le_rfl (by decide)

lemma double_right (ι : Type*) (m : ℕ) :
    PolyBound (if Even m then 1 else (genericCurve ι).Ψ₂Sq ^ 2)
      (if Even m then 0 else 12) (8^3) := by
  split
  · exact PolyBound.one.mono le_rfl (by decide)
  · exact ((double_bound ι).pow 2).mono le_rfl (by decide)

/-- The weighted degree and the sum over all coefficients are both
controlled by one induction on the genuine normalized EDS recursion. -/
theorem preΨ_bound (ι : Type*) (b : ℕ) :
    PolyBound ((genericCurve ι).preΨ' b) (weight b) (8^exponent b) := by
  induction b using normEDSRec with
  | zero =>
    rw [WeierstrassCurve.preΨ'_zero]
    exact PolyBound.zero _ _
  | one =>
    rw [WeierstrassCurve.preΨ'_one]
    exact PolyBound.one.mono (by decide) (by decide)
  | two =>
    rw [WeierstrassCurve.preΨ'_two]
    exact PolyBound.one.mono (by decide) (by decide)
  | three =>
    rw [WeierstrassCurve.preΨ'_three]
    exact (triple_bound ι).mono (by decide) (by decide)
  | four =>
    rw [WeierstrassCurve.preΨ'_four]
    exact (quadruple_bound ι).mono (by decide) (by decide)
  | even m h1 h2 h3 h4 h5 =>
    rw [WeierstrassCurve.preΨ'_even]
    have hl := ((h2.pow 2).mul h3).mul h5
    have hr := (h1.mul h3).mul (h4.pow 2)
    refine (hl.sub hr).mono ?_ ?_
    · rw [(weight_rec m).1.1, (weight_rec m).1.2, max_self]
    · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact add_powers (exponent_rec m).1.1 (exponent_rec m).1.2
  | odd m h1 h2 h3 h4 =>
    rw [WeierstrassCurve.preΨ'_odd]
    have hl := (h4.mul (h2.pow 3)).mul (double_left ι m)
    have hr := (h1.mul (h3.pow 3)).mul (double_right ι m)
    refine (hl.sub hr).mono ?_ ?_
    · rw [(weight_rec m).2.1, (weight_rec m).2.2, max_self]
    · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact add_powers (exponent_rec m).2.1 (exponent_rec m).2.2

theorem coeff_bound_sharp (ι : Type*) (b j : ℕ) :
    Bound (((genericCurve ι).preΨ' b).coeff j)
      (weight b - 2*j) (8^(b^2-3)) := (preΨ_bound ι b).coeff j

theorem sum_mass_sharp (ι : Type*) (b : ℕ) :
    (∑ j ∈ ((genericCurve ι).preΨ' b).support,
      mass (((genericCurve ι).preΨ' b).coeff j)) ≤ 8^(b^2-3) :=
  (preΨ_bound ι b).size

/-- Convenient uniform form for the integral quotient estimates. -/
theorem coeff_bound (ι : Type*) (b j : ℕ) :
    Bound (((genericCurve ι).preΨ' b).coeff j) (b^2) (8^(44*b^2)) :=
  (coeff_bound_sharp ι b j).mono (by unfold weight; omega) (eight_mono (by omega))

theorem sum_mass (ι : Type*) (b : ℕ) :
    (∑ j ∈ ((genericCurve ι).preΨ' b).support,
      mass (((genericCurve ι).preΨ' b).coeff j)) ≤ 8^(44*b^2) :=
  (sum_mass_sharp ι b).trans (eight_mono (by omega))


/-- In particular, the usual total degree of the j-th coefficient has
the expected saving of 2j. It is also valid for zero coefficients. -/
theorem coeff_totalDegree (ι : Type*) (b j : ℕ) :
    (((genericCurve ι).preΨ' b).coeff j).totalDegree ≤
      b^2 - (if Even b then 4 else 1) - 2*j :=
  (coeff_bound_sharp ι b j).totalDegree

/-- The ordinary unweighted integral ℓ¹ norm, summed over the X-index
and over every monomial in the coefficient ring. -/
theorem sum_abs (ι : Type*) (b : ℕ) :
    (∑ j ∈ ((genericCurve ι).preΨ' b).support,
      ∑ v ∈ (((genericCurve ι).preΨ' b).coeff j).support,
        ((((genericCurve ι).preΨ' b).coeff j).coeff v).natAbs) ≤ 8^(b^2-3) := by
  refine le_trans (sum_le_sum fun j _ => ?_) (sum_mass_sharp ι b)
  exact Bound.unweighted (p := ((genericCurve ι).preΨ' b).coeff j)
    (d := weight b - 2*j) ⟨(coeff_bound_sharp ι b j).deg, le_rfl⟩

/-- The support sum can be replaced with the full formal interval.
No nonvanishing of a leading coefficient is required. -/
theorem sum_mass_interval (ι : Type*) (b : ℕ) :
    (∑ j ∈ range (weight b / 2 + 1), mass (((genericCurve ι).preΨ' b).coeff j)) ≤
      8^(b^2-3) := by
  have hs : ((genericCurve ι).preΨ' b).support ⊆ range (weight b / 2 + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans
      ((genericCurve ι).natDegree_preΨ'_le b)))
  rw [← mass_over _ hs]
  exact (preΨ_bound ι b).size


/-! ## Exact homogeneity in the Weierstrass parameters

Assign any common weight u to the auxiliary point variables. Letting u
vary will also show that none occurs in the universal coefficients. -/

def parameterWeight (u : ℕ) : Var ι → ℕ
  | .a₁ => 1
  | .a₂ => 2
  | .a₃ => 3
  | .a₄ => 4
  | .a₆ => 6
  | .x _ | .y _ => u

def Homogeneous (u : ℕ) (p : Poly ι) (d : ℕ) : Prop :=
  ∀ (j : ℕ) (v : Exps ι), (p.coeff j).coeff v ≠ 0 →
    Finsupp.weight (parameterWeight u) v + 2*j = d

namespace Homogeneous

variable {u d e : ℕ} {p q : Poly ι}

theorem zero (u d : ℕ) : Homogeneous u (0 : Poly ι) d := by
  intro j v hv
  simp at hv

theorem add (hp : Homogeneous u p d) (hq : Homogeneous u q d) :
    Homogeneous u (p+q) d := by
  intro j v hv
  rw [coeff_add, MvPolynomial.coeff_add] at hv
  by_cases h : (p.coeff j).coeff v = 0
  · rw [h, zero_add] at hv
    exact hq j v hv
  · exact hp j v h

theorem sub (hp : Homogeneous u p d) (hq : Homogeneous u q d) :
    Homogeneous u (p-q) d := by
  intro j v hv
  rw [coeff_sub, MvPolynomial.coeff_sub] at hv
  by_cases h : (p.coeff j).coeff v = 0
  · rw [h, zero_sub, neg_ne_zero] at hv
    exact hq j v hv
  · exact hp j v h

theorem mul (hp : Homogeneous u p d) (hq : Homogeneous u q e) :
    Homogeneous u (p*q) (d+e) := by
  classical
  intro j v hv
  rw [coeff_mul, MvPolynomial.coeff_sum] at hv
  obtain ⟨⟨i,k⟩,hik,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hmem := MvPolynomial.support_mul (p.coeff i) (q.coeff k)
    (MvPolynomial.mem_support_iff.mpr hn)
  obtain ⟨v₁,h₁,v₂,h₂,rfl⟩ := Finset.mem_add.mp hmem
  have h₁' := hp i v₁ (MvPolynomial.mem_support_iff.mp h₁)
  have h₂' := hq k v₂ (MvPolynomial.mem_support_iff.mp h₂)
  have he : i+k = j := mem_antidiagonal.mp hik
  rw [map_add]
  omega

theorem atom (u : ℕ) (a : Var ι) :
    Homogeneous u (C (MvPolynomial.X a)) (parameterWeight u a) := by
  intro j v hv
  cases j with
  | zero =>
    rw [coeff_C_zero] at hv
    have hv' := MvPolynomial.mem_support_iff.mpr hv
    rw [MvPolynomial.support_X, mem_singleton] at hv'
    rw [hv', Finsupp.weight_single]
    simp
  | succ j => simp at hv

theorem one (u : ℕ) : Homogeneous u (1 : Poly ι) 0 := by
  intro j v hv
  cases j with
  | zero =>
    rw [Polynomial.coeff_one_zero] at hv
    have hv' := MvPolynomial.mem_support_iff.mpr hv
    rw [MvPolynomial.support_one, mem_singleton] at hv'
    simp [hv']
  | succ j => simp [coeff_one] at hv

theorem indet (u : ℕ) : Homogeneous u (X : Poly ι) 2 := by
  intro j v hv
  by_cases h : j = 1
  · rw [h, coeff_X_one] at hv
    have hv' := MvPolynomial.mem_support_iff.mpr hv
    rw [MvPolynomial.support_one, mem_singleton] at hv'
    simp [hv', h]
  · simp [coeff_X, Ne.symm h] at hv

theorem natural (u k : ℕ) : Homogeneous u (k : Poly ι) 0 := by
  induction k with
  | zero => simpa using (zero (ι := ι) u 0)
  | succ k ih => simpa using ih.add (one u)

theorem pow (hp : Homogeneous u p d) (k : ℕ) : Homogeneous u (p^k) (d*k) := by
  induction k with
  | zero => simpa using (one (ι := ι) u)
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hp

end Homogeneous


theorem initial_homogeneous (ι : Type*) (u : ℕ) :
    Homogeneous u (genericCurve ι).Ψ₂Sq 6 ∧
    Homogeneous u (genericCurve ι).Ψ₃ 8 ∧
    Homogeneous u (genericCurve ι).preΨ₄ 12 := by
  have h1 : Homogeneous u (C (genericCurve ι).a₁) 1 := Homogeneous.atom u .a₁
  have h2 : Homogeneous u (C (genericCurve ι).a₂) 2 := Homogeneous.atom u .a₂
  have h3 : Homogeneous u (C (genericCurve ι).a₃) 3 := Homogeneous.atom u .a₃
  have h4 : Homogeneous u (C (genericCurve ι).a₄) 4 := Homogeneous.atom u .a₄
  have h6 : Homogeneous u (C (genericCurve ι).a₆) 6 := Homogeneous.atom u .a₆
  have hx := Homogeneous.indet (ι := ι) u
  have n2 : Homogeneous u (2 : Poly ι) 0 := by simpa using Homogeneous.natural (ι := ι) u 2
  have n3 : Homogeneous u (3 : Poly ι) 0 := by simpa using Homogeneous.natural (ι := ι) u 3
  have n4 : Homogeneous u (4 : Poly ι) 0 := by simpa using Homogeneous.natural (ι := ι) u 4
  have n5 : Homogeneous u (5 : Poly ι) 0 := by simpa using Homogeneous.natural (ι := ι) u 5
  have n10 : Homogeneous u (10 : Poly ι) 0 := by simpa using Homogeneous.natural (ι := ι) u 10
  have hb2 : Homogeneous u (C (genericCurve ι).b₂) 2 := by
    rw [WeierstrassCurve.b₂, map_add, map_pow, map_mul, map_ofNat]
    exact (h1.pow 2).add (n4.mul h2)
  have hb4 : Homogeneous u (C (genericCurve ι).b₄) 4 := by
    rw [WeierstrassCurve.b₄, map_add, map_mul, map_mul, map_ofNat]
    exact (n2.mul h4).add (h1.mul h3)
  have hb6 : Homogeneous u (C (genericCurve ι).b₆) 6 := by
    rw [WeierstrassCurve.b₆, map_add, map_pow, map_mul, map_ofNat]
    exact (h3.pow 2).add (n4.mul h6)
  have hb8 : Homogeneous u (C (genericCurve ι).b₈) 8 := by
    simp only [WeierstrassCurve.b₈, map_add, map_sub, map_pow, map_mul, map_ofNat]
    exact (((((h1.pow 2).mul h6).add ((n4.mul h2).mul h6)).sub
      ((h1.mul h3).mul h4)).add (h2.mul (h3.pow 2))).sub (h4.pow 2)
  refine ⟨?_,?_,?_⟩
  · simp only [WeierstrassCurve.Ψ₂Sq, map_ofNat, map_mul]
    exact (((n4.mul (hx.pow 3)).add (hb2.mul (hx.pow 2))).add ((n2.mul hb4).mul hx)).add hb6
  · exact ((((n3.mul (hx.pow 4)).add (hb2.mul (hx.pow 3))).add
      ((n3.mul hb4).mul (hx.pow 2))).add ((n3.mul hb6).mul hx)).add hb8
  · simp only [WeierstrassCurve.preΨ₄, map_sub, map_mul, map_pow]
    have q6 := n2.mul (hx.pow 6)
    have q5 := hb2.mul (hx.pow 5)
    have q4 := (n5.mul hb4).mul (hx.pow 4)
    have q3 := (n10.mul hb6).mul (hx.pow 3)
    have q2 := (n10.mul hb8).mul (hx.pow 2)
    have q1 := ((hb2.mul hb8).sub (hb4.mul hb6)).mul hx
    have q0 := (hb4.mul hb8).sub (hb6.pow 2)
    exact (((((q6.add q5).add q4).add q3).add q2).add q1).add q0

theorem preΨ_homogeneous (ι : Type*) (u b : ℕ) :
    Homogeneous u ((genericCurve ι).preΨ' b) (weight b) := by
  obtain ⟨hF,h3,h4⟩ := initial_homogeneous ι u
  induction b using normEDSRec with
  | zero =>
    rw [WeierstrassCurve.preΨ'_zero]
    exact Homogeneous.zero _ _
  | one =>
    rw [WeierstrassCurve.preΨ'_one, show weight 1 = 0 by decide]
    exact Homogeneous.one _
  | two =>
    rw [WeierstrassCurve.preΨ'_two, show weight 2 = 0 by decide]
    exact Homogeneous.one _
  | three =>
    rw [WeierstrassCurve.preΨ'_three, show weight 3 = 8 by decide]
    exact h3
  | four =>
    rw [WeierstrassCurve.preΨ'_four, show weight 4 = 12 by decide]
    exact h4
  | even m a b c d e =>
    rw [WeierstrassCurve.preΨ'_even]
    have hl := ((b.pow 2).mul c).mul e
    have hr := (a.mul c).mul (d.pow 2)
    rw [(weight_rec m).1.1] at hl
    rw [(weight_rec m).1.2] at hr
    exact hl.sub hr
  | odd m a b c d =>
    rw [WeierstrassCurve.preΨ'_odd]
    have l : Homogeneous u (if Even m then (genericCurve ι).Ψ₂Sq ^ 2 else 1)
        (if Even m then 12 else 0) := by
      split
      · exact hF.pow 2
      · exact Homogeneous.one u
    have r : Homogeneous u (if Even m then 1 else (genericCurve ι).Ψ₂Sq ^ 2)
        (if Even m then 0 else 12) := by
      split
      · exact Homogeneous.one u
      · exact hF.pow 2
    have hl := (d.mul (b.pow 3)).mul l
    have hr := (a.mul (c.pow 3)).mul r
    rw [(weight_rec m).2.1] at hl
    rw [(weight_rec m).2.2] at hr
    exact hl.sub hr


/-- No monomial in any coefficient contains either variable belonging
to an auxiliary point. Give these variables weight larger than the total. -/
theorem no_point_vars {b j : ℕ} {v : Exps ι}
    (hv : v ∈ (((genericCurve ι).preΨ' b).coeff j).support) (i : ι) :
    v (.x i) = 0 ∧ v (.y i) = 0 := by
  have he := preΨ_homogeneous ι (weight b+1) b j v (MvPolynomial.mem_support_iff.mp hv)
  have h (a : Var ι) (ha : parameterWeight (weight b+1) a = weight b+1) : v a = 0 := by
    by_contra hn
    have hs : parameterWeight (weight b+1) a ≤ Finsupp.weight (parameterWeight (weight b+1)) v := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      apply le_trans _ (single_le_sum (f := fun t => v t • parameterWeight (weight b+1) t)
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn))
      change parameterWeight (weight b+1) a ≤ v a * parameterWeight (weight b+1) a
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
    omega
  exact ⟨h (.x i) rfl,h (.y i) rfl⟩

/-- The weighted mass used by JetHeight agrees with the ordinary sum
of absolute values on every one of the universal coefficients. -/
theorem coeff_mass_eq (ι : Type*) (b j : ℕ) :
    mass (((genericCurve ι).preΨ' b).coeff j) =
      ∑ v ∈ (((genericCurve ι).preΨ' b).coeff j).support,
        ((((genericCurve ι).preΨ' b).coeff j).coeff v).natAbs := by
  unfold mass
  refine sum_congr rfl fun v hv => ?_
  have hz : yWeight v = 0 := by
    rw [yWeight, Finsupp.weight_apply, Finsupp.sum]
    refine sum_eq_zero fun a _ => ?_
    cases a with
    | y i => simp [(no_point_vars hv i).2]
    | _ => simp [yCount]
  simp [termMass, hz]

#print axioms mass_zero
#print axioms mass_over
#print axioms mass_add
#print axioms PolyBound.mono
#print axioms PolyBound.coeff_mass
#print axioms PolyBound.coeff
#print axioms PolyBound.add
#print axioms PolyBound.neg
#print axioms PolyBound.sub
#print axioms PolyBound.zero
#print axioms PolyBound.monoTerm
#print axioms PolyBound.const
#print axioms PolyBound.one
#print axioms PolyBound.indet
#print axioms PolyBound.natural
#print axioms PolyBound.sum
#print axioms PolyBound.mul
#print axioms PolyBound.pow
#print axioms b₂_bound
#print axioms b₄_bound
#print axioms b₆_bound
#print axioms b₈_bound
#print axioms double_bound
#print axioms triple_bound
#print axioms quadruple_bound
#print axioms weight_cast
#print axioms weight_rec
#print axioms exponent_rec
#print axioms add_powers
#print axioms double_left
#print axioms double_right
#print axioms preΨ_bound
#print axioms coeff_bound_sharp
#print axioms sum_mass_sharp
#print axioms coeff_bound
#print axioms sum_mass
#print axioms coeff_totalDegree
#print axioms sum_abs
#print axioms sum_mass_interval
#print axioms Homogeneous.zero
#print axioms Homogeneous.add
#print axioms Homogeneous.sub
#print axioms Homogeneous.mul
#print axioms Homogeneous.atom
#print axioms Homogeneous.one
#print axioms Homogeneous.indet
#print axioms Homogeneous.natural
#print axioms Homogeneous.pow
#print axioms initial_homogeneous
#print axioms preΨ_homogeneous
#print axioms no_point_vars
#print axioms coeff_mass_eq

end ECIdentity.DivisionHeight

end
