import ECIdentity.Digits
import ECIdentity.Duplication
import ECIdentity.Scales
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination

/-!
# Joint boxes for products of regular theta quotients

This file works in one branch over a commutative ring with
`t^(M+1) = 0`. It begins with the explicit expressions on the
right hand sides of the Tate formulas. The underlying curve
and the numerical summation algorithms do not enter here.

The main theorem `flat_quadratic` starts with the affine digit inputs
of the paper and ends with a genuine cartesian product of integer
intervals. There is one inner sum for each map `Fin k → Fin 4`.
Here h counts ordinary net factors and k counts regular quotients.
Every mode uses the same list of units and one nilpotent parameter.
The degree certificates are multivariate rational polynomials, with
integrality on the whole integer lattice. The proofs are algebraic
existence results and do not formalize coefficient construction costs.
-/

namespace ECIdentity.Joint

open Finset ECIdentity.Boxes ECIdentity.Scales ECIdentity.Digits
open ECIdentity.Duplication (degree twice_degree)

variable {R : Type*} [CommRing R]


/-! ## Four boxes for one quotient -/

abbrev Triple := ℤ × ℕ × ℕ

/-- Modes 0 and 1 are the two parity pieces. Modes 2 and 3 are the
positive and negative Laurent shifts in the Lambert tail. -/
def firstInterval (M : ℕ) (m : Fin 4) : Finset ℤ :=
  if m.val < 2 then Icc 0 (M:ℤ) else spanIdx M

def secondInterval (M : ℕ) (m : Fin 4) : Finset ℕ :=
  if m.val < 2 then range (M+1) else Icc 1 M

def thirdInterval (M b : ℕ) (m : Fin 4) : Finset ℕ :=
  if m.val < 2 then range b else range (M+1)

def tripleBox (M b : ℕ) (m : Fin 4) : Finset Triple :=
  firstInterval M m ×ˢ (secondInterval M m ×ˢ thirdInterval M b m)

def jIndex (m : Fin 4) (p : Triple) : ℤ := p.1 + p.2.1 + m.val

def signExp (m : Fin 4) (p : Triple) : ℤ :=
  if m.val < 2 then jIndex m p
  else p.1 + p.2.1 + (if m.val = 2 then 0 else 1)

def argExp (b : ℕ) (m : Fin 4) (p : Triple) : ℤ :=
  if m.val < 2 then (b:ℤ)*(p.1-p.2.1)+p.2.2
  else (b:ℤ)*p.1 + (if m.val = 2 then (p.2.2:ℤ) else -(p.2.2:ℤ)-1)

def tExp (m : Fin 4) (p : Triple) : ℕ :=
  if m.val < 2 then degree (-jIndex m p)
  else degree p.1 + degree (-(p.2.1:ℤ)) + p.2.1*p.2.2

def tripleTerm (t : R) (z : Rˣ) (b : ℕ) (m : Fin 4) (p : Triple) : R :=
  zp (-1:Rˣ) (signExp m p) * t^tExp m p * zp z (argExp b m p)

lemma degree_neg_nat (n : ℕ) : degree (-(n:ℤ)) = tri n := by
  unfold degree
  rw [show -(n:ℤ)*(-n-1) = ((n*(n+1):ℕ):ℤ) by push_cast; ring,
      Int.toNat_natCast]
  rfl

private lemma A_as_monomial (t : R) (n : ℕ) :
    Boxes.A t n = zp (-1:Rˣ) n * t^degree (-(n:ℤ)) := by
  simp [Boxes.A, degree_neg_nat, zp]

private lemma span_as_nat {S : Type*} [AddCommMonoid S] (M : ℕ) (f : ℤ → S) :
    ∑ a ∈ Icc 0 (M:ℤ), f a = ∑ i ∈ range (M+1), f (i:ℤ) := by
  symm
  refine sum_bij' (fun i _ => (i:ℤ)) (fun a _ => a.toNat)
    ?_ ?_ ?_ ?_ (by intros; rfl) <;>
    simp only [mem_range, mem_Icc] <;> intros <;> omega

private lemma parity_part (M : ℕ) (t : R) (z : Rˣ) (b : ℕ)
    (m : Fin 4) (hm : m.val < 2) :
    ∑ p ∈ tripleBox M b m, tripleTerm t z b m p =
    ∑ a ∈ range (M+1), ∑ c ∈ range (M+1), ∑ r ∈ range b,
      Boxes.A t (a+c+m.val) * zp z ((b:ℤ)*((a:ℤ)-c)+r) := by
  simp only [tripleBox, firstInterval, secondInterval, thirdInterval, if_pos hm, sum_product]
  rw [span_as_nat]
  simp only [tripleTerm, signExp, tExp, argExp, jIndex, if_pos hm,
    A_as_monomial, Nat.cast_add]

private lemma tail_pos (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) :
    ∑ p ∈ tripleBox M b 2, tripleTerm t z b 2 p =
      tailBox M t z b (fun k => k) := by
  have h₂ : (2:Fin 4).val = 2 := rfl
  simp only [tripleBox, firstInterval, secondInterval, thirdInterval, sum_product, tripleTerm,
    signExp, tExp, argExp, h₂, lt_self_iff_false, if_false, if_true, add_zero, tailBox,
    B_quadratic, Boxes.K, A_as_monomial, zp_add (-1:Rˣ), pow_add, degree]
  refine sum_congr rfl ?_
  intro l _
  refine sum_congr rfl ?_
  intro ν _
  refine sum_congr rfl ?_
  intro k _
  ring

private lemma tail_neg (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) :
    ∑ p ∈ tripleBox M b 3, tripleTerm t z b 3 p =
      -(tailBox M t z b (fun k => -(k:ℤ)-1)) := by
  have h₃ : (3:Fin 4).val = 3 := rfl
  have h₁ : zp (-1:Rˣ) 1 = -1 := by simp [zp]
  simp only [tripleBox, firstInterval, secondInterval, thirdInterval, sum_product, tripleTerm,
    signExp, tExp, argExp, h₃, show ¬ (3:ℕ) < 2 by omega, show (3:ℕ) ≠ 2 by omega,
    if_false, tailBox, B_quadratic, Boxes.K, A_as_monomial, zp_add (-1:Rˣ),
    pow_add, degree, ← sum_neg_distrib, h₁]
  refine sum_congr rfl ?_
  intro l _
  refine sum_congr rfl ?_
  intro ν _
  refine sum_congr rfl ?_
  intro k _
  ring

theorem four_modes (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) :
    fourBoxes M t z b = ∑ m : Fin 4, ∑ p ∈ tripleBox M b m, tripleTerm t z b m p := by
  let F (m : Fin 4) := ∑ p ∈ tripleBox M b m, tripleTerm t z b m p
  have hsum : ∑ m : Fin 4, F m = F 0 + F 1 + (F 2 + F 3) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rw [add_assoc]
    rfl
  have hrect : rectSum M t z b = F 0 + F 1 := by
    dsimp only [F]
    rw [parity_part M t z b 0 (by decide), parity_part M t z b 1 (by decide)]
    rw [rectSum, sum_range_succ, sum_range_one]
    rfl
  rw [fourBoxes, hrect, hsum]
  unfold F
  rw [tail_pos, tail_neg, sub_eq_add_neg]

/-! ## Rearranging independent finite choices -/

abbrev Mode (k : ℕ) := Fin k → Fin 4
abbrev Aux (h k : ℕ) := (Fin h → ℤ) × (Fin k → Triple)
abbrev Point (B d h k : ℕ) := Word B d × Aux h k

variable {B d h k a M : ℕ}

def extras (M h : ℕ) (b : Fin k → ℕ) (s : Mode k) : Finset (Aux h k) :=
  Fintype.piFinset (fun _ : Fin h => spanIdx M) ×ˢ
    Fintype.piFinset (fun i => tripleBox M (b i) (s i))

def jointBox (M h : ℕ) (b : Fin k → ℕ) (s : Mode k) (Ω : Finset (Word B d)) :
    Finset (Point B d h k) := Ω ×ˢ extras M h b s

theorem mode_count (k : ℕ) : Fintype.card (Mode k) = 4^k := by
  simp [Mode]

/-- First distribute the k independent choices. For a fixed mode, the
ordinary and quotient variables range over one cartesian product. -/
theorem fubini (M : ℕ) (b : Fin k → ℕ) (Ω : Finset (Word B d))
    (f : Word B d → Fin h → ℤ → R)
    (q : Word B d → Fin k → Fin 4 → Triple → R) (w : Word B d → R) :
    (∑ z ∈ Ω, (∏ i, ∑ l ∈ spanIdx M, f z i l) *
      (∏ j, ∑ m : Fin 4, ∑ p ∈ tripleBox M (b j) m, q z j m p) * w z) =
    ∑ s : Mode k, ∑ p ∈ jointBox M h b s Ω,
      (∏ i, f p.1 i (p.2.1 i)) * (∏ j, q p.1 j (s j) (p.2.2 j)) * w p.1 := by
  simp only [jointBox, extras, sum_product]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  rw [prod_univ_sum (fun _ : Fin h => spanIdx M) (f z),
    Fintype.prod_sum (fun j m => ∑ p ∈ tripleBox M (b j) m, q z j m p),
    mul_sum, sum_mul]
  refine sum_congr rfl ?_
  intro s _
  rw [prod_univ_sum (fun j => tripleBox M (b j) (s j)) (fun j => q z j (s j)),
      sum_mul_sum]
  simp only [sum_mul]

/-- Nonzero bases for one fixed branch. The unit named lam is required
to represent the Jacobi scalar in the specialized summation theorem. -/
structure Bases (R ι : Type*) [CommRing R] (a : ℕ) where
  g : Rˣ
  lam : Rˣ
  U : ι → Rˣ
  x : ι → Rˣ
  y : ι → ι → Rˣ
  c : Fin a → Rˣ

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def ordinary (M : ℕ) (t : R) (A : Bases R ι a) (v : ι → ℤ) :=
  value v A.g A.U A.x A.y (fun z => theta M t z 1)

def quotient {t : R} (ht : t^(M+1) = 0) (A : Bases R ι a) (b : ℕ) (v : ι → ℤ) :=
  (quotientScale b v A.g A.U A.x A.y).val * normalized ht (argument v A.U) b

def ordinaryTerm (t : R) (A : Bases R ι a) (v : ι → ℤ) (l : ℤ) :=
  (thetaScale v A.g A.U A.x A.y).val *
    (zp (-1:Rˣ) l * t^degree l * zp (argument v A.U) l)

def quotientTerm (t : R) (A : Bases R ι a) (b : ℕ) (v : ι → ℤ)
    (m : Fin 4) (p : Triple) :=
  (quotientScale b v A.g A.U A.x A.y).val *
    ((A.lam⁻¹).val * tripleTerm t (argument v A.U) b m p)

def external (A : Bases R ι a) (Q : Fin a → ℤ) := ∏ r, zp (A.c r) (Q r)

theorem ordinary_sum (M : ℕ) (t : R) (A : Bases R ι a) (v : ι → ℤ) :
    ordinary M t A v = ∑ l ∈ spanIdx M, ordinaryTerm t A v l := by
  simp only [ordinary, value, theta, mul_sum, B_quadratic, Nat.cast_one, one_mul,
    ordinaryTerm, degree]

theorem quotient_sum {t : R} (ht : t^(M+1) = 0) (A : Bases R ι a)
    (hl : A.lam.val = jacobi M t) (b : ℕ) (v : ι → ℤ) :
    quotient ht A b v =
      ∑ m : Fin 4, ∑ p ∈ tripleBox M b m, quotientTerm t A b v m p := by
  have hq : normalized ht (argument v A.U) b =
      (A.lam⁻¹).val * fourBoxes M t (argument v A.U) b := by
    apply A.lam.isUnit.mul_right_cancel
    rw [mul_right_comm (A.lam⁻¹).val, Units.inv_mul, one_mul, hl, normalized_mul_jacobi]
  simp only [quotient, hq, four_modes, mul_sum, quotientTerm]

def jointTerm (t : R) (A : Bases R ι a) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (s : Mode k) (p : Point B d h k) : R :=
  (∏ i, ordinaryTerm t A (v i p.1) (p.2.1 i)) *
    (∏ j, quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j)) *
    external A (fun r => Q r p.1)

/-- Exact simultaneous expansion of all factors in one branch, including
zero ordinary factors and removable zeros of the quotient. -/
theorem joint_expansion {t : R} (ht : t^(M+1) = 0)
    (A : Bases R ι a) (hl : A.lam.val = jacobi M t) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (Ω : Finset (Word B d)) :
    (∑ z ∈ Ω, (∏ i, ordinary M t A (v i z)) *
      (∏ j, quotient ht A (b j) (w j z)) * external A (fun r => Q r z)) =
    ∑ s : Mode k, ∑ p ∈ jointBox M h b s Ω, jointTerm t A b v w Q s p := by
  simp_rw [ordinary_sum, quotient_sum ht A hl]
  exact fubini M b Ω (fun z i => ordinaryTerm t A (v i z))
    (fun z j => quotientTerm t A (b j) (w j z))
    (fun z => external A (fun r => Q r z))

/-! ## Integer-valued multivariate polynomials -/

section Polynomials

open MvPolynomial
variable {Y σ τ : Type*} {L : Y → σ → ℤ} {m n : ℕ} {f g : Y → ℤ}

noncomputable def evalInt (x : σ → ℤ) (P : MvPolynomial σ ℚ) : ℚ := eval (fun i => (x i:ℚ)) P

/-- A rational polynomial of bounded total degree extending the exponent.
Its integrality is required on the entire integer lattice, not merely on
the points of a chosen finite box. -/
def Poly (L : Y → σ → ℤ) (n : ℕ) (f : Y → ℤ) : Prop :=
  ∃ P : MvPolynomial σ ℚ, P.totalDegree ≤ n ∧
    (∀ y, evalInt (L y) P = (f y:ℚ)) ∧ (∀ x, ∃ k : ℤ, evalInt x P = (k:ℚ))

namespace Poly

theorem const (c : ℤ) : Poly L n (fun _ => c) :=
  ⟨C (c:ℚ), by rw [totalDegree_C]; exact Nat.zero_le n, by simp [evalInt], fun _ => ⟨c, by simp [evalInt]⟩⟩

theorem coord (i : σ) : Poly L 1 (fun y => L y i) :=
  ⟨X i, by simp, by simp [evalInt], fun x => ⟨x i, by simp [evalInt]⟩⟩

theorem mono (hf : Poly L n f) (h : n ≤ m) : Poly L m f := by
  obtain ⟨P,d,e,i⟩ := hf
  exact ⟨P,d.trans h,e,i⟩

theorem add (hf : Poly L n f) (hg : Poly L n g) :
    Poly L n (fun y => f y + g y) := by
  obtain ⟨P,dp,ep,ip⟩ := hf
  obtain ⟨Q,dq,eq,iq⟩ := hg
  refine ⟨P+Q, (totalDegree_add _ _).trans (max_le dp dq), ?_, ?_⟩
  · intro y
    unfold evalInt at *
    rw [map_add, ep, eq, Int.cast_add]
  · intro x
    obtain ⟨a,ha⟩ := ip x
    obtain ⟨b,hb⟩ := iq x
    refine ⟨a+b,?_⟩
    unfold evalInt at *
    rw [map_add, ha, hb, Int.cast_add]

theorem sub (hf : Poly L n f) (hg : Poly L n g) :
    Poly L n (fun y => f y - g y) := by
  obtain ⟨P,dp,ep,ip⟩ := hf
  obtain ⟨Q,dq,eq,iq⟩ := hg
  refine ⟨P-Q, (totalDegree_sub _ _).trans (max_le dp dq), ?_, ?_⟩
  · intro y
    unfold evalInt at *
    rw [map_sub, ep, eq, Int.cast_sub]
  · intro x
    obtain ⟨a,ha⟩ := ip x
    obtain ⟨b,hb⟩ := iq x
    refine ⟨a-b,?_⟩
    unfold evalInt at *
    rw [map_sub, ha, hb, Int.cast_sub]

theorem neg (hf : Poly L n f) : Poly L n (fun y => -f y) := by
  simpa only [zero_sub] using (Poly.const 0).sub hf

theorem mul (hf : Poly L n f) (hg : Poly L m g) :
    Poly L (n+m) (fun y => f y * g y) := by
  obtain ⟨P,dp,ep,ip⟩ := hf
  obtain ⟨Q,dq,eq,iq⟩ := hg
  refine ⟨P*Q, (totalDegree_mul _ _).trans (Nat.add_le_add dp dq), ?_, ?_⟩
  · intro y
    unfold evalInt at *
    rw [map_mul, ep, eq, Int.cast_mul]
  · intro x
    obtain ⟨a,ha⟩ := ip x
    obtain ⟨b,hb⟩ := iq x
    refine ⟨a*b,?_⟩
    unfold evalInt at *
    rw [map_mul, ha, hb, Int.cast_mul]

theorem mul_const (hf : Poly L n f) (c : ℤ) :
    Poly L n (fun y => f y * c) := hf.mul (Poly.const (n:=0) c)

theorem const_mul (hf : Poly L n f) (c : ℤ) :
    Poly L n (fun y => c * f y) := by
  simpa only [mul_comm c] using hf.mul_const c

theorem sum {α : Type*} [Fintype α] {p : α → Y → ℤ}
    (hp : ∀ i, Poly L n (p i)) : Poly L n (fun y => ∑ i, p i y) := by
  choose P hd he hi using hp
  refine ⟨∑ i, P i, totalDegree_finsetSum_le (fun i _ => hd i), ?_, ?_⟩
  · intro y
    unfold evalInt at *
    simp only [map_sum, he, Int.cast_sum]
  · intro x
    choose k hk using fun i => hi i x
    refine ⟨∑ i, k i, ?_⟩
    unfold evalInt at *
    simp only [map_sum, hk, Int.cast_sum]

private lemma half_eval (x : σ → ℤ) (P : MvPolynomial σ ℚ) {a : ℤ}
    (ha : evalInt x P = (a:ℚ)) :
    evalInt x (C (1/2:ℚ) * (P^2-P)) = (chooseTwo a:ℚ) := by
  unfold evalInt at *
  rw [map_mul, eval_C, map_sub, map_pow, ha]
  have h := congrArg (fun m : ℤ => (m:ℚ)) (twice_chooseTwo a)
  push_cast at h
  linear_combination - (1/2:ℚ) * h

theorem choose (hf : Poly L 1 f) : Poly L 2 (fun y => chooseTwo (f y)) := by
  obtain ⟨P,dp,ep,ip⟩ := hf
  refine ⟨C (1/2:ℚ) * (P^2-P), ?_, fun y => half_eval _ _ (ep y), ?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_sub _ _).trans
    exact max_le ((totalDegree_pow _ _).trans (by omega)) (by omega)
  · intro x
    obtain ⟨a,ha⟩ := ip x
    exact ⟨chooseTwo a, half_eval _ _ ha⟩

theorem thetaDegree (hf : Poly L 1 f) : Poly L 2 (fun y => (degree (f y):ℤ)) := by
  have h (a : ℤ) : (degree a:ℤ) = chooseTwo a := by
    have h₁ := twice_degree a
    have h₂ := twice_chooseTwo a
    rw [show a*(a-1) = a^2-a by ring] at h₁
    omega
  simp_rw [h]
  exact hf.choose

theorem lift {Y' : Type*} {L' : Y' → τ → ℤ}
    (hf : Poly L n f) (π : Y' → Y) (j : σ → τ)
    (he : ∀ y i, L' y (j i) = L (π y) i) :
    Poly L' n (fun y => f (π y)) := by
  obtain ⟨P,dp,ep,ip⟩ := hf
  refine ⟨rename j P, (totalDegree_rename_le _ _).trans dp, ?_, ?_⟩
  · intro y
    unfold evalInt at *
    rw [eval_rename, ← ep]
    simp only [Function.comp_def, he]
  · intro x
    unfold evalInt at *
    rw [eval_rename]
    exact ip (x ∘ j)

end Poly
end Polynomials

/-! ## Products over a common list of bases -/

section Monomials

variable {Y σ ρ : Type*} [Fintype ρ] {L : Y → σ → ℤ} {u : ρ → Rˣ}

def Monomial (L : Y → σ → ℤ) (u : ρ → Rˣ) (V : Y → Rˣ) : Prop :=
  ∃ e : ρ → Y → ℤ, (∀ i, Poly L 2 (e i)) ∧ ∀ y, V y = ∏ i, u i ^ e i y

namespace Monomial
variable {V W : Y → Rˣ}

theorem atom {b : Rˣ} (hb : b ∈ Set.range u) {e : Y → ℤ} (he : Poly L 2 e) :
    Monomial L u (fun y => b ^ e y) := by
  classical
  rcases hb with ⟨i,rfl⟩
  refine ⟨fun j y => if i=j then e y else 0, ?_, ?_⟩
  · intro j
    by_cases h : i = j
    · simpa only [if_pos h] using he
    · simp only [if_neg h]
      exact Poly.const _
  · intro y
    simp

theorem single {b : Rˣ} (hb : b ∈ Set.range u) : Monomial L u (fun _ => b) := by
  simpa only [zpow_one] using atom hb (Poly.const (L:=L) 1)

theorem mul (hv : Monomial L u V) (hw : Monomial L u W) :
    Monomial L u (fun y => V y * W y) := by
  obtain ⟨e,he,hv'⟩ := hv
  obtain ⟨g,hg,hw'⟩ := hw
  refine ⟨fun i y => e i y + g i y, fun i => (he i).add (hg i), ?_⟩
  intro y
  simp only [hv', hw', zpow_add, prod_mul_distrib]

theorem inv (hv : Monomial L u V) :
    Monomial L u (fun y => (V y)⁻¹) := by
  obtain ⟨e,he,hv'⟩ := hv
  refine ⟨fun i y => -e i y, fun i => (he i).neg, ?_⟩
  intro y
  simp only [hv', zpow_neg, prod_inv_distrib]

theorem zpow (hv : Monomial L u V) (n : ℤ) :
    Monomial L u (fun y => (V y)^n) := by
  obtain ⟨e,he,hv'⟩ := hv
  refine ⟨fun i y => e i y * n, fun i => (he i).mul_const n, ?_⟩
  intro y
  simp only [hv', zpow_mul, prod_zpow]

theorem prod {α : Type*} [Fintype α] {F : α → Y → Rˣ}
    (hF : ∀ i, Monomial L u (F i)) :
    Monomial L u (fun y => ∏ i, F i y) := by
  choose e he h using hF
  refine ⟨fun r y => ∑ i, e i r y,
    fun r => Poly.sum (p:=fun i => e i r) (fun i => he i r), ?_⟩
  intro y
  simp_rw [h]
  rw [prod_comm]
  simp only [Scales.pow_sum]

end Monomial

/-- The parameter t can be nilpotent, so its combined exponent is a
natural number. Only the fixed unit bases receive signed exponents. -/
def Template (L : Y → σ → ℤ) (u : ρ → Rˣ) (t : R) (F : Y → R) : Prop :=
  ∃ (n : Y → ℕ) (V : Y → Rˣ), Poly L 2 (fun y => n y) ∧ Monomial L u V ∧
    ∀ y, F y = t^(n y) * (V y:R)

namespace Template
variable {t : R} {F G : Y → R}

theorem unit {V : Y → Rˣ} (h : Monomial L u V) :
    Template L u t (fun y => (V y:R)) :=
  ⟨fun _ => 0, V, by simp only [Nat.cast_zero]; exact Poly.const _, h,
    fun _ => by simp⟩

theorem param {n : Y → ℕ} (hn : Poly L 2 (fun y => n y)) :
    Template L u t (fun y => t^(n y)) :=
  ⟨n, fun _ => 1, hn, ⟨fun _ _ => 0, fun _ => Poly.const _, by simp⟩, by simp⟩

theorem mul (hf : Template L u t F) (hg : Template L u t G) :
    Template L u t (fun y => F y * G y) := by
  obtain ⟨n,V,hn,hv,hf'⟩ := hf
  obtain ⟨m,W,hm,hw,hg'⟩ := hg
  refine ⟨fun y => n y + m y, fun y => V y * W y,
    by simp only [Nat.cast_add]; exact hn.add hm, hv.mul hw, ?_⟩
  intro y
  dsimp only
  rw [hf', hg', pow_add, Units.val_mul]
  ring

theorem prod {α : Type*} [Fintype α] {P : α → Y → R}
    (hp : ∀ i, Template L u t (P i)) :
    Template L u t (fun y => ∏ i, P i y) := by
  choose n V hn hv h using hp
  refine ⟨fun y => ∑ i, n i y, fun y => ∏ i, V i y, ?_, Monomial.prod hv, ?_⟩
  · simp only [Nat.cast_sum]
    exact Poly.sum (p:=fun i y => (n i y:ℤ)) hn
  · intro y
    simp only [h, prod_mul_distrib]
    rw [← prod_pow_eq_pow_sum]
    exact congrArg (_ * ·) (map_prod (Units.coeHom R) (fun i => V i y) univ).symm

theorem collect (hf : Template L u t F) :
    ∃ (n : Y → ℕ) (e : ρ → Y → ℤ),
      Poly L 2 (fun y => n y) ∧ (∀ i, Poly L 2 (e i)) ∧
      ∀ y, F y = t^(n y) * ∏ i, zp (u i) (e i y) := by
  obtain ⟨n,V,hn,⟨e,he,hv⟩,hf'⟩ := hf
  refine ⟨n,e,hn,he,fun y => ?_⟩
  rw [hf', hv]
  exact congrArg (_ * ·) (map_prod (Units.coeHom R) (fun i => u i ^ e i y) univ)

end Template
end Monomials

/-! ## All original and auxiliary coordinates in one vector -/

abbrev Axis (d h k : ℕ) := Fin d ⊕ Fin h ⊕ Fin k ⊕ Fin k ⊕ Fin k

def digitsVec (z : Word B d) (i : Fin d) : ℤ := (z i).val

def jointVec (p : Point B d h k) : Axis d h k → ℤ :=
  Sum.elim (digitsVec p.1) (Sum.elim p.2.1
    (Sum.elim (fun j => (p.2.2 j).1) (Sum.elim
      (fun j => ((p.2.2 j).2.1:ℤ)) (fun j => ((p.2.2 j).2.2:ℤ)))))

theorem axes_count (d h k : ℕ) : Fintype.card (Axis d h k) = d+h+3*k := by
  simp only [Axis, Fintype.card_sum, Fintype.card_fin]
  omega

theorem dimension_bound (hh : h ≤ 4*d-1) (hk : k ≤ d) :
    Fintype.card (Axis d h k) ≤ 8*d-1 := by
  rw [axes_count]
  omega

theorem digits_affine {f : Word B d → ℤ} (hf : IntAffine f) :
    Poly digitsVec 1 f := by
  obtain ⟨c,u,hf'⟩ := hf
  rw [show f = fun z => c + ∑ i, u i * (digitsVec z i) from funext hf']
  exact (Poly.const _).add (Poly.sum (p:=fun i z => u i * digitsVec z i)
    (fun i => (Poly.coord i).const_mul _))

theorem lift_digits {n : ℕ} {f : Word B d → ℤ} (hf : Poly digitsVec n f) :
    Poly jointVec n (fun p : Point B d h k => f p.1) :=
  hf.lift Prod.fst Sum.inl (by intros; rfl)

theorem joint_affine {f : Word B d → ℤ} (hf : IntAffine f) :
    Poly jointVec 1 (fun p : Point B d h k => f p.1) :=
  lift_digits (digits_affine hf)

theorem ordinary_affine (i : Fin h) :
    Poly jointVec 1 (fun p : Point B d h k => p.2.1 i) :=
  Poly.coord (Sum.inr (Sum.inl i))

theorem first_affine (j : Fin k) :
    Poly jointVec 1 (fun p : Point B d h k => (p.2.2 j).1) :=
  Poly.coord (Sum.inr (Sum.inr (Sum.inl j)))

theorem second_affine (j : Fin k) :
    Poly jointVec 1 (fun p : Point B d h k => ((p.2.2 j).2.1:ℤ)) :=
  Poly.coord (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))

theorem third_affine (j : Fin k) :
    Poly jointVec 1 (fun p : Point B d h k => ((p.2.2 j).2.2:ℤ)) :=
  Poly.coord (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))

theorem j_affine (m : Fin 4) (j : Fin k) :
    Poly jointVec 1 (fun p : Point B d h k => jIndex m (p.2.2 j)) :=
  ((first_affine j).add (second_affine j)).add (Poly.const _)

theorem sign_affine (m : Fin 4) (j : Fin k) :
    Poly jointVec 1 (fun p : Point B d h k => signExp m (p.2.2 j)) := by
  by_cases hm : m.val < 2
  · simp only [signExp, if_pos hm]
    exact j_affine m j
  · simp only [signExp, if_neg hm]
    exact ((first_affine j).add (second_affine j)).add (Poly.const _)

theorem arg_affine (b : ℕ) (m : Fin 4) (j : Fin k) :
    Poly jointVec 1 (fun p : Point B d h k => argExp b m (p.2.2 j)) := by
  by_cases hm : m.val < 2
  · simp only [argExp, if_pos hm]
    exact (((first_affine j).sub (second_affine j)).const_mul _).add (third_affine j)
  · simp only [argExp, if_neg hm]
    by_cases he : m.val = 2
    · simp only [if_pos he]
      exact ((first_affine j).const_mul _).add (third_affine j)
    · simp only [if_neg he]
      exact ((first_affine j).const_mul _).add ((third_affine j).neg.sub (Poly.const 1))

theorem t_quadratic (m : Fin 4) (j : Fin k) :
    Poly jointVec 2 (fun p : Point B d h k => (tExp m (p.2.2 j):ℤ)) := by
  by_cases hm : m.val < 2
  · simp only [tExp, if_pos hm]
    exact (j_affine m j).neg.thetaDegree
  · simp only [tExp, if_neg hm, Nat.cast_add, Nat.cast_mul]
    exact ((first_affine j).thetaDegree.add
      (second_affine j).neg.thetaDegree).add ((second_affine j).mul (third_affine j))

/-- This includes v_i(z)(b(a-c)+r) and v_i(z)(b l-k-1) as ordinary
products of two affine forms in the joint variables. -/
theorem cross_quadratic {f : Word B d → ℤ} (hf : IntAffine f)
    (b : ℕ) (m : Fin 4) (j : Fin k) :
    Poly jointVec 2 (fun p : Point B d h k => f p.1 * argExp b m (p.2.2 j)) :=
  (joint_affine hf).mul (arg_affine b m j)

/-! ## The list of bases does not depend on a point or a mode -/

/-- Three scalar units, the U and single-theta lists, all pair slots
(the unused lower-triangular exponents may be zero), and external units. -/
abbrev Tag (ι : Type*) (a : ℕ) := Fin 3 ⊕ ι ⊕ ι ⊕ (ι × ι) ⊕ Fin a

omit [LinearOrder ι] in
theorem base_count (ι : Type*) [Fintype ι] (a : ℕ) :
    Fintype.card (Tag ι a) = 3 + 2*Fintype.card ι + Fintype.card ι ^ 2 + a := by
  simp only [Tag, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

def bases (A : Bases R ι a) : Tag ι a → Rˣ :=
  Sum.elim (fun i : Fin 3 => if i.val = 0 then -1 else if i.val = 1 then A.g else A.lam)
    (Sum.elim A.U (Sum.elim A.x (Sum.elim (fun p => A.y p.1 p.2) A.c)))

section BaseLemmas
variable (A : Bases R ι a)
omit [Fintype ι] [LinearOrder ι]

lemma base_sign : (-1:Rˣ) ∈ Set.range (bases A) := ⟨Sum.inl 0, rfl⟩
lemma base_g : A.g ∈ Set.range (bases A) := ⟨Sum.inl 1, rfl⟩
lemma base_lam : A.lam ∈ Set.range (bases A) := ⟨Sum.inl 2, rfl⟩
lemma base_U (i : ι) : A.U i ∈ Set.range (bases A) := ⟨Sum.inr (Sum.inl i), rfl⟩
lemma base_x (i : ι) : A.x i ∈ Set.range (bases A) :=
  ⟨Sum.inr (Sum.inr (Sum.inl i)), rfl⟩
lemma base_y (i j : ι) : A.y i j ∈ Set.range (bases A) :=
  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (i,j)))), rfl⟩
lemma base_c (i : Fin a) : A.c i ∈ Set.range (bases A) :=
  ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr i))), rfl⟩
end BaseLemmas

section Scales

variable {Y σ : Type*} {L : Y → σ → ℤ} {v : Y → ι → ℤ}

omit [LinearOrder ι] in
theorem A_quadratic (hv : ∀ i, Poly L 1 (fun y => v y i)) (i : ι) :
    Poly L 2 (fun y => Scales.A (v y) i) := by
  simp only [Scales.A, pow_two]
  exact (((hv i).mul (hv i)).const_mul 2).sub ((hv i).mul
    (Poly.sum (p:=fun j y => v y j) hv))

omit [Fintype ι] in
theorem B_quadratic_pair (hv : ∀ i, Poly L 1 (fun y => v y i)) (i j : ι) :
    Poly L 2 (fun y => Scales.B (v y) i j) := by
  by_cases hij : i<j
  · simp only [Scales.B, if_pos hij]
    exact (hv i).mul (hv j)
  · simp only [Scales.B, if_neg hij]
    exact Poly.const _

theorem D_quadratic (hv : ∀ i, Poly L 1 (fun y => v y i)) :
    Poly L 2 (fun y => Scales.D (v y)) :=
  (Poly.sum (p:=fun i y => Scales.A (v y) i) (A_quadratic hv)).add
    (Poly.sum (p:=fun i y => ∑ j, Scales.B (v y) i j)
      (fun i => Poly.sum (p:=fun j y => Scales.B (v y) i j) (B_quadratic_pair hv i)))

theorem mixed_monomial (A : Bases R ι a) (hv : ∀ i, Poly L 1 (fun y => v y i)) :
    Monomial L (bases A) (fun z => mixed (v z) A.x A.y) := by
  unfold mixed
  apply Monomial.mul
  · exact Monomial.prod (F:=fun i z => A.x i ^ Scales.A (v z) i)
      (fun i => Monomial.atom (base_x A i) (A_quadratic hv i))
  · exact Monomial.prod (F:=fun i z => ∏ j, A.y i j ^ Scales.B (v z) i j)
      (fun i => Monomial.prod (F:=fun j z => A.y i j ^ Scales.B (v z) i j)
        (fun j => Monomial.atom (base_y A i j) (B_quadratic_pair hv i j)))

theorem ordinary_scale (A : Bases R ι a) (hv : ∀ i, Poly L 1 (fun y => v y i)) :
    Monomial L (bases A) (fun z => thetaScale (v z) A.g A.U A.x A.y) := by
  unfold thetaScale
  apply Monomial.mul _ (mixed_monomial A hv).inv
  apply Monomial.mul (Monomial.atom (base_g A) ((D_quadratic hv).sub (Poly.const 1)))
  exact Monomial.prod (F:=fun i z => A.U i ^ chooseTwo (v z i))
    (fun i => Monomial.atom (base_U A i) (hv i).choose)

theorem quotient_scale (A : Bases R ι a) (b : ℤ)
    (hv : ∀ i, Poly L 1 (fun y => v y i)) :
    Monomial L (bases A) (fun z => quotientScale b (v z) A.g A.U A.x A.y) := by
  unfold quotientScale
  apply Monomial.mul _ ((mixed_monomial A hv).zpow (1-b^2))
  apply Monomial.mul (Monomial.atom (base_g A) ((D_quadratic hv).const_mul (b^2-1)))
  exact Monomial.prod
    (F:=fun i z => A.U i ^ (chooseTwo (b*v z i) - chooseTwo (v z i)))
    (fun i => Monomial.atom (base_U A i) (((hv i).const_mul b).choose.sub (hv i).choose))

omit [LinearOrder ι] in
theorem argument_cross (A : Bases R ι a) (hv : ∀ i, Poly L 1 (fun y => v y i))
    {f : Y → ℤ} (hf : Poly L 1 f) :
    Monomial L (bases A) (fun z => argument (v z) A.U ^ f z) := by
  simp only [argument, ← prod_zpow, ← zpow_mul]
  exact Monomial.prod (F:=fun i z => A.U i ^ (v z i * f z))
    (fun i => Monomial.atom (base_U A i) ((hv i).mul hf))

end Scales

/-! ## Combining all affine indices and quadratic scales -/

theorem ordinary_template (t : R) (A : Bases R ι a)
    {v : Word B d → ι → ℤ} (hv : ∀ i, IntAffine (fun z => v z i)) (l : Fin h) :
    Template jointVec (bases A) t
      (fun p : Point B d h k => ordinaryTerm t A (v p.1) (p.2.1 l)) := by
  let V (p : Point B d h k) := v p.1
  have hV : ∀ i, Poly jointVec 1 (fun p => V p i) := fun i => joint_affine (hv i)
  unfold ordinaryTerm zp
  exact (Template.unit (ordinary_scale A hV)).mul
    (((Template.unit (Monomial.atom (base_sign A) ((ordinary_affine l).mono (by decide : 1 ≤ 2)))).mul
      (Template.param (n:=fun p => degree (p.2.1 l)) (ordinary_affine l).thetaDegree)).mul
        (Template.unit (argument_cross A hV (ordinary_affine l))))

theorem quotient_template (t : R) (A : Bases R ι a)
    {w : Word B d → ι → ℤ} (hw : ∀ i, IntAffine (fun z => w z i))
    (b : ℕ) (m : Fin 4) (j : Fin k) :
    Template jointVec (bases A) t
      (fun p : Point B d h k => quotientTerm t A b (w p.1) m (p.2.2 j)) := by
  let V (p : Point B d h k) := w p.1
  have hV : ∀ i, Poly jointVec 1 (fun p => V p i) := fun i => joint_affine (hw i)
  unfold quotientTerm tripleTerm zp
  refine Template.mul (Template.unit (quotient_scale A b hV)) ?_
  refine Template.mul (Template.unit (Monomial.single (base_lam A)).inv) ?_
  refine Template.mul ?_ (Template.unit (argument_cross A hV (arg_affine b m j)))
  refine Template.mul (Template.unit (Monomial.atom (base_sign A)
    ((sign_affine m j).mono (by decide : 1 ≤ 2)))) ?_
  exact Template.param (n:=fun p : Point B d h k => tExp m (p.2.2 j)) (t_quadratic m j)

omit [LinearOrder ι] in
theorem external_template (t : R) (A : Bases R ι a)
    {Q : Fin a → Word B d → ℤ} (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    Template jointVec (bases A) t
      (fun p : Point B d h k => external A (fun i => Q i p.1)) := by
  exact Template.prod (P:=fun i (p : Point B d h k) => zp (A.c i) (Q i p.1))
    (fun i => Template.unit (Monomial.atom (base_c A i) (lift_digits (hQ i))))

theorem joint_template (t : R) (A : Bases R ι a) (b : Fin k → ℕ)
    {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
    {Q : Fin a → Word B d → ℤ}
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) (s : Mode k) :
    Template jointVec (bases A) t (jointTerm t A b v w Q s) := by
  unfold jointTerm
  apply Template.mul _ (external_template (h:=h) (k:=k) t A hQ)
  exact (Template.prod (P:=fun i (p : Point B d h k) => ordinaryTerm t A (v i p.1) (p.2.1 i))
    (fun i => ordinary_template (k:=k) t A (v:=v i) (hv i) i)).mul
    (Template.prod (P:=fun j (p : Point B d h k) => quotientTerm t A (b j) (w j p.1) (s j) (p.2.2 j))
      (fun j => quotient_template (h:=h) t A (w:=w j) (hw j) (b j) (s j) j))

/-- One exact combined exponent template for every mode.
A single set of bases serves every box. All exponents, including the
nonnegative t-degree, have integral-valued rational extensions with
total degree at most two in *all* variables. -/
theorem joint_quadratic {t : R} (ht : t^(M+1) = 0)
    (A : Bases R ι a) (hl : A.lam.val = jacobi M t) (b : Fin k → ℕ)
    {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
    {Q : Fin a → Word B d → ℤ}
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ (n : Mode k → Point B d h k → ℕ)
      (e : Mode k → Tag ι a → Point B d h k → ℤ),
      (∀ s, Poly jointVec 2 (fun p => (n s p:ℤ))) ∧
      (∀ s i, Poly jointVec 2 (e s i)) ∧
      ∀ Ω : Finset (Word B d),
        (∑ z ∈ Ω, (∏ i, ordinary M t A (v i z)) *
          (∏ j, quotient ht A (b j) (w j z)) * external A (fun r => Q r z)) =
        ∑ s : Mode k, ∑ p ∈ jointBox M h b s Ω,
          t^(n s p) * ∏ i : Tag ι a, zp (bases A i) (e s i p) := by
  choose n e hn he hsum using fun s => (joint_template t A b hv hw hQ s).collect
  refine ⟨n,e,hn,he,fun Ω => ?_⟩
  rw [joint_expansion ht A hl b v w Q Ω]
  exact sum_congr rfl fun s _ => sum_congr rfl fun p _ => hsum s p

/-! ## An explicit cartesian product in the full integer lattice -/

def digitLimits (u : Word B d) (l i : Fin d) : ℤ × ℤ :=
  if i < l then (0,B) else if i = l then (0,(u l).val)
  else ((u i).val, (u i).val + 1)

def firstLimits (M : ℕ) (m : Fin 4) : ℤ × ℤ :=
  if m.val < 2 then (0,(M:ℤ)+1) else (-(M:ℤ),(M:ℤ)+2)

def secondLimits (M : ℕ) (m : Fin 4) : ℤ × ℤ :=
  if m.val < 2 then (0,(M:ℤ)+1) else (1,(M:ℤ)+1)

def thirdLimits (M b : ℕ) (m : Fin 4) : ℤ × ℤ :=
  if m.val < 2 then (0,b) else (0,(M:ℤ)+1)

def limits (M h : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d) :
    Axis d h k → ℤ × ℤ :=
  Sum.elim (digitLimits u l)
    (Sum.elim (fun _ => (-(M:ℤ),(M:ℤ)+2))
      (Sum.elim (fun j => firstLimits M (s j))
        (Sum.elim (fun j => secondLimits M (s j))
          (fun j => thirdLimits M (b j) (s j)))))

def interval (p : ℤ × ℤ) : Finset ℤ := Ico p.1 p.2

def flatBox (M h : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d) :
    Finset (Axis d h k → ℤ) :=
  Fintype.piFinset (fun i => interval (limits M h b s u l i))

lemma digitBounds (u : Word B d) (l i : Fin d) {z : ℤ}
    (hz : z ∈ interval (digitLimits u l i)) : 0 ≤ z ∧ z < B := by
  unfold interval digitLimits at hz
  split_ifs at hz <;> simp only [mem_Ico] at hz <;> omega

lemma digit_mem (u z : Word B d) (l i : Fin d) :
    digitsVec z i ∈ interval (digitLimits u l i) ↔
      z i ∈ (if i < l then univ else if i = l then Iio (u l) else {u i}) := by
  unfold interval digitLimits digitsVec
  split_ifs <;> simp only [mem_Ico, mem_univ, mem_Iio, mem_singleton, iff_true] <;> omega

lemma triple_mem (M b : ℕ) (m : Fin 4) (p : Triple) :
    p ∈ tripleBox M b m ↔
      p.1 ∈ interval (firstLimits M m) ∧
      (p.2.1:ℤ) ∈ interval (secondLimits M m) ∧
      (p.2.2:ℤ) ∈ interval (thirdLimits M b m) := by
  simp only [tripleBox, firstInterval, secondInterval, thirdInterval, interval,
    firstLimits, secondLimits, thirdLimits, spanIdx, mem_product]
  split <;> simp only [mem_Ico, mem_Icc, mem_range] <;> omega

theorem flat_mem (M : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d)
    (l : Fin d) (p : Point B d h k) :
    jointVec p ∈ flatBox M h b s u l ↔ p ∈ jointBox M h b s (box u l) := by
  simp only [flatBox, jointBox, extras, box, Fintype.mem_piFinset, mem_product,
    jointVec, limits, Sum.forall, Sum.elim_inl, Sum.elim_inr, digit_mem, triple_mem,
    forall_and]
  have span (i : ℤ) : i ∈ interval (-(M:ℤ), (M:ℤ)+2) ↔ i ∈ spanIdx M := by
    simp only [interval, spanIdx, mem_Ico, mem_Icc]; omega
  simp only [span]

theorem jointVec_injective : Function.Injective (jointVec (B:=B) (d:=d) (h:=h) (k:=k)) := by
  intro p q he
  apply Prod.ext
  · funext i
    apply Fin.ext
    have h' : ((p.1 i).val:ℤ) = (q.1 i).val := congrFun he (Sum.inl i)
    omega
  · apply Prod.ext
    · funext i
      exact congrFun he (Sum.inr (Sum.inl i))
    · funext i
      apply Prod.ext
      · exact congrFun he (Sum.inr (Sum.inr (Sum.inl i)))
      · apply Prod.ext
        · have h' : ((p.2.2 i).2.1:ℤ) = (q.2.2 i).2.1 :=
            congrFun he (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
          omega
        · have h' : ((p.2.2 i).2.2:ℤ) = (q.2.2 i).2.2 :=
            congrFun he (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
          omega

theorem flat_preimage (M : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d)
    (z : Axis d h k → ℤ) (hz : z ∈ flatBox M h b s u l) :
    ∃ p : Point B d h k, p ∈ jointBox M h b s (box u l) ∧ jointVec p = z := by
  have hs := Fintype.mem_piFinset.mp hz
  have hd (i : Fin d) : 0 ≤ z (Sum.inl i) ∧ z (Sum.inl i) < B :=
    digitBounds u l i (hs (Sum.inl i))
  have hn (i : Fin k) : 0 ≤ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) := by
    have h' : z (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) ∈
        interval (secondLimits M (s i)) := hs (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    unfold interval secondLimits at h'
    split at h' <;> simp only [mem_Ico] at h' <;> omega
  have hk (i : Fin k) : 0 ≤ z (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) := by
    have h' : z (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) ∈
        interval (thirdLimits M (b i) (s i)) := hs (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
    unfold interval thirdLimits at h'
    split at h' <;> simp only [mem_Ico] at h' <;> omega
  let w : Word B d := fun i => ⟨(z (Sum.inl i)).toNat,by have := hd i; omega⟩
  let r (i : Fin h) := z (Sum.inr (Sum.inl i))
  let q (i : Fin k) : Triple := (z (Sum.inr (Sum.inr (Sum.inl i))),
    (z (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).toNat,
    (z (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))).toNat)
  let p : Point B d h k := (w,r,q)
  have he : jointVec p = z := by
    funext i
    rcases i with i|i|i|i|i
    · exact Int.toNat_of_nonneg (hd i).1
    · rfl
    · rfl
    · exact Int.toNat_of_nonneg (hn i)
    · exact Int.toNat_of_nonneg (hk i)
  refine ⟨p,(flat_mem M b s u l p).mp ?_,he⟩
  rwa [he]

theorem flat_sum (M : ℕ) (b : Fin k → ℕ) (s : Mode k) (u : Word B d) (l : Fin d)
    (F : (Axis d h k → ℤ) → R) :
    ∑ p ∈ jointBox M h b s (box u l), F (jointVec p) =
      ∑ z ∈ flatBox M h b s u l, F z := by
  refine sum_bij (fun p _ => jointVec p) ?_ ?_ ?_ (by intros; rfl)
  · exact fun p hp => (flat_mem M b s u l p).mpr hp
  · exact fun _ _ _ _ he => jointVec_injective he
  · intro z hz
    obtain ⟨p,hp,he⟩ := flat_preimage M b s u l z hz
    exact ⟨p,hp,he⟩

theorem side_bound {b : Fin k → ℕ} (hb : ∀ j, b j ≤ B)
    (M : ℕ) (s : Mode k) (u : Word B d) (l : Fin d) (i : Axis d h k) :
    #(interval (limits M h b s u l i)) ≤ 2*M+B+2 := by
  rw [interval, Int.card_Ico]
  rcases i with i|i|i|i|i
  · simp only [limits, Sum.elim_inl, digitLimits]
    split_ifs <;> simp only <;> omega
  · simp only [limits, Sum.elim_inl, Sum.elim_inr]; omega
  · simp only [limits, Sum.elim_inl, Sum.elim_inr, firstLimits]
    split <;> simp only <;> omega
  · simp only [limits, Sum.elim_inl, Sum.elim_inr, secondLimits]
    split <;> simp only <;> omega
  · have h' := hb i
    simp only [limits, Sum.elim_inr, thirdLimits]
    split <;> simp only <;> omega

lemma Poly.extend {Y σ : Type*} {L : Y → σ → ℤ} {n : ℕ} {f : Y → ℤ} (hf : Poly L n f) :
    ∃ F : (σ → ℤ) → ℤ, Poly id n F ∧ ∀ p, F (L p) = f p := by
  obtain ⟨P,dP,ev,hInt⟩ := hf
  choose F hF using hInt
  refine ⟨F, ⟨P,dP,hF,fun x => ⟨_,hF x⟩⟩, ?_⟩
  intro p
  exact Int.cast_injective (α:=ℚ) ((hF (L p)).symm.trans (ev p))

/-- The joint expression on a flat integer box. This is simultaneously
valid for every radix box. The first variable group has d coordinates,
the second has h and the last three have k each. -/
theorem flat_quadratic {t : R} (ht : t^(M+1) = 0)
    (A : Bases R ι a) (hl : A.lam.val = jacobi M t) (b : Fin k → ℕ)
    {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
    {Q : Fin a → Word B d → ℤ}
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ (T : Mode k → (Axis d h k → ℤ) → ℤ)
      (E : Mode k → Tag ι a → (Axis d h k → ℤ) → ℤ),
      (∀ s, Poly id 2 (T s)) ∧ (∀ s i, Poly id 2 (E s i)) ∧
      (∀ s (u : Word B d) l, ∀ z ∈ flatBox M h b s u l, 0 ≤ T s z) ∧
      ∀ (u : Word B d) (l : Fin d),
        (∑ z ∈ box u l, (∏ i, ordinary M t A (v i z)) *
          (∏ j, quotient ht A (b j) (w j z)) * external A (fun r => Q r z)) =
        ∑ s : Mode k, ∑ z ∈ flatBox M h b s u l,
          t^(T s z).toNat * ∏ i : Tag ι a, zp (bases A i) (E s i z) := by
  obtain ⟨n,e,hn,he,hs⟩ := joint_quadratic ht A hl b hv hw hQ
  choose T hT en using fun s => (hn s).extend
  choose E hE ee using fun s i => (he s i).extend
  refine ⟨T,E,hT,hE,?_,?_⟩
  · intro s u l z hz
    obtain ⟨p,_,rfl⟩ := flat_preimage M b s u l z hz
    rw [en]
    exact Int.natCast_nonneg _
  · intro u l
    rw [hs]
    refine sum_congr rfl ?_
    intro s _
    rw [← flat_sum M b s u l
      (fun z => t^(T s z).toNat * ∏ i : Tag ι a, zp (bases A i) (E s i z))]
    refine sum_congr rfl ?_
    intro p _
    simp only [en, ee, Int.toNat_natCast]

/-! ## Size bounds and the subsequent positive-exponent shift -/

omit [LinearOrder ι] in
theorem branch_count (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Fintype.card ((ι → Bool) × Mode k) = 2^Fintype.card ι * 4^k := by
  classical
  rw [Fintype.card_prod, Fintype.card_fun, mode_count, Fintype.card_bool]

theorem branch_bound (s d k : ℕ) (hs : s ≤ 3*d-1) (hk : k ≤ d) :
    2^s * 4^k ≤ 2^(5*d) := by
  rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem counts_for_digit_edge {z : Word B d} {i : ℕ} (hi : i < (schedule z).length) :
    let e := 1 + 2 * (Telescope.rest (schedule z).length i).card
    let c := 1 + (schedule z)[i].2
    Fintype.card (Axis d e c) ≤ 8*d-1 ∧ Fintype.card (Mode c) ≤ 4^d := by
  have he := ordinary_count z hi
  have hc := quotient_count z hi
  exact ⟨dimension_bound he hc,
    (mode_count _).trans_le (Nat.pow_le_pow_right (by omega) hc)⟩

lemma shift_one (u : Rˣ) (e : ℤ) (J : ℕ) (h : -(J:ℤ) ≤ e) :
    zp u e = (u:R)^(e+J).toNat * (↑u⁻¹:R)^J := by
  have h₀ : 0 ≤ e + J := by omega
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, Int.toNat_of_nonneg h₀, inv_pow, ← zpow_natCast, ← zpow_sub,
      add_sub_cancel_right]
  rfl

theorem shift_product {ρ : Type*} [Fintype ρ] (u : ρ → Rˣ)
    (e : ρ → ℤ) (J : ρ → ℕ) (hJ : ∀ i, -(J i:ℤ) ≤ e i) :
    ∏ i, zp (u i) (e i) =
      (∏ i, (u i:R)^(e i+J i).toNat) * ∏ i, (↑(u i)⁻¹:R)^(J i) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => shift_one _ _ _ (hJ i)

lemma shifted_nonnegative {σ : Type*} {f : (σ → ℤ) → ℤ} (hf : Poly id 2 f)
    (J : ℕ) (S : Finset (σ → ℤ)) (hJ : ∀ z ∈ S, |f z| ≤ (J:ℤ)) :
    Poly id 2 (fun z => f z + (J:ℤ)) ∧
      ∀ z ∈ S, 0 ≤ f z + (J:ℤ) ∧ f z + (J:ℤ) ≤ 2*J := by
  refine ⟨hf.add (Poly.const _), ?_⟩
  intro z hz
  have h := abs_le.mp (hJ z hz)
  omega

#print axioms four_modes
#print axioms fubini
#print axioms mode_count
#print axioms ordinary_sum
#print axioms quotient_sum
#print axioms joint_expansion
#print axioms Poly.choose
#print axioms Poly.thetaDegree
#print axioms axes_count
#print axioms dimension_bound
#print axioms t_quadratic
#print axioms cross_quadratic
#print axioms base_count
#print axioms mixed_monomial
#print axioms ordinary_scale
#print axioms quotient_scale
#print axioms argument_cross
#print axioms joint_template
#print axioms joint_quadratic
#print axioms jointVec_injective
#print axioms flat_mem
#print axioms flat_preimage
#print axioms flat_sum
#print axioms side_bound
#print axioms flat_quadratic
#print axioms branch_count
#print axioms branch_bound
#print axioms counts_for_digit_edge
#print axioms shift_product
#print axioms shifted_nonnegative

end ECIdentity.Joint
