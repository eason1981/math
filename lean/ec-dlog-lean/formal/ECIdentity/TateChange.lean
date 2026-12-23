import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-!
# An integral change to the long Tate equation

The input is an arbitrary long Weierstrass family reducing to the split
nodal cubic. Only the integer coefficient formula uses division. The
coordinate comparison, the lifting equations and their inverse hold over
any commutative ring, including in characteristics two and three.
-/

namespace ECIdentity.TateChange

open Finset PowerSeries
noncomputable section

/-- The division in the sixth coefficient takes place before base change. -/
theorem twelve_dvd (n : ℕ) : 12 ∣ n^3 * (5 + 7*n^2) := by
  have h : ∀ r : Fin 12, 12 ∣ r.val^3 * (5 + 7*r.val^2) := by decide
  have hn := (Nat.mod_modEq n 12).symm
  exact Nat.modEq_zero_iff_dvd.mp (((hn.pow 3).mul
    ((Nat.ModEq.refl 5).add ((Nat.ModEq.refl 7).mul (hn.pow 2)))).trans
      (Nat.modEq_zero_iff_dvd.mpr (h ⟨n % 12, Nat.mod_lt n (by decide)⟩)))

def sigma (k j : ℕ) : ℕ := ∑ n ∈ j.divisors, n^k

def sixth (j : ℕ) : ℕ := ∑ n ∈ j.divisors, n^3 * (5 + 7*n^2) / 12

theorem sixth_exact (j : ℕ) : 12 * sixth j = 5 * sigma 3 j + 7 * sigma 5 j := by
  simp only [sixth, sigma, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [Nat.mul_div_cancel' (twelve_dvd n)]
  ring

variable {R : Type*} [CommRing R]

def A4 : R⟦X⟧ := PowerSeries.mk fun j => -(5:R) * (sigma 3 j : R)

def A6 : R⟦X⟧ := PowerSeries.mk fun j => -(sixth j : R)

theorem A4_zero : constantCoeff (A4 : R⟦X⟧) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, A4, coeff_mk]
  simp [sigma]

theorem A6_zero : constantCoeff (A6 : R⟦X⟧) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, A6, coeff_mk]
  simp [sixth]

theorem A4_one : coeff 1 (A4 : R⟦X⟧) = -5 := by simp [A4, sigma]

theorem A6_one : coeff 1 (A6 : R⟦X⟧) = -1 := by simp [A6, sixth]

/-- The long Weierstrass equation, left side minus right side. -/
def W (a1 a2 a3 a4 a6 x y : R) : R :=
  y^2 + a1*x*y + a3*y - (x^3 + a2*x^2 + a4*x + a6)

def B1 (a1 s u : R) : R := a1 + 2*s - u

def B2 (a1 a2 r s : R) : R := a2 - s*a1 + 3*r - s^2

def B3 (a1 a3 r w : R) : R := a3 + r*a1 + 2*w

def B4 (a1 a2 a3 a4 r s w u c4 : R) : R :=
  a4 - s*a3 + 2*r*a2 - (w+r*s)*a1 + 3*r^2 - 2*s*w - u^4*c4

def B6 (a1 a2 a3 a4 a6 r w u c6 : R) : R :=
  a6 + r*a4 + r^2*a2 + r^3 - w*a3 - r*w*a1 - w^2 - u^6*c6

/-- Coefficient comparison without completing a square or a cube.
Here c4 and c6 denote the two coefficients of the target equation. -/
theorem change_identity (a1 a2 a3 a4 a6 r s w u c4 c6 x y : R) :
    W a1 a2 a3 a4 a6 (u^2*x + r) (u^3*y + u^2*s*x + w) =
      u^6 * W 1 0 0 c4 c6 x y +
      u^5 * B1 a1 s u * x*y - u^4 * B2 a1 a2 r s * x^2 +
      u^3 * B3 a1 a3 r w * y - u^2 * B4 a1 a2 a3 a4 r s w u c4 * x -
      B6 a1 a2 a3 a4 a6 r w u c6 := by
  unfold W B1 B2 B3 B4 B6
  ring

/-!
## Coefficient comparison at arbitrary order

Jet n x y a d means that x and y have constant term a and coincide below
order n. The difference at order n is d. The witness is the full tail
of the difference, so products need only the ordinary product rule.
-/

structure Jet (n : ℕ) (x y : R⟦X⟧) (a d : R) : Prop where
  left : constantCoeff x = a
  right : constantCoeff y = a
  tail : ∃ q : R⟦X⟧, x - y = X^n * q ∧ constantCoeff q = d

namespace Jet

variable {x y z w : R⟦X⟧} {n : ℕ} {a b d e : R}

lemma of_coeff (hx : constantCoeff x = a) (hy : constantCoeff y = a)
    (hl : ∀ i < n, coeff i x = coeff i y)
    (hd : coeff n x - coeff n y = d) : Jet n x y a d := by
  obtain ⟨q, hq⟩ := (X_pow_dvd_iff (φ := x-y) (n := n)).mpr
    (fun i hi => by rw [map_sub, hl i hi, sub_self])
  refine ⟨hx, hy, q, hq, ?_⟩
  rw [← map_sub, hq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply] at hd
  exact hd

lemma lower (h : Jet n x y a d) (i : ℕ) (hi : i < n) : coeff i x = coeff i y := by
  obtain ⟨q, hq, _⟩ := h.tail
  rw [← sub_eq_zero, ← map_sub, hq, coeff_X_pow_mul', if_neg (not_le.mpr hi)]

lemma top (h : Jet n x y a d) : coeff n x - coeff n y = d := by
  obtain ⟨q, hq, hd⟩ := h.tail
  rw [← map_sub, hq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, hd]

lemma fixed (hx : constantCoeff x = a) : Jet n x x a 0 :=
  ⟨hx, hx, 0, by simp, by simp⟩

lemma add (hx : Jet n x y a d) (hz : Jet n z w b e) :
    Jet n (x+z) (y+w) (a+b) (d+e) := by
  obtain ⟨q, hq, hqd⟩ := hx.tail
  obtain ⟨p, hp, hpe⟩ := hz.tail
  refine ⟨by rw [map_add, hx.left, hz.left], by rw [map_add, hx.right, hz.right],
    q+p, ?_, by rw [map_add, hqd, hpe]⟩
  rw [mul_add, ← hq, ← hp]
  ring

lemma sub (hx : Jet n x y a d) (hz : Jet n z w b e) :
    Jet n (x-z) (y-w) (a-b) (d-e) := by
  obtain ⟨q, hq, hqd⟩ := hx.tail
  obtain ⟨p, hp, hpe⟩ := hz.tail
  refine ⟨by rw [map_sub, hx.left, hz.left], by rw [map_sub, hx.right, hz.right],
    q-p, ?_, by rw [map_sub, hqd, hpe]⟩
  rw [mul_sub, ← hq, ← hp]
  ring

lemma mul (hx : Jet n x y a d) (hz : Jet n z w b e) :
    Jet n (x*z) (y*w) (a*b) (d*b+a*e) := by
  obtain ⟨q, hq, hqd⟩ := hx.tail
  obtain ⟨p, hp, hpe⟩ := hz.tail
  refine ⟨by rw [map_mul, hx.left, hz.left], by rw [map_mul, hx.right, hz.right],
    q*z+y*p, ?_, by rw [map_add, map_mul, map_mul, hqd, hz.left, hx.right, hpe]⟩
  rw [mul_add, ← mul_assoc, ← hq, mul_left_comm (X^n) y, ← hp]
  ring

lemma pow (hx : Jet n x y a d) (k : ℕ) :
    Jet n (x^k) (y^k) (a^k) ((k:R)*a^(k-1)*d) := by
  induction k with
  | zero => simpa using (fixed (n := n) (R := R) (x := 1) (map_one _))
  | succ k ih =>
    rw [pow_succ, pow_succ y, pow_succ a, Nat.succ_sub_one]
    have h := ih.mul hx
    rw [show (k:R)*a^(k-1)*d*a + a^k*d = ((k+1:ℕ):R)*a^k*d by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, pow_succ]; ring] at h
    exact h

lemma subst (hx : Jet n x y 0 d) {F : R⟦X⟧} (hF : constantCoeff F = 0) :
    Jet n (F.subst x) (F.subst y) 0 (coeff 1 F * d) := by
  have h₁ := HasSubst.of_constantCoeff_zero' hx.left
  have h₂ := HasSubst.of_constantCoeff_zero' hx.right
  refine of_coeff (constantCoeff_subst_eq_zero hx.left F hF)
    (constantCoeff_subst_eq_zero hx.right F hF) ?_ ?_
  · intro i hi
    rw [coeff_subst' h₁, coeff_subst' h₂]
    exact finsum_congr fun k => by rw [(hx.pow k).lower i hi]
  · rw [coeff_subst' h₁, coeff_subst' h₂, ← finsum_sub_distrib
      (coeff_subst_finite' h₁ F n) (coeff_subst_finite' h₂ F n), finsum_eq_single _ 1]
    · rw [pow_one, pow_one, ← smul_sub, hx.top, smul_eq_mul]
    · intro k hk
      rw [← smul_sub, (hx.pow k).top]
      obtain _ | _ | k := k
      · simp
      · exact (hk rfl).elim
      · simp

end Jet

/-!
## The triangular system

The components are in the order t, w, r, s, u. The corresponding residuals
are B6, B4, B3, B2, B1.
-/

inductive Slot
  | t | w | r | s | u

open Slot

abbrev Five (A : Type*) := Slot → A

def base : Five R
  | u => 1
  | _ => 0

def jac (d : Five R) : Five R
  | t => d t
  | w => 5*d t - d w
  | r => d r + 2*d w
  | s => 3*d r - d s
  | u => 2*d s - d u

def solve (b : Five R) : Five R :=
  let dt := b t
  let dw := 5*dt - b w
  let dr := b r - 2*dw
  let ds := 3*dr - b s
  let du := 2*ds - b u
  fun
  | t => dt
  | w => dw
  | r => dr
  | s => ds
  | u => du

theorem jac_solve (b : Five R) : jac (solve b) = b := by
  funext i
  cases i <;> simp [solve, jac]

theorem solve_jac (d : Five R) : solve (jac d) = d := by
  funext i
  cases i <;> simp [solve, jac]

theorem jac_bijective : Function.Bijective (jac (R := R)) :=
  ⟨Function.LeftInverse.injective solve_jac, Function.RightInverse.surjective jac_solve⟩

structure Family (R : Type*) [CommRing R] where
  a1 : R⟦X⟧
  a2 : R⟦X⟧
  a3 : R⟦X⟧
  a4 : R⟦X⟧
  a6 : R⟦X⟧
  h1 : constantCoeff a1 = 1
  h2 : constantCoeff a2 = 0
  h3 : constantCoeff a3 = 0
  h4 : constantCoeff a4 = 0
  h6 : constantCoeff a6 = 0

def residual (a : Family R) (p : Five R⟦X⟧) : Five R⟦X⟧
  | t => B6 a.a1 a.a2 a.a3 a.a4 a.a6 (p r) (p w) (p u) ((A6 : R⟦X⟧).subst (p t))
  | w => B4 a.a1 a.a2 a.a3 a.a4 (p r) (p s) (p w) (p u) ((A4 : R⟦X⟧).subst (p t))
  | r => B3 a.a1 a.a3 (p r) (p w)
  | s => B2 a.a1 a.a2 (p r) (p s)
  | u => B1 a.a1 (p s) (p u)

def row (n : ℕ) (p : Five R⟦X⟧) : Five R := fun i => coeff n (p i)

def Close (n : ℕ) (p q : Five R⟦X⟧) : Prop := ∀ k < n, row k p = row k q

theorem residual_jet (a : Family R) {p q : Five R⟦X⟧} {n : ℕ}
    (hp : row 0 p = base) (hq : row 0 q = base) (hl : Close n p q) (i : Slot) :
    Jet n (residual a p i) (residual a q i) 0 (jac (row n p - row n q) i) := by
  have h (j : Slot) : Jet n (p j) (q j) (base j) ((row n p - row n q) j) := by
    exact Jet.of_coeff (by rw [← coeff_zero_eq_constantCoeff_apply]; exact congrFun hp j)
      (by rw [← coeff_zero_eq_constantCoeff_apply]; exact congrFun hq j)
      (fun k hk => congrFun (hl k hk) j) rfl
  have ha1 := Jet.fixed (n := n) a.h1
  have ha2 := Jet.fixed (n := n) a.h2
  have ha3 := Jet.fixed (n := n) a.h3
  have ha4 := Jet.fixed (n := n) a.h4
  have ha6 := Jet.fixed (n := n) a.h6
  have h2 := Jet.fixed (n := n) (x := (2 : R⟦X⟧)) (map_ofNat _ 2)
  have h3 := Jet.fixed (n := n) (x := (3 : R⟦X⟧)) (map_ofNat _ 3)
  have ht : Jet n (p t) (q t) 0 ((row n p - row n q) t) := h t
  have hw := h w
  have hr := h r
  have hs := h s
  have hu := h u
  cases i with
  | t =>
    have h₀ := ((ha6.add (hr.mul ha4)).add ((hr.pow 2).mul ha2)).add (hr.pow 3)
    have h₁ := ((h₀.sub (hw.mul ha3)).sub ((hr.mul hw).mul ha1)).sub (hw.pow 2)
    have h₂ := h₁.sub ((hu.pow 6).mul (ht.subst A6_zero))
    simpa [residual, B6, base, jac, A6_one] using h₂
  | w =>
    have h₀ := ((ha4.sub (hs.mul ha3)).add ((h2.mul hr).mul ha2)).sub
      ((hw.add (hr.mul hs)).mul ha1)
    have h₁ := (h₀.add (h3.mul (hr.pow 2))).sub ((h2.mul hs).mul hw)
    have h₂ := h₁.sub ((hu.pow 4).mul (ht.subst A4_zero))
    simpa [residual, B4, base, jac, A4_one, sub_eq_add_neg, add_comm] using h₂
  | r =>
    simpa [residual, B3, base, jac] using (ha3.add (hr.mul ha1)).add (h2.mul hw)
  | s =>
    simpa [residual, B2, base, jac, sub_eq_add_neg, add_comm] using
      ((ha2.sub (hs.mul ha1)).add (h3.mul hr)).sub (hs.pow 2)
  | u =>
    simpa [residual, B1, base, jac] using (ha1.add (h2.mul hs)).sub hu

theorem linearized (a : Family R) {p q : Five R⟦X⟧} {n : ℕ}
    (hp : row 0 p = base) (hq : row 0 q = base) (hl : Close n p q) :
    Close n (residual a p) (residual a q) ∧
      row n (residual a p) - row n (residual a q) = jac (row n p - row n q) := by
  exact ⟨fun k hk => funext fun i => (residual_jet a hp hq hl i).lower k hk,
    funext fun i => (residual_jet a hp hq hl i).top⟩

theorem residual_zero (a : Family R) {p : Five R⟦X⟧} (hp : row 0 p = base) :
    row 0 (residual a p) = 0 := by
  funext i
  rw [row, coeff_zero_eq_constantCoeff_apply]
  exact (residual_jet a (n := 0) hp hp (fun _ _ => rfl) i).left

/-!
## Lifting one coefficient and passage to all orders
-/

def perturb (n : ℕ) (p : Five R⟦X⟧) (d : Five R) : Five R⟦X⟧ :=
  fun i => p i + X^n * C (d i)

lemma perturb_close (n : ℕ) (p : Five R⟦X⟧) (d : Five R) :
    Close n (perturb n p d) p := by
  intro k hk
  funext i
  simp only [row, perturb, map_add, coeff_X_pow_mul', if_neg (not_le.mpr hk), add_zero]

lemma perturb_base {n : ℕ} (hn : 0 < n) {p : Five R⟦X⟧} (hp : row 0 p = base)
    (d : Five R) : row 0 (perturb n p d) = base :=
  (perturb_close n p d 0 hn).trans hp

lemma perturb_row (n : ℕ) (p : Five R⟦X⟧) (d : Five R) :
    row n (perturb n p d) - row n p = d := by
  funext i
  simp [row, perturb]

theorem perturb_residual (a : Family R) {n : ℕ} (hn : 0 < n)
    {p : Five R⟦X⟧} (hp : row 0 p = base) (d : Five R) :
    Close n (residual a (perturb n p d)) (residual a p) ∧
      row n (residual a (perturb n p d)) - row n (residual a p) = jac d := by
  have h := linearized a (perturb_base hn hp d) hp (perturb_close n p d)
  rw [perturb_row] at h
  exact h

def correction (a : Family R) (n : ℕ) (p : Five R⟦X⟧) : Five R :=
  solve (-row n (residual a p))

theorem correct_iff (a : Family R) {n : ℕ} (hn : 0 < n)
    {p : Five R⟦X⟧} (hp : row 0 p = base) (d : Five R) :
    row n (residual a (perturb n p d)) = 0 ↔ d = correction a n p := by
  have he := (perturb_residual a hn hp d).2
  constructor
  · intro h
    rw [h, zero_sub] at he
    rw [correction, he, solve_jac]
  · rintro rfl
    rw [correction, jac_solve, sub_eq_iff_eq_add, neg_add_cancel] at he
    exact he

theorem unique_correction (a : Family R) {n : ℕ} (hn : 0 < n)
    {p : Five R⟦X⟧} (hp : row 0 p = base) :
    ∃! d, row n (residual a (perturb n p d)) = 0 :=
  ⟨correction a n p, (correct_iff a hn hp _).mpr rfl,
    fun d hd => (correct_iff a hn hp d).mp hd⟩

def Good (a : Family R) (n : ℕ) (p : Five R⟦X⟧) : Prop :=
  row 0 p = base ∧ ∀ k ≤ n, row k (residual a p) = 0

def initial : Five R⟦X⟧ := fun i => C (base i)

theorem initial_base : row 0 (initial : Five R⟦X⟧) = base := by
  funext i
  exact coeff_zero_C _

def approx (a : Family R) : ℕ → Five R⟦X⟧
  | 0 => initial
  | n+1 => perturb (n+1) (approx a n) (correction a (n+1) (approx a n))

theorem approx_good (a : Family R) (n : ℕ) : Good a n (approx a n) := by
  induction n with
  | zero =>
    rw [approx]
    refine ⟨initial_base, fun k hk => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact residual_zero a initial_base
  | succ n ih =>
    rw [approx]
    refine ⟨perturb_base (Nat.succ_pos n) ih.1 _, fun k hk => ?_⟩
    rcases lt_or_eq_of_le hk with h | rfl
    · exact ((perturb_residual a (Nat.succ_pos n) ih.1 _).1 k h).trans (ih.2 k (by omega))
    · exact (correct_iff a (Nat.succ_pos n) ih.1 _).mpr rfl

/-- Every solution modulo S^(n+1) has the same coefficients through n,
irrespective of its higher coefficients. -/
theorem same_coefficients {a : Family R} {n : ℕ} {p q : Five R⟦X⟧}
    (hp : Good a n p) (hq : Good a n q) : Close (n+1) p q := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have lower : Close k p q := fun j hj => ih j hj (by omega)
    have he := (linearized a hp.1 hq.1 lower).2
    rw [hp.2 k (by omega), hq.2 k (by omega), sub_self] at he
    apply sub_eq_zero.mp
    apply jac_bijective.1
    rw [← he]
    funext i
    cases i <;> simp [jac]

def parameters (a : Family R) : Five R⟦X⟧ :=
  fun i => PowerSeries.mk fun n => row n (approx a n) i

theorem parameters_close (a : Family R) (n : ℕ) :
    Close (n+1) (parameters a) (approx a n) := by
  intro k hk
  have h := approx_good a n
  have h' : Good a k (approx a n) := ⟨h.1, fun j hj => h.2 j (by omega)⟩
  funext i
  rw [row, parameters, coeff_mk]
  exact congrFun (same_coefficients (approx_good a k) h' k (Nat.lt_succ_self k)) i

theorem parameters_base (a : Family R) : row 0 (parameters a) = base :=
  (parameters_close a 0 0 (by decide)).trans (approx_good a 0).1

theorem parameters_solve (a : Family R) : residual a (parameters a) = 0 := by
  funext i
  apply PowerSeries.ext
  intro n
  have h := approx_good a n
  have he := (linearized a (parameters_base a) h.1 (parameters_close a n)).1 n
    (Nat.lt_succ_self n)
  rw [h.2 n le_rfl] at he
  rw [Pi.zero_apply, map_zero]
  exact congrFun he i

theorem exists_unique_change (a : Family R) :
    ∃! p, row 0 p = base ∧ residual a p = 0 := by
  have good {p : Five R⟦X⟧} (h : row 0 p = base ∧ residual a p = 0) (n : ℕ) :
      Good a n p := by
    refine ⟨h.1, fun k _ => ?_⟩
    rw [h.2]
    funext i
    exact map_zero _
  refine ⟨parameters a, ⟨parameters_base a, parameters_solve a⟩, fun p hp => ?_⟩
  funext i
  apply PowerSeries.ext
  intro n
  exact congrFun (same_coefficients (good hp n)
    (good ⟨parameters_base a, parameters_solve a⟩ n) n (Nat.lt_succ_self n)) i

theorem scale_unit (a : Family R) : IsUnit (parameters a u) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  change IsUnit (row 0 (parameters a) u)
  rw [parameters_base]
  exact isUnit_one

lemma subst_origin {F : R⟦X⟧} (hF : constantCoeff F = 0) :
    F.subst (0 : R⟦X⟧) = 0 := by
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr hF
  have h : HasSubst (0 : R⟦X⟧) := .of_constantCoeff_zero' (map_zero _)
  rw [hg, subst_mul h, subst_X h, zero_mul]

/-- In particular a6 = S + O(S²) gives t = -S + O(S²). -/
theorem t_linear (a : Family R) : coeff 1 (parameters a t) = -coeff 1 a.a6 := by
  have hl : Close 1 (parameters a) initial := by
    intro k hk
    rw [show k = 0 by omega, initial_base, parameters_base]
  have h := congrFun (linearized a (parameters_base a) initial_base hl).2 t
  have he : residual a initial t = a.a6 := by
    simp [residual, B6, initial, base, subst_origin A6_zero]
  simp only [jac, Pi.sub_apply, row, parameters_solve, Pi.zero_apply, he, map_zero,
    zero_sub, initial, base, map_zero, sub_zero] at h
  exact h.symm

/-- On the lifted family the equation is multiplied by u^6. -/
theorem equation (a : Family R) (p : Five R⟦X⟧) (hp : residual a p = 0)
    (x y : R⟦X⟧) :
    W a.a1 a.a2 a.a3 a.a4 a.a6
      ((p u)^2*x + p r) ((p u)^3*y + (p u)^2*p s*x + p w) =
    (p u)^6 * W 1 0 0 ((A4 : R⟦X⟧).subst (p t)) ((A6 : R⟦X⟧).subst (p t)) x y := by
  have h (i : Slot) : residual a p i = 0 := congrFun hp i
  rw [change_identity (c4 := (A4 : R⟦X⟧).subst (p t))
    (c6 := (A6 : R⟦X⟧).subst (p t))]
  have h1 := h u
  have h2 := h s
  have h3 := h r
  have h4 := h w
  have h6 := h t
  simp only [residual] at h1 h2 h3 h4 h6
  simp [h1, h2, h3, h4, h6]

def forward (u r s w : R) (P : R × R) : R × R :=
  (u^2 * P.1 + r, u^3 * P.2 + u^2*s*P.1 + w)

def backward (v r s w : R) (P : R × R) : R × R :=
  (v^2 * (P.1-r), v^3 * (P.2 - s*(P.1-r) - w))

private lemma cancel_scale {u v : R} (h : u*v = 1) (n : ℕ) (x : R) :
    u^n * (v^n * x) = x := by
  rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul]

theorem forward_backward {u v : R} (h : u*v = 1) (r s w : R) (P : R × R) :
    forward u r s w (backward v r s w P) = P := by
  rcases P with ⟨x, y⟩
  simp only [forward, backward, cancel_scale h, sub_add_cancel, Prod.mk.injEq, true_and]
  rw [mul_comm (u^2) s, mul_assoc s, cancel_scale h]
  ring

theorem backward_forward {u v : R} (h : u*v = 1) (r s w : R) (P : R × R) :
    backward v r s w (forward u r s w P) = P := by
  rcases P with ⟨x, y⟩
  have h' : v*u = 1 := by rw [mul_comm, h]
  simp only [forward, backward, add_sub_cancel_right, cancel_scale h',
    Prod.mk.injEq, true_and]
  rw [show u^3*y + u^2*s*x + w - s*(u^2*x) - w = u^3*y by ring, cancel_scale h']

theorem forward_bijective {u : R} (hu : IsUnit u) (r s w : R) :
    Function.Bijective (forward u r s w) := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨Function.LeftInverse.injective (backward_forward hv r s w),
    Function.RightInverse.surjective (forward_backward hv r s w)⟩

theorem equation_iff (a : Family R) (x y : R⟦X⟧) :
    let p := parameters a
    W a.a1 a.a2 a.a3 a.a4 a.a6
      ((p u)^2*x+p r) ((p u)^3*y+(p u)^2*p s*x+p w) = 0 ↔
      W 1 0 0 ((A4 : R⟦X⟧).subst (p t)) ((A6 : R⟦X⟧).subst (p t)) x y = 0 := by
  dsimp only
  rw [equation a _ (parameters_solve a)]
  constructor
  · intro h
    exact ((scale_unit a).pow 6).mul_left_cancel (h.trans (mul_zero _).symm)
  · intro h
    rw [h, mul_zero]

/-!
## The nodal coordinate and its first variation

At t = 0, x = c/(1-c)^2 and y = c^2/(1-c)^3. We keep the two
denominators cleared. The following arguments never divide by 2.
-/

theorem nodal_unit {c x : R} (hx : (1-c)^2*x = c) : IsUnit (1-c) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨1+(1-c)*x, ?_⟩
  rw [mul_add, mul_one, ← mul_assoc, ← sq, hx, sub_add_cancel]

theorem nodal_point {c x y : R} (hx : (1-c)^2*x = c) (hy : (1-c)^3*y = c^2) :
    W 1 0 0 0 0 x y = 0 ∧ (1-c)^3 * (2*y+x) = c*(1+c) := by
  constructor
  · apply ((nodal_unit hx).pow 6).mul_left_cancel
    calc
      _ = ((1-c)^3*y)^2 + (1-c)*((1-c)^2*x)*((1-c)^3*y) - ((1-c)^2*x)^3 := by
        unfold W
        ring
      _ = _ := by rw [hy, hx]; ring
  · calc
      _ = 2*((1-c)^3*y) + (1-c)*((1-c)^2*x) := by ring
      _ = _ := by rw [hy, hx]; ring

/-- The derivative identity (1-c)^3 dx = (1+c) dc, expressed in
coefficients at any order. -/
theorem nodal_derivative {n : ℕ} {U V Y Z : R⟦X⟧} {c x d e : R}
    (hu : Jet n U V c d) (hy : Jet n Y Z x e)
    (hU : (1-U)^2*Y = U) (hV : (1-V)^2*Z = V) :
    (1-c)^3*e = (1+c)*d := by
  have h1 : Jet n (1:R⟦X⟧) 1 1 0 := Jet.fixed (map_one _)
  have h := ((h1.sub hu).pow 2).mul hy
  have hx : (1-c)^2*x = c := h.left.symm.trans ((congrArg constantCoeff hU).trans hu.left)
  have he := h.top
  rw [hU, hV, hu.top] at he
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub] at he
  calc
    _ = (1-c)*(2*(1-c)*(-d)*x + (1-c)^2*e) + 2*((1-c)^2*x)*d := by ring
    _ = _ := by rw [← he, hx]; ring

def nodalResidual (U K : R) : R := U - (1-U)^2*K

lemma nodal_jac {c x : R} (hx : (1-c)^2*x = c) :
    (1-c)*(1 + 2*(1-c)*x) = 1+c := by
  calc
    _ = (1-c)+2*((1-c)^2*x) := by ring
    _ = _ := by rw [hx]; ring

theorem nodal_jac_unit {c x : R} (hx : (1-c)^2*x = c) (hc : IsUnit (1+c)) :
    IsUnit (1 + 2*(1-c)*x) :=
  isUnit_of_mul_isUnit_right (show IsUnit ((1-c)*(1 + 2*(1-c)*x)) by rw [nodal_jac hx]; exact hc)

lemma nodal_jet {n : ℕ} {U V K L : R⟦X⟧} {c x d : R}
    (hu : Jet n U V c d) (hk : Jet n K L x 0) (hx : (1-c)^2*x = c) :
    Jet n (nodalResidual U K) (nodalResidual V L) 0 ((1 + 2*(1-c)*x)*d) := by
  have h1 : Jet n (1:R⟦X⟧) 1 1 0 := Jet.fixed (map_one _)
  have h := hu.sub (((h1.sub hu).pow 2).mul hk)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, hx, sub_self,
    mul_zero, add_zero] at h
  rw [show d - 2*(1-c)*(-d)*x = (1 + 2*(1-c)*x)*d by ring] at h
  exact h

/-- The remaining positive-order part may depend on U provided that a
change at order n affects it only at higher order. This is the precise
hypothesis on K in the cleared equation U - (1-U)^2 K(U) = 0. -/
theorem unique_nodal_correction {n : ℕ} (hn : 0 < n) {U : R⟦X⟧} {c x : R}
    (hu : constantCoeff U = c) (hx : (1-c)^2*x = c) (hc : IsUnit (1+c))
    (K : R⟦X⟧ → R⟦X⟧) (hk : ∀ d, Jet n (K (U + X^n*C d)) (K U) x 0) :
    ∃! d : R, coeff n (nodalResidual (U + X^n*C d) (K (U + X^n*C d))) = 0 := by
  have h (d : R) : Jet n (U + X^n*C d) U c d :=
    ⟨by simp [hu, hn.ne'], hu, C d, by simp, by simp⟩
  have eq (d : R) :
      coeff n (nodalResidual (U + X^n*C d) (K (U + X^n*C d))) = 0 ↔
        (1 + 2*(1-c)*x)*d = -coeff n (nodalResidual U (K U)) := by
    rw [← (nodal_jet (h d) (hk d) hx).top, ← zero_sub (coeff n (nodalResidual U (K U))),
      sub_left_inj]
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (nodal_jac_unit hx hc)
  let d := v * (-coeff n (nodalResidual U (K U)))
  have hd : (1 + 2*(1-c)*x)*d = -coeff n (nodalResidual U (K U)) := by
    rw [show d = _ by rfl, ← mul_assoc, hv, one_mul]
  refine ⟨d, (eq d).mpr hd, fun e he => ?_⟩
  exact (nodal_jac_unit hx hc).mul_left_cancel (((eq e).mp he).trans hd.symm)

#print axioms twelve_dvd
#print axioms sixth_exact
#print axioms A4_zero
#print axioms A6_zero
#print axioms A4_one
#print axioms A6_one
#print axioms change_identity
#print axioms Jet.subst
#print axioms jac_bijective
#print axioms residual_jet
#print axioms linearized
#print axioms perturb_residual
#print axioms unique_correction
#print axioms approx_good
#print axioms same_coefficients
#print axioms parameters_solve
#print axioms exists_unique_change
#print axioms scale_unit
#print axioms t_linear
#print axioms forward_bijective
#print axioms equation_iff
#print axioms nodal_point
#print axioms nodal_derivative
#print axioms nodal_jac_unit
#print axioms unique_nodal_correction

end
end ECIdentity.TateChange
