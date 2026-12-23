import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic

/-!
# Section 7: Interpolation Before Division by the Common Denominator

This module formalizes Section 7 (`lifting.tex`) of the paper
*Elliptic Curve Discrete Logarithms in $L(1/2)$ Time*:

1. **The lifted ring `R = (ℤ/p^(e+1)ℤ)[X]/(f̃)`**:
   Construction as `LiftedRing p e f̃ := AdjoinRoot f̃`, the reduction ring homomorphism
   `reduce : LiftedRing p e f̃ →+* AdjoinRoot f`, the power-basis coordinate isomorphism
   `LiftedRing p e f̃ ≃ₗ[ZMod (p^(e+1))] (Fin m → ZMod (p^(e+1)))`, and canonical
   coordinate representatives in `Fin m → Fin (p^(e+1))`.
2. **Hensel unit inversion**:
   If `reduce a * reduce b = 1` in `k = AdjoinRoot f`, then
   `b * ∑ j ∈ Finset.range (e + 1), (1 - a * b) ^ j` is a two-sided inverse of `a` in `R`.
   In particular, `IsUnit a ↔ reduce a ≠ 0` when `f` is irreducible.
3. **Shifted positive-exponent truncated power agreement**:
   For polynomials `U, U' : R[X]` of degree `≤ K` with `U * U' ≡ 1 [mod X^(K+1)]` and
   any integer `P > -J₀`, `U ^ (P + J₀).toNat * U' ^ J₀` has strictly positive exponents
   (when `J₀ > 0`), degree `≤ (P + 2 * J₀).toNat * K` (and `≤ 3 * J₀ * K` when `P ≤ J₀`),
   and agrees modulo `X^(K+1)` with the formal power series unit power `U ^ P`.
4. **Lagrange interpolation over arbitrary commutative rings**:
   For any commutative ring `R` and nodes `lam : Fin N → R` whose pairwise differences
   `lam i - lam j` (`i ≠ j`) are units in `R`, explicit Lagrange interpolation recovers
   every polynomial `H : R[X]` with `H.natDegree < N` from its evaluations `H.eval (lam i)`.
   Applied to `LiftedRing p e f̃`, lifts of distinct elements of `k` have unit differences.
5. **Late exact division by `D_w = p^e * D'` (`¬ p ∣ D'`)**:
   If `H_hat, H_can : R[X]` satisfy `H_hat.coeff j = (D_w : R) * H_can.coeff j` for `j ≤ K`,
   then each `[0, p^(e+1))` coordinate representative of `H_hat.coeff j` is divisible by `p^e`,
   and `(rep / p^e : ZMod p) * (D' : ZMod p)⁻¹` recovers `reduce (H_can.coeff j)`,
   independently of the choice of lift `H_can`.
6. **Finite-difference integral basis recovery**:
   Every integer-valued quadratic form (degree `≤ 2` polynomial) in `s` variables is uniquely
   and explicitly recovered in the integral basis `{1, z_i, z_i(z_i-1)/2, z_i z_j (i < j)}`
   by finite differences at `0, e_i, 2 e_i, e_i + e_j`.
-/

open scoped Polynomial BigOperators
open Polynomial

namespace Sqrt12.PadicLift

/-!
## 1. The Lifted Ring `R = (ℤ/p^(e+1)ℤ)[X]/(f̃)`, Reduction, and Coordinates
-/

section LiftedRing

/-- The lifted ring `R = (ℤ/p^(e+1)ℤ)[X]/(fLift)`, realized as `AdjoinRoot fLift`
(definitionally `(ZMod (p ^ (e + 1)))[X] ⧸ Ideal.span {fLift}`). -/
abbrev LiftedRing (p e : ℕ) (fLift : (ZMod (p ^ (e + 1)))[X]) : Type :=
  AdjoinRoot fLift

/-- Canonical coefficient reduction `ℤ/p^(e+1)ℤ →+* ℤ/pℤ`. -/
def redCoeff (p e : ℕ) : ZMod (p ^ (e + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)

lemma redCoeff_surjective (p e : ℕ) : Function.Surjective (redCoeff p e) := by
  cases p with
  | zero =>
    intro x
    refine ⟨x, ?_⟩
    simp only [redCoeff, ZMod.castHom_apply]
    exact Int.cast_id
  | succ p =>
    intro x
    refine ⟨(x.val : ZMod ((p + 1) ^ (e + 1))), ?_⟩
    simp [redCoeff]

/-- Canonical monic lift of a polynomial `f : (ZMod p)[X]` to `(ZMod (p^(e+1)))[X]`
with all coefficients lifted to their `[0, p)` representatives. -/
noncomputable def canonicalLift (p e : ℕ) (f : (ZMod p)[X]) : (ZMod (p ^ (e + 1)))[X] :=
  ∑ n ∈ f.support, Polynomial.monomial n ((f.coeff n).val : ZMod (p ^ (e + 1)))

lemma coeff_canonicalLift (p e : ℕ) (f : (ZMod p)[X]) (n : ℕ) :
    (canonicalLift p e f).coeff n = ((f.coeff n).val : ZMod (p ^ (e + 1))) := by
  unfold canonicalLift
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases hn : n ∈ f.support
  · simp [hn]
  · have h0 : f.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp [hn, h0]

theorem canonicalLift_map_redCoeff {p : ℕ} [Fact p.Prime] (e : ℕ) (f : (ZMod p)[X]) :
    (canonicalLift p e f).map (redCoeff p e) = f := by
  ext n
  rw [Polynomial.coeff_map, coeff_canonicalLift]
  simp [redCoeff]

theorem canonicalLift_monic {p : ℕ} [Fact p.Prime] (e : ℕ) {f : (ZMod p)[X]} (hf : f.Monic) :
    (canonicalLift p e f).Monic := by
  haveI : Fact (1 < p ^ (e + 1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero e)⟩
  have hdeg : (canonicalLift p e f).natDegree ≤ f.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_canonicalLift, Polynomial.coeff_eq_zero_of_natDegree_lt hn]
    simp
  have hlead : (canonicalLift p e f).coeff f.natDegree = 1 := by
    rw [coeff_canonicalLift, hf.coeff_natDegree, ZMod.val_one]
    simp
  have hdeg_eq : (canonicalLift p e f).natDegree = f.natDegree := by
    refine le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hlead]
    exact one_ne_zero
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hlead]

lemma neZero_pow_succ (p e : ℕ) [Fact p.Prime] : NeZero (p ^ (e + 1)) :=
  ⟨pow_ne_zero (e + 1) (Fact.out : p.Prime).ne_zero⟩

lemma redCoeff_eq_zero_iff {p : ℕ} [Fact p.Prime] {e : ℕ} (c : ZMod (p ^ (e + 1))) :
    redCoeff p e c = 0 ↔ ∃ d : ZMod (p ^ (e + 1)), c = (p : ZMod (p ^ (e + 1))) * d := by
  haveI : NeZero (p ^ (e + 1)) := neZero_pow_succ p e
  constructor
  · intro hc
    have hval : ((c.val : ℕ) : ZMod p) = 0 := by
      have h1 : redCoeff p e ((c.val : ℕ) : ZMod (p ^ (e + 1))) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hc
      simpa [redCoeff] using h1
    have hdvd : p ∣ c.val := (ZMod.natCast_eq_zero_iff c.val p).mp hval
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ (e + 1))), ?_⟩
    have hc' : c = ((c.val : ℕ) : ZMod (p ^ (e + 1))) := (ZMod.natCast_zmod_val c).symm
    rw [hc', hk, Nat.cast_mul]
  · rintro ⟨d, rfl⟩
    simp [redCoeff]

lemma monic_of_map_redCoeff {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) : f.Monic := by
  rw [← hlift]
  exact hfLift.map (redCoeff p e)

lemma natDegree_eq_of_map_redCoeff {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) : fLift.natDegree = f.natDegree := by
  rw [← hlift]
  exact (hfLift.natDegree_map (redCoeff p e)).symm

lemma degree_eq_of_map_redCoeff {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) : fLift.degree = f.degree := by
  rw [← hlift]
  exact (hfLift.degree_map (redCoeff p e)).symm

/-- The canonical reduction ring homomorphism `R = (ℤ/p^(e+1)ℤ)[X]/(fLift) →+* (ℤ/pℤ)[X]/(f)`. -/
noncomputable def reduce {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e) = f) : LiftedRing p e fLift →+* AdjoinRoot f :=
  AdjoinRoot.lift ((AdjoinRoot.of f).comp (redCoeff p e)) (AdjoinRoot.root f) (by
    rw [← Polynomial.eval₂_map, hlift]
    exact AdjoinRoot.eval₂_root f)

@[simp]
lemma reduce_mk {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e) = f) (g : (ZMod (p ^ (e + 1)))[X]) :
    reduce hlift (AdjoinRoot.mk fLift g) = AdjoinRoot.mk f (g.map (redCoeff p e)) := by
  unfold reduce
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

@[simp]
lemma reduce_of {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e) = f) (c : ZMod (p ^ (e + 1))) :
    reduce hlift (AdjoinRoot.of fLift c) = AdjoinRoot.of f (redCoeff p e c) := by
  simp [reduce]

@[simp]
lemma reduce_root {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e) = f) :
    reduce hlift (AdjoinRoot.root fLift) = AdjoinRoot.root f := by
  simp [reduce]

theorem reduce_surjective {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e) = f) : Function.Surjective (reduce hlift) := by
  intro y
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨gLift, hgLift⟩ := Polynomial.map_surjective (redCoeff p e) (redCoeff_surjective p e) g
  refine ⟨AdjoinRoot.mk fLift gLift, ?_⟩
  rw [reduce_mk, hgLift]

lemma modByMonicHom_reduce {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (a : LiftedRing p e fLift) :
    AdjoinRoot.modByMonicHom (monic_of_map_redCoeff hfLift hlift) (reduce hlift a) =
      (AdjoinRoot.modByMonicHom hfLift a).map (redCoeff p e) := by
  haveI : Fact (1 < p ^ (e + 1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero e)⟩
  have hfm : f.Monic := monic_of_map_redCoeff hfLift hlift
  set g := AdjoinRoot.modByMonicHom hfLift a
  have ha : AdjoinRoot.mk fLift g = a := AdjoinRoot.mk_leftInverse hfLift a
  have hdeg_g : g.degree < fLift.degree := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    simpa [g] using Polynomial.degree_modByMonic_lt q hfLift
  have hdeg_map : (g.map (redCoeff p e)).degree < f.degree := by
    calc (g.map (redCoeff p e)).degree
        ≤ g.degree := Polynomial.degree_map_le
      _ < fLift.degree := hdeg_g
      _ = f.degree := degree_eq_of_map_redCoeff hfLift hlift
  rw [← ha, reduce_mk, AdjoinRoot.modByMonicHom_mk]
  exact (Polynomial.modByMonic_eq_self_iff hfm).mpr hdeg_map

/-- Power-basis coordinate isomorphism `LiftedRing p e fLift ≃ₗ[ZMod (p^(e+1))] (Fin m → ZMod (p^(e+1)))`
for a monic lift `fLift` of degree `m`. -/
noncomputable def coordZMod {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m) :
    LiftedRing p e fLift ≃ₗ[ZMod (p ^ (e + 1))] (Fin m → ZMod (p ^ (e + 1))) :=
  (AdjoinRoot.powerBasis' hfLift).basis.equivFun.trans
    (LinearEquiv.funCongrLeft (ZMod (p ^ (e + 1))) (ZMod (p ^ (e + 1)))
      (finCongr ((natDegree_eq_of_map_redCoeff hfLift hlift).trans hdeg)).symm)

lemma coordZMod_apply {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (a : LiftedRing p e fLift) (i : Fin m) :
    coordZMod hfLift hlift hdeg a i = (AdjoinRoot.modByMonicHom hfLift a).coeff i.val :=
  rfl

/-- Power-basis coordinate isomorphism `AdjoinRoot f ≃ₗ[ZMod p] (Fin m → ZMod p)`. -/
noncomputable def residueCoord {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m) :
    AdjoinRoot f ≃ₗ[ZMod p] (Fin m → ZMod p) :=
  (AdjoinRoot.powerBasis' (monic_of_map_redCoeff hfLift hlift)).basis.equivFun.trans
    (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr hdeg).symm)

lemma residueCoord_apply {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (x : AdjoinRoot f) (i : Fin m) :
    residueCoord hfLift hlift hdeg x i =
      (AdjoinRoot.modByMonicHom (monic_of_map_redCoeff hfLift hlift) x).coeff i.val :=
  rfl

lemma residueCoord_reduce {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (a : LiftedRing p e fLift) (i : Fin m) :
    residueCoord hfLift hlift hdeg (reduce hlift a) i =
      redCoeff p e (coordZMod hfLift hlift hdeg a i) := by
  rw [residueCoord_apply, coordZMod_apply, modByMonicHom_reduce hfLift hlift, Polynomial.coeff_map]

/-- Canonical coordinate representation in `Fin m → Fin (p ^ (e + 1))`
(representatives in `[0, p ^ (e + 1))` for each power-basis coordinate). -/
noncomputable def coordRep {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m) :
    LiftedRing p e fLift ≃ (Fin m → Fin (p ^ (e + 1))) :=
  haveI : NeZero (p ^ (e + 1)) := neZero_pow_succ p e
  (coordZMod hfLift hlift hdeg).toEquiv.trans
    (Equiv.piCongrRight fun _ =>
      { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        invFun := fun y => (y.val : ZMod (p ^ (e + 1)))
        left_inv := fun x => ZMod.natCast_zmod_val x
        right_inv := fun y => Fin.ext (ZMod.val_natCast_of_lt y.isLt) })

lemma coordRep_val {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (a : LiftedRing p e fLift) (i : Fin m) :
    (coordRep hfLift hlift hdeg a i).val = (coordZMod hfLift hlift hdeg a i).val :=
  rfl

/-- Characterization of the kernel of `reduce`: an element reduces to `0` mod `p` iff it is
a multiple of `p` in `LiftedRing p e fLift`. -/
theorem reduce_eq_zero_iff_exists_p_mul {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (a : LiftedRing p e fLift) :
    reduce hlift a = 0 ↔ ∃ b : LiftedRing p e fLift, a = (p : LiftedRing p e fLift) * b := by
  constructor
  · intro ha
    set g := AdjoinRoot.modByMonicHom hfLift a
    have hmap0 : g.map (redCoeff p e) = 0 := by
      have h1 := modByMonicHom_reduce hfLift hlift a
      rw [ha, map_zero] at h1
      exact h1.symm
    have hcoeff : ∀ n, ∃ d : ZMod (p ^ (e + 1)), g.coeff n = (p : ZMod (p ^ (e + 1))) * d := by
      intro n
      have hn : redCoeff p e (g.coeff n) = 0 := by
        simpa [Polynomial.coeff_map] using congrArg (fun P => P.coeff n) hmap0
      exact (redCoeff_eq_zero_iff (g.coeff n)).mp hn
    choose d hd using hcoeff
    let q : (ZMod (p ^ (e + 1)))[X] :=
      ∑ n ∈ g.support, Polynomial.monomial n (d n)
    have hgq : g = Polynomial.C (p : ZMod (p ^ (e + 1))) * q := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      by_cases hn : n ∈ g.support
      · simp [hn, hd n]
      · have hg0 : g.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
        simp [hn, hg0]
    refine ⟨AdjoinRoot.mk fLift q, ?_⟩
    have ha_eq : a = AdjoinRoot.mk fLift g := (AdjoinRoot.mk_leftInverse hfLift a).symm
    rw [ha_eq, hgq, map_mul]
    simp
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_natCast]
    have hp0 : (p : AdjoinRoot f) = 0 := by
      rw [← map_natCast (AdjoinRoot.of f)]
      simp
    rw [hp0, zero_mul]

/-- Every element in `ker reduce` is nilpotent of index at most `e + 1`. -/
theorem pow_succ_eq_zero_of_reduce_eq_zero {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) {a : LiftedRing p e fLift}
    (ha : reduce hlift a = 0) : a ^ (e + 1) = 0 := by
  obtain ⟨b, rfl⟩ := (reduce_eq_zero_iff_exists_p_mul hfLift hlift a).mp ha
  rw [mul_pow]
  have hp : ((p : LiftedRing p e fLift) ^ (e + 1)) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (AdjoinRoot.of fLift)]
    simp
  rw [hp, zero_mul]

end LiftedRing

/-!
## 2. Hensel Unit Inversion
-/

section HenselInversion

/-- The explicit Hensel-Newton lifted inverse `b * ∑_{j=0}^{e} (1 - a * b)^j`. -/
def henselInv (e : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  b * ∑ j ∈ Finset.range (e + 1), (1 - a * b) ^ j

/-- **Hensel unit inversion (right inverse)**:
if `reduce a * reduce b = 1` in `AdjoinRoot f`, then `a * henselInv e a b = 1` in `LiftedRing`. -/
theorem mul_henselInv_eq_one {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f)
    {a b : LiftedRing p e fLift} (hab : reduce hlift a * reduce hlift b = 1) :
    a * henselInv e a b = 1 := by
  have hred : reduce hlift (1 - a * b) = 0 := by
    rw [map_sub, map_one, map_mul, hab, sub_self]
  have hnil : (1 - a * b) ^ (e + 1) = 0 :=
    pow_succ_eq_zero_of_reduce_eq_zero hfLift hlift hred
  have hgeom : (∑ j ∈ Finset.range (e + 1), (1 - a * b) ^ j) * (1 - (1 - a * b)) =
      1 - (1 - a * b) ^ (e + 1) :=
    geom_sum_mul_neg (1 - a * b) (e + 1)
  rw [sub_sub_cancel, hnil, sub_zero] at hgeom
  unfold henselInv
  calc a * (b * ∑ j ∈ Finset.range (e + 1), (1 - a * b) ^ j)
      = (∑ j ∈ Finset.range (e + 1), (1 - a * b) ^ j) * (a * b) := by ring
    _ = 1 := hgeom

/-- **Hensel unit inversion (left inverse)**:
if `reduce a * reduce b = 1` in `AdjoinRoot f`, then `henselInv e a b * a = 1` in `LiftedRing`. -/
theorem henselInv_mul_eq_one {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f)
    {a b : LiftedRing p e fLift} (hab : reduce hlift a * reduce hlift b = 1) :
    henselInv e a b * a = 1 := by
  rw [mul_comm]
  exact mul_henselInv_eq_one hfLift hlift hab

/-- Every element of `LiftedRing p e fLift` with nonzero residue in the field `AdjoinRoot f`
is a unit in `LiftedRing p e fLift`. -/
theorem isUnit_of_reduce_ne_zero {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    {a : LiftedRing p e fLift} (ha : reduce hlift a ≠ 0) : IsUnit a := by
  obtain ⟨b, hb⟩ := reduce_surjective hlift (reduce hlift a)⁻¹
  have hab : reduce hlift a * reduce hlift b = 1 := by
    rw [hb, mul_inv_cancel₀ ha]
  exact IsUnit.of_mul_eq_one (henselInv e a b) (mul_henselInv_eq_one hfLift hlift hab)

/-- Characterization of units in `LiftedRing p e fLift`: `IsUnit a ↔ reduce a ≠ 0`. -/
theorem isUnit_iff_reduce_ne_zero {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    (a : LiftedRing p e fLift) : IsUnit a ↔ reduce hlift a ≠ 0 := by
  constructor
  · intro hu h0
    have h1 : IsUnit (reduce hlift a) := hu.map (reduce hlift)
    rw [h0] at h1
    exact not_isUnit_zero h1
  · exact isUnit_of_reduce_ne_zero hfLift hlift

/-- Lifts of distinct elements of `k = AdjoinRoot f` have unit difference in `LiftedRing`. -/
theorem isUnit_sub_of_reduce_ne {p : ℕ} [Fact p.Prime] {e : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    {a b : LiftedRing p e fLift} (hab : reduce hlift a ≠ reduce hlift b) :
    IsUnit (a - b) := by
  apply isUnit_of_reduce_ne_zero hfLift hlift
  rw [map_sub]
  exact sub_ne_zero.mpr hab

end HenselInversion

/-!
## 3. Shifted Positive-Exponent Truncated Power Agreement
-/

section ShiftedPowers

variable {R : Type*} [CommRing R]

/-- The shifted positive-exponent polynomial `U ^ (P + J₀).toNat * U' ^ J₀`. -/
noncomputable def shiftedPower (U U' : R[X]) (P : ℤ) (J₀ : ℕ) : R[X] :=
  U ^ (P + (J₀ : ℤ)).toNat * U' ^ J₀

/-- Both exponents in `shiftedPower U U' P J₀` are strictly positive when `-J₀ < P` and `0 < J₀`. -/
theorem shiftedPower_exponents_pos {P : ℤ} {J₀ : ℕ} (hP : -(J₀ : ℤ) < P) (hJ₀ : 0 < J₀) :
    0 < (P + (J₀ : ℤ)).toNat ∧ 0 < J₀ := by
  refine ⟨?_, hJ₀⟩
  omega

/-- Degree bound: `(U^(P + J₀).toNat * U'^J₀).natDegree ≤ (P + 2 * J₀).toNat * K`. -/
theorem shiftedPower_natDegree_le {U U' : R[X]} {K J₀ : ℕ} {P : ℤ}
    (hU : U.natDegree ≤ K) (hU' : U'.natDegree ≤ K) (hP : -(J₀ : ℤ) < P) :
    (shiftedPower U U' P J₀).natDegree ≤ (P + 2 * (J₀ : ℤ)).toNat * K := by
  unfold shiftedPower
  have hsum : (P + (J₀ : ℤ)).toNat + J₀ = (P + 2 * (J₀ : ℤ)).toNat := by omega
  calc (U ^ (P + (J₀ : ℤ)).toNat * U' ^ J₀).natDegree
      ≤ (U ^ (P + (J₀ : ℤ)).toNat).natDegree + (U' ^ J₀).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (P + (J₀ : ℤ)).toNat * U.natDegree + J₀ * U'.natDegree :=
        add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ ≤ (P + (J₀ : ℤ)).toNat * K + J₀ * K :=
        add_le_add (Nat.mul_le_mul_left _ hU) (Nat.mul_le_mul_left _ hU')
    _ = ((P + (J₀ : ℤ)).toNat + J₀) * K := (Nat.add_mul _ _ _).symm
    _ = (P + 2 * (J₀ : ℤ)).toNat * K := by rw [hsum]

/-- Paper degree bound (eq. (40)-(42)): when `-J₀ < P ≤ J₀`, the sum of exponents is at most
`3 * J₀` and the degree is at most `3 * J₀ * K`. -/
theorem shiftedPower_natDegree_le_three_mul {U U' : R[X]} {K J₀ : ℕ} {P : ℤ}
    (hU : U.natDegree ≤ K) (hU' : U'.natDegree ≤ K)
    (hP_low : -(J₀ : ℤ) < P) (hP_high : P ≤ (J₀ : ℤ)) :
    (shiftedPower U U' P J₀).natDegree ≤ 3 * J₀ * K := by
  have h1 := shiftedPower_natDegree_le hU hU' hP_low
  have h2 : (P + 2 * (J₀ : ℤ)).toNat ≤ 3 * J₀ := by omega
  exact h1.trans (Nat.mul_le_mul_right K h2)

/-- If `U * U' ≡ 1 [mod X^(K+1)]`, then `U` (viewed as a formal power series) is a unit in `R⟦X⟧`. -/
theorem isUnit_coe_powerSeries_of_mul_equiv_one {U U' : R[X]} {K : ℕ}
    (hinv : ∀ j ≤ K, (U * U').coeff j = (1 : R[X]).coeff j) :
    IsUnit (U : PowerSeries R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
  have h0 := hinv 0 (Nat.zero_le K)
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero] at h0
  exact IsUnit.of_mul_eq_one (U'.coeff 0) h0

/-- Divisibility by `PowerSeries.X ^ (K + 1)` is equivalent to agreement on all coefficients `≤ K`. -/
lemma powerSeries_X_pow_dvd_sub_iff {F G : PowerSeries R} {K : ℕ} :
    PowerSeries.X ^ (K + 1) ∣ F - G ↔ ∀ j ≤ K, PowerSeries.coeff j F = PowerSeries.coeff j G := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h j hj
    have := h j (Nat.lt_succ_of_le hj)
    rwa [map_sub, sub_eq_zero] at this
  · intro h j hj
    rw [map_sub, sub_eq_zero]
    exact h j (Nat.lt_succ_iff.mp hj)

/-- **Shifted positive-exponent truncated power agreement** (coefficient form):
if `U * U' ≡ 1 [mod X^(K+1)]` and `-J₀ < P`, then `U^(P + J₀).toNat * U'^J₀` agrees with the
power-series unit power `U^P` on all coefficients `j ≤ K`. -/
theorem shiftedPower_agrees_with_powerSeries_zpow {U U' : R[X]} {K J₀ : ℕ} {P : ℤ}
    (hinv : ∀ j ≤ K, (U * U').coeff j = (1 : R[X]).coeff j)
    (hP : -(J₀ : ℤ) < P) :
    ∀ j ≤ K,
      (shiftedPower U U' P J₀).coeff j =
        PowerSeries.coeff j
          ((((isUnit_coe_powerSeries_of_mul_equiv_one hinv).unit ^ P : (PowerSeries R)ˣ) :
            PowerSeries R)) := by
  set hu := isUnit_coe_powerSeries_of_mul_equiv_one hinv
  set u : (PowerSeries R)ˣ := hu.unit
  have hu_val : (u : PowerSeries R) = (U : PowerSeries R) := hu.unit_spec
  have hdvd_mul : PowerSeries.X ^ (K + 1) ∣ (U : PowerSeries R) * (U' : PowerSeries R) - 1 := by
    rw [powerSeries_X_pow_dvd_sub_iff]
    intro j hj
    have hcoe : (U : PowerSeries R) * (U' : PowerSeries R) = ((U * U' : R[X]) : PowerSeries R) :=
      (Polynomial.coe_mul U U').symm
    rw [hcoe, Polynomial.coeff_coe, hinv j hj, ← Polynomial.coe_one, Polynomial.coeff_coe]
  have hdvd_inv : PowerSeries.X ^ (K + 1) ∣ (U' : PowerSeries R) - ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
    have hmul : PowerSeries.X ^ (K + 1) ∣
        ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * ((U : PowerSeries R) * (U' : PowerSeries R) - 1) :=
      dvd_mul_of_dvd_right hdvd_mul _
    have hsimp : ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * ((U : PowerSeries R) * (U' : PowerSeries R) - 1) =
        (U' : PowerSeries R) - ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← hu_val, Units.inv_mul, one_mul]
    rwa [hsimp] at hmul
  have hdvd_pow : PowerSeries.X ^ (K + 1) ∣
      (U' : PowerSeries R) ^ J₀ - (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) := by
    exact dvd_trans hdvd_inv (sub_dvd_pow_sub_pow _ _ J₀)
  have hdvd_prod : PowerSeries.X ^ (K + 1) ∣
      (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (U' : PowerSeries R) ^ J₀ -
        (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) := by
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hdvd_pow _
  have hpow_eq :
      (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) =
        ((u ^ P : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [← hu_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    have hexp : ((P + (J₀ : ℤ)).toNat : ℤ) + -(J₀ : ℤ) = P := by omega
    rw [hexp]
  rw [hpow_eq] at hdvd_prod
  have hcoe_shifted :
      ((shiftedPower U U' P J₀ : R[X]) : PowerSeries R) =
        (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (U' : PowerSeries R) ^ J₀ := by
    simp [shiftedPower]
  rw [← hcoe_shifted] at hdvd_prod
  intro j hj
  have h := (powerSeries_X_pow_dvd_sub_iff.mp hdvd_prod) j hj
  rwa [Polynomial.coeff_coe] at h

/-- **Shifted positive-exponent truncated power agreement** (power-series congruence form). -/
theorem shiftedPower_dvd_sub_powerSeries_zpow {U U' : R[X]} {K J₀ : ℕ} {P : ℤ}
    (hinv : ∀ j ≤ K, (U * U').coeff j = (1 : R[X]).coeff j)
    (hP : -(J₀ : ℤ) < P) :
    PowerSeries.X ^ (K + 1) ∣
      ((shiftedPower U U' P J₀ : R[X]) : PowerSeries R) -
        (((isUnit_coe_powerSeries_of_mul_equiv_one hinv).unit ^ P : (PowerSeries R)ˣ) : PowerSeries R) := by
  rw [powerSeries_X_pow_dvd_sub_iff]
  intro j hj
  rw [Polynomial.coeff_coe]
  exact shiftedPower_agrees_with_powerSeries_zpow hinv hP j hj

/-- Corollary for truncations `U = [V^a]_K` and `U' = [V^(-a)]_K` of a power-series unit `V`:
`shiftedPower U U' P J₀` agrees with `V^(a * P)` modulo `X^(K+1)` and has degree
`≤ (P + 2 * J₀).toNat * K`. -/
theorem shiftedPower_trunc_agrees_with_zpow (V : (PowerSeries R)ˣ) (a P : ℤ) (K J₀ : ℕ)
    (hP : -(J₀ : ℤ) < P) :
    let U : R[X] := PowerSeries.trunc (K + 1) ((V ^ a : (PowerSeries R)ˣ) : PowerSeries R)
    let U' : R[X] := PowerSeries.trunc (K + 1) ((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R)
    U.natDegree ≤ K ∧
    U'.natDegree ≤ K ∧
    (shiftedPower U U' P J₀).natDegree ≤ (P + 2 * (J₀ : ℤ)).toNat * K ∧
    ∀ j ≤ K, (shiftedPower U U' P J₀).coeff j =
      PowerSeries.coeff j ((V ^ (a * P) : (PowerSeries R)ˣ) : PowerSeries R) := by
  intro U U'
  have hdeg_trunc : ∀ F : PowerSeries R, (PowerSeries.trunc (K + 1) F).natDegree ≤ K := by
    intro F
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    rw [PowerSeries.coeff_trunc]
    have hnot : ¬ n < K + 1 := by omega
    simp [hnot]
  have hU_deg : U.natDegree ≤ K := hdeg_trunc _
  have hU'_deg : U'.natDegree ≤ K := hdeg_trunc _
  have hU_agree : PowerSeries.X ^ (K + 1) ∣
      (U : PowerSeries R) - ((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [powerSeries_X_pow_dvd_sub_iff]
    intro j hj
    rw [Polynomial.coeff_coe]
    simp [U, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hj]
  have hU'_agree : PowerSeries.X ^ (K + 1) ∣
      (U' : PowerSeries R) - ((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R) := by
    rw [powerSeries_X_pow_dvd_sub_iff]
    intro j hj
    rw [Polynomial.coeff_coe]
    simp [U', PowerSeries.coeff_trunc, Nat.lt_succ_of_le hj]
  have hprod : PowerSeries.X ^ (K + 1) ∣
      (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (U' : PowerSeries R) ^ J₀ -
        ((V ^ (a * P) : (PowerSeries R)ˣ) : PowerSeries R) := by
    have h1 : PowerSeries.X ^ (K + 1) ∣
        (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat -
          (((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat) :=
      dvd_trans hU_agree (sub_dvd_pow_sub_pow _ _ _)
    have h2 : PowerSeries.X ^ (K + 1) ∣
        (U' : PowerSeries R) ^ J₀ -
          (((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) :=
      dvd_trans hU'_agree (sub_dvd_pow_sub_pow _ _ _)
    have h3 : PowerSeries.X ^ (K + 1) ∣
        (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (U' : PowerSeries R) ^ J₀ -
          (((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat) *
            (((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) := by
      have hsplit :
          (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (U' : PowerSeries R) ^ J₀ -
            (((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat) *
              (((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) =
          ((U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat -
            (((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat)) *
            (U' : PowerSeries R) ^ J₀ +
          (((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat) *
            ((U' : PowerSeries R) ^ J₀ -
              (((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀)) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    have hVpow :
        (((V ^ a : (PowerSeries R)ˣ) : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat) *
          (((V ^ (-a) : (PowerSeries R)ˣ) : PowerSeries R) ^ J₀) =
        ((V ^ (a * P) : (PowerSeries R)ˣ) : PowerSeries R) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 1
      have hexp : ((P + (J₀ : ℤ)).toNat : ℤ) = P + (J₀ : ℤ) := by omega
      rw [hexp]
      ring
    rwa [hVpow] at h3
  refine ⟨hU_deg, hU'_deg, shiftedPower_natDegree_le hU_deg hU'_deg hP, ?_⟩
  intro j hj
  have h := (powerSeries_X_pow_dvd_sub_iff.mp hprod) j hj
  have hcoe_shifted :
      ((shiftedPower U U' P J₀ : R[X]) : PowerSeries R) =
        (U : PowerSeries R) ^ (P + (J₀ : ℤ)).toNat * (U' : PowerSeries R) ^ J₀ := by
    simp [shiftedPower]
  rw [← hcoe_shifted, Polynomial.coeff_coe] at h
  exact h

end ShiftedPowers

/-!
## 4. Lagrange Interpolation over Arbitrary Commutative Rings
-/

section LagrangeRing

variable {R : Type*} [CommRing R]

/-- The `i`-th Lagrange basis polynomial over an arbitrary commutative ring `R`, using
`Ring.inverse (lam i - lam j)` for pairwise unit node differences. -/
noncomputable def lagrangeBasis {N : ℕ} (lam : Fin N → R) (i : Fin N) : R[X] :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (Ring.inverse (lam i - lam j)) * (Polynomial.X - Polynomial.C (lam j))

/-- The explicit Lagrange interpolating polynomial over an arbitrary commutative ring `R`. -/
noncomputable def lagrangeInterpolate {N : ℕ} (lam : Fin N → R) (vals : Fin N → R) : R[X] :=
  ∑ i : Fin N, Polynomial.C (vals i) * lagrangeBasis lam i

theorem lagrangeBasis_eval_self {N : ℕ} {lam : Fin N → R}
    (hunit : ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j)) (i : Fin N) :
    (lagrangeBasis lam i).eval (lam i) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one ?_
  intro j hj
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact Ring.inverse_mul_cancel (lam i - lam j) (hunit i j hij)

theorem lagrangeBasis_eval_ne {N : ℕ} (lam : Fin N → R) {i k : Fin N} (hki : k ≠ i) :
    (lagrangeBasis lam i).eval (lam k) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) ?_
  simp

theorem lagrangeInterpolate_eval {N : ℕ} {lam : Fin N → R}
    (hunit : ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j)) (vals : Fin N → R) (k : Fin N) :
    (lagrangeInterpolate lam vals).eval (lam k) = vals k := by
  unfold lagrangeInterpolate
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp [lagrangeBasis_eval_self hunit k]
  · intro i _ hik
    simp [lagrangeBasis_eval_ne lam hik.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

lemma lagrangeBasis_degree_lt {N : ℕ} (lam : Fin N → R) (i : Fin N) :
    (lagrangeBasis lam i).degree < (N : WithBot ℕ) := by
  unfold lagrangeBasis
  have hle : (∏ j ∈ Finset.univ.erase i,
      (Polynomial.C (Ring.inverse (lam i - lam j)) * (Polynomial.X - Polynomial.C (lam j)))).degree ≤
      ∑ j ∈ Finset.univ.erase i,
        (Polynomial.C (Ring.inverse (lam i - lam j)) * (Polynomial.X - Polynomial.C (lam j))).degree :=
    Polynomial.degree_prod_le _ _
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (Polynomial.C (Ring.inverse (lam i - lam j)) * (Polynomial.X - Polynomial.C (lam j))).degree ≤ (1 : WithBot ℕ) := by
    intro j _
    calc (Polynomial.C (Ring.inverse (lam i - lam j)) * (Polynomial.X - Polynomial.C (lam j))).degree
        ≤ (Polynomial.C (Ring.inverse (lam i - lam j))).degree + (Polynomial.X - Polynomial.C (lam j)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_sub_C_le (lam j))
      _ = 1 := zero_add 1
  have hsum_le : ∑ j ∈ Finset.univ.erase i,
      (Polynomial.C (Ring.inverse (lam i - lam j)) * (Polynomial.X - Polynomial.C (lam j))).degree ≤
      ∑ _j ∈ Finset.univ.erase i, (1 : WithBot ℕ) :=
    Finset.sum_le_sum hterm
  have hcard : (Finset.univ.erase i).card = N - 1 := by
    simp [Finset.card_erase_of_mem]
  have hNpos : 0 < N := Fin.pos i
  have hconst : (∑ _j ∈ Finset.univ.erase i, (1 : WithBot ℕ)) = ((N - 1 : ℕ) : WithBot ℕ) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  have hlt : ((N - 1 : ℕ) : WithBot ℕ) < (N : WithBot ℕ) := by
    exact_mod_cast Nat.sub_lt hNpos Nat.one_pos
  exact lt_of_le_of_lt (hle.trans (hsum_le.trans hconst.le)) hlt

lemma lagrangeInterpolate_degree_lt {N : ℕ} (lam : Fin N → R) (vals : Fin N → R) :
    (lagrangeInterpolate lam vals).degree < (N : WithBot ℕ) := by
  unfold lagrangeInterpolate
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr ?_
  intro i _
  calc (Polynomial.C (vals i) * lagrangeBasis lam i).degree
      ≤ (Polynomial.C (vals i)).degree + (lagrangeBasis lam i).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (lagrangeBasis lam i).degree := add_le_add Polynomial.degree_C_le le_rfl
    _ = (lagrangeBasis lam i).degree := zero_add _
    _ < (N : WithBot ℕ) := lagrangeBasis_degree_lt lam i

/-- Over an arbitrary commutative ring `R`, if `P` vanishes at nodes in `s` whose pairwise
differences are units, then `∏_{i ∈ s} (X - C (lam i))` divides `P`. -/
theorem prod_X_sub_C_dvd_of_eval_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {lam : ι → R}
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (lam i - lam j))
    {P : R[X]} (heval : ∀ i ∈ s, P.eval (lam i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (lam i))) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunit_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (lam i - lam j) :=
      fun i hi j hj hij => hunit i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have heval_s : ∀ i ∈ s, P.eval (lam i) = 0 :=
      fun i hi => heval i (Finset.mem_insert_of_mem hi)
    obtain ⟨Q, hQ⟩ := ih hunit_s heval_s
    have hPa : P.eval (lam a) = 0 := heval a (Finset.mem_insert_self a s)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hPa
    have hprod_unit : IsUnit (∏ i ∈ s, (Polynomial.X - Polynomial.C (lam i)).eval (lam a)) := by
      refine Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ hx hy => hx.mul hy) isUnit_one ?_
      intro i hi
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      exact hunit a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hai
    have hQa : Q.eval (lam a) = 0 := by
      have hmul := congrArg (fun x => Ring.inverse (∏ i ∈ s, (Polynomial.X - Polynomial.C (lam i)).eval (lam a)) * x) hPa
      simp only [mul_zero, ← mul_assoc] at hmul
      rwa [Ring.inverse_mul_cancel _ hprod_unit, one_mul] at hmul
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert ha, hQ, hQ']
    ring

/-- Over an arbitrary commutative ring `R`, a polynomial of degree `< N` vanishing at `N` nodes
whose pairwise differences are units must be zero. -/
theorem eq_zero_of_degree_lt_of_eval_eq_zero {N : ℕ} {lam : Fin N → R}
    (hunit : ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j))
    {P : R[X]} (hdeg : P.degree < (N : WithBot ℕ))
    (heval : ∀ i : Fin N, P.eval (lam i) = 0) : P = 0 := by
  nontriviality R
  obtain ⟨Q, hQ⟩ := prod_X_sub_C_dvd_of_eval_eq_zero Finset.univ
    (fun i _ j _ hij => hunit i j hij) (fun i _ => heval i)
  set D : R[X] := ∏ i : Fin N, (Polynomial.X - Polynomial.C (lam i))
  have hD_monic : D.Monic := Polynomial.monic_prod_of_monic Finset.univ _ (fun i _ => Polynomial.monic_X_sub_C (lam i))
  have hD_deg : D.degree = (N : WithBot ℕ) := by
    rw [Polynomial.degree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (lam i))]
    simp [Polynomial.degree_X_sub_C]
  by_contra hP
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hQ
    exact hP hQ
  have hP_deg : P.degree = (N : WithBot ℕ) + Q.degree := by
    rw [hQ, mul_comm, hD_monic.degree_mul, hD_deg, add_comm]
  have hQ_nonneg : (0 : WithBot ℕ) ≤ Q.degree :=
    Polynomial.degree_eq_natDegree hQ0 ▸ WithBot.coe_le_coe.mpr (Nat.zero_le _)
  have hge : (N : WithBot ℕ) ≤ P.degree := by
    rw [hP_deg]
    simpa using add_le_add_right hQ_nonneg (N : WithBot ℕ)
  exact not_lt_of_ge hge hdeg

/-- **Lagrange interpolation recovery (degree form)** over any commutative ring `R`:
any `H : R[X]` with `H.degree < N` is recovered identically by `lagrangeInterpolate`. -/
theorem lagrangeInterpolate_recover_of_degree_lt {N : ℕ} {lam : Fin N → R}
    (hunit : ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j))
    {H : R[X]} (hdeg : H.degree < (N : WithBot ℕ)) :
    lagrangeInterpolate lam (fun i => H.eval (lam i)) = H := by
  have hsub_deg : (lagrangeInterpolate lam (fun i => H.eval (lam i)) - H).degree < (N : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (lagrangeInterpolate_degree_lt lam _) hdeg)
  have hsub_eval : ∀ i : Fin N, (lagrangeInterpolate lam (fun j => H.eval (lam j)) - H).eval (lam i) = 0 := by
    intro i
    rw [Polynomial.eval_sub, lagrangeInterpolate_eval hunit, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_degree_lt_of_eval_eq_zero hunit hsub_deg hsub_eval)

/-- **Lagrange interpolation recovery (`natDegree` form)** over any commutative ring `R`:
any `H : R[X]` with `H.natDegree < N` is recovered identically by `lagrangeInterpolate`. -/
theorem lagrangeInterpolate_recover {N : ℕ} {lam : Fin N → R}
    (hunit : ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j))
    {H : R[X]} (hdeg : H.natDegree < N) :
    lagrangeInterpolate lam (fun i => H.eval (lam i)) = H := by
  apply lagrangeInterpolate_recover_of_degree_lt hunit
  by_cases hH : H = 0
  · simp [hH]
  · rw [Polynomial.degree_eq_natDegree hH]
    exact_mod_cast hdeg

/-- Lifts of distinct elements of `k = AdjoinRoot f` have pairwise unit differences in `LiftedRing`. -/
theorem lifted_nodes_unit_diff {p : ℕ} [Fact p.Prime] {e N : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    {lam : Fin N → LiftedRing p e fLift}
    (hinj : Function.Injective (fun i => reduce hlift (lam i))) :
    ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j) :=
  fun _ _ hij => isUnit_sub_of_reduce_ne hfLift hlift (hinj.ne hij)

/-- Lagrange interpolation recovery in `LiftedRing p e fLift` at lifts of distinct elements of `k`. -/
theorem lagrangeInterpolate_recover_liftedRing {p : ℕ} [Fact p.Prime] {e N : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    {lam : Fin N → LiftedRing p e fLift}
    (hinj : Function.Injective (fun i => reduce hlift (lam i)))
    {H : (LiftedRing p e fLift)[X]} (hdeg : H.natDegree < N) :
    lagrangeInterpolate lam (fun i => H.eval (lam i)) = H :=
  lagrangeInterpolate_recover (lifted_nodes_unit_diff hfLift hlift hinj) hdeg

/-- Whenever `N < p ^ m`, there exist `N` nodes in `LiftedRing p e fLift` that lift distinct
nonzero elements of `k = AdjoinRoot f` (so every node and every pairwise node difference is a unit). -/
theorem exists_lifted_nonzero_nodes {p : ℕ} [Fact p.Prime] {e m N : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    [Fact (Irreducible f)] (hN : N < p ^ m) :
    ∃ lam : Fin N → LiftedRing p e fLift,
      (∀ i : Fin N, IsUnit (lam i)) ∧
      (∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j)) ∧
      Function.Injective (fun i => reduce hlift (lam i)) := by
  let e_fin : AdjoinRoot f ≃ Fin (p ^ m) :=
    (residueCoord hfLift hlift hdeg).toEquiv.trans
      ((Fintype.equivFin (Fin m → ZMod p)).trans
        (finCongr (by simp [Fintype.card_pi, ZMod.card])))
  let e_nz : {x : AdjoinRoot f // x ≠ 0} ≃ Fin (p ^ m - 1) := by
    haveI : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin (p ^ m)) e_fin.symm
    have hcard_k : Fintype.card (AdjoinRoot f) = p ^ m := by
      rw [Fintype.card_congr e_fin, Fintype.card_fin]
    have hcard_nz : Fintype.card {x : AdjoinRoot f // x ≠ 0} = p ^ m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_k]
    exact (Fintype.equivFin _).trans (finCongr hcard_nz)
  let nodes_k : Fin N → AdjoinRoot f := fun i =>
    (e_nz.symm ⟨i.val, by omega⟩).val
  have hnodes_nz : ∀ i : Fin N, nodes_k i ≠ 0 := fun i => (e_nz.symm ⟨i.val, by omega⟩).property
  have hnodes_inj : Function.Injective nodes_k := by
    intro i j hij
    have hsub : e_nz.symm ⟨i.val, by omega⟩ = e_nz.symm ⟨j.val, by omega⟩ := Subtype.ext hij
    have hfin := e_nz.symm.injective hsub
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  choose lam hlam using fun i : Fin N => reduce_surjective hlift (nodes_k i)
  have hinj : Function.Injective (fun i => reduce hlift (lam i)) := by
    intro i j hij
    dsimp only at hij
    rw [hlam i, hlam j] at hij
    exact hnodes_inj hij
  refine ⟨lam, ?_, lifted_nodes_unit_diff hfLift hlift hinj, hinj⟩
  intro i
  apply isUnit_of_reduce_ne_zero hfLift hlift
  rw [hlam i]
  exact hnodes_nz i

end LagrangeRing

/-!
## 5. Late Exact Division by `D_w = p^e * D'`
-/

section LateExactDivision

/-- Coordinate-level late exact division: divide representative `rep` by `p^e`, reduce mod `p`,
and multiply by `(D' : ZMod p)⁻¹`. -/
noncomputable def lateDivCoord (p e D' : ℕ) (rep : ℕ) : ZMod p :=
  ((rep / p ^ e : ℕ) : ZMod p) * (D' : ZMod p)⁻¹

/-- Changing a coordinate representative by any multiple of `M₀ = p ^ (e + 1)` changes the quotient
by `p^e` by a multiple of `p`, leaving `lateDivCoord` invariant. -/
theorem lateDivCoord_add_mul_modulus (p e D' rep q : ℕ) [Fact p.Prime] :
    lateDivCoord p e D' (rep + q * p ^ (e + 1)) = lateDivCoord p e D' rep := by
  unfold lateDivCoord
  have hpe_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hmul : rep + q * p ^ (e + 1) = rep + (q * p) * p ^ e := by
    rw [pow_succ]; ring
  rw [hmul, Nat.add_mul_div_right _ _ hpe_pos, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero]

/-- Reconstruct an element of `AdjoinRoot f` from `[0, p^(e+1))` coordinate representatives of
`u : LiftedRing p e fLift` by applying `lateDivCoord` to each coordinate. -/
noncomputable def lateDivElem {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (D' : ℕ) (u : LiftedRing p e fLift) : AdjoinRoot f :=
  (residueCoord hfLift hlift hdeg).symm
    (fun i => lateDivCoord p e D' (coordRep hfLift hlift hdeg u i).val)

/-- Key `ZMod (p^(e+1))` coordinate arithmetic lemma: multiplying by `p^e * D'` makes the
`[0, p^(e+1))` representative divisible by `p^e`, with quotient mod `p` equal to `D' * reduce`. -/
lemma zmod_mul_pow_val_eq {p : ℕ} [Fact p.Prime] {e : ℕ} (D' : ℕ) (c : ZMod (p ^ (e + 1))) :
    (((p ^ e * D' : ℕ) : ZMod (p ^ (e + 1))) * c).val =
      p ^ e * (((D' : ZMod (p ^ (e + 1))) * c).val % p) := by
  haveI : NeZero (p ^ (e + 1)) := neZero_pow_succ p e
  set w : ZMod (p ^ (e + 1)) := (D' : ZMod (p ^ (e + 1))) * c
  have heq : ((p ^ e * D' : ℕ) : ZMod (p ^ (e + 1))) * c =
      ((p ^ e * w.val : ℕ) : ZMod (p ^ (e + 1))) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast]
  set n : ℕ := w.val
  rw [pow_succ, Nat.mul_mod_mul_left]

/-- Every `[0, p^(e+1))` coordinate representative of `(p^e * D') * v` is divisible by `p^e`. -/
theorem coordRep_dvd_of_eq_Dw_mul {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    {D' : ℕ} {u v : LiftedRing p e fLift}
    (huv : u = ((p ^ e * D' : ℕ) : LiftedRing p e fLift) * v) (i : Fin m) :
    p ^ e ∣ (coordRep hfLift hlift hdeg u i).val := by
  rw [coordRep_val, huv]
  have hsmul : ((p ^ e * D' : ℕ) : LiftedRing p e fLift) * v =
      ((p ^ e * D' : ℕ) : ZMod (p ^ (e + 1))) • v := by
    rw [Algebra.smul_def]
    simp [AdjoinRoot.algebraMap_eq]
  rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, zmod_mul_pow_val_eq]
  exact dvd_mul_right _ _

/-- Coordinate-level exact recovery: if `u = (p^e * D') * v` with `¬ p ∣ D'`, then
`lateDivCoord p e D' (coordRep u i).val = residueCoord (reduce v) i`. -/
theorem lateDivCoord_eq_residueCoord {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    {D' : ℕ} (hD' : ¬ p ∣ D') {u v : LiftedRing p e fLift}
    (huv : u = ((p ^ e * D' : ℕ) : LiftedRing p e fLift) * v) (i : Fin m) :
    lateDivCoord p e D' (coordRep hfLift hlift hdeg u i).val =
      residueCoord hfLift hlift hdeg (reduce hlift v) i := by
  haveI : NeZero (p ^ (e + 1)) := neZero_pow_succ p e
  have hpe_pos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hD'_ne : (D' : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  unfold lateDivCoord
  rw [coordRep_val, huv]
  have hsmul : ((p ^ e * D' : ℕ) : LiftedRing p e fLift) * v =
      ((p ^ e * D' : ℕ) : ZMod (p ^ (e + 1))) • v := by
    rw [Algebra.smul_def]
    simp [AdjoinRoot.algebraMap_eq]
  rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, zmod_mul_pow_val_eq,
    Nat.mul_div_cancel_left _ hpe_pos]
  set w : ZMod (p ^ (e + 1)) := (D' : ZMod (p ^ (e + 1))) * coordZMod hfLift hlift hdeg v i
  have hmod : ((w.val % p : ℕ) : ZMod p) = redCoeff p e w := by
    rw [ZMod.natCast_mod]
    have hw : redCoeff p e ((w.val : ℕ) : ZMod (p ^ (e + 1))) = redCoeff p e w := by
      rw [ZMod.natCast_zmod_val]
    rw [← hw]
    simp [redCoeff]
  rw [hmod]
  have hw_red : redCoeff p e w = (D' : ZMod p) * redCoeff p e (coordZMod hfLift hlift hdeg v i) := by
    simp [w, redCoeff]
  rw [hw_red, mul_comm (D' : ZMod p), mul_assoc, mul_inv_cancel₀ hD'_ne, mul_one,
    residueCoord_reduce]

/-- Element-level exact recovery: if `u = (p^e * D') * v` with `¬ p ∣ D'`, then
`lateDivElem D' u = reduce v`. -/
theorem lateDivElem_eq_reduce {p : ℕ} [Fact p.Prime] {e m : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    {D' : ℕ} (hD' : ¬ p ∣ D') {u v : LiftedRing p e fLift}
    (huv : u = ((p ^ e * D' : ℕ) : LiftedRing p e fLift) * v) :
    lateDivElem hfLift hlift hdeg D' u = reduce hlift v := by
  unfold lateDivElem
  have hfun : (fun i => lateDivCoord p e D' (coordRep hfLift hlift hdeg u i).val) =
      residueCoord hfLift hlift hdeg (reduce hlift v) :=
    funext fun i => lateDivCoord_eq_residueCoord hfLift hlift hdeg hD' huv i
  rw [hfun, LinearEquiv.symm_apply_apply]

/-- **Late exact division for polynomials** (Section 7.3):
if `H_hat, H_can : (LiftedRing p e fLift)[X]` satisfy `H_hat.coeff j = (D_w : R) * H_can.coeff j`
for all `j ≤ K` where `D_w = p^e * D'` and `¬ p ∣ D'`, then:
1. For every `j ≤ K` and coordinate `i : Fin m`, `p^e` divides the `[0, p^(e+1))` coordinate
   representative of `H_hat.coeff j`.
2. For every `j ≤ K`, dividing each coordinate representative by `p^e`, reducing mod `p`,
   and multiplying by `(D' : ZMod p)⁻¹` recovers `reduce (H_can.coeff j)`.
3. This recovered residue depends only on `H_hat` and is completely independent of the choice
   of lift `H_can`. -/
theorem late_exact_division_poly {p : ℕ} [Fact p.Prime] {e m K D_w D' : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (hDw : D_w = p ^ e * D') (hD' : ¬ p ∣ D')
    {H_hat H_can : (LiftedRing p e fLift)[X]}
    (hrel : ∀ j ≤ K, H_hat.coeff j = (D_w : LiftedRing p e fLift) * H_can.coeff j) :
    (∀ j ≤ K, ∀ i : Fin m, p ^ e ∣ (coordRep hfLift hlift hdeg (H_hat.coeff j) i).val) ∧
    (∀ j ≤ K, lateDivElem hfLift hlift hdeg D' (H_hat.coeff j) = reduce hlift (H_can.coeff j)) ∧
    (∀ H_can' : (LiftedRing p e fLift)[X],
      (∀ j ≤ K, H_hat.coeff j = (D_w : LiftedRing p e fLift) * H_can'.coeff j) →
      ∀ j ≤ K, reduce hlift (H_can'.coeff j) = reduce hlift (H_can.coeff j)) := by
  subst hDw
  refine ⟨?_, ?_, ?_⟩
  · intro j hj i
    exact coordRep_dvd_of_eq_Dw_mul hfLift hlift hdeg (hrel j hj) i
  · intro j hj
    exact lateDivElem_eq_reduce hfLift hlift hdeg hD' (hrel j hj)
  · intro H_can' hrel' j hj
    rw [← lateDivElem_eq_reduce hfLift hlift hdeg hD' (hrel' j hj),
        lateDivElem_eq_reduce hfLift hlift hdeg hD' (hrel j hj)]

/-- **End-to-end Section 7 reconstruction**:
Lagrange interpolation at `N` lifts of distinct elements of `k = AdjoinRoot f` recovers `H_hat`
(when `H_hat.natDegree < N`), and subsequent late exact division by `D_w = p^e * D'` on the
low coefficients `j ≤ K` recovers `reduce (H_can.coeff j)` in `k` without inverting `p`. -/
theorem section7_interpolate_then_divide {p : ℕ} [Fact p.Prime] {e m K N D_w D' : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    [Fact (Irreducible f)]
    (hDw : D_w = p ^ e * D') (hD' : ¬ p ∣ D')
    {lam : Fin N → LiftedRing p e fLift}
    (hinj : Function.Injective (fun i => reduce hlift (lam i)))
    {H_hat H_can : (LiftedRing p e fLift)[X]}
    (hdegH : H_hat.natDegree < N)
    (hrel : ∀ j ≤ K, H_hat.coeff j = (D_w : LiftedRing p e fLift) * H_can.coeff j) :
    let H_interp := lagrangeInterpolate lam (fun i => H_hat.eval (lam i))
    H_interp = H_hat ∧
    (∀ j ≤ K, ∀ i : Fin m, p ^ e ∣ (coordRep hfLift hlift hdeg (H_interp.coeff j) i).val) ∧
    (∀ j ≤ K, lateDivElem hfLift hlift hdeg D' (H_interp.coeff j) = reduce hlift (H_can.coeff j)) := by
  intro H_interp
  have hrec : H_interp = H_hat := lagrangeInterpolate_recover_liftedRing hfLift hlift hinj hdegH
  have hdiv := late_exact_division_poly hfLift hlift hdeg hDw hD' hrel
  refine ⟨hrec, ?_, ?_⟩
  · simpa [hrec] using hdiv.1
  · simpa [hrec] using hdiv.2.1

end LateExactDivision

/-!
## 6. Finite-Difference Integral Basis Recovery for Integer-Valued Quadratic Forms
-/

section IntegralBasis

/-- The integer binomial coefficient `z * (z - 1) / 2`. -/
def binom2 (z : ℤ) : ℤ := z * (z - 1) / 2

lemma two_dvd_mul_pred (z : ℤ) : (2 : ℤ) ∣ z * (z - 1) := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

lemma binom2_cast_rat (z : ℤ) : (binom2 z : ℚ) = (z : ℚ) * ((z : ℚ) - 1) / 2 := by
  unfold binom2
  obtain ⟨k, hk⟩ := two_dvd_mul_pred z
  have hdiv : z * (z - 1) / 2 = k := by
    rw [hk, Int.mul_ediv_cancel_left k (by decide : (2 : ℤ) ≠ 0)]
  rw [hdiv]
  have hq : ((z : ℚ) * ((z : ℚ) - 1)) = 2 * (k : ℚ) := by
    exact_mod_cast hk
  linarith

lemma binom2_nonneg (z : ℤ) : 0 ≤ binom2 z := by
  unfold binom2
  have h : 0 ≤ z * (z - 1) := by
    rcases le_or_gt z 0 with hz | hz
    · nlinarith
    · nlinarith
  exact Int.ediv_nonneg h (by decide)

/-- The `i`-th standard basis vector `e_i ∈ ℤ^s`. -/
def basisVec {s : ℕ} (i : Fin s) : Fin s → ℤ := Pi.single i 1

/-- Finite-difference constant coefficient `Q(0)`. -/
def fdConst {s : ℕ} (Q : (Fin s → ℤ) → ℤ) : ℤ := Q 0

/-- Finite-difference linear coefficient `Q(e_i) - Q(0)`. -/
def fdLin {s : ℕ} (Q : (Fin s → ℤ) → ℤ) (i : Fin s) : ℤ := Q (basisVec i) - Q 0

/-- Finite-difference diagonal quadratic coefficient `Q(2 e_i) - 2 Q(e_i) + Q(0)`. -/
def fdQuad {s : ℕ} (Q : (Fin s → ℤ) → ℤ) (i : Fin s) : ℤ :=
  Q (2 • basisVec i) - 2 * Q (basisVec i) + Q 0

/-- Finite-difference cross coefficient `Q(e_i + e_j) - Q(e_i) - Q(e_j) + Q(0)`. -/
def fdCross {s : ℕ} (Q : (Fin s → ℤ) → ℤ) (i j : Fin s) : ℤ :=
  Q (basisVec i + basisVec j) - Q (basisVec i) - Q (basisVec j) + Q 0

/-- Evaluation of an integer linear combination in the integral basis
`{1, z_i, z_i(z_i-1)/2, z_i z_j (i < j)}`. -/
def evalIntegralBasis {s : ℕ} (c₀ : ℤ) (c₁ c₂ : Fin s → ℤ) (c₁₁ : Fin s → Fin s → ℤ)
    (z : Fin s → ℤ) : ℤ :=
  c₀ + ∑ i : Fin s, c₁ i * z i + ∑ i : Fin s, c₂ i * binom2 (z i) +
    ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), c₁₁ i j * (z i * z j)

lemma eval_quad_at_zero {s : ℕ} (d₀ : ℚ) (l : Fin s → ℚ) (q : Fin s → Fin s → ℚ) :
    d₀ + ∑ i : Fin s, l i * ((0 : Fin s → ℤ) i : ℚ) +
      ∑ i : Fin s, ∑ j : Fin s, q i j * ((0 : Fin s → ℤ) i : ℚ) * ((0 : Fin s → ℤ) j : ℚ) = d₀ := by
  simp

lemma eval_quad_at_basisVec {s : ℕ} (d₀ : ℚ) (l : Fin s → ℚ) (q : Fin s → Fin s → ℚ) (a : Fin s) :
    d₀ + ∑ i : Fin s, l i * ((basisVec a i : ℤ) : ℚ) +
      ∑ i : Fin s, ∑ j : Fin s, q i j * ((basisVec a i : ℤ) : ℚ) * ((basisVec a j : ℤ) : ℚ) =
      d₀ + l a + q a a := by
  have h1 : (∑ i : Fin s, l i * ((basisVec a i : ℤ) : ℚ)) = l a := by
    rw [Finset.sum_eq_single a]
    · simp [basisVec]
    · intro i _ hia; simp [basisVec, Pi.single_eq_of_ne hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h2 : (∑ i : Fin s, ∑ j : Fin s, q i j * ((basisVec a i : ℤ) : ℚ) * ((basisVec a j : ℤ) : ℚ)) = q a a := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [basisVec]
      · intro j _ hja; simp [basisVec, Pi.single_eq_of_ne hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [basisVec, Pi.single_eq_of_ne hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [h1, h2]

lemma eval_quad_at_two_basisVec {s : ℕ} (d₀ : ℚ) (l : Fin s → ℚ) (q : Fin s → Fin s → ℚ) (a : Fin s) :
    d₀ + ∑ i : Fin s, l i * (((2 • basisVec a) i : ℤ) : ℚ) +
      ∑ i : Fin s, ∑ j : Fin s,
        q i j * (((2 • basisVec a) i : ℤ) : ℚ) * (((2 • basisVec a) j : ℤ) : ℚ) =
      d₀ + 2 * l a + 4 * q a a := by
  have h1 : (∑ i : Fin s, l i * (((2 • basisVec a) i : ℤ) : ℚ)) = 2 * l a := by
    rw [Finset.sum_eq_single a]
    · simp [basisVec]; ring
    · intro i _ hia; simp [basisVec, Pi.single_eq_of_ne hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h2 : (∑ i : Fin s, ∑ j : Fin s,
      q i j * (((2 • basisVec a) i : ℤ) : ℚ) * (((2 • basisVec a) j : ℤ) : ℚ)) = 4 * q a a := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [basisVec]; ring
      · intro j _ hja; simp [basisVec, Pi.single_eq_of_ne hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [basisVec, Pi.single_eq_of_ne hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [h1, h2]

lemma eval_quad_at_add_basisVec {s : ℕ} (d₀ : ℚ) (l : Fin s → ℚ) (q : Fin s → Fin s → ℚ)
    {a b : Fin s} (hab : a ≠ b) :
    d₀ + ∑ i : Fin s, l i * (((basisVec a + basisVec b) i : ℤ) : ℚ) +
      ∑ i : Fin s, ∑ j : Fin s,
        q i j * (((basisVec a + basisVec b) i : ℤ) : ℚ) * (((basisVec a + basisVec b) j : ℤ) : ℚ) =
      d₀ + l a + l b + q a a + q b b + q a b + q b a := by
  have h1 : (∑ i : Fin s, l i * (((basisVec a + basisVec b) i : ℤ) : ℚ)) = l a + l b := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single a]
      · simp [basisVec]
      · intro i _ hia; simp [basisVec, Pi.single_eq_of_ne hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [Finset.sum_eq_single b]
      · simp [basisVec]
      · intro i _ hib; simp [basisVec, Pi.single_eq_of_ne hib]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  have h2 : (∑ i : Fin s, ∑ j : Fin s,
      q i j * (((basisVec a + basisVec b) i : ℤ) : ℚ) * (((basisVec a + basisVec b) j : ℤ) : ℚ)) =
      q a a + q a b + q b a + q b b := by
    have hsingle : ∀ x y : Fin s,
        (∑ i : Fin s, ∑ j : Fin s, q i j * ((basisVec x i : ℤ) : ℚ) * ((basisVec y j : ℤ) : ℚ)) = q x y := by
      intro x y
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp [basisVec]
        · intro j _ hjy; simp [basisVec, Pi.single_eq_of_ne hjy]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro i _ hix
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [basisVec, Pi.single_eq_of_ne hix]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hexpand : ∀ i j : Fin s,
        q i j * (((basisVec a + basisVec b) i : ℤ) : ℚ) * (((basisVec a + basisVec b) j : ℤ) : ℚ) =
        q i j * ((basisVec a i : ℤ) : ℚ) * ((basisVec a j : ℤ) : ℚ) +
        q i j * ((basisVec a i : ℤ) : ℚ) * ((basisVec b j : ℤ) : ℚ) +
        q i j * ((basisVec b i : ℤ) : ℚ) * ((basisVec a j : ℤ) : ℚ) +
        q i j * ((basisVec b i : ℤ) : ℚ) * ((basisVec b j : ℤ) : ℚ) := by
      intro i j
      simp only [Pi.add_apply, Int.cast_add]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    rw [hsingle a a, hsingle a b, hsingle b a, hsingle b b]
  have _ := hab
  rw [h1, h2]
  ring

/-- Splitting a double sum over `Fin s × Fin s` into diagonal and upper-triangular (`i < j`) parts. -/
lemma double_sum_split_lt {s : ℕ} (f : Fin s → Fin s → ℚ) :
    (∑ i : Fin s, ∑ j : Fin s, f i j) =
      (∑ i : Fin s, f i i) +
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (f i j + f j i) := by
  have hpart : ∀ i : Fin s,
      (∑ j : Fin s, f i j) =
        f i i + (∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
    intro i
    have h1 : (Finset.univ : Finset (Fin s)) =
        insert i ((Finset.univ.filter (fun j => i < j)) ∪ (Finset.univ.filter (fun j => j < i))) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
    have hdisj : Disjoint (Finset.univ.filter (fun j => i < j))
        (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      exact lt_asymm hj1.2 hj2.2
    have hnotmem : i ∉ (Finset.univ.filter (fun j => i < j)) ∪
        (Finset.univ.filter (fun j => j < i)) := by
      simp
    conv_lhs => rw [h1]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, add_assoc]
  simp_rw [hpart, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) =
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), f j i) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  ring

/-- **Finite-difference integral basis recovery for integer-valued quadratic forms**:
if `Q : (Fin s → ℤ) → ℤ` has a rational degree-≤-2 representation, then for every `z : Fin s → ℤ`,
`Q z` is recovered identically in the integral basis `{1, z_i, z_i(z_i-1)/2, z_i z_j (i < j)}`
by the integer finite differences at `0, e_i, 2 e_i, e_i + e_j`. -/
theorem integralBasis_recovery_quadratic {s : ℕ} (Q : (Fin s → ℤ) → ℤ)
    (d₀ : ℚ) (l : Fin s → ℚ) (q : Fin s → Fin s → ℚ)
    (hQ : ∀ z : Fin s → ℤ,
      (Q z : ℚ) = d₀ + ∑ i : Fin s, l i * (z i : ℚ) +
        ∑ i : Fin s, ∑ j : Fin s, q i j * (z i : ℚ) * (z j : ℚ)) :
    ∀ z : Fin s → ℤ,
      Q z = evalIntegralBasis (fdConst Q) (fdLin Q) (fdQuad Q) (fdCross Q) z := by
  have hc0 : (fdConst Q : ℚ) = d₀ := by
    rw [fdConst, hQ 0, eval_quad_at_zero]
  have hc1 : ∀ i : Fin s, (fdLin Q i : ℚ) = l i + q i i := by
    intro i
    unfold fdLin
    rw [Int.cast_sub, hQ (basisVec i), hQ 0, eval_quad_at_basisVec, eval_quad_at_zero]
    ring
  have hc2 : ∀ i : Fin s, (fdQuad Q i : ℚ) = 2 * q i i := by
    intro i
    unfold fdQuad
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      hQ (2 • basisVec i), hQ (basisVec i), hQ 0,
      eval_quad_at_two_basisVec, eval_quad_at_basisVec, eval_quad_at_zero]
    ring
  have hc11 : ∀ i j : Fin s, i ≠ j → (fdCross Q i j : ℚ) = q i j + q j i := by
    intro i j hij
    unfold fdCross
    rw [Int.cast_add, Int.cast_sub, Int.cast_sub,
      hQ (basisVec i + basisVec j), hQ (basisVec i), hQ (basisVec j), hQ 0,
      eval_quad_at_add_basisVec d₀ l q hij, eval_quad_at_basisVec, eval_quad_at_basisVec,
      eval_quad_at_zero]
    ring
  intro z
  apply Int.cast_injective (α := ℚ)
  rw [hQ z]
  unfold evalIntegralBasis
  push_cast
  simp_rw [binom2_cast_rat, hc0, hc1, hc2]
  have hcross :
      (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (fdCross Q i j : ℚ) * ((z i : ℚ) * (z j : ℚ))) =
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (q i j * (z i : ℚ) * (z j : ℚ) + q j i * (z j : ℚ) * (z i : ℚ)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    rw [hc11 i j hij]
    ring
  rw [hcross]
  have hdiag :
      (∑ i : Fin s, (l i + q i i) * (z i : ℚ)) +
        (∑ i : Fin s, (2 * q i i) * ((z i : ℚ) * ((z i : ℚ) - 1) / 2)) =
      (∑ i : Fin s, l i * (z i : ℚ)) +
        (∑ i : Fin s, q i i * (z i : ℚ) * (z i : ℚ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsplit := double_sum_split_lt (fun i j => q i j * (z i : ℚ) * (z j : ℚ))
  linarith

/-- Every multivariate polynomial `P : MvPolynomial (Fin s) ℚ` of `totalDegree ≤ 2` admits a
quadratic representation `d₀ + ∑ i, l i * x i + ∑ i, ∑ j, q i j * x i * x j`. -/
lemma mvPolynomial_totalDegree_le_two_repr {s : ℕ} (P : MvPolynomial (Fin s) ℚ)
    (hdeg : P.totalDegree ≤ 2) :
    ∃ (d₀ : ℚ) (l : Fin s → ℚ) (q : Fin s → Fin s → ℚ),
      ∀ x : Fin s → ℚ,
        MvPolynomial.eval x P =
          d₀ + ∑ i : Fin s, l i * x i + ∑ i : Fin s, ∑ j : Fin s, q i j * x i * x j := by
  let d₀ : ℚ := P.coeff 0
  let l : Fin s → ℚ := fun i => P.coeff (Finsupp.single i 1)
  let q : Fin s → Fin s → ℚ := fun i j =>
    if i = j then P.coeff (Finsupp.single i 2)
    else if i < j then P.coeff (Finsupp.single i 1 + Finsupp.single j 1)
    else 0
  refine ⟨d₀, l, q, fun x => ?_⟩
  have hsum : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) :=
    P.as_sum
  conv_lhs => rw [hsum]
  rw [map_sum]
  -- Every `d ∈ P.support` belongs to one of: `{0}`, `{single i 1}`, `{single i 2}`, `{single i 1 + single j 1 | i < j}`
  let S0 : Finset (Fin s →₀ ℕ) := {0}
  let S1 : Finset (Fin s →₀ ℕ) := Finset.univ.image (fun i : Fin s => Finsupp.single i 1)
  let S2d : Finset (Fin s →₀ ℕ) := Finset.univ.image (fun i : Fin s => Finsupp.single i 2)
  let S2o : Finset (Fin s →₀ ℕ) :=
    (Finset.univ.biUnion fun i : Fin s =>
      (Finset.univ.filter (fun j => i < j)).image
        (fun j => Finsupp.single i 1 + Finsupp.single j 1))
  let S : Finset (Fin s →₀ ℕ) := S0 ∪ S1 ∪ S2d ∪ S2o
  have hsub : P.support ⊆ S := by
    intro d hd
    have htot : d.sum (fun _ e => e) ≤ 2 :=
      le_trans (MvPolynomial.le_totalDegree hd) hdeg
    have hsum_univ : ∑ i : Fin s, d i ≤ 2 := by
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at htot
    by_cases h0 : ∑ i : Fin s, d i = 0
    · have hd0 : d = 0 := by
        ext i
        have hi : d i ≤ ∑ j : Fin s, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.zero_apply]
        omega
      rw [hd0]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0)))
    · by_cases h1 : ∑ i : Fin s, d i = 1
      · have hex : ∃ i : Fin s, d i ≠ 0 := by
          by_contra h
          push Not at h
          have : ∑ i : Fin s, d i = 0 := Finset.sum_eq_zero (fun i _ => h i)
          omega
        rcases hex with ⟨i, hi⟩
        have hdi : d i = 1 := by
          have hle : d i ≤ ∑ j : Fin s, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hother : ∀ j : Fin s, j ≠ i → d j = 0 := by
          intro j hji
          have hle : d i + d j ≤ ∑ k : Fin s, d k := by
            have := Finset.add_le_sum (s := Finset.univ) (f := fun k => d k)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hji.symm
            exact this
          omega
        have hd_eq : d = Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [hdi]
          · simp [Finsupp.single_eq_of_ne hji, hother j hji]
        rw [hd_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · have h2 : ∑ i : Fin s, d i = 2 := by omega
        by_cases hdiag : ∃ i : Fin s, d i = 2
        · rcases hdiag with ⟨i, hdi⟩
          have hother : ∀ j : Fin s, j ≠ i → d j = 0 := by
            intro j hji
            have hle : d i + d j ≤ ∑ k : Fin s, d k :=
              Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hji.symm
            omega
          have hd_eq : d = Finsupp.single i 2 := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [hdi]
            · simp [Finsupp.single_eq_of_ne hji, hother j hji]
          rw [hd_eq]
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        · push Not at hdiag
          have hle1 : ∀ i : Fin s, d i ≤ 1 := by
            intro i
            have hle : d i ≤ ∑ k : Fin s, d k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hne := hdiag i
            omega
          have hex1 : ∃ i : Fin s, d i = 1 := by
            by_contra h
            push Not at h
            have : ∑ i : Fin s, d i = 0 := Finset.sum_eq_zero fun i _ => by
              have := hle1 i; have := h i; omega
            omega
          rcases hex1 with ⟨i, hdi⟩
          have hex2 : ∃ j : Fin s, j ≠ i ∧ d j = 1 := by
            by_contra h
            push Not at h
            have hsum1 : ∑ k : Fin s, d k = d i := by
              rw [Finset.sum_eq_single i]
              · intro k _ hki
                have := hle1 k; have := h k hki; omega
              · intro hi; exact absurd (Finset.mem_univ i) hi
            omega
          rcases hex2 with ⟨j, hji, hdj⟩
          have hother : ∀ k : Fin s, k ≠ i → k ≠ j → d k = 0 := by
            intro k hki hkj
            have hsub3 : ({i, j, k} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum3 : ∑ m ∈ ({i, j, k} : Finset (Fin s)), d m ≤ ∑ m : Fin s, d m :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => Nat.zero_le _)
            have hij : i ≠ j := hji.symm
            have hcard3 : ∑ m ∈ ({i, j, k} : Finset (Fin s)), d m = d i + d j + d k := by
              rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · ring
              · simp [hkj.symm]
              · simp [hij, hki.symm]
            omega
          rcases lt_or_gt_of_ne hji.symm with hij | hji'
          · have hd_eq : d = Finsupp.single i 1 + Finsupp.single j 1 := by
              ext k
              by_cases hki : k = i
              · subst hki; simp [hdi, Finsupp.single_eq_of_ne hji.symm]
              · by_cases hkj : k = j
                · subst hkj; simp [hdj, Finsupp.single_eq_of_ne hji]
                · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj, hother k hki hkj]
            rw [hd_eq]
            refine Finset.mem_union_right _ ?_
            refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
          · have hd_eq : d = Finsupp.single j 1 + Finsupp.single i 1 := by
              ext k
              by_cases hki : k = i
              · subst hki; simp [hdi, Finsupp.single_eq_of_ne hji.symm]
              · by_cases hkj : k = j
                · subst hkj; simp [hdj, Finsupp.single_eq_of_ne hji]
                · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj, hother k hki hkj]
            rw [hd_eq]
            refine Finset.mem_union_right _ ?_
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji'⟩)
  rw [Finset.sum_subset hsub (fun d _ hd => by
    have hc : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hc])]
  -- Disjointness of S0, S1, S2d, S2o by degree and max coordinate
  have hdisj_01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro d hd0 hd1
    simp only [S0, S1, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hd0 hd1
    rcases hd1 with ⟨i, hi⟩
    have := congrArg (fun f : Fin s →₀ ℕ => f i) (hd0.symm.trans hi.symm)
    simp at this
  have hdisj_01_2d : Disjoint (S0 ∪ S1) S2d := by
    rw [Finset.disjoint_left]
    intro d hd01 hd2d
    simp only [S0, S1, S2d, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hd01 hd2d
    rcases hd2d with ⟨j, rfl⟩
    rcases hd01 with h0 | ⟨i, hi⟩
    · have := congrArg (fun f : Fin s →₀ ℕ => f j) h0
      simp at this
    · have := congrArg (fun f : Fin s →₀ ℕ => f j) hi
      by_cases hji : j = i <;> simp [hji] at this
  have hdisj_all_2o : Disjoint (S0 ∪ S1 ∪ S2d) S2o := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2o
    simp only [S0, S1, S2d, S2o, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2o
    rcases hd2o with ⟨a, b, hab, rfl⟩
    have hne : a ≠ b := ne_of_lt hab
    rcases hd1 with (h0 | ⟨i, hi⟩) | ⟨i, hi⟩
    · have := congrArg (fun f : Fin s →₀ ℕ => f a) h0
      simp [Finsupp.single_eq_of_ne hne] at this
    · have hsum_eq := congrArg (fun f : Fin s →₀ ℕ => ∑ k : Fin s, f k) hi
      simp [Finsupp.single_apply, Finset.sum_add_distrib] at hsum_eq
    · have ha := congrArg (fun f : Fin s →₀ ℕ => f a) hi
      have hb := congrArg (fun f : Fin s →₀ ℕ => f b) hi
      by_cases hai : a = i
      · subst hai; simp [Finsupp.single_eq_of_ne hne] at ha
      · simp [Finsupp.single_eq_of_ne hai, Finsupp.single_eq_of_ne hne] at ha
  simp only [S]
  rw [Finset.sum_union hdisj_all_2o, Finset.sum_union hdisj_01_2d, Finset.sum_union hdisj_01]
  -- Evaluate each of the 4 sums
  have hS0 : (∑ d ∈ S0, MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d))) = d₀ := by
    simp [S0, d₀, MvPolynomial.eval_monomial]
  have hS1 : (∑ d ∈ S1, MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d))) =
      ∑ i : Fin s, l i * x i := by
    rw [Finset.sum_image (fun i _ j _ hij => by
      by_contra hne
      have := congrArg (fun f : Fin s →₀ ℕ => f i) hij
      simp [Finsupp.single_eq_of_ne hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [l, MvPolynomial.eval_monomial]
  have hS2d : (∑ d ∈ S2d, MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d))) =
      ∑ i : Fin s, q i i * x i * x i := by
    rw [Finset.sum_image (fun i _ j _ hij => by
      by_contra hne
      have := congrArg (fun f : Fin s →₀ ℕ => f i) hij
      simp [Finsupp.single_eq_of_ne hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [q, MvPolynomial.eval_monomial]
    ring
  have hS2o : (∑ d ∈ S2o, MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d))) =
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (q i j * x i * x j + q j i * x j * x i) := by
    have hdisj_bi : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)) (fun i =>
        (Finset.univ.filter (fun j => i < j)).image
          (fun j => Finsupp.single i 1 + Finsupp.single j 1)) := by
      intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
      rcases hd1 with ⟨j₁, hj₁, rfl⟩
      rcases hd2 with ⟨j₂, hj₂, heq⟩
      have hne1 : i₁ ≠ j₁ := ne_of_lt hj₁
      have hne2 : i₂ ≠ j₂ := ne_of_lt hj₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have := congrArg (fun f : Fin s →₀ ℕ => f i₁) heq
        have hi₁_ne_j₂ : i₁ ≠ j₂ := ne_of_lt (lt_trans h12 hj₂)
        simp [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne,
          Finsupp.single_eq_of_ne hi₁_ne_j₂] at this
      · have := congrArg (fun f : Fin s →₀ ℕ => f i₂) heq
        have hi₂_ne_j₁ : i₂ ≠ j₁ := ne_of_lt (lt_trans h21 hj₁)
        simp [Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne.symm,
          Finsupp.single_eq_of_ne hi₂_ne_j₁] at this
    rw [Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj_bi hi₁ hi₂ hne)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq => by
      have hsub := add_left_cancel heq
      by_contra hne
      have := congrArg (fun f : Fin s →₀ ℕ => f j₁) hsub
      simp [Finsupp.single_eq_of_ne hne] at this)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    rw [MvPolynomial.eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [q, hne, hne.symm, hij, hnot]
    ring
  rw [hS0, hS1, hS2d, hS2o, double_sum_split_lt (fun i j => q i j * x i * x j)]
  ring

/-- **Finite-difference integral basis recovery for integer-valued `MvPolynomial (Fin s) ℚ`
of total degree `≤ 2`**. -/
theorem integralBasis_recovery_mvPolynomial {s : ℕ} (P : MvPolynomial (Fin s) ℚ)
    (hdeg : P.totalDegree ≤ 2) (Q : (Fin s → ℤ) → ℤ)
    (hQ : ∀ z : Fin s → ℤ, (Q z : ℚ) = MvPolynomial.eval (fun i => (z i : ℚ)) P) :
    ∀ z : Fin s → ℤ,
      Q z = evalIntegralBasis (fdConst Q) (fdLin Q) (fdQuad Q) (fdCross Q) z := by
  obtain ⟨d₀, l, q, hrepr⟩ := mvPolynomial_totalDegree_le_two_repr P hdeg
  exact integralBasis_recovery_quadratic Q d₀ l q (fun z => (hQ z).trans (hrepr _))

/-- Uniqueness of the coefficients in the integral basis `{1, z_i, z_i(z_i-1)/2, z_i z_j (i < j)}`. -/
theorem integralBasis_coeffs_unique {s : ℕ} (Q : (Fin s → ℤ) → ℤ)
    (c₀ : ℤ) (c₁ c₂ : Fin s → ℤ) (c₁₁ : Fin s → Fin s → ℤ)
    (hQ : ∀ z : Fin s → ℤ, Q z = evalIntegralBasis c₀ c₁ c₂ c₁₁ z) :
    c₀ = fdConst Q ∧
    (∀ i : Fin s, c₁ i = fdLin Q i) ∧
    (∀ i : Fin s, c₂ i = fdQuad Q i) ∧
    (∀ i j : Fin s, i < j → c₁₁ i j = fdCross Q i j) := by
  have hq_form : ∀ z : Fin s → ℤ,
      (Q z : ℚ) = (c₀ : ℚ) +
        ∑ i : Fin s, ((c₁ i : ℚ) - (c₂ i : ℚ) / 2) * (z i : ℚ) +
        ∑ i : Fin s, ∑ j : Fin s,
          (if i = j then (c₂ i : ℚ) / 2
           else if i < j then (c₁₁ i j : ℚ)
           else 0) * (z i : ℚ) * (z j : ℚ) := by
    intro z
    rw [hQ z]
    unfold evalIntegralBasis
    push_cast
    simp_rw [binom2_cast_rat]
    rw [double_sum_split_lt]
    have hcross :
        (∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          ((if i = j then (c₂ i : ℚ) / 2 else if i < j then (c₁₁ i j : ℚ) else 0) * (z i : ℚ) * (z j : ℚ) +
           (if j = i then (c₂ j : ℚ) / 2 else if j < i then (c₁₁ j i : ℚ) else 0) * (z j : ℚ) * (z i : ℚ))) =
        ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (c₁₁ i j : ℚ) * ((z i : ℚ) * (z j : ℚ)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := ne_of_lt hij
      have hnot : ¬ j < i := not_lt_of_gt hij
      simp [hne, hne.symm, hij, hnot]
      ring
    rw [hcross]
    have hdiag :
        (∑ i : Fin s, ((c₁ i : ℚ) - (c₂ i : ℚ) / 2) * (z i : ℚ)) +
          (∑ i : Fin s, (if i = i then (c₂ i : ℚ) / 2 else if i < i then (c₁₁ i i : ℚ) else 0) * (z i : ℚ) * (z i : ℚ)) =
        (∑ i : Fin s, (c₁ i : ℚ) * (z i : ℚ)) +
          (∑ i : Fin s, (c₂ i : ℚ) * ((z i : ℚ) * ((z i : ℚ) - 1) / 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [fdConst, hq_form 0, eval_quad_at_zero]
  · intro i
    apply Int.cast_injective (α := ℚ)
    rw [fdLin, Int.cast_sub, hq_form (basisVec i), hq_form 0,
      eval_quad_at_basisVec, eval_quad_at_zero]
    simp; ring
  · intro i
    apply Int.cast_injective (α := ℚ)
    rw [fdQuad, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      hq_form (2 • basisVec i), hq_form (basisVec i), hq_form 0,
      eval_quad_at_two_basisVec, eval_quad_at_basisVec, eval_quad_at_zero]
    simp; ring
  · intro i j hij
    apply Int.cast_injective (α := ℚ)
    have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    rw [fdCross, Int.cast_add, Int.cast_sub, Int.cast_sub,
      hq_form (basisVec i + basisVec j), hq_form (basisVec i), hq_form (basisVec j), hq_form 0,
      eval_quad_at_add_basisVec _ _ _ hne, eval_quad_at_basisVec, eval_quad_at_basisVec,
      eval_quad_at_zero]
    simp [hne, hne.symm, hij, hnot]; ring

/-- Bounds on the integral basis elements for `|z_i| ≤ C` (`C ≥ 1`): every basis element
`1, z_i, z_i(z_i-1)/2, z_i z_j` lies strictly above `-J₀` and at most `J₀` where `J₀ = C^2 + 1`. -/
theorem integralBasis_bounds {s C : ℕ} (hC : 1 ≤ C) {z : Fin s → ℤ}
    (hz : ∀ i : Fin s, |z i| ≤ (C : ℤ)) :
    let J₀ : ℕ := C ^ 2 + 1
    (-(J₀ : ℤ) < (1 : ℤ) ∧ (1 : ℤ) ≤ (J₀ : ℤ)) ∧
    (∀ i : Fin s, -(J₀ : ℤ) < z i ∧ z i ≤ (J₀ : ℤ)) ∧
    (∀ i : Fin s, -(J₀ : ℤ) < binom2 (z i) ∧ binom2 (z i) ≤ (J₀ : ℤ)) ∧
    (∀ i j : Fin s, -(J₀ : ℤ) < z i * z j ∧ z i * z j ≤ (J₀ : ℤ)) := by
  intro J₀
  have hC1 : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
  have hC_le_sq : (C : ℤ) ≤ (C : ℤ) ^ 2 := by nlinarith
  have hJ₀_eq : (J₀ : ℤ) = (C : ℤ) ^ 2 + 1 := by simp [J₀]
  refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro i
    have hi := abs_le.mp (hz i)
    omega
  · intro i
    have h0 : 0 ≤ binom2 (z i) := binom2_nonneg (z i)
    have hi := abs_le.mp (hz i)
    have hmul : z i * (z i - 1) ≤ 2 * (C : ℤ) ^ 2 := by nlinarith
    have hdiv : binom2 (z i) ≤ (C : ℤ) ^ 2 := by
      unfold binom2
      have := Int.ediv_le_ediv (by decide : (0 : ℤ) < 2) hmul
      simpa [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)] using this
    omega
  · intro i j
    have hij : |z i * z j| ≤ (C : ℤ) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hz i) (hz j) (abs_nonneg _) (by omega)
    have habs := abs_le.mp hij
    omega

end IntegralBasis

/-!
## 7. Axiom Verification
-/

#print axioms canonicalLift_map_redCoeff
#print axioms canonicalLift_monic
#print axioms reduce_surjective
#print axioms reduce_eq_zero_iff_exists_p_mul
#print axioms mul_henselInv_eq_one
#print axioms henselInv_mul_eq_one
#print axioms isUnit_of_reduce_ne_zero
#print axioms isUnit_iff_reduce_ne_zero
#print axioms shiftedPower_exponents_pos
#print axioms shiftedPower_natDegree_le
#print axioms shiftedPower_agrees_with_powerSeries_zpow
#print axioms shiftedPower_trunc_agrees_with_zpow
#print axioms lagrangeInterpolate_eval
#print axioms lagrangeInterpolate_recover
#print axioms lifted_nodes_unit_diff
#print axioms lagrangeInterpolate_recover_liftedRing
#print axioms exists_lifted_nonzero_nodes
#print axioms lateDivCoord_add_mul_modulus
#print axioms late_exact_division_poly
#print axioms section7_interpolate_then_divide
#print axioms integralBasis_recovery_quadratic
#print axioms integralBasis_recovery_mvPolynomial
#print axioms integralBasis_coeffs_unique
#print axioms integralBasis_bounds

end Sqrt12.PadicLift
