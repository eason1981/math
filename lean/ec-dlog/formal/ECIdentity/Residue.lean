import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite algebra for common residue-shell weights

The modular-form argument that supplies a relation among truncated theta
coefficients is an input. The finite argument below works over any field.
In each layer the digits are *pairs* of integer vectors. Carrying is exact
over the integers. The finite sum over all expansions has total weight
one without assuming independence of residues in successive layers.
-/

namespace ECIdentity.Residue

open Finset

section Common

variable {K W J : Type*} [Field K] [Fintype W] [Fintype J]

/-- Every relation among the columns annihilates the constant row. -/
def Compatible (a : W → J → K) : Prop :=
  ∀ b : W → K, (∀ j, ∑ w, b w * a w j = 0) → ∑ w, b w = 0

/-- If the all-ones row is outside the row span, a separating linear
functional gives a forbidden relation among the columns. -/
theorem common_weights {a : W → J → K} (h : Compatible a) :
    ∃ c : J → K, ∀ w, ∑ j, c j * a w j = 1 := by
  classical
  let row : J → W → K := fun j w => a w j
  have hspan : (1 : W → K) ∈ Submodule.span K (Set.range row) := by
    by_contra hn
    obtain ⟨f, hne, hker⟩ := Submodule.exists_le_ker_of_notMem hn
    let b : W → K := fun w => f (Pi.single w 1)
    have he (x : W → K) : f x = ∑ w, b w * x w := by
      calc
        f x = f (∑ w, x w • (Pi.single w 1 : W → K)) := congrArg f (pi_eq_sum_univ' x)
        _ = _ := by
          rw [map_sum]
          apply sum_congr rfl
          intro w _
          rw [map_smul, smul_eq_mul, mul_comm]
    have hr (j : J) : ∑ w, b w * a w j = 0 := by
      have hx : row j ∈ Submodule.span K (Set.range row) :=
        Submodule.subset_span (Set.mem_range_self j)
      have hz := LinearMap.mem_ker.mp (hker hx)
      rw [he] at hz
      exact hz
    apply hne
    simpa only [he, Pi.one_apply, mul_one] using h b hr
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  refine ⟨c, fun w => ?_⟩
  have hw := congrFun hc w
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, row] using hw

theorem compatible_iff (a : W → J → K) :
    Compatible a ↔ ∃ c : J → K, ∀ w, ∑ j, c j * a w j = 1 := by
  refine ⟨common_weights, ?_⟩
  rintro ⟨c, hc⟩ b hb
  calc
    ∑ w, b w = ∑ w, ∑ j, b w * (c j * a w j) := by
      apply sum_congr rfl
      intro w _
      rw [← mul_sum, hc, mul_one]
    _ = ∑ j, c j * (∑ w, b w * a w j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    _ = 0 := by simp [hb]

variable {D : Type*} [DecidableEq W] [DecidableEq J]

/-- Entries of the matrix, counted in the coefficient field. -/
def fiberCount (K : Type*) [Field K] (S : Finset D) (ρ : D → W) (q : D → J)
    (w : W) (j : J) : K :=
  (((S.filter fun d => ρ d = w).filter fun d => q d = j).card : K)

omit [Fintype W] in
theorem sum_by_shell (S : Finset D) (ρ : D → W) (q : D → J) (c : J → K) (w : W) :
    (∑ d ∈ S with ρ d = w, c (q d)) = ∑ j, c j * fiberCount K S ρ q w j := by
  rw [← sum_fiberwise_of_maps_to (g := q) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  rw [fiberCount, mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro d hd
  rw [(mem_filter.mp hd).2]

/-- A weight shared by all residue fibers normalizes the sum over actual
digits, including the multiplicities of equal shell indices. -/
theorem common_fiber_weights (S : Finset D) (ρ : D → W) (q : D → J)
    (h : Compatible (fiberCount K S ρ q)) :
    ∃ c : J → K, ∀ w, ∑ d ∈ S with ρ d = w, c (q d) = 1 := by
  obtain ⟨c, hc⟩ := common_weights h
  exact ⟨c, fun w => (sum_by_shell S ρ q c w).trans (hc w)⟩

end Common

/-- A pair of integer digit vectors, in the order `(r,s)`. -/
abbrev Digit (ι : Type*) := (ι → ℤ) × (ι → ℤ)

/-- The active coordinates and the finite list of admitted digit pairs may
vary by layer. The active sets need not be nested. -/
structure Schedule (ι : Type*) where
  active : ℕ → Finset ι
  allowed : ℕ → Finset (Digit ι)

namespace Schedule

variable {ι : Type*} [DecidableEq ι]
variable (L : Schedule ι) (B : ℕ) (u : ℤ)

/-- An inactive coordinate is passed through unchanged. -/
def base (j : ℕ) (i : ι) : ℤ := if i ∈ L.active j then (B : ℤ) else 1

def low (j : ℕ) (d : Digit ι) (i : ι) : ℤ :=
  if i ∈ L.active j then d.1 i + u*d.2 i else 0

/-- Only active residues index the columns. Adding arbitrary residue
columns on inactive axes would introduce unattainable zero columns. -/
def residue (j : ℕ) (y : ι → ℤ) (i : L.active j) : ZMod B := (y i : ZMod B)

def digitResidue (j : ℕ) (d : Digit ι) : L.active j → ZMod B :=
  L.residue B j (fun i => d.1 i + u*d.2 i)

def carry (j : ℕ) (y : ι → ℤ) (d : Digit ι) (i : ι) : ℤ :=
  if i ∈ L.active j then (y i - (d.1 i + u*d.2 i)) / (B : ℤ) else y i

def choices (j : ℕ) (y : ι → ℤ) : Finset (Digit ι) :=
  (L.allowed j).filter (fun d => L.digitResidue B u j d = L.residue B j y)

/-- This equivalence includes uniqueness of the carry and works for signed
inputs. On each active coordinate the equation reads `y = r + u*s + B*t`. -/
theorem choice_iff (hB : 0 < B) (j : ℕ) (y t : ι → ℤ) (d : Digit ι) :
    d ∈ L.choices B u j y ∧ L.carry B u j y d = t ↔
      d ∈ L.allowed j ∧ ∀ i, y i = L.low u j d i + L.base B j i * t i := by
  rw [choices, mem_filter]
  constructor
  · rintro ⟨⟨hd, he⟩, rfl⟩
    refine ⟨hd, fun i => ?_⟩
    by_cases hi : i ∈ L.active j
    · have hm := congrFun he ⟨i, hi⟩
      simp only [digitResidue, residue, ZMod.intCast_eq_intCast_iff_dvd_sub] at hm
      simp only [low, base, carry, hi, if_true, Int.mul_ediv_cancel' hm]
      omega
    · simp [low, base, carry, hi]
  · rintro ⟨hd, he⟩
    refine ⟨⟨hd, ?_⟩, ?_⟩
    · funext i
      simp only [digitResidue, residue, ZMod.intCast_eq_intCast_iff_dvd_sub]
      have h := he i
      simp only [low, base, i.property, if_true] at h
      exact ⟨t i, by omega⟩
    · funext i
      have h := he i
      by_cases hi : i ∈ L.active j
      · simp only [low, base, hi, if_true] at h
        rw [carry, if_pos hi, h, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by omega)]
      · simpa [low, base, carry, hi] using h

/-- The transition weights may depend on the layer and the digit pair. -/
def Normalized {R : Type*} [CommSemiring R] (g : ℕ → Digit ι → R) : Prop :=
  ∀ j y, ∑ d ∈ L.choices B u j y, g j d = 1

/-- The common-weight criterion supplies one system of shell weights per
layer, even when the number of shells changes between layers. -/
theorem normalize_of_compatible {K : Type*} [Field K] [NeZero B]
    {J : ℕ → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (q : ∀ j, Digit ι → J j)
    (h : ∀ j, Compatible (fiberCount K (L.allowed j) (L.digitResidue B u j) (q j))) :
    ∃ c : ∀ j, J j → K, L.Normalized B u (fun j d => c j (q j d)) := by
  have he (j : ℕ) := common_fiber_weights _ _ _ (h j)
  refine ⟨fun j => Classical.choose (he j), fun j y => ?_⟩
  exact Classical.choose_spec (he j) (L.residue B j y)

/-- The finite sum is indexed by the low digit lists. The final vector is
uniquely determined by these digits, so there is no extra multiplicity. -/
private def prepend (m : ℕ) :
    (Σ _ : Digit ι, Fin m → Digit ι) ↪ (Fin (m+1) → Digit ι) where
  toFun := fun p => Fin.cons p.1 p.2
  inj' := by
    rintro ⟨d, p⟩ ⟨e, q⟩ he
    change (Fin.cons d p : Fin (m+1) → Digit ι) = Fin.cons e q at he
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp he
    rfl

def paths : (m : ℕ) → ℕ → (ι → ℤ) → Finset (Fin m → Digit ι)
  | 0, _, _ => {fun i => Fin.elim0 i}
  | m+1, j, y =>
    ((L.choices B u j y).sigma (fun d =>
      paths m (j+1) (L.carry B u j y d))).map (prepend m)

def top : (m : ℕ) → ℕ → (ι → ℤ) → (Fin m → Digit ι) → (ι → ℤ)
  | 0, _, y, _ => y
  | m+1, j, y, p => top m (j+1) (L.carry B u j y (p 0)) (Fin.tail p)

theorem cons_mem_paths {m : ℕ} (j : ℕ) (y : ι → ℤ) (d : Digit ι) (p : Fin m → Digit ι) :
    Fin.cons d p ∈ L.paths B u (m+1) j y ↔
      d ∈ L.choices B u j y ∧ p ∈ L.paths B u m (j+1) (L.carry B u j y d) := by
  rw [paths, mem_map]
  constructor
  · rintro ⟨⟨e, q⟩, h, he⟩
    change (Fin.cons e q : Fin (m+1) → Digit ι) = Fin.cons d p at he
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp he
    exact mem_sigma.mp h
  · intro h
    exact ⟨⟨d, p⟩, mem_sigma.mpr h, rfl⟩

variable {R : Type*} [CommSemiring R]

def weight (g : ℕ → Digit ι → R) {m : ℕ} (j : ℕ) (p : Fin m → Digit ι) : R :=
  ∏ t : Fin m, g (j+t.val) (p t)

omit [DecidableEq ι] in
lemma weight_cons (g : ℕ → Digit ι → R) {m : ℕ} (j : ℕ) (d : Digit ι) (p : Fin m → Digit ι) :
    weight g j (Fin.cons d p) = g j d * weight g (j+1) p := by
  unfold weight
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.val_zero, add_zero]
  congr 1
  apply prod_congr rfl
  intro t _
  rw [Fin.cons_succ, Fin.val_succ, show j + (t.val+1) = j+1+t.val by omega]

/-- The first digit determines the next input, but the total remaining
weight is one for *every* input. This is a finite identity over any
commutative semiring. -/
theorem sum_weights {g : ℕ → Digit ι → R} (h : L.Normalized B u g)
    (m j : ℕ) (y : ι → ℤ) : ∑ p ∈ L.paths B u m j y, weight g j p = 1 := by
  induction m generalizing j y with
  | zero => simp [paths, weight]
  | succ m ih =>
    rw [paths, sum_map, sum_sigma, ← h j y]
    apply sum_congr rfl
    intro d _
    change (∑ p ∈ L.paths B u m (j+1) (L.carry B u j y d), weight g j (Fin.cons d p)) = g j d
    simp only [weight_cons, ← mul_sum, ih, mul_one]

/-- The relation criterion alone suffices for all depths and starting
states, with one choice of shell weights for each layer. -/
theorem weighted_expansions {K : Type*} [Field K] [NeZero B]
    {J : ℕ → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (q : ∀ j, Digit ι → J j)
    (h : ∀ j, Compatible (fiberCount K (L.allowed j) (L.digitResidue B u j) (q j))) :
    ∃ c : ∀ j, J j → K, ∀ m j y, (∑ p ∈ L.paths B u m j y,
      ∏ t : Fin m, c (j+t.val) (q (j+t.val) (p t))) = 1 := by
  obtain ⟨c, hc⟩ := L.normalize_of_compatible B u q h
  exact ⟨c, L.sum_weights B u hc⟩

end Schedule

namespace Schedule

variable {ι : Type*} [DecidableEq ι]
variable (L : Schedule ι) (B : ℕ) (u : ℤ)

/-- The place value is multiplied by `B` exactly at active layers. -/
def factor (j m : ℕ) (i : ι) : ℤ :=
  ∏ t : Fin m, L.base B (j+t.val) i

def depth (j m : ℕ) (i : ι) : ℕ :=
  (univ.filter fun t : Fin m => i ∈ L.active (j+t.val)).card

theorem factor_depth (j m : ℕ) (i : ι) :
    L.factor B j m i = (B : ℤ) ^ L.depth j m i := by
  unfold factor base depth
  rw [prod_ite, prod_const, prod_const, one_pow, mul_one]

lemma factor_succ (j m : ℕ) (i : ι) :
    L.factor B j (m+1) i = L.base B j i * L.factor B (j+1) m i := by
  unfold factor
  rw [Fin.prod_univ_succ, Fin.val_zero, add_zero]
  congr 1
  apply prod_congr rfl
  intro t _
  rw [Fin.val_succ, show j + (t.val+1) = j+1+t.val by omega]

lemma factor_full (j m : ℕ) (i : ι) (ha : ∀ t : Fin m, i ∈ L.active (j+t.val)) :
    L.factor B j m i = (B : ℤ) ^ m := by
  simp [factor, base, ha]

/-- Integer value represented by the low digits and terminal vector. -/
def assemble {m : ℕ} (j : ℕ) (p : Fin m → Digit ι) (v : ι → ℤ) (i : ι) : ℤ :=
  (∑ t : Fin m, L.factor B j t.val i * L.low u (j+t.val) (p t) i) +
    L.factor B j m i * v i

theorem assemble_cons {m : ℕ} (j : ℕ) (d : Digit ι) (p : Fin m → Digit ι)
    (v : ι → ℤ) (i : ι) :
    L.assemble B u j (Fin.cons d p) v i =
      L.low u j d i + L.base B j i * L.assemble B u (j+1) p v i := by
  unfold assemble
  rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.val_zero, add_zero,
    show L.factor B j 0 i = 1 by simp [factor], one_mul, factor_succ, mul_add (L.base B j i),
    mul_sum]
  rw [← add_assoc, ← mul_assoc]
  congr 2
  apply sum_congr rfl
  intro t _
  rw [Fin.cons_succ, Fin.val_succ, factor_succ, ← mul_assoc,
    show j + (t.val+1) = j+1+t.val by omega]

/-- For decreasing active sets the current low digit always has the usual
place value. A coordinate dropped after `d` layers keeps its top digit
with multiplier `B^d`. -/
theorem assemble_decreasing {m : ℕ} (ha : Antitone L.active)
    (j : ℕ) (p : Fin m → Digit ι) (v : ι → ℤ) (i : ι) :
    L.assemble B u j p v i =
      (∑ t : Fin m, (B : ℤ)^t.val * L.low u (j+t.val) (p t) i) +
        (B : ℤ) ^ L.depth j m i * v i := by
  unfold assemble
  rw [factor_depth L B j m i]
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases h : i ∈ L.active (j+t.val)
  · have ht : ∀ s : Fin t.val, i ∈ L.active (j+s.val) :=
      fun s => ha (Nat.add_le_add_left s.isLt.le j) h
    rw [factor_full L B j t.val i ht]
  · simp [low, h]

theorem assemble_full {m : ℕ} (j : ℕ) (p : Fin m → Digit ι) (v : ι → ℤ) (i : ι)
    (ha : ∀ t : Fin m, i ∈ L.active (j+t.val)) :
    L.assemble B u j p v i =
      (∑ t : Fin m, (B : ℤ)^t.val * ((p t).1 i + u * (p t).2 i)) + (B : ℤ)^m * v i := by
  unfold assemble
  rw [factor_full L B j m i ha]
  congr 1
  apply sum_congr rfl
  intro t _
  have ht : ∀ s : Fin t.val, i ∈ L.active (j+s.val) :=
    fun s => ha ⟨s.val, s.isLt.trans t.isLt⟩
  rw [factor_full L B j t.val i ht, low, if_pos (ha t)]

/-- This is an exact characterization of the index set. Every admissible
representation occurs, and the quotient vector is unique. -/
theorem paths_iff (hB : 0 < B) (m j : ℕ) (y v : ι → ℤ) (p : Fin m → Digit ι) :
    p ∈ L.paths B u m j y ∧ L.top B u m j y p = v ↔
      (∀ t : Fin m, p t ∈ L.allowed (j+t.val)) ∧ y = L.assemble B u j p v := by
  induction m generalizing j y with
  | zero =>
    have hp : p = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    have hv : L.assemble B u j p v = v := by funext i; simp [assemble, factor]
    rw [hv]
    simp [paths, top, hp]
  | succ m ih =>
    obtain ⟨d, p, rfl⟩ := Fin.exists_cons p
    rw [cons_mem_paths, top, Fin.cons_zero, Fin.tail_cons, and_assoc, ih]
    constructor
    · rintro ⟨hd, hp, he⟩
      obtain ⟨had, ht⟩ := (L.choice_iff B u hB j y _ d).mp ⟨hd, he⟩
      constructor
      · intro t
        cases t using Fin.cases with
        | zero => simpa only [Fin.cons_zero, Fin.val_zero, add_zero] using had
        | succ t =>
          rw [Fin.cons_succ, Fin.val_succ, show j + (t.val+1) = j+1+t.val by omega]
          exact hp t
      · funext i
        rw [assemble_cons]
        exact ht i
    · rintro ⟨hall, he⟩
      have had : d ∈ L.allowed j := by
        simpa only [Fin.cons_zero, Fin.val_zero, add_zero] using hall 0
      have ht := (L.choice_iff B u hB j y (L.assemble B u (j+1) p v) d).mpr
        ⟨had, fun i => (congrFun he i).trans (L.assemble_cons B u j d p v i)⟩
      refine ⟨ht.1, ?_, ht.2⟩
      intro t
      have h := hall t.succ
      rw [Fin.cons_succ, Fin.val_succ, show j + (t.val+1) = j+1+t.val by omega] at h
      exact h

/-- In the constant active case the resulting equality is the usual
multi-digit expansion, with no restriction on the signs of the entries. -/
theorem expansion {m j : ℕ} {p : Fin m → Digit ι} {y : ι → ℤ} (hB : 0 < B)
    (hp : p ∈ L.paths B u m j y) (i : ι) (ha : ∀ t : Fin m, i ∈ L.active (j+t.val)) :
    y i = (∑ t : Fin m, (B : ℤ)^t.val * ((p t).1 i + u * (p t).2 i)) +
      (B : ℤ)^m * L.top B u m j y p i := by
  have h := ((L.paths_iff B u hB m j y _ p).mp ⟨hp, rfl⟩).2
  exact (congrFun h i).trans (L.assemble_full B u j p _ i ha)

/-- Integer form of the geometric bound on the final quotient. The
effective number of digits may be different for every coordinate. -/
theorem top_bound (hB : 2 ≤ B) {m j : ℕ} {p : Fin m → Digit ι} {y : ι → ℤ}
    (hp : p ∈ L.paths B u m j y) (i : ι) {D : ℤ}
    (hd : ∀ t : Fin m, |L.low u (j+t.val) (p t) i| ≤ D) :
    ((B : ℤ)-1) * L.factor B j m i * |L.top B u m j y p i| ≤
      ((B : ℤ)-1) * |y i| + (L.factor B j m i - 1) * D := by
  induction m generalizing j y with
  | zero => simp [factor, top]
  | succ m ih =>
    obtain ⟨d, p, rfl⟩ := Fin.exists_cons p
    obtain ⟨hdig, htail⟩ := (L.cons_mem_paths B u j y d p).mp hp
    have he := ((L.choice_iff B u (by omega) j y _ d).mp ⟨hdig, rfl⟩).2 i
    have hi := ih htail (by
      intro t
      have h := hd t.succ
      rw [Fin.cons_succ, Fin.val_succ, show j + (t.val+1) = j+1+t.val by omega] at h
      exact h)
    rw [factor_succ, top, Fin.cons_zero, Fin.tail_cons]
    by_cases ha : i ∈ L.active j
    · have hb : L.base B j i = B := if_pos ha
      rw [hb] at he ⊢
      have hu := hd 0
      rw [Fin.cons_zero, Fin.val_zero, add_zero] at hu
      have he' : y i - L.low u j d i = (B : ℤ) * L.carry B u j y d i := by omega
      have ht := abs_sub (y i) (L.low u j d i)
      rw [he', abs_mul, abs_of_nonneg (Int.natCast_nonneg B)] at ht
      have hb' : 0 ≤ (B : ℤ)-1 := by omega
      nlinarith only [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg B),
        mul_le_mul_of_nonneg_left ht hb', mul_le_mul_of_nonneg_left hu hb']
    · simp only [base, low, ha, if_false, one_mul, zero_add] at he ⊢
      rw [he]
      exact hi

end Schedule

/-! ### Quadratic shells and their reflection -/

def Q (ε r s : ℤ) : ℤ := r^2 + ε*r*s + s^2

theorem Q_neg (ε r s : ℤ) : Q ε (-r) (-s) = Q ε r s := by
  unfold Q
  ring

theorem Q_lower {ε : ℤ} (he : ε = 0 ∨ ε = 1) (r s : ℤ) :
    r^2 + s^2 ≤ 2 * Q ε r s := by
  unfold Q
  rcases he with rfl | rfl
  · nlinarith only [sq_nonneg r, sq_nonneg s]
  · nlinarith only [sq_nonneg (r+s)]

/-- The determinant identity for the kernel basis. -/
theorem kernel_discriminant (ε u B : ℤ) (hB : u^2 - ε*u + 1 = B) :
    2*B*2 - (ε-2*u)^2 = 4 - ε^2 := by
  rw [← hB]
  ring

theorem kernel_form (ε u B a b : ℤ) (hB : u^2 - ε*u + 1 = B) :
    Q ε (B*a-u*b) b = B*(B*a^2 + (ε-2*u)*a*b + b^2) := by
  unfold Q
  rw [← hB]
  ring

variable {ι : Type*}

def energy [Fintype ι] (ε : ℤ) (d : Digit ι) : ℤ := ∑ i, Q ε (d.1 i) (d.2 i)

variable [DecidableEq ι]

def reflect (S : Finset ι) (y : ι → ℤ) (i : ι) : ℤ :=
  if i ∈ S then -y i else y i

def flip (S : Finset ι) (d : Digit ι) : Digit ι :=
  (reflect S d.1, reflect S d.2)

theorem flip_involutive (S : Finset ι) : Function.Involutive (flip S) := by
  intro d
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [flip, reflect, h]

theorem energy_flip [Fintype ι] (S : Finset ι) (ε : ℤ) (d : Digit ι) :
    energy ε (flip S d) = energy ε d := by
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [flip, reflect, h, Q_neg]

/-- Centering by the integral affine map `l ↦ 2*l-1` turns `l ↦ 1-l` into
a sign change. No division by two is made in the coefficient field. -/
theorem affine_reflection (S : Finset ι) (l : ι → ℤ) :
    reflect S (fun i => 2*l i-1) =
      fun i => 2*(if i ∈ S then 1-l i else l i)-1 := by
  funext i
  by_cases h : i ∈ S <;> simp [reflect, h]
  ring

namespace Schedule

variable (L : Schedule ι) (B : ℕ) (u : ℤ)

theorem low_flip (j : ℕ) (S : Finset ι) (d : Digit ι) :
    L.low u j (flip S d) = reflect S (L.low u j d) := by
  funext i
  by_cases h : i ∈ S <;> by_cases ha : i ∈ L.active j <;>
    simp [low, flip, reflect, h, ha]
  ring

theorem assemble_flip {m : ℕ} (j : ℕ) (S : Finset ι) (p : Fin m → Digit ι) (v : ι → ℤ) :
    L.assemble B u j (fun t => flip S (p t)) (reflect S v) =
      reflect S (L.assemble B u j p v) := by
  funext i
  by_cases h : i ∈ S
  · simp only [assemble, low_flip, reflect, h, if_true, mul_neg, sum_neg_distrib]
    ring
  · simp only [assemble, low_flip, reflect, h, if_false]

theorem path_flip {m j : ℕ} {p : Fin m → Digit ι} {y : ι → ℤ} (hB : 0 < B)
    (S : Finset ι) (hclosed : ∀ n d, d ∈ L.allowed n → flip S d ∈ L.allowed n)
    (hp : p ∈ L.paths B u m j y) :
    (fun t => flip S (p t)) ∈ L.paths B u m j (reflect S y) ∧
    L.top B u m j (reflect S y) (fun t => flip S (p t)) = reflect S (L.top B u m j y p) := by
  obtain ⟨hall, hv⟩ := (L.paths_iff B u hB m j y _ p).mp ⟨hp, rfl⟩
  apply (L.paths_iff B u hB _ _ _ _ _).mpr
  refine ⟨fun t => hclosed _ _ (hall t), ?_⟩
  rw [assemble_flip]
  exact congrArg (reflect S) hv

theorem path_affine_flip {m j : ℕ} {p : Fin m → Digit ι} {l : ι → ℤ} (hB : 0 < B)
    (S : Finset ι) (hclosed : ∀ n d, d ∈ L.allowed n → flip S d ∈ L.allowed n)
    (hp : p ∈ L.paths B u m j (fun i => 2*l i-1)) :
    (fun t => flip S (p t)) ∈ L.paths B u m j
      (fun i => 2*(if i ∈ S then 1-l i else l i)-1) := by
  rw [← affine_reflection]
  exact (L.path_flip B u hB S hclosed hp).1

theorem weight_flip [Fintype ι] {R : Type*} [CommSemiring R] (ε : ℤ) (c : ℕ → ℤ → R)
    {m : ℕ} (j : ℕ) (S : Finset ι) (p : Fin m → Digit ι) :
    weight (fun n d => c n (energy ε d)) j (fun t => flip S (p t)) =
      weight (fun n d => c n (energy ε d)) j p := by
  simp [weight, energy_flip]

end Schedule

/-! ### Concrete bounded quadratic layers -/

omit [DecidableEq ι] in
lemma Q_nonneg {ε : ℤ} (he : ε = 0 ∨ ε = 1) (r s : ℤ) : 0 ≤ Q ε r s := by
  have h := Q_lower he r s
  have hr := sq_nonneg r
  have hs := sq_nonneg s
  omega

variable [Fintype ι]

omit [DecidableEq ι] in
lemma energy_nonneg {ε : ℤ} (he : ε = 0 ∨ ε = 1) (d : Digit ι) : 0 ≤ energy ε d :=
  sum_nonneg fun _ _ => Q_nonneg he _ _

omit [DecidableEq ι] in
theorem coord_bound {ε : ℤ} (he : ε = 0 ∨ ε = 1) (d : Digit ι) (i : ι) :
    d.1 i ^ 2 + d.2 i ^ 2 ≤ 2 * energy ε d := by
  have hq : Q ε (d.1 i) (d.2 i) ≤ energy ε d :=
    single_le_sum (f := fun t => Q ε (d.1 t) (d.2 t))
      (fun _ _ => Q_nonneg he _ _) (mem_univ i)
  exact (Q_lower he _ _).trans (by omega)

def box (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(Nat.sqrt (2*M) : ℤ)) (Nat.sqrt (2*M) : ℤ)

theorem mem_box (M : ℕ) (x : ι → ℤ) : x ∈ box ι M ↔ ∀ i, x i ^ 2 ≤ 2 * (M : ℤ) := by
  rw [box, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le, Nat.le_sqrt',
    ← Int.ofNat_le, Int.natCast_pow, Int.natAbs_sq, Int.natCast_mul]
  rfl

/-- Zero padding prevents multiplicities from inactive coordinates. -/
def layer (ε : ℤ) (S : Finset ι) (M : ℕ) : Finset (Digit ι) :=
  (box ι M ×ˢ box ι M).filter fun d =>
    energy ε d ≤ M ∧ ∀ i, i ∉ S → d.1 i = 0 ∧ d.2 i = 0

theorem mem_layer {ε : ℤ} (he : ε = 0 ∨ ε = 1) (S : Finset ι) (M : ℕ) (d : Digit ι) :
    d ∈ layer ε S M ↔ energy ε d ≤ M ∧ ∀ i, i ∉ S → d.1 i = 0 ∧ d.2 i = 0 := by
  rw [layer, mem_filter, mem_product, mem_box, mem_box]
  apply and_iff_right_of_imp
  rintro ⟨h, _⟩
  constructor
  · intro i
    have := coord_bound he d i
    have hsq := sq_nonneg (d.2 i)
    omega
  · intro i
    have := coord_bound he d i
    have hsq := sq_nonneg (d.1 i)
    omega

theorem layer_flip {ε : ℤ} (he : ε = 0 ∨ ε = 1) (T S : Finset ι) (M : ℕ) (d : Digit ι)
    (hd : d ∈ layer ε S M) : flip T d ∈ layer ε S M := by
  obtain ⟨hE, h0⟩ := (mem_layer he S M d).mp hd
  rw [mem_layer he, energy_flip]
  refine ⟨hE, fun i hi => ?_⟩
  obtain ⟨hr, hs⟩ := h0 i hi
  simp [flip, reflect, hr, hs]

/-- A total shell index. The clamp is never used on admitted digits. -/
def tag (ε : ℤ) (M : ℕ) (d : Digit ι) : Fin (M+1) :=
  ⟨min (energy ε d).toNat M, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem tag_exact {ε : ℤ} (he : ε = 0 ∨ ε = 1) {S : Finset ι} {M : ℕ} {d : Digit ι}
    (hd : d ∈ layer ε S M) : ((tag ε M d).val : ℤ) = energy ε d := by
  have hu := ((mem_layer he S M d).mp hd).1
  have hl := energy_nonneg he d
  simp only [tag]
  omega

def quadratic (ε : ℤ) (S : ℕ → Finset ι) (M : ℕ → ℕ) : Schedule ι where
  active := S
  allowed := fun j => layer ε (S j) (M j)

open scoped Classical in
theorem tagged_fiber {ε : ℤ} (he : ε = 0 ∨ ε = 1) (B : ℕ) (u : ℤ)
    (S : ℕ → Finset ι) (M : ℕ → ℕ) (j : ℕ) (w : S j → ZMod B) (e : Fin (M j+1))
    (d : Digit ι) :
    d ∈ (((layer ε (S j) (M j)).filter fun x =>
      (quadratic ε S M).digitResidue B u j x = w).filter fun x => tag ε (M j) x = e) ↔
    (∀ i, i ∉ S j → d.1 i = 0 ∧ d.2 i = 0) ∧
    (∀ i : S j, ((d.1 i + u*d.2 i : ℤ) : ZMod B) = w i) ∧
    energy ε d = (e.val : ℤ) := by
  rw [mem_filter, mem_filter]
  constructor
  · rintro ⟨⟨hd, hw⟩, rfl⟩
    exact ⟨((mem_layer he _ _ _).mp hd).2, fun i => congrFun hw i, (tag_exact he hd).symm⟩
  · rintro ⟨h0, hw, hE⟩
    have hd : d ∈ layer ε (S j) (M j) := (mem_layer he _ _ _).mpr ⟨by omega, h0⟩
    refine ⟨⟨hd, funext hw⟩, Fin.ext ?_⟩
    have ht := tag_exact he hd
    omega

/-- These are the actual truncated quadratic-shell counts reduced into
the field. Only the relation condition on these finite matrices is assumed. -/
def coefficients (K : Type*) [Field K] (ε : ℤ) (B : ℕ) (u : ℤ)
    (S : ℕ → Finset ι) (M : ℕ → ℕ) (j : ℕ) : (S j → ZMod B) → Fin (M j+1) → K :=
  fiberCount K (layer ε (S j) (M j)) ((quadratic ε S M).digitResidue B u j)
    (tag ε (M j))

theorem quadratic_weights {K : Type*} [Field K] (ε : ℤ) (B : ℕ) [NeZero B] (u : ℤ)
    (S : ℕ → Finset ι) (M : ℕ → ℕ)
    (h : ∀ j, Compatible (coefficients K ε B u S M j)) :
    ∃ c : ∀ j, Fin (M j + 1) → K, ∀ m j y,
      (∑ p ∈ (quadratic ε S M).paths B u m j y,
        ∏ t : Fin m, c (j+t.val) (tag ε (M (j+t.val)) (p t))) = 1 := by
  exact (quadratic ε S M).weighted_expansions B u (fun j => tag ε (M j)) h

theorem quadratic_affine_flip {ε : ℤ} (he : ε = 0 ∨ ε = 1) {B : ℕ} (hB : 0 < B) (u : ℤ)
    (S : ℕ → Finset ι) (M : ℕ → ℕ) {m j : ℕ} {p : Fin m → Digit ι} {l : ι → ℤ}
    (T : Finset ι)
    (hp : p ∈ (quadratic ε S M).paths B u m j (fun i => 2*l i-1)) :
    (fun t => flip T (p t)) ∈ (quadratic ε S M).paths B u m j
      (fun i => 2*(if i ∈ T then 1-l i else l i)-1) ∧
      ∀ t, tag ε (M (j+t.val)) (flip T (p t)) = tag ε (M (j+t.val)) (p t) := by
  refine ⟨(quadratic ε S M).path_affine_flip B u hB T
    (fun n d => layer_flip he T (S n) (M n) d) hp, ?_⟩
  intro t
  simp [tag, energy_flip]

/-- If the active set and cutoff are constant, one common weight vector
works at every depth and for every signed starting vector. -/
theorem constant_weights {K : Type*} [Field K] (ε : ℤ) (B : ℕ) [NeZero B] (u : ℤ)
    (S : Finset ι) (M : ℕ)
    (h : Compatible (coefficients K ε B u (fun _ => S) (fun _ => M) 0)) :
    ∃ c : Fin (M+1) → K, ∀ m y,
      (∑ p ∈ (quadratic ε (fun _ => S) (fun _ => M)).paths B u m 0 y,
        ∏ t : Fin m, c (tag ε M (p t))) = 1 := by
  let L := quadratic ε (fun _ => S) (fun _ => M)
  obtain ⟨c, hc⟩ := common_fiber_weights (layer ε S M) (L.digitResidue B u 0) (tag ε M) h
  have hn : L.Normalized B u (fun _ d => c (tag ε M d)) :=
    fun j y => hc (L.residue B j y)
  exact ⟨c, fun m y => L.sum_weights B u hn m 0 y⟩

theorem bounded_low {ε : ℤ} (u : ℤ) (S : ℕ → Finset ι)
    (M : ℕ → ℕ) (j : ℕ) (i : ι) {d : Digit ι} (hd : d ∈ layer ε (S j) (M j)) :
    |(quadratic ε S M).low u j d i| ≤ (1+|u|) * (Nat.sqrt (2*M j) : ℤ) := by
  obtain ⟨hr, hs⟩ := mem_product.mp (mem_filter.mp hd).1
  have hr' := abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hr i))
  have hs' := abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hs i))
  by_cases ha : i ∈ S j
  · simp only [Schedule.low, quadratic, ha, if_true]
    apply (abs_add_le _ _).trans
    rw [abs_mul, add_mul, one_mul]
    exact add_le_add hr' (mul_le_mul_of_nonneg_left hs' (abs_nonneg _))
  · simp only [Schedule.low, quadratic, ha, if_false, abs_zero]
    exact mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (Int.natCast_nonneg _)

/-! ### Linear compression of products

The algebra can in particular be a truncated polynomial ring. The second
component keeps the constant target of the equations under row operations.
-/

section Products

variable {K A W : Type*} [Field K] [CommRing A] [Algebra K A]

def productRows (K : Type*) [Field K] (V : W → A) (n : ℕ) : Set (A × K) :=
  Set.range fun w : Fin n → W => ((∏ i, V (w i)), (1 : K))

def advance (V : W → A) (s : Set (A × K)) : Set (A × K) :=
  ⋃ w, ((LinearMap.mulLeft K (V w)).prodMap (LinearMap.id : K →ₗ[K] K)) '' s

theorem advance_span (V : W → A) {s t : Set (A × K)}
    (hs : Submodule.span K s = Submodule.span K t) :
    Submodule.span K (advance V s) = Submodule.span K (advance V t) := by
  unfold advance
  rw [Submodule.span_iUnion, Submodule.span_iUnion]
  apply iSup_congr
  intro w
  rw [← Submodule.map_span, ← Submodule.map_span, hs]

theorem productRows_succ (V : W → A) (n : ℕ) :
    productRows K V (n+1) = advance V (productRows K V n) := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    rw [advance, Set.mem_iUnion]
    refine ⟨w 0, _, ⟨Fin.tail w, rfl⟩, ?_⟩
    simp only [Fin.prod_univ_succ, LinearMap.prodMap_apply, LinearMap.mulLeft_apply,
      LinearMap.id_apply, Fin.tail]
  · rw [advance, Set.mem_iUnion]
    rintro ⟨a, _, ⟨w, rfl⟩, rfl⟩
    refine ⟨Fin.cons a w, ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      LinearMap.prodMap_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]

/-- Replacing the intermediate rows by any spanning family preserves
precisely the span of the full product family, including the target column. -/
theorem product_compression (V : W → A) (s : ℕ → Set (A × K))
    (h0 : Submodule.span K (s 0) = Submodule.span K {(1,1)})
    (hstep : ∀ n, Submodule.span K (s (n+1)) = Submodule.span K (advance V (s n)))
    (n : ℕ) : Submodule.span K (s n) = Submodule.span K (productRows K V n) := by
  induction n with
  | zero =>
    have he : productRows K V 0 = {(1,1)} := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        simp
      · rintro rfl
        exact ⟨fun i => Fin.elim0 i, by simp⟩
    rw [he, h0]
  | succ n ih =>
    rw [hstep, productRows_succ]
    exact advance_span V ih

/-- Equations checked on a compressed family hold on all rows of its span. -/
theorem equations_of_span {s t : Set (A × K)} (hs : Submodule.span K s = Submodule.span K t)
    (f : A →ₗ[K] K) (hf : ∀ x ∈ s, f x.1 = x.2) :
    ∀ x ∈ t, f x.1 = x.2 := by
  let g := f.comp (LinearMap.fst K A K) - LinearMap.snd K A K
  have hk : Submodule.span K s ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf x hx))
  rw [hs] at hk
  intro x hx
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hk (Submodule.subset_span hx)))

end Products

end ECIdentity.Residue

#print axioms ECIdentity.Residue.common_weights
#print axioms ECIdentity.Residue.compatible_iff
#print axioms ECIdentity.Residue.sum_by_shell
#print axioms ECIdentity.Residue.common_fiber_weights
#print axioms ECIdentity.Residue.Schedule.choice_iff
#print axioms ECIdentity.Residue.Schedule.normalize_of_compatible
#print axioms ECIdentity.Residue.Schedule.cons_mem_paths
#print axioms ECIdentity.Residue.Schedule.weight_cons
#print axioms ECIdentity.Residue.Schedule.sum_weights
#print axioms ECIdentity.Residue.Schedule.weighted_expansions
#print axioms ECIdentity.Residue.Schedule.factor_depth
#print axioms ECIdentity.Residue.Schedule.factor_succ
#print axioms ECIdentity.Residue.Schedule.factor_full
#print axioms ECIdentity.Residue.Schedule.assemble_cons
#print axioms ECIdentity.Residue.Schedule.assemble_decreasing
#print axioms ECIdentity.Residue.Schedule.assemble_full
#print axioms ECIdentity.Residue.Schedule.paths_iff
#print axioms ECIdentity.Residue.Schedule.expansion
#print axioms ECIdentity.Residue.Schedule.top_bound
#print axioms ECIdentity.Residue.Q_neg
#print axioms ECIdentity.Residue.Q_lower
#print axioms ECIdentity.Residue.kernel_discriminant
#print axioms ECIdentity.Residue.kernel_form
#print axioms ECIdentity.Residue.flip_involutive
#print axioms ECIdentity.Residue.energy_flip
#print axioms ECIdentity.Residue.affine_reflection
#print axioms ECIdentity.Residue.Schedule.low_flip
#print axioms ECIdentity.Residue.Schedule.assemble_flip
#print axioms ECIdentity.Residue.Schedule.path_flip
#print axioms ECIdentity.Residue.Schedule.path_affine_flip
#print axioms ECIdentity.Residue.Schedule.weight_flip
#print axioms ECIdentity.Residue.Q_nonneg
#print axioms ECIdentity.Residue.energy_nonneg
#print axioms ECIdentity.Residue.coord_bound
#print axioms ECIdentity.Residue.mem_box
#print axioms ECIdentity.Residue.mem_layer
#print axioms ECIdentity.Residue.layer_flip
#print axioms ECIdentity.Residue.tag_exact
#print axioms ECIdentity.Residue.tagged_fiber
#print axioms ECIdentity.Residue.quadratic_weights
#print axioms ECIdentity.Residue.quadratic_affine_flip
#print axioms ECIdentity.Residue.constant_weights
#print axioms ECIdentity.Residue.bounded_low
#print axioms ECIdentity.Residue.advance_span
#print axioms ECIdentity.Residue.productRows_succ
#print axioms ECIdentity.Residue.product_compression
#print axioms ECIdentity.Residue.equations_of_span
