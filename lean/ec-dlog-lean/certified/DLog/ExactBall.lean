/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/ExactBall.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.Enumeration
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
/-!
# Exact enumeration of a closed ball

The assigned integer list is stored newest first. Its center can depend on
the whole list. A node branches over a closed interval of integers. All
completions of a prefix use the same remaining squared radius.
-/

namespace DLog.ExactBall

open DLog.Enumeration

/-- Full assignments returned by the recursion. An empty set of choices at
a positive remaining depth contributes no assignment. -/
def leaves (branch : List ℤ → Finset ℤ) : (s : List ℝ) → List ℤ → Finset (Coeff s)
  | [], _ => {()}
  | _ :: t, z =>
    ((branch z).sigma fun i => leaves branch t (i :: z)).map
      (Equiv.sigmaEquivProd ℤ (Coeff t)).toEmbedding

theorem mem_leaves_cons (branch : List ℤ → Finset ℤ) (h : ℝ) (t : List ℝ)
    (z : List ℤ) (i : ℤ) (p : Coeff t) :
    (i, p) ∈ leaves branch (h :: t) z ↔ i ∈ branch z ∧ p ∈ leaves branch t (i :: z) := by
  rw [leaves]
  exact (Finset.mem_map_equiv (f := Equiv.sigmaEquivProd ℤ (Coeff t)) (b := (i, p))
    (s := (branch z).sigma fun i => leaves branch t (i :: z))).trans Finset.mem_sigma

noncomputable section

/-- The interval for a coordinate of length `h` with squared budget `E`. -/
def interval (c h E : ℝ) : Finset ℤ :=
  if E < 0 then ∅ else Finset.Icc ⌈c - Real.sqrt E / h⌉ ⌊c + Real.sqrt E / h⌋

theorem mem_interval (c : ℝ) {h : ℝ} (hh : 0 < h) (E : ℝ) (i : ℤ) :
    i ∈ interval c h E ↔ (h * ((i : ℝ) - c)) ^ 2 ≤ E := by
  rw [interval]
  split
  · rename_i he
    exact iff_of_false (Finset.notMem_empty _) (not_le.mpr (he.trans_le (sq_nonneg _)))
  · rename_i he
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, Real.sq_le (le_of_not_gt he),
      sub_le_comm, ← sub_le_iff_le_add', le_div_iff₀ hh, le_div_iff₀ hh]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Remaining coordinates and squared budget after an assignment. -/
def state (center : List ℤ → ℝ) (s : List ℝ) (R : ℝ) : List ℤ → List ℝ × ℝ
  | [] => (s, R ^ 2)
  | i :: z =>
    match state center s R z with
    | ([], E) => ([], E)
    | (h :: t, E) => (t, E - (h * ((i : ℝ) - center z)) ^ 2)

/-- The precise finite set of children of each node. -/
def choices (center : List ℤ → ℝ) (s : List ℝ) (R : ℝ) (z : List ℤ) : Finset ℤ :=
  match state center s R z with
  | ([], _) => ∅
  | (h :: _, E) => interval (center z) h E

variable {center : List ℤ → ℝ} {s t : List ℝ} {R h E : ℝ} {z : List ℤ}

theorem state_step (hz : state center s R z = (h :: t, E)) (i : ℤ) :
    state center s R (i :: z) = (t, E - (h * ((i : ℝ) - center z)) ^ 2) := by
  rw [state, hz]

theorem mem_choices (hz : state center s R z = (h :: t, E)) (hh : 0 < h) (i : ℤ) :
    i ∈ choices center s R z ↔ (h * ((i : ℝ) - center z)) ^ 2 ≤ E := by
  rw [choices, hz]
  exact mem_interval _ hh _ _

private theorem inBall_aux (hz : state center s R z = (t, E))
    (ht : ∀ x ∈ t, 0 < x) (he : 0 ≤ E) :
    InBall (choices center s R) t z (-E) := by
  induction t generalizing z E with
  | nil => exact neg_nonpos.mpr he
  | cons h t ih =>
    refine ⟨neg_nonpos.mpr he, center z, ?_⟩
    intro i hi
    have hle := (mem_choices hz (ht h (by simp)) i).mp hi
    rw [← sub_eq_add_neg, ← neg_sub]
    exact ih (state_step hz i) (fun x hx => ht x (by simp [hx])) (sub_nonneg.mpr hle)

theorem inBall (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (R : ℝ) :
    InBall (choices center s R) s [] (-(R ^ 2)) :=
  inBall_aux (state.eq_1 center s R) hs (sq_nonneg _)

private theorem energy_nonneg (center : List ℤ → ℝ) (s : List ℝ) (z : List ℤ) (p : Coeff s) :
    0 ≤ energy center s z p := by
  induction s generalizing z with
  | nil => exact le_rfl
  | cons h t ih =>
    obtain ⟨i, p⟩ := p
    rw [energy]
    exact add_nonneg (sq_nonneg _) (ih _ _)

private theorem mem_leaves_aux (hz : state center s R z = (t, E))
    (ht : ∀ x ∈ t, 0 < x) (he : 0 ≤ E) (p : Coeff t) :
    p ∈ leaves (choices center s R) t z ↔ energy center t z p ≤ E := by
  induction t generalizing z E with
  | nil =>
    change p ∈ ({()} : Finset Unit) ↔ 0 ≤ E
    exact iff_of_true (Finset.mem_singleton.mpr (@Subsingleton.elim Unit _ p ())) he
  | cons h t ih =>
    obtain ⟨i, p⟩ := p
    apply (mem_leaves_cons (choices center s R) h t z i p).trans
    rw [mem_choices hz (ht h (by simp)), energy]
    have hpos : ∀ x ∈ t, 0 < x := fun x hx => ht x (by simp [hx])
    constructor
    · rintro ⟨hi, hp⟩
      exact (le_sub_iff_add_le').mp ((ih (state_step hz i) hpos (sub_nonneg.mpr hi) p).mp hp)
    · intro hp
      have hi := (le_add_of_nonneg_right (energy_nonneg center t (i :: z) p)).trans hp
      exact ⟨hi, (ih (state_step hz i) hpos (sub_nonneg.mpr hi) p).mpr
        ((le_sub_iff_add_le').mpr hp)⟩

/-- The closed ball as the finite set of complete assignments. -/
def ball (center : List ℤ → ℝ) {s : List ℝ} (_hs : ∀ x ∈ s, 0 < x) (R : ℝ) :
    Finset (Coeff s) := leaves (choices center s R) s []

theorem mem_ball (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (R : ℝ)
    (p : Coeff s) : p ∈ ball center hs R ↔ energy center s [] p ≤ R ^ 2 :=
  mem_leaves_aux (state.eq_1 center s R) hs (sq_nonneg _) p

end

/-! ## Integer square roots for rational data -/

/-- Enumerate a closed integer interval by translating an initial natural range. -/
def integerInterval (a b : ℤ) : Finset ℤ :=
  (Finset.range (b + 1 - a).toNat).map (Nat.castEmbedding.trans (addLeftEmbedding a))

theorem integerInterval_eq (a b : ℤ) : integerInterval a b = Finset.Icc a b :=
  (Int.Icc_eq_finset_map a b).symm

/-- With center `c = a / d`, squared length `q` and budget `E`, the scaled
distance `|i * d - a|` is integral. The endpoints need only Euclidean divisions
and the integer square root of a nonnegative integer. -/
def rationalInterval (c q E : ℚ) : Finset ℤ :=
  if E < 0 then ∅ else
    let d : ℤ := c.den
    let m : ℤ := Nat.sqrt ⌊E / q * (c.den : ℚ) ^ 2⌋₊
    integerInterval (-((m - c.num) / d)) ((m + c.num) / d)

private theorem abs_le_sqrt_floor (x : ℤ) {t : ℚ} (ht : 0 ≤ t) :
    |x| ≤ (Nat.sqrt ⌊t⌋₊ : ℤ) ↔ (x : ℚ) ^ 2 ≤ t := by
  rw [← Int.natCast_natAbs, Int.ofNat_le, Nat.le_sqrt, Nat.le_floor_iff ht]
  have hx : ((x.natAbs * x.natAbs : ℕ) : ℚ) = (x : ℚ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natAbs_mul_self, Int.cast_mul, sq]
  rw [hx]

theorem mem_rationalInterval (c : ℚ) {q : ℚ} (hq : 0 < q) (E : ℚ) (i : ℤ) :
    i ∈ rationalInterval c q E ↔ q * ((i : ℚ) - c) ^ 2 ≤ E := by
  rw [rationalInterval]
  split
  · rename_i he
    exact iff_of_false (Finset.notMem_empty _)
      (not_le.mpr (he.trans_le (mul_nonneg hq.le (sq_nonneg _))))
  · rename_i he
    have hd : 0 < (c.den : ℤ) := by exact_mod_cast c.den_pos
    have hd' : 0 < (c.den : ℚ) := by exact_mod_cast c.den_pos
    have ht := mul_nonneg (div_nonneg (le_of_not_gt he) hq.le) (sq_nonneg (c.den : ℚ))
    dsimp only
    rw [integerInterval_eq, Finset.mem_Icc, neg_le, Int.le_ediv_iff_mul_le hd,
      Int.le_ediv_iff_mul_le hd, neg_mul]
    apply Iff.trans _ ((abs_le_sqrt_floor (i * c.den - c.num) ht).trans ?_)
    · rw [abs_le]
      omega
    · have heq : ((i * c.den - c.num : ℤ) : ℚ) = ((i : ℚ) - c) * c.den := by
        rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul]
        exact congrArg ((i : ℚ) * c.den - ·) ((div_eq_iff hd'.ne').mp (Rat.num_div_den c))
      rw [heq, mul_pow, mul_le_mul_iff_left₀ (pow_pos hd' 2), le_div_iff₀ hq, mul_comm _ q]

theorem rationalInterval_eq (c : ℚ) {q : ℚ} (hq : 0 < q) (E : ℚ) :
    rationalInterval c q E = interval c (Real.sqrt q) E := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  ext i
  rw [mem_rationalInterval c hq, mem_interval _ (Real.sqrt_pos_of_pos hp),
    mul_pow, Real.sq_sqrt hp.le]
  exact_mod_cast Iff.rfl

/-- Rational traversal uses squared lengths and a squared radius throughout. -/
def rationalState (c : List ℤ → ℚ) (sq : List ℚ) (B : ℚ) : List ℤ → List ℚ × ℚ
  | [] => (sq, B)
  | i :: z =>
    match rationalState c sq B z with
    | ([], E) => ([], E)
    | (q :: t, E) => (t, E - q * ((i : ℚ) - c z) ^ 2)

def rationalChoices (c : List ℤ → ℚ) (sq : List ℚ) (B : ℚ) (z : List ℤ) : Finset ℤ :=
  match rationalState c sq B z with
  | ([], _) => ∅
  | (q :: _, E) => rationalInterval (c z) q E

noncomputable def lengths (sq : List ℚ) : List ℝ := sq.map fun q : ℚ => Real.sqrt (q : ℝ)

theorem lengths_pos {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q) : ∀ h ∈ lengths sq, 0 < h := by
  intro h hh
  simp only [lengths, List.mem_map] at hh
  obtain ⟨q, hq, rfl⟩ := hh
  exact Real.sqrt_pos_of_pos (by exact_mod_cast hs q hq)

private theorem state_cast (c : List ℤ → ℚ) {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q)
    {B : ℚ} (hB : 0 ≤ B) (z : List ℤ) :
    let p := rationalState c sq B z
    state (fun w => c w) (lengths sq) (Real.sqrt B) z = (lengths p.1, (p.2 : ℝ)) ∧
      ∀ q ∈ p.1, 0 < q := by
  induction z with
  | nil =>
    simpa only [rationalState, state, Real.sq_sqrt (by exact_mod_cast hB : 0 ≤ (B : ℝ)),
      true_and] using hs
  | cons i z ih =>
    dsimp only at ih ⊢
    rw [rationalState, state]
    generalize rationalState c sq B z = p at ih ⊢
    obtain ⟨t, E⟩ := p
    obtain ⟨he, ht⟩ := ih
    rw [he]
    cases t with
    | nil => exact ⟨rfl, by simp⟩
    | cons q t =>
      have hq : 0 < (q : ℝ) := by exact_mod_cast ht q (by simp)
      refine ⟨?_, fun x hx => ht x (by simp [hx])⟩
      simp [lengths, mul_pow, Real.sq_sqrt hq.le]

theorem rationalChoices_eq (c : List ℤ → ℚ) {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q)
    {B : ℚ} (hB : 0 ≤ B) :
    rationalChoices c sq B = choices (fun z => c z) (lengths sq) (Real.sqrt B) := by
  funext z
  have h := state_cast c hs hB z
  rw [rationalChoices, choices]
  generalize rationalState c sq B z = p at h ⊢
  obtain ⟨t, E⟩ := p
  obtain ⟨he, ht⟩ := h
  rw [he]
  cases t with
  | nil => rfl
  | cons q t => exact rationalInterval_eq _ (ht q (by simp)) _

theorem rational_leaves_eq_ball (c : List ℤ → ℚ) {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q)
    {B : ℚ} (hB : 0 ≤ B) :
    leaves (rationalChoices c sq B) (lengths sq) [] =
      ball (fun z => c z) (lengths_pos hs) (Real.sqrt B) := by
  rw [rationalChoices_eq c hs hB]
  rfl

/-! ## Executable traversal with ordinary integer lists -/

private def prepend : ((_ : ℤ) × List ℤ) ↪ List ℤ where
  toFun p := p.1 :: p.2
  inj' := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

/-- A list-based version of the traversal with no real-valued arguments. -/
def paths (branch : List ℤ → Finset ℤ) : ℕ → List ℤ → Finset (List ℤ)
  | 0, _ => {[]}
  | n + 1, z => ((branch z).sigma fun i => paths branch n (i :: z)).map prepend

def coordinates : (s : List ℝ) → Coeff s → List ℤ
  | [], _ => []
  | _ :: t, (i, p) => i :: coordinates t p

theorem coordinates_injective (s : List ℝ) : Function.Injective (coordinates s) := by
  induction s with
  | nil => exact fun p q _ => @Subsingleton.elim Unit _ p q
  | cons h t ih =>
    rintro ⟨i, p⟩ ⟨j, q⟩ he
    obtain ⟨rfl, he'⟩ := List.cons.inj he
    rw [ih he']

def encode (s : List ℝ) : Coeff s ↪ List ℤ := ⟨coordinates s, coordinates_injective s⟩

theorem paths_eq (branch : List ℤ → Finset ℤ) (s : List ℝ) (z : List ℤ) :
    paths branch s.length z = (leaves branch s z).map (encode s) := by
  induction s generalizing z with
  | nil =>
    ext p
    rw [Finset.mem_map, List.length_nil, paths, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(), Finset.mem_singleton_self (), rfl⟩
    · rintro ⟨q, _, rfl⟩
      rfl
  | cons h t ih =>
    ext q
    rw [List.length_cons, paths, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨⟨i, l⟩, hmem, rfl⟩
      obtain ⟨hi, hl⟩ := Finset.mem_sigma.mp hmem
      change l ∈ paths branch t.length (i :: z) at hl
      rw [ih, Finset.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      exact ⟨(i, p), (mem_leaves_cons branch h t z i p).mpr ⟨hi, hp⟩, rfl⟩
    · rintro ⟨⟨i, p⟩, hmem, rfl⟩
      obtain ⟨hi, hp⟩ := (mem_leaves_cons branch h t z i p).mp hmem
      refine ⟨⟨i, encode t p⟩, Finset.mem_sigma.mpr ⟨hi, ?_⟩, rfl⟩
      change encode t p ∈ paths branch t.length (i :: z)
      rw [ih]
      exact Finset.mem_map.mpr ⟨p, hp, rfl⟩

/-- Enumerate the closed ball using only rational arithmetic and integers.
The output lists follow the order in which coefficients are chosen. -/
def rationalBall (c : List ℤ → ℚ) (sq : List ℚ) (B : ℚ) : Finset (List ℤ) :=
  paths (rationalChoices c sq B) sq.length []

theorem rationalBall_eq (c : List ℤ → ℚ) {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q)
    {B : ℚ} (hB : 0 ≤ B) :
    rationalBall c sq B =
      (ball (fun z => c z) (lengths_pos hs) (Real.sqrt B)).map (encode (lengths sq)) := by
  rw [rationalBall, ← rational_leaves_eq_ball c hs hB, ← paths_eq]
  simp [lengths]

/-- Count the calls of the list-based traversal, including the current node. -/
def nodeCount (branch : List ℤ → Finset ℤ) : ℕ → List ℤ → ℕ
  | 0, _ => 1
  | n + 1, z => 1 + ∑ i ∈ branch z, nodeCount branch n (i :: z)

theorem nodeCount_eq_visits (branch : List ℤ → Finset ℤ) (s : List ℝ) (z : List ℤ) :
    nodeCount branch s.length z = visits branch s z := by
  induction s generalizing z with
  | nil => rfl
  | cons h t ih => simp only [nodeCount, visits, List.length_cons, ih]

def rationalVisits (c : List ℤ → ℚ) (sq : List ℚ) (B : ℚ) : ℕ :=
  nodeCount (rationalChoices c sq B) sq.length []

theorem rationalVisits_eq (c : List ℤ → ℚ) {sq : List ℚ} (hs : ∀ q ∈ sq, 0 < q)
    {B : ℚ} (hB : 0 ≤ B) :
    rationalVisits c sq B =
      visits (choices (fun z => c z) (lengths sq) (Real.sqrt B)) (lengths sq) [] := by
  rw [rationalVisits, rationalChoices_eq c hs hB, ← nodeCount_eq_visits]
  simp [lengths]

end DLog.ExactBall
