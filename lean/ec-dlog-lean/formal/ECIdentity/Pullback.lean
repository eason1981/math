import ECIdentity.Digits
import ECIdentity.Scales
import Mathlib.Data.Sum.Order

/-!
# Changing the columns of a normalized net

Negative powers in the ring proofs live in a group of fixed units.
The numerator of the normalized value at a general lattice vector may
be zero. The final field formulas use ordinary integer powers.

The main algebraic identity is `normalized_pullback`. Its field form
is `field_pullback`. The resulting regular quotient law feeds into
`prefix_pullback` and its parameter-free version `canonical_prefix`.
The latter assumes the generic net and quotient identities and the
support criterion at the specialized points. Neither proof constructs
a geometric sigma function or identifies a geometric integral model.
-/

namespace ECIdentity.Pullback

open Finset Scales

variable {ι κ D G R : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    [AddCommGroup D] [CommGroup G] [CommRing R]

/-- The column map, in the same convention used in the digit sums. -/
def matrix (t : ι → D) : (ι → ℤ) →+ D where
  toFun := Digits.combine t
  map_zero' := by simp [Digits.combine]
  map_add' v w := by simp [Digits.combine, add_zsmul, sum_add_distrib]

omit [LinearOrder ι] in
theorem matrix_apply (t : ι → D) (v : ι → ℤ) :
    matrix t v = ∑ i, v i • t i := rfl

def basis (r : ι) : ι → ℤ := fun i => if i = r then 1 else 0

theorem matrix_basis (t : ι → D) (r : ι) : matrix t (basis r) = t r := by
  rw [matrix_apply, sum_eq_single_of_mem r (mem_univ _)]
  · simp [basis]
  · intro i _ hi
    simp [basis, hi]

/-- Polarized version of the quadratic identity for the denominator.
The proof uses only integral polynomial identities. -/
theorem bilinear (v a b : ι → ℤ) :
    (∑ i, v i * a i) * (∑ j, v j * b j) =
      (∑ i, A v i * (a i * b i)) +
        ∑ i, ∑ j, B v i j * ((a i + a j) * (b i + b j)) := by
  let f (i j : ι) := v i * v j * a i * (b i + b j)
  have hp (i j : ι) : B v i j * ((a i + a j) * (b i + b j)) =
      if i < j then f i j + f j i else 0 := by
    by_cases h : i < j <;> simp [B, h, f]
    ring
  have hd (i : ι) : A v i * (a i * b i) =
      f i i - ∑ j, v i * v j * a i * b i := by
    simp only [A, f, ← sum_mul, ← mul_sum]
    ring
  simp_rw [hp, hd]
  rw [sum_sub_distrib, sub_add_eq_add_sub, add_comm, split_sum, sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  ring

/-- Evaluate a multiplicative expression on each column and each
unordered pair sum, then take its mixed product. -/
def reweight (t : ι → D) (v : ι → ℤ) : (D → G) →* G where
  toFun f := mixed v (fun i => f (t i)) (fun i j => f (t i + t j))
  map_one' := by simp [mixed]
  map_mul' f g := mixed_mul _ _ _ _ _

theorem reweight_power (t : ι → D) (v : ι → ℤ) (x : G) (l r : D →+ ℤ) :
    reweight t v (fun u => x ^ (l u * r u)) =
      x ^ (l (matrix t v) * r (matrix t v)) := by
  change mixed v (fun i => x ^ (l (t i) * r (t i)))
    (fun i j => x ^ (l (t i + t j) * r (t i + t j))) = _
  simp only [mixed, matrix_apply, map_sum, map_add, map_zsmul, zsmul_eq_mul,
    Int.cast_id, ← zpow_mul, pow_sum, ← zpow_add]
  rw [bilinear]
  congr 1
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => mul_comm _ _)
    (sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _)

def coordinate (k : κ) : (κ → ℤ) →+ ℤ where
  toFun u := u k
  map_zero' := rfl
  map_add' _ _ := rfl

def companion (k : κ) : (κ → ℤ) →+ ℤ where
  toFun u := 2 * u k - ∑ s, u s
  map_zero' := by simp
  map_add' u w := by
    simp only [Pi.add_apply, sum_add_distrib]
    ring

omit [LinearOrder κ] in
theorem reweight_A (t : ι → κ → ℤ) (v : ι → ℤ) (x : G) (k : κ) :
    reweight t v (fun u => x ^ A u k) = x ^ A (matrix t v) k := by
  have he (u : κ → ℤ) : A u k = coordinate k u * companion k u := by
    simp only [A, coordinate, companion, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  simp_rw [he]
  exact reweight_power _ _ _ _ _

omit [Fintype κ] in
theorem reweight_B (t : ι → κ → ℤ) (v : ι → ℤ) (x : G) (k l : κ) :
    reweight t v (fun u => x ^ B u k l) = x ^ B (matrix t v) k l := by
  by_cases h : k < l
  · simp only [B, if_pos h]
    exact reweight_power _ _ _ (coordinate k) (coordinate l)
  · simp only [B, if_neg h, zpow_zero]
    exact map_one (reweight t v)

/-- The denominator for a composed lattice map agrees exactly with the
mixed product of the original denominators on the columns and pair sums. -/
theorem mixed_matrix (t : ι → κ → ℤ) (v : ι → ℤ) (x : κ → G) (y : κ → κ → G) :
    mixed (matrix t v) x y =
      mixed v (fun i => mixed (t i) x y) (fun i j => mixed (t i + t j) x y) := by
  have he : (fun u => mixed u x y) =
      ((∏ k, fun u => x k ^ A u k) *
        ∏ k, ∏ l, fun u => y k l ^ B u k l : (κ → ℤ) → G) := by
    funext u
    simp only [mixed, Pi.mul_apply, Finset.prod_apply]
  change _ = reweight t v (fun u => mixed u x y)
  rw [he, map_mul]
  simp only [map_prod, reweight_A, reweight_B, mixed]

/-! ## Unit bases and the common numerator formula -/

/-- Only the entries on columns and on *distinct* pairs need be units.
The unused lower triangle can be filled with ones. -/
structure Bases (W : D → R) (t : ι → D) where
  x : ι → Rˣ
  y : ι → ι → Rˣ
  single : ∀ i, (x i : R) = W (t i)
  pair : ∀ i j, i < j → (y i j : R) = W (t i + t j)

variable {W : D → R} {t : ι → D}

noncomputable def Bases.ofUnit (t : ι → D) (W : D → R)
    (hs : ∀ i, IsUnit (W (t i))) (hp : ∀ i j, i < j → IsUnit (W (t i + t j))) :
    Bases W t where
  x i := (hs i).unit
  y i j := if h : i < j then (hp i j h).unit else 1
  single i := (hs i).unit_spec
  pair i j h := by rw [dif_pos h, IsUnit.unit_spec]

/-- J is a product in the unit group even when W at the desired index
is zero or when the ambient ring has zero divisors. -/
def Bases.J (b : Bases W t) (v : ι → ℤ) := mixed v b.x b.y

theorem Bases.J_formula (b : Bases W t) (v : ι → ℤ) :
    b.J v = (∏ i, b.x i ^ A v i) *
      ∏ i, ∏ j, if i < j then b.y i j ^ (v i * v j) else 1 := by
  rw [Bases.J, mixed]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_)
  by_cases h : i < j <;> simp [B, h]

theorem mixed_basis (x : ι → G) (y : ι → ι → G) (r : ι) :
    mixed (basis r) x y = x r := by
  have ha (i : ι) : A (basis r) i = if i = r then 1 else 0 := by
    by_cases hi : i = r <;> simp [A, basis, hi]
  have hb (i j : ι) : B (basis r) i j = 0 := by
    by_cases hi : i = r
    · subst i
      by_cases hj : j = r <;> simp [B, basis, hj]
    · simp [B, basis, hi]
  simp only [mixed, ha, hb, zpow_zero, prod_const_one, mul_one]
  rw [prod_eq_single_of_mem r (mem_univ _)]
  · simp
  · intro i _ hi
    simp [hi]

theorem Bases.J_basis (b : Bases W t) (r : ι) : b.J (basis r) = b.x r :=
  mixed_basis _ _ _

theorem Bases.J_pair (b : Bases W t) (v : ι → ℤ) {r : ι} (hr : W (t r) = 1) :
    (b.J (v + basis r) : R) * (b.J (v - basis r) : R) = (b.J v : R)^2 := by
  have hone : b.x r = 1 := Units.val_inj.mp ((b.single r).trans hr)
  rw [← Units.val_mul, Bases.J, Bases.J, mixed_pair, mixed_basis, hone,
    one_pow, mul_one, Units.val_pow_eq_pow_val]
  rfl

/-- Division notation is replaced by multiplication by the inverse of
the *denominator unit*, since R need not be a field. -/
def normalized (F : (κ → ℤ) → R) (x : κ → Rˣ) (y : κ → κ → Rˣ) (v : κ → ℤ) : R :=
  F v * ↑((mixed v x y)⁻¹)

section Normalize

variable {F : (κ → ℤ) → R} {T : ι → κ → ℤ}

/-- Extract the values of W on new columns from the corresponding
values of the numerator and the old denominator. -/
def Bases.normalize (b : Bases F T) (x : κ → Rˣ) (y : κ → κ → Rˣ) :
    Bases (normalized F x y) T where
  x i := b.x i * (mixed (T i) x y)⁻¹
  y i j := b.y i j * (mixed (T i + T j) x y)⁻¹
  single i := by rw [Units.val_mul, b.single, normalized]
  pair i j h := by rw [Units.val_mul, b.pair i j h, normalized]

def induced {F₀ : D → R} {t₀ : ι → D} (b : Bases F₀ t₀) :=
  normalized (F₀ ∘ matrix t₀) b.x b.y

theorem J_ratio (b : Bases F T) (x : κ → Rˣ) (y : κ → κ → Rˣ) (v : ι → ℤ) :
    (b.normalize x y).J v = mixed v b.x b.y * (mixed (matrix T v) x y)⁻¹ := by
  simp only [Bases.J, Bases.normalize, mixed_mul, mixed_inv, mixed_matrix]

/-- Algebraic pullback from a common numerator F. No assumption is made
on F at the argument T v, even if that argument is the zero vector. -/
theorem normalized_pullback (b : Bases F T) (x : κ → Rˣ) (y : κ → κ → Rˣ)
    (v : ι → ℤ) :
    normalized F x y (matrix T v) = ((b.normalize x y).J v : R) * induced b v := by
  rw [J_ratio, induced, normalized, normalized, Function.comp_apply, Units.val_mul]
  generalize mixed v b.x b.y = a
  generalize mixed (matrix T v) x y = c
  calc
    _ = F (matrix T v) * (↑(c⁻¹) : R) * ((a:R) * ↑(a⁻¹)) := by
      rw [Units.mul_inv, mul_one]
    _ = _ := by ring

/-- Equivalent formulation using any chosen lifts of the old net values.
All choices agree on the factors occurring with nonzero exponents. -/
theorem sigma_pullback (x : κ → Rˣ) (y : κ → κ → Rˣ) (p : Bases F T)
    {W₀ : (κ → ℤ) → R} {U : (ι → ℤ) → R}
    (hw : ∀ a, W₀ a = normalized F x y a) (hu : ∀ v, U v = induced p v)
    (b : Bases W₀ T) (v : ι → ℤ) :
    W₀ (matrix T v) = (b.J v : R) * U v := by
  have he : (p.normalize x y).J v = b.J v := by
    apply mixed_congr
    · intro i
      exact Units.val_inj.mp (by rw [Bases.single, b.single, hw])
    · intro i j hij
      exact Units.val_inj.mp (by rw [Bases.pair _ i j hij, b.pair _ _ hij, hw])
  rw [hw, hu, normalized_pullback p, he]

end Normalize

/-! ## The regular quotient for an odd positive multiplier -/

def X (W : D → R) (e : D) (x₀ : R) (u : D) :=
  x₀ * W u ^ 2 - W (u+e) * W (u-e)

def regular (W : D → R) (e : D) (x₀ : R) (c : ℕ → ℕ → R) (n : ℕ) (u : D) :=
  Telescope.homogeneous (c n) ((n^2-1)/2) (X W e x₀ u) (W u ^ 2)

theorem odd_degree {n : ℕ} (hn : Odd n) : 2*((n^2-1)/2) = n^2-1 := by
  have hp : Odd (n^2) := hn.pow
  rw [Nat.odd_iff] at hp
  omega

variable {U : (ι → ℤ) → R}

theorem X_pullback (b : Bases W t) (hw : ∀ v, W (matrix t v) = (b.J v : R) * U v)
    {r : ι} (hr : W (t r) = 1) (x₀ : R) (v : ι → ℤ) :
    X W (t r) x₀ (matrix t v) = (b.J v : R)^2 * X U (basis r) x₀ v := by
  have he : W (matrix t v + t r) * W (matrix t v - t r) =
      (b.J v : R)^2 * (U (v + basis r) * U (v - basis r)) := by
    rw [← matrix_basis t r, ← map_add, ← map_sub, hw, hw,
      mul_mul_mul_comm, b.J_pair v hr]
  rw [X, X, he, hw, mul_pow]
  ring

theorem regular_pullback (b : Bases W t) (hw : ∀ v, W (matrix t v) = (b.J v : R) * U v)
    {r : ι} (hr : W (t r) = 1) (x₀ : R) (c : ℕ → ℕ → R) {n : ℕ} (hn : Odd n)
    (v : ι → ℤ) :
    regular W (t r) x₀ c n (matrix t v) =
      (b.J v : R)^(n^2-1) * regular U (basis r) x₀ c n v := by
  have h := Telescope.pullback_quotient W U (fun z => (b.J z : R)) (matrix t)
    (basis r) v hw (b.J_pair v hr) (c n) ((n^2-1)/2) x₀
  rw [matrix_basis, odd_degree hn] at h
  exact h

/-- The quotient changes by J^(n²−1) directly from the shared
numerator model, with arbitrary coefficients in every characteristic. -/
theorem normalized_quotient {F : (κ → ℤ) → R} {T : ι → κ → ℤ}
    (p : Bases F T) (x : κ → Rˣ) (y : κ → κ → Rˣ)
    {r : ι} (hr : normalized F x y (T r) = 1)
    (x₀ : R) (c : ℕ → ℕ → R) {n : ℕ} (hn : Odd n) (v : ι → ℤ) :
    regular (normalized F x y) (T r) x₀ c n (matrix T v) =
      ((p.normalize x y).J v : R)^(n^2-1) * regular (induced p) (basis r) x₀ c n v :=
  regular_pullback _ (normalized_pullback p x y) hr _ _ hn _

/-- Specialization of a common numerator identity commutes with
the regular quotient, even at a vanishing net value. -/
theorem map_regular {S : Type*} [CommRing S] (σ : R →+* S) (W : D → R)
    (e : D) (x₀ : R) (c : ℕ → ℕ → R) (n : ℕ) (u : D) :
    σ (regular W e x₀ c n u) =
      regular (σ ∘ W) e (σ x₀) (fun b j => σ (c b j)) n u := by
  simp only [regular, X, Telescope.homogeneous, Function.comp_apply, map_sum,
    map_mul, map_pow, map_sub]

theorem map_pullback {S : Type*} [CommRing S] (σ : R →+* S) (b : Bases W t)
    (hw : ∀ v, W (matrix t v) = (b.J v : R) * U v) (v : ι → ℤ) :
    σ (W (matrix t v)) =
      (mixed v (fun i => Units.map σ.toMonoidHom (b.x i))
        (fun i j => Units.map σ.toMonoidHom (b.y i j)) : Sˣ) * σ (U v) := by
  have he : Units.map σ.toMonoidHom (b.J v) =
      mixed v (fun i => Units.map σ.toMonoidHom (b.x i))
        (fun i j => Units.map σ.toMonoidHom (b.y i j)) := by
    simp only [Bases.J, mixed, map_mul, map_prod, map_zpow]
  rw [← he, Units.coe_map, hw, map_mul]
  rfl

/-! ## Simultaneous exponents and coordinate envelopes -/

/-- Lower triangular labels are padded with exponent zero. -/
abbrev Label (ι : Type*) := ι ⊕ (ι × ι)

def exponent (v : ι → ℤ) : Label ι → ℤ :=
  Sum.elim (A v) (fun p => B v p.1 p.2)

def Bases.value (b : Bases W t) : Label ι → Rˣ :=
  Sum.elim b.x (fun p => b.y p.1 p.2)

omit [LinearOrder ι] in
theorem label_count : Fintype.card (Label ι) =
    Fintype.card ι + Fintype.card ι ^ 2 := by
  rw [Fintype.card_sum, Fintype.card_prod, sq]

theorem Bases.J_prod (b : Bases W t) (v : ι → ℤ) :
    b.J v = ∏ a, b.value a ^ exponent v a := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

def limit (L : ι → ℤ) (H : ℤ) : Label ι → ℤ :=
  Sum.elim (fun i => 3 * L i * H) (fun p => L p.1 * L p.2)

section Limits
variable {v L : ι → ℤ} {H : ℤ}

omit [Fintype ι] [LinearOrder ι] in
theorem limit_nonneg (hL : ∀ i, 0 ≤ L i) (hH : 0 ≤ H) (a : Label ι) :
    0 ≤ limit L H a := by
  cases a with
  | inl i => exact mul_nonneg (mul_nonneg (by decide) (hL i)) hH
  | inr p => exact mul_nonneg (hL p.1) (hL p.2)

theorem exponent_le (hv : ∀ i, |v i| ≤ L i) (hH : (∑ i, L i) ≤ H) (a : Label ι) :
    |exponent v a| ≤ limit L H a := by
  have hL (i) : 0 ≤ L i := (abs_nonneg _).trans (hv i)
  have hs : |∑ i, v i| ≤ H :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hv i).trans hH)
  cases a with
  | inl i =>
    have hi : |v i| ≤ H :=
      (hv i).trans ((single_le_sum (fun j _ => hL j) (mem_univ i)).trans hH)
    change |2 * v i ^ 2 - v i * ∑ j, v j| ≤ 3 * L i * H
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 2), abs_pow, sq, abs_mul]
    have h₁ := mul_le_mul (hv i) hi (abs_nonneg _) (hL i)
    have h₂ := mul_le_mul (hv i) hs (abs_nonneg _) (hL i)
    calc
      _ ≤ 2 * (L i * H) + L i * H :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by decide)) h₂
      _ = _ := by ring
  | inr p =>
    change |B v p.1 p.2| ≤ L p.1 * L p.2
    unfold B
    split
    · rw [abs_mul]
      exact mul_le_mul (hv _) (hv _) (abs_nonneg _) (hL _)
    · rw [abs_zero]
      exact mul_nonneg (hL _) (hL _)

omit [LinearOrder ι] in
theorem limit_sum (hL : ∀ i, 0 ≤ L i) (hH : (∑ i, L i) ≤ H) :
    (∑ a, limit L H a) ≤ 4*H^2 := by
  have hs : 0 ≤ ∑ i, L i := sum_nonneg fun i _ => hL i
  have hh : 0 ≤ H := hs.trans hH
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [limit, Sum.elim_inl, Sum.elim_inr, ← sum_mul, ← mul_sum]
  calc
    _ ≤ 3*H*H + H*H := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by decide)) hh)
      (mul_le_mul hH hH hs hh)
    _ = _ := by ring

theorem exponent_mass (hv : (∑ i, |v i|) ≤ H) :
    (∑ i, |A v i|) + (∑ i, ∑ j, |B v i j|) ≤ 4*H^2 := by
  have he : (∑ a, |exponent v a|) ≤ 4*H^2 :=
    (sum_le_sum fun a _ => exponent_le (v:=v) (fun _ => le_rfl) hv a).trans
      (limit_sum (fun i => abs_nonneg (v i)) hv)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at he
  exact he

end Limits

/-- A simultaneous product of powers, additive in its exponent vector. -/
def character {α : Type*} [Fintype α] (c : α → G) : (α → ℤ) →+ Additive G where
  toFun q := Additive.ofMul (∏ i, c i ^ q i)
  map_zero' := by simp
  map_add' q u := by simp [zpow_add, prod_mul_distrib]

def evaluate {α : Type*} [Fintype α] (c : α → Rˣ) (q : α → ℤ) : R :=
  (Units.coeHom R) (character c q).toMul

theorem evaluate_prod {α : Type*} [Fintype α] (c : α → Rˣ) (q : α → ℤ) :
    evaluate c q = ↑(∏ i, c i ^ q i) := rfl

theorem evaluate_exponent (b : Bases W t) (v : ι → ℤ) :
    evaluate b.value (exponent v) = (b.J v : R) := by
  rw [evaluate_prod, b.J_prod]

theorem evaluate_add {α : Type*} [Fintype α] (c : α → Rˣ) (q u : α → ℤ) :
    evaluate c (q+u) = evaluate c q * evaluate c u := by
  simp only [evaluate, map_add, toMul_add, map_mul]

theorem evaluate_nsmul {α : Type*} [Fintype α] (c : α → Rˣ) (n : ℕ) (q : α → ℤ) :
    evaluate c (n • q) = evaluate c q ^ n := by
  simp only [evaluate, map_nsmul, toMul_nsmul, map_pow]

theorem evaluate_sum {α β : Type*} [Fintype α] (c : α → Rˣ) (s : Finset β)
    (q : β → α → ℤ) : evaluate c (∑ i ∈ s, q i) = ∏ i ∈ s, evaluate c (q i) := by
  simp only [evaluate, map_sum, toMul_sum, map_prod]

/-! ## A single exponent vector for every term of the box sum -/

section Digits

open Digits

variable {N d : ℕ}

local instance colOrder (d : ℕ) : LinearOrder (Col d) :=
  LinearOrder.lift' toLex toLex.injective

abbrev Forms (N d : ℕ) := ℕ → ℕ → Word N d → Col d → ℤ

def total (w : Word N d) (v : Forms N d) (z : Word N d) (j : ℕ) : Label (Col d) → ℤ :=
  let b := piece w j
  ((b.1^2-1) • exponent (v (N^b.2) 0 z) +
    ∑ k ∈ range b.2, (N^2-1) • exponent (v (N^k) 0 z)) +
    exponent (v (endpoint w (j+1) + endpoint w j) 2 z) +
    ∑ i ∈ Telescope.rest (schedule w).length j, (2:ℕ) • exponent (v (endpoint w i) 1 z)

/-- Extract one product of powers from the entire digit summand.
The quotient formula is used only for the odd multipliers present
in the actual summand. -/
theorem affineTerm_pullback {t : Col d → D} {U : (Col d → ℤ) → R} (b : Bases W t)
    (hw : ∀ q, W (matrix t q) = (b.J q : R) * U q)
    {r : Col d} (hr : W (t r) = 1) (x₀ : R) (c : ℕ → ℕ → R)
    {C : ℕ → D → R} (hc : ∀ n, Odd n → ∀ a, C n a = regular W (t r) x₀ c n a)
    (hN : Odd N) (w : Word N d) (v : Forms N d) (z : Word N d)
    {j : ℕ} (hj : j < (schedule w).length) :
    affineTerm w (W ∘ matrix t) (fun n => C n ∘ matrix t) v z j =
      affineTerm w U (regular U (basis r) x₀ c) v z j * evaluate b.value (total w v z j) := by
  have hq (n : ℕ) (hn : Odd n) (q : Col d → ℤ) :
      C n (matrix t q) =
        (b.J q : R)^(n^2-1) * regular U (basis r) x₀ c n q := by
    rw [hc _ hn, regular_pullback b hw hr _ _ hn]
  have ho := (piece_bound hj).2.1
  simp only [affineTerm, total, Function.comp_apply, hw, hq _ ho, hq _ hN,
    evaluate_add, evaluate_sum, evaluate_nsmul, evaluate_exponent, mul_pow,
    prod_mul_distrib]
  ring

theorem labels_card (d : ℕ) : Fintype.card (Label (Col d)) ≤ 3*d + (3*d)^2 := by
  rw [label_count, column_count]
  have h : 3*d-1 ≤ 3*d := Nat.sub_le _ _
  exact Nat.add_le_add h (Nat.pow_le_pow_left h _)

/-- An absolute bound on every coordinate of the collapsed exponent. -/
def totalLimit (N d : ℕ) (L : Col d → ℤ) (H : ℤ) (a : Label (Col d)) :=
  (((d*N^2+4*d : ℕ) : ℤ)) * limit L H a

theorem totalLimit_sum {H : ℤ} {L : Col d → ℤ} (hL : ∀ i, 0 ≤ L i)
    (hH : (∑ i, L i) ≤ H) (hN : 0 < N) :
    (∑ a, totalLimit N d L H a) ≤ 20 * (d:ℤ) * (N:ℤ)^2 * H^2 := by
  unfold totalLimit
  rw [← mul_sum]
  have hN' : 1 ≤ N^2 := pow_pos hN _
  have hc : ((d*N^2+4*d : ℕ) : ℤ) ≤ ((5*d*N^2:ℕ):ℤ) := by
    apply Int.ofNat_le.mpr
    have he := Nat.mul_le_mul_left d hN'
    nlinarith
  have h₁ : 0 ≤ H := (sum_nonneg fun i _ => hL i).trans hH
  have h₂ : 0 ≤ ∑ a, limit L H a := sum_nonneg fun a _ => limit_nonneg hL h₁ a
  apply (mul_le_mul hc (limit_sum hL hH) h₂ (Int.natCast_nonneg _)).trans_eq
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

section Bound

variable {α β : Type*} {a : α} {K : ℤ} {q r : α → ℤ} {m n : ℕ}

private def BoundedAt (a : α) (K : ℤ) (n : ℕ) (q : α → ℤ) : Prop :=
  |q a| ≤ (n:ℤ)*K

private theorem BoundedAt.one (hq : |q a| ≤ K) : BoundedAt a K 1 q := by
  simpa [BoundedAt] using hq

private theorem BoundedAt.add (hq : BoundedAt a K m q) (hr : BoundedAt a K n r) :
    BoundedAt a K (m+n) (q+r) := by
  rw [BoundedAt, Pi.add_apply, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hq hr)

private theorem BoundedAt.mono (hq : BoundedAt a K m q) (hK : 0 ≤ K) (hm : m ≤ n) :
    BoundedAt a K n q :=
  le_trans hq (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hm) hK)

private theorem BoundedAt.scale (hq : BoundedAt a K 1 q) (n : ℕ) :
    BoundedAt a K n (n • q) := by
  simp only [BoundedAt, Pi.smul_apply, nsmul_eq_mul, abs_mul, Nat.cast_one,
    one_mul, abs_of_nonneg (Int.natCast_nonneg n)] at *
  exact mul_le_mul_of_nonneg_left hq (Int.natCast_nonneg _)

private theorem BoundedAt.sum {s : Finset β} {f : β → α → ℤ}
    (hf : ∀ i ∈ s, BoundedAt a K n (f i)) :
    BoundedAt a K (s.card*n) (∑ i ∈ s, f i) := by
  rw [BoundedAt, Finset.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  have he := sum_le_card_nsmul s (fun i => |f i a|) ((n:ℤ)*K) hf
  simpa only [nsmul_eq_mul, Nat.cast_mul, mul_assoc] using he

end Bound

/-- Uniform bounds hold for every word in every box, even though
only a subset of the coefficients is used in each summand. -/
theorem total_le {L : Col d → ℤ} {H : ℤ} {w : Word N d} {v : Forms N d}
    {z : Word N d} {j : ℕ} (hj : j < (schedule w).length)
    (hv : ∀ m u, Admissible w m u → ∀ i, |v m u z i| ≤ L i)
    (hH : (∑ i, L i) ≤ H) (a : Label (Col d)) :
    |total w v z j a| ≤ totalLimit N d L H a := by
  let K := limit L H a
  have hq (m u : ℕ) (hm : Admissible w m u) :
      BoundedAt a K 1 (exponent (v m u z)) :=
    BoundedAt.one (exponent_le (hv _ _ hm) hH a)
  have hm : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have hs (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (exponent_le (hv _ _ hm) hH a)
  obtain ⟨hh,hk⟩ := quotient_admissible hj
  have h₁ := ((hq _ _ hh).scale ((piece w j).1^2-1)).mono hK
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left (piece_bound hj).2.2.1.le 2))
  have h₂ := BoundedAt.sum (s:=range (piece w j).2)
    (f:=fun k => (N^2-1) • exponent (v (N^k) 0 z))
    (fun k h => ((hq _ _ (hk k h)).scale (N^2-1)).mono hK (Nat.sub_le _ _))
  have h₃ := hq _ _ hm
  have h₄ := BoundedAt.sum (s:=Telescope.rest (schedule w).length j)
    (f:=fun i => (2:ℕ) • exponent (v (endpoint w i) 1 z))
    (fun i _ => (hq _ _ (hs i)).scale 2)
  apply (((h₁.add h₂).add h₃).add h₄).mono hK
  have hm₁ : 1 + (range (piece w j).2).card ≤ d := by
    rw [piece_eq hj, card_range]
    exact quotient_count _ hj
  have hm₂ := Nat.mul_le_mul_right (N^2) hm₁
  rw [add_mul, one_mul] at hm₂
  have hm₃ := ordinary_count w hj
  omega

def coordinateLimit (N : ℕ) (hd : 0 < d) (i : Col d) : ℤ :=
  (envelope N d (first hd) i : ℤ)

def Hbound (N d : ℕ) : ℤ := ((100*(d+1)^3*N^2 : ℕ) : ℤ)

def budget (N : ℕ) (hd : 0 < d) :=
  totalLimit N d (coordinateLimit N hd) (Hbound N d)

theorem coordinateLimit_sum (hd : 0 < d) (hN : 0 < N) :
    (∑ i, coordinateLimit N hd i) ≤ Hbound N d := by
  unfold coordinateLimit Hbound
  rw [← Nat.cast_sum]
  exact Int.ofNat_le.mpr (envelope_sum _ hN column_count.le)

theorem budget_sum (hd : 0 < d) (hN : 0 < N) :
    (∑ a, budget N hd a) ≤ 20 * (d:ℤ) * (N:ℤ)^2 * (Hbound N d)^2 :=
  totalLimit_sum (fun _ => Int.natCast_nonneg _) (coordinateLimit_sum hd hN) hN

theorem total_budget {hd : 0 < d} {w : Word N d} {v : Forms N d} {h : Col d → ℕ}
    (hv : ∀ m u, Admissible w m u → Represents hd h m u (v m u))
    (z : Word N d) {j : ℕ} (hj : j < (schedule w).length) (a : Label (Col d)) :
    |total w v z j a| ≤ budget N hd a := by
  have hN := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  exact total_le hj (fun _ _ hm => (hv _ _ hm).2.1 z) (coordinateLimit_sum hd hN) a

/-! ## Quadratic dependence on the digits -/

/-- An integer polynomial of degree at most two, written as an affine
term plus the sum of each digit times another affine form. -/
def Quadratic (f : Word N d → ℤ) : Prop :=
  ∃ c : Word N d → ℤ, ∃ a : Fin d → Word N d → ℤ,
    IntAffine c ∧ (∀ i, IntAffine (a i)) ∧
      ∀ z, f z = c z + ∑ i, a i z * (z i).val

theorem Quadratic.of_affine {f : Word N d → ℤ} (hf : IntAffine f) : Quadratic f :=
  ⟨f, fun _ _ => 0, hf, fun _ => IntAffine.const 0, by simp⟩

theorem Quadratic.product {f g : Word N d → ℤ} (hf : IntAffine f) (hg : IntAffine g) :
    Quadratic (fun z => f z * g z) := by
  obtain ⟨c,a,ha⟩ := hg
  refine ⟨fun z => f z*c, fun i z => f z*a i, hf.mul_right c,
    fun i => hf.mul_right (a i), fun z => ?_⟩
  dsimp only
  rw [ha, mul_add, mul_sum]
  simp only [mul_assoc]

theorem Quadratic.add {f g : Word N d → ℤ} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun z => f z + g z) := by
  obtain ⟨c,a,hc,ha,hf⟩ := hf
  obtain ⟨k,b,hk,hb,hg⟩ := hg
  refine ⟨fun z => c z+k z, fun i z => a i z+b i z, hc.add hk, fun i => (ha i).add (hb i),
    fun z => ?_⟩
  simp only [hf, hg, add_mul, sum_add_distrib]
  ring

theorem Quadratic.nsmul {f : Word N d → ℤ} (hf : Quadratic f) (n : ℕ) :
    Quadratic (fun z => n • f z) := by
  induction n with
  | zero =>
    simp only [zero_smul]
    exact Quadratic.of_affine (IntAffine.const 0)
  | succ n ih =>
    simp only [succ_nsmul]
    exact ih.add hf

theorem Quadratic.sum {α : Type*} {s : Finset α} {f : α → Word N d → ℤ}
    (hf : ∀ i ∈ s, Quadratic (f i)) :
    Quadratic (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Quadratic.of_affine (IntAffine.const 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem exponent_quadratic {v : Word N d → ι → ℤ}
    (hv : ∀ i, IntAffine fun z => v z i) (a : Label ι) :
    Quadratic (fun z => exponent (v z) a) := by
  cases a with
  | inl i =>
    have hs : IntAffine fun z => ∑ j, v z j := IntAffine.sum (f:=fun j z => v z j) hv
    have h := Quadratic.product (hv i) (((hv i).mul_right 2).add (hs.mul_right (-1)))
    have he : (fun z => exponent (v z) (Sum.inl i)) =
        (fun z => v z i * (v z i * 2 + (∑ j, v z j)*(-1))) := by
      funext z
      change A (v z) i = _
      rw [A]
      ring
    rw [he]
    exact h
  | inr p =>
    change Quadratic (fun z => B (v z) p.1 p.2)
    by_cases h : p.1 < p.2
    · simp only [B, if_pos h]
      exact Quadratic.product (hv _) (hv _)
    · simp only [B, if_neg h]
      exact Quadratic.of_affine (IntAffine.const 0)

theorem total_quadratic {hd : 0 < d} {w : Word N d} {v : Forms N d} {h : Col d → ℕ}
    (hv : ∀ m u, Admissible w m u → Represents hd h m u (v m u))
    {j : ℕ} (hj : j < (schedule w).length) (a : Label (Col d)) :
    Quadratic (fun z => total w v z j a) := by
  have hq (m u : ℕ) (hm : Admissible w m u) :
      Quadratic (fun z => exponent (v m u z) a) :=
    exponent_quadratic (hv _ _ hm).1 a
  have hm : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have hs (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  obtain ⟨hh,hk⟩ := quotient_admissible hj
  have h₁ := (hq _ _ hh).nsmul ((piece w j).1^2-1)
  have h₂ := Quadratic.sum (s:=range (piece w j).2)
    (f:=fun k z => (N^2-1) • exponent (v (N^k) 0 z) a)
    (fun k h => (hq _ _ (hk k h)).nsmul _)
  have h₃ := hq _ _ hm
  have h₄ := Quadratic.sum (s:=Telescope.rest (schedule w).length j)
    (f:=fun i z => (2:ℕ) • exponent (v (endpoint w i) 1 z) a)
    (fun i _ => (hq _ _ (hs i)).nsmul 2)
  simp only [total, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  exact ((h₁.add h₂).add h₃).add h₄

/-! ## Full specialization and prefix identity -/

variable {E S : Type*} [AddCommGroup E] [CommRing S]

/-- The finite set of denominator units is supplied by separation of
the points and the support criterion for the original specialized net. -/
noncomputable def basesOfSeparated (F : D → R) (t : ι → D) (π : D →+ E)
    (hF : ∀ u, π u ≠ 0 → IsUnit (F u)) (hs : Separated univ (π ∘ t)) :
    Bases F t :=
  Bases.ofUnit t F (fun i => hF _ (hs.1 i (mem_univ _))) (by
    intro i j hij
    apply hF
    rw [map_add, ne_eq, ← eq_neg_iff_add_eq_zero]
    exact (hs.2 i (mem_univ _) j (mem_univ _) hij.ne).2)

theorem numerator_unit {F : (κ → ℤ) → R} {x : κ → Rˣ} {y : κ → κ → Rˣ}
    {u : κ → ℤ} (h : IsUnit (normalized F x y u)) : IsUnit (F u) := by
  have hn := h.mul (mixed u x y).isUnit
  rw [normalized, mul_assoc, Units.inv_mul, mul_one] at hn
  exact hn

def shifted (N : ℕ) (hd : 0 < d) (e₁ e₂ : D) (h : Col d → ℕ) :=
  shift (columns N d e₁ e₂) (first hd) h

theorem shifted_first {hd : 0 < d} (N : ℕ) (e₁ e₂ : D)
    {h : Col d → ℕ} (hr : h (first hd) = 0) :
    shifted N hd e₁ e₂ h (first hd) = e₁ := by
  rw [shifted, shift, hr, zero_smul, add_zero, columns_first]

theorem shifted_map (π : D →+ E) (N : ℕ) (hd : 0 < d) (e₁ e₂ : D) (h : Col d → ℕ) :
    π ∘ shifted N hd e₁ e₂ h = shifted N hd (π e₁) (π e₂) h := by
  have he (i) : π (columns N d e₁ e₂ i) = columns N d (π e₁) (π e₂) i := by
    cases i <;> simp [columns]
  funext i
  simp only [shifted, shift, Function.comp_apply, map_add, map_nsmul, he]

/-- The original specialized summand is the product of the new
regular-net summand and the common-base exponential weight. -/
theorem specialize_term {W : (κ → ℤ) → R} {C : ℕ → (κ → ℤ) → R} {e₁ : κ → ℤ}
    (σ : R →+* S) (hone : W e₁ = 1) (x₀ : R) (c : ℕ → ℕ → R)
    (hc : ∀ n, Odd n → ∀ a, C n a = regular W e₁ x₀ c n a)
    {F : (κ → ℤ) → S} {x : κ → Sˣ} {y : κ → κ → Sˣ}
    (hσ : ∀ a, σ (W a) = normalized F x y a)
    {t : Col d → κ → ℤ} (p : Bases F t) {r : Col d} (hr : t r = e₁)
    (hN : Odd N) (w : Word N d) (v : Forms N d) (z : Word N d)
    {j : ℕ} (hj : j < (schedule w).length) :
    affineTerm w ((σ ∘ W) ∘ combine t) (fun n => (σ ∘ C n) ∘ combine t) v z j =
      affineTerm w (induced p) (regular (induced p) (basis r) (σ x₀)
        (fun n k => σ (c n k))) v z j * evaluate (p.normalize x y).value (total w v z j) := by
  have he : σ ∘ W = normalized F x y := funext hσ
  have h₁ : normalized F x y (t r) = 1 := by
    rw [hr, ← hσ, hone, map_one]
  have hq (n) (hn : Odd n) (a) :
      (σ ∘ C n) a = regular (normalized F x y) (t r) (σ x₀)
        (fun b k => σ (c b k)) n a := by
    rw [Function.comp_apply, hc n hn, map_regular, he, hr]
  rw [he]
  exact affineTerm_pullback _ (normalized_pullback p x y) h₁ _ _ hq hN w v z hj

/-- The initial prefix in the original lattice. -/
def sourcePrefix (σ : R →+* S) (W : D → R) (C : ℕ → D → R)
    (e₁ e₂ : D) (w : Word N d) (m : ℕ) :=
  let V := fun i : ℕ => i • e₁ - e₂
  ∑ i ∈ range m, σ (C (number w) (V i)) *
    σ (W (number w • V i + (e₁+e₁))) *
    ∏ j ∈ range (schedule w).length, σ (W (endpoint w j • V i + e₁))^2

/-- The box sum after the column change. The last factor is exactly one
product of powers of fixed units, using the labels of `Bases.J_prod`. -/
def pulledPrefix {F : (κ → ℤ) → S} {t : Col d → κ → ℤ} (p : Bases F t)
    (r : Col d) (x : κ → Sˣ) (y : κ → κ → Sˣ) (x₀ : S) (c : ℕ → ℕ → S)
    (w : Word N d) (v : Forms N d) (m : ℕ) (hm : m < N^d) :=
  ∑ l : Fin d, ∑ j ∈ range (schedule w).length, ∑ z ∈ box (digits N d m hm) l,
    affineTerm w (induced p) (regular (induced p) (basis r) x₀ c) v z j *
      evaluate (p.normalize x y).value (total w v z j)

/-- Full prefix reduction. The homomorphism π evaluates the old index
lattice on the base points. The hypotheses separate the generic-domain
net identities, the support condition on the specialization, and the
common numerator presentation. No net value at a variable index needs
to be nonzero in the target ring. -/
theorem prefix_pullback [IsDomain R] {W : (κ → ℤ) → R} {C : ℕ → (κ → ℤ) → R}
    {e₁ : κ → ℤ} (e₂ : κ → ℤ) (π : (κ → ℤ) →+ E)
    (hd : 0 < d) (hN : Odd N) (w : Word N d)
    (hp : 12*d+6 < addOrderOf (π e₁))
    (hw : Telescope.NetLaw W e₁) (hW : ∀ a, a ≠ 0 → W a ≠ 0)
    (hC : ∀ n a, W (n • a) = W a * C n a)
    (hzero : ∀ n, C n 0 = (n:R))
    (x₀ : R) (c : ℕ → ℕ → R)
    (hc : ∀ n, Odd n → ∀ a, C n a = regular W e₁ x₀ c n a)
    (σ : R →+* S) (hsupp : ∀ a, π a ≠ 0 → IsUnit (σ (W a)))
    {F : (κ → ℤ) → S} {x : κ → Sˣ} {y : κ → κ → Sˣ}
    (hσ : ∀ a, σ (W a) = normalized F x y a) :
    ∃ h : Col d → ℕ, h (first hd) = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
      Separated univ (shifted N hd (π e₁) (π e₂) h) ∧
      ∃ (p : Bases F (shifted N hd e₁ e₂ h)) (v : Forms N d),
        (∀ m u, Admissible w m u → Represents hd h m u (v m u)) ∧
        (∀ j < (schedule w).length, ∀ a, Quadratic (fun z => total w v z j a)) ∧
        (∀ j < (schedule w).length, ∀ z a, |total w v z j a| ≤ budget N hd a) ∧
        (∑ a, budget N hd a) ≤ 20*(d:ℤ)*(N:ℤ)^2*(Hbound N d)^2 ∧
        ∀ m (hm : m < N^d), sourcePrefix σ W C e₁ e₂ w m =
          pulledPrefix p (first hd) x y (σ x₀) (fun n k => σ (c n k)) w v m hm := by
  obtain ⟨h,hr,hh,hs,_,v,hv,he⟩ := prefix_affine hd w (π e₁) (π e₂) hp e₂ hw hW hC hzero σ
  have hF (a) (ha : π a ≠ 0) : IsUnit (F a) := by
    have hu := hsupp a ha
    rw [hσ] at hu
    exact numerator_unit hu
  have hsep : Separated univ (π ∘ shifted N hd e₁ e₂ h) := by
    rw [shifted_map]
    exact hs
  let p := basesOfSeparated F _ π hF hsep
  have hn := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  refine ⟨h,hr,hh,hs,p,v,hv,fun _ hj => total_quadratic hv hj,
    fun _ hj z => total_budget hv z hj, budget_sum hd hn, ?_⟩
  intro m hm
  refine (he m hm).trans ?_
  unfold pulledPrefix
  refine sum_congr rfl fun _ _ => sum_congr rfl fun j hj => sum_congr rfl fun z _ => ?_
  exact specialize_term σ hw.one x₀ c hc hσ p (shifted_first _ _ _ hr)
    hN w v z (mem_range.mp hj)

end Digits

/-! ## Canonical induced net and its intrinsic identities -/

theorem induced_apply (b : Bases W t) (v : ι → ℤ) :
    induced b v = W (matrix t v) * ↑((b.J v)⁻¹) := rfl

theorem canonical_pullback (b : Bases W t) (v : ι → ℤ) :
    W (matrix t v) = (b.J v : R) * induced b v := by
  rw [induced_apply, mul_left_comm, Units.mul_inv, mul_one]

theorem induced_unique (b : Bases W t) (hw : ∀ v, W (matrix t v) = (b.J v : R) * U v) :
    U = induced b := by
  funext v
  rw [induced_apply, hw, mul_right_comm, Units.mul_inv, one_mul]

/-- Normalizing by the original lattice first or directly by the new
columns produces exactly the same induced net. -/
theorem induced_normalize {F : (κ → ℤ) → R} {T : ι → κ → ℤ}
    (p : Bases F T) (x : κ → Rˣ) (y : κ → κ → Rˣ) :
    induced p = induced (p.normalize x y) :=
  induced_unique _ (normalized_pullback p x y)

theorem induced_map {S : Type*} [CommRing S] (σ : R →+* S) (b : Bases W t)
    (p : Bases (σ ∘ W) t) : σ ∘ induced b = induced p := by
  apply induced_unique
  intro v
  have he : mixed v (fun i => Units.map σ.toMonoidHom (b.x i))
        (fun i j => Units.map σ.toMonoidHom (b.y i j)) = p.J v := by
    apply mixed_congr
    · intro i
      exact Units.val_inj.mp (by rw [Units.coe_map, b.single, p.single]; rfl)
    · intro i j hij
      exact Units.val_inj.mp (by rw [Units.coe_map, b.pair i j hij, p.pair i j hij]; rfl)
  rw [Function.comp_apply, map_pullback σ b (canonical_pullback b), he]
  rfl

theorem induced_zero_iff (b : Bases W t) (v : ι → ℤ) :
    induced b v = 0 ↔ W (matrix t v) = 0 := by
  constructor
  · intro h
    rw [canonical_pullback b, h, mul_zero]
  · intro h
    rw [induced_apply, h, zero_mul]

theorem mixed_basis_add (x : ι → G) (y : ι → ι → G) {i j : ι} (hij : i < j) :
    mixed (basis i + basis j) x y = y i j := by
  have hs : (∑ k, (basis i + basis j) k) = 2 := by
    simp only [Pi.add_apply, sum_add_distrib, basis]
    simp
  have ha (k) : A (basis i + basis j) k = 0 := by
    rw [A, hs]
    by_cases hki : k = i
    · simp [hki, basis, hij.ne]
    · by_cases hkj : k = j <;> simp [Pi.add_apply, basis, hki, hkj, hij.ne']
  have hb (k l) : B (basis i + basis j) k l = if k = i ∧ l = j then 1 else 0 := by
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l
        simp [B, basis, hij, hij.ne, hij.ne']
      · by_cases hli : l = i <;> simp [B, basis, hli, hlj, hij.ne]
    · by_cases hkj : k = j
      · subst k
        by_cases hli : l = i
        · subst l
          simp [B, hij.not_gt, hij.ne']
        · by_cases hlj : l = j <;> simp [B, basis, hli, hlj, hij.ne']
      · simp [B, basis, hki, hkj]
  simp only [mixed, ha, hb, zpow_zero, prod_const_one, one_mul]
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp
    · intro l _ hl
      simp [hl]
  · intro k _ hk
    simp [hk]

theorem induced_basis (b : Bases W t) (i : ι) : induced b (basis i) = 1 := by
  rw [induced_apply, matrix_basis, Bases.J_basis, ← b.single, Units.mul_inv]

theorem induced_basis_add (b : Bases W t) {i j : ι} (hij : i < j) :
    induced b (basis i + basis j) = 1 := by
  rw [induced_apply, map_add, matrix_basis, matrix_basis, Bases.J,
    mixed_basis_add _ _ hij, ← b.pair _ _ hij, Units.mul_inv]

theorem Bases.J_neg (b : Bases W t) (u : ι → ℤ) : b.J (-u) = b.J u := by
  have he : -u = dilate (-1) u := by funext i; simp [dilate]
  rw [he, Bases.J, mixed_dilate]
  simp [Bases.J]

theorem Bases.J_nsmul (b : Bases W t) (u : ι → ℤ) (n : ℕ) :
    b.J (n • u) = b.J u ^ (n^2) := by
  have he : n • u = dilate (n:ℤ) u := by funext i; simp [dilate]
  rw [he, Bases.J, mixed_dilate, ← Int.natCast_pow, zpow_natCast]
  rfl

private theorem induced_ward_term (b : Bases W t) (u v w : ι → ℤ) :
    induced b (u+v) * induced b (u-v) * (induced b w)^2 =
    W (matrix t u + matrix t v) * W (matrix t u - matrix t v) * W (matrix t w)^2 *
      ((↑((b.J u)⁻¹) : R)^2 * (↑((b.J v)⁻¹) : R)^2 * (↑((b.J w)⁻¹) : R)^2) := by
  have h : (↑((b.J (u+v))⁻¹) : R) * ↑((b.J (u-v))⁻¹) =
      (↑((b.J u)⁻¹) : R)^2 * (↑((b.J v)⁻¹) : R)^2 := by
    rw [← Units.val_mul, ← mul_inv, Bases.J, Bases.J, mixed_pair,
      mul_inv, ← inv_pow, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val]
    rfl
  rw [induced_apply, induced_apply, induced_apply, map_add, map_sub,
    mul_mul_mul_comm, h, mul_pow]
  ring

/-- Every normalized column pullback still satisfies the three-term
Ward identity, including at all relations of the column map. -/
theorem induced_netLaw (b : Bases W t) {e : D} (hw : Telescope.NetLaw W e) (r : ι) :
    Telescope.NetLaw (induced b) (basis r) where
  zero := by rw [induced_apply, map_zero, hw.zero, zero_mul]
  odd u := by rw [induced_apply, induced_apply, b.J_neg, map_neg, hw.odd, neg_mul]
  one := induced_basis _ _
  ward u v w := by
    rw [induced_ward_term, induced_ward_term, induced_ward_term]
    let a (p q r : ι → ℤ) :=
      W (matrix t p + matrix t q) * W (matrix t p - matrix t q) * W (matrix t r)^2
    have h : a u v w + a v w u + a w u v = 0 := hw.ward _ _ _
    calc
      _ = (a u v w + a v w u + a w u v) *
          ((↑((b.J u)⁻¹) : R)^2 * (↑((b.J v)⁻¹) : R)^2 * (↑((b.J w)⁻¹) : R)^2) := by
        unfold a
        ring
      _ = 0 := by rw [h, zero_mul]

/-- The regular multiplication law is inherited without cancelling
the value of either net. Only the fixed scaling unit is cancelled. -/
theorem induced_multiple (b : Bases W t) {r : ι} (hr : W (t r) = 1)
    (x₀ : R) (c : ℕ → ℕ → R) {n : ℕ} (hn : Odd n)
    (hW : ∀ a, W (n • a) = W a * regular W (t r) x₀ c n a)
    (v : ι → ℤ) :
    induced b (n • v) = induced b v * regular (induced b) (basis r) x₀ c n v := by
  have hp : 1 ≤ n^2 := by
    have : Odd (n^2) := hn.pow
    rw [Nat.odd_iff] at this
    omega
  have h := hW (matrix t v)
  rw [← map_nsmul, canonical_pullback b (n • v), canonical_pullback b v,
    regular_pullback b (canonical_pullback b) hr _ _ hn, mul_mul_mul_comm,
    ← pow_succ', Nat.sub_add_cancel hp, ← Units.val_pow_eq_pow_val, ← b.J_nsmul] at h
  exact (b.J (n • v)).isUnit.mul_left_cancel h

theorem netLaw_map {S : Type*} [CommRing S] (σ : R →+* S)
    {e : D} (hw : Telescope.NetLaw W e) : Telescope.NetLaw (σ ∘ W) e where
  zero := by simp [hw.zero]
  odd u := by simp [hw.odd]
  one := by simp [hw.one]
  ward u v w := by
    simpa only [Function.comp_apply, map_zero, map_add, map_mul, map_pow] using
      congrArg σ (hw.ward u v w)

theorem normalized_one (F : (κ → ℤ) → R) (v : κ → ℤ) :
    normalized F (fun _ => 1) (fun _ _ => 1) v = F v := by
  simp [normalized, mixed]

section CanonicalPrefix

open Digits

attribute [local instance] colOrder

variable {N d : ℕ} {S E : Type*} [CommRing S] [AddCommGroup E]

/-- The canonical specialization of the full box identity takes its
numerator to be the old specialized net itself and the old denominator
to be one. The result needs no choice of analytic parameters. It
also certifies the Ward and odd multiplication laws of the induced
net. Identifying it geometrically with net functions on the new points
requires the geometric input furnishing a common numerator. -/
theorem canonical_prefix [IsDomain R] {W : (κ → ℤ) → R} {C : ℕ → (κ → ℤ) → R}
    {e₁ : κ → ℤ} (e₂ : κ → ℤ) (π : (κ → ℤ) →+ E)
    (hd : 0 < d) (hN : Odd N) (w : Word N d)
    (hp : 12*d+6 < addOrderOf (π e₁))
    (hw : Telescope.NetLaw W e₁) (hW : ∀ a, a ≠ 0 → W a ≠ 0)
    (hC : ∀ n a, W (n • a) = W a * C n a)
    (hzero : ∀ n, C n 0 = (n:R))
    (x₀ : R) (c : ℕ → ℕ → R)
    (hc : ∀ n, Odd n → ∀ a, C n a = regular W e₁ x₀ c n a)
    (σ : R →+* S) (hsupp : ∀ a, π a ≠ 0 → IsUnit (σ (W a))) :
    ∃ h : Col d → ℕ, h (first hd) = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
      Separated univ (shifted N hd (π e₁) (π e₂) h) ∧
      ∃ (b : Bases (σ ∘ W) (shifted N hd e₁ e₂ h)) (v : Forms N d),
        let U := induced b
        let K := regular U (basis (first hd)) (σ x₀) (fun n k => σ (c n k))
        Telescope.NetLaw U (basis (first hd)) ∧
        (∀ n, Odd n → ∀ q, U (n • q) = U q * K n q) ∧
        (∀ m u, Admissible w m u → Represents hd h m u (v m u)) ∧
        (∀ j < (schedule w).length, ∀ a, Quadratic (fun z => total w v z j a)) ∧
        (∀ j < (schedule w).length, ∀ z a, |total w v z j a| ≤ budget N hd a) ∧
        (∑ a, budget N hd a) ≤ 20*(d:ℤ)*(N:ℤ)^2*(Hbound N d)^2 ∧
        ∀ m (hm : m < N^d), sourcePrefix σ W C e₁ e₂ w m =
          ∑ l : Fin d, ∑ j ∈ range (schedule w).length, ∑ z ∈ box (digits N d m hm) l,
            affineTerm w U K v z j * evaluate b.value (total w v z j) := by
  have hσ (a) : σ (W a) = normalized (σ ∘ W) (fun _ => 1) (fun _ _ => 1) a :=
    (normalized_one (σ ∘ W) a).symm
  obtain ⟨h,hr,hh,hs,b,v,hv,hq,hb,hsum,he⟩ :=
    prefix_pullback e₂ π hd hN w hp hw hW hC hzero x₀ c hc σ hsupp hσ
  have hn := netLaw_map σ hw
  have ht : (σ ∘ W) (shifted N hd e₁ e₂ h (first hd)) = 1 := by
    rw [shifted_first _ _ _ hr, hn.one]
  have hval : (b.normalize (fun _ => 1) (fun _ _ => 1)).value = b.value := by
    funext a
    cases a <;> simp [Bases.value, Bases.normalize, mixed]
  refine ⟨h,hr,hh,hs,b,v,?_⟩
  dsimp only
  refine ⟨induced_netLaw b hn _, ?_, hv,hq,hb,hsum,?_⟩
  · intro n ho
    apply induced_multiple b ht _ _ ho
    intro a
    rw [shifted_first _ _ _ hr, Function.comp_apply, hC, hc n ho, map_mul, map_regular]
    rfl
  · intro m hm
    rw [he m hm, pulledPrefix, hval]

end CanonicalPrefix

/-! ## Formulas in ordinary field notation -/

section Field
variable {K : Type*} [Field K]

def fieldJ (W : D → K) (t : ι → D) (v : ι → ℤ) :=
  (∏ i, W (t i) ^ A v i) *
    ∏ i, ∏ j, if i < j then W (t i + t j) ^ (v i * v j) else 1

theorem fieldJ_eq {W : D → K} (b : Bases W t) (v : ι → ℤ) :
    (b.J v : K) = fieldJ W t v := by
  have hp (f : ι → Kˣ) : ((∏ i, f i : Kˣ) : K) = ∏ i, (f i : K) :=
    map_prod (Units.coeHom K) f univ
  rw [b.J_formula, fieldJ, Units.val_mul, hp, hp]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_)
    (prod_congr rfl fun i _ => ?_)
  · rw [Units.val_zpow_eq_zpow_val, b.single]
  · rw [hp]
    refine prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [if_pos hij, if_pos hij, Units.val_zpow_eq_zpow_val, b.pair _ _ hij]
    · rw [if_neg hij, if_neg hij, Units.val_one]

theorem fieldJ_ne_zero {W : D → K} (b : Bases W t) (v : ι → ℤ) :
    fieldJ W t v ≠ 0 := by
  rw [← fieldJ_eq b]
  exact (b.J v).ne_zero

theorem field_normalized (F : (κ → ℤ) → K) (x : κ → Kˣ) (y : κ → κ → Kˣ)
    (v : κ → ℤ) :
    normalized F x y v = F v / ↑(mixed v x y : Kˣ) := by
  rw [normalized, Units.val_inv_eq_inv_val, div_eq_mul_inv]

/-- In a field, the factors of J are literally W on the columns and
the distinct pair sums. The only nonzero hypotheses concern fixed
column arguments of F and the original denominator bases. -/
theorem field_pullback {F : (κ → ℤ) → K} {T : ι → κ → ℤ}
    (p : Bases F T) (x : κ → Kˣ) (y : κ → κ → Kˣ) (v : ι → ℤ) :
    F (matrix T v) / ↑(mixed (matrix T v) x y : Kˣ) =
      fieldJ (normalized F x y) T v * (F (matrix T v) / ↑(mixed v p.x p.y : Kˣ)) := by
  rw [← field_normalized, normalized_pullback p, fieldJ_eq, induced,
    field_normalized, Function.comp_apply]

theorem field_quotient {F : (κ → ℤ) → K} {T : ι → κ → ℤ}
    (p : Bases F T) (x : κ → Kˣ) (y : κ → κ → Kˣ)
    {r : ι} (hr : normalized F x y (T r) = 1)
    (x₀ : K) (c : ℕ → ℕ → K) {n : ℕ} (hn : Odd n) (v : ι → ℤ) :
    regular (normalized F x y) (T r) x₀ c n (matrix T v) =
      fieldJ (normalized F x y) T v ^ (n^2-1) *
        regular (induced p) (basis r) x₀ c n v := by
  rw [normalized_quotient p x y hr x₀ c hn, fieldJ_eq]

end Field


#print axioms matrix_basis
#print axioms bilinear
#print axioms reweight_power
#print axioms reweight_A
#print axioms reweight_B
#print axioms mixed_matrix
#print axioms Bases.J_formula
#print axioms mixed_basis
#print axioms Bases.J_pair
#print axioms J_ratio
#print axioms normalized_pullback
#print axioms sigma_pullback
#print axioms X_pullback
#print axioms odd_degree
#print axioms regular_pullback
#print axioms normalized_quotient
#print axioms map_regular
#print axioms map_pullback
#print axioms Bases.J_prod
#print axioms label_count
#print axioms exponent_le
#print axioms limit_sum
#print axioms exponent_mass
#print axioms evaluate_prod
#print axioms evaluate_exponent
#print axioms affineTerm_pullback
#print axioms labels_card
#print axioms totalLimit_sum
#print axioms total_le
#print axioms coordinateLimit_sum
#print axioms budget_sum
#print axioms total_budget
#print axioms Quadratic.product
#print axioms exponent_quadratic
#print axioms total_quadratic
#print axioms basesOfSeparated
#print axioms numerator_unit
#print axioms shifted_map
#print axioms specialize_term
#print axioms prefix_pullback
#print axioms canonical_pullback
#print axioms induced_unique
#print axioms induced_normalize
#print axioms induced_map
#print axioms induced_zero_iff
#print axioms mixed_basis_add
#print axioms induced_basis
#print axioms induced_basis_add
#print axioms Bases.J_neg
#print axioms Bases.J_nsmul
#print axioms induced_netLaw
#print axioms induced_multiple
#print axioms netLaw_map
#print axioms canonical_prefix
#print axioms fieldJ_eq
#print axioms fieldJ_ne_zero
#print axioms field_normalized
#print axioms field_pullback
#print axioms field_quotient

end ECIdentity.Pullback

