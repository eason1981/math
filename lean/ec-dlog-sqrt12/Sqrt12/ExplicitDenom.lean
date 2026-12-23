import ECSolve.SmallColumns
import ECSolve.QuotientHalveCommon
import ECSolve.Degree
import ECSolve.DegreeClear
import ECSolve.Project
import Sqrt12.PTKit
import Mathlib.Tactic

/-!
# Explicit RingHom-Natural Short Denominator (`denomCommon`)

Constructs an explicit, computable, RingHom-natural common denominator `D₀ = denomCommon`
over ANY commutative ring `R` mirroring `ECSolve.Height.{NetHeight, RowHeight, BlockHeight}`,
`ECSolve.SmallColumns`, and `ECSolve.RationalHeight.Bdd.common`, using ONLY:
- the base curve/point ring data `(a, r, s, X, y)` in `R`, and
- the destination-only Boolean nonzero test `nz : (ι → ℤ) → Bool` (`decide (T.F.W v ≠ 0)`).

Because `denomCommon` commutes with every `RingHom φ : R →+* R'`:
- Evaluating at `R = Project.Ring ι K` yields `D₀` with `D₀.1 ≠ 0`, `Poly T.vars L₀ D₀`,
  and directly satisfies all hypotheses of `ECSolve.QuotientHalve.all_poly` and
  `ECSolve.Degree.frame_regular` (with `L₀ = 2 * cap (4*s + 6) * 13 * 3^(s - 1) ≤ overhead C n`).
- Evaluating at `R = K` gives `D₀.1` explicitly.
- Evaluating at `R = K[S]/(S^(K+1))` (or `TruncSeries`) on each branch `ε` gives `cut K (D₀.2 ε)`
  explicitly!
- Bottom-up memoization (`denomCommonMemo`) evaluates `denomCommon` in at most
  `O(3^s * s) ≤ overhead C n` ring operations!
-/

namespace Sqrt12.ExplicitDenom

open Finset ECSolve ECSolve.Height ECIdentity.Uniqueness

/-! ## Section 1: Ring-Polymorphic `BddPair` Combinators -/

/-- Ring-valued input parameters `(a, r, s, X, y)` for the explicit denominator recursion. -/
structure RingData (ι R : Type*) where
  a : R
  r : R
  s : R
  X : ι → R
  y : ι → R

/-- Push `RingData` along any ring homomorphism `φ : R →+* R'`. -/
def RingData.map {ι R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (rd : RingData ι R) : RingData ι R' where
  a := φ rd.a
  r := φ rd.r
  s := φ rd.s
  X := fun i => φ (rd.X i)
  y := fun i => φ (rd.y i)

/-- A pair `(t, num)` representing `num = t * x` with nonzero destination denominator `t`. -/
abbrev BddPair (R : Type*) := R × R

def BddPair.map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (p : BddPair R) : BddPair R' :=
  (φ p.1, φ p.2)

section PairOps

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')

def bpPoly (x : R) : BddPair R := (1, x)
def bpZero : BddPair R := (1, 0)
def bpOne : BddPair R := (1, 1)
def bpNeg (p : BddPair R) : BddPair R := (p.1, -p.2)
def bpMul (p q : BddPair R) : BddPair R := (p.1 * q.1, p.2 * q.2)
def bpAdd (p q : BddPair R) : BddPair R := (p.1 * q.1, p.2 * q.1 + p.1 * q.2)
def bpSub (p q : BddPair R) : BddPair R := (p.1 * q.1, p.2 * q.1 - p.1 * q.2)
def bpPow (p : BddPair R) (n : ℕ) : BddPair R := (p.1 ^ n, p.2 ^ n)
def bpByPivot (piv h : BddPair R) : BddPair R := (h.1 * piv.2, h.2 * piv.1)

def bpPairStep (hd hp hp₁ hp₂ hq hq₁ hq₂ : BddPair R) : BddPair R :=
  bpByPivot hd (bpSub (bpMul (bpNeg (bpMul hq₁ hq₂)) (bpPow hp 2))
                      (bpMul (bpNeg (bpMul hp₁ hp₂)) (bpPow hq 2)))

def bpWardStep (hd he hf a b c d u v w x : BddPair R) : BddPair R :=
  let ht := bpNeg (bpAdd (bpMul (bpMul (bpMul a b) c) d)
                         (bpMul (bpMul (bpMul u v) w) x))
  bpByPivot hd (bpByPivot he (bpByPivot hf ht))

@[simp] lemma bpPoly_map (x : R) : (bpPoly x).map φ = bpPoly (φ x) := by
  simp [bpPoly, BddPair.map]
@[simp] lemma bpZero_map : (bpZero (R := R)).map φ = bpZero := by
  simp [bpZero, BddPair.map]
@[simp] lemma bpOne_map : (bpOne (R := R)).map φ = bpOne := by
  simp [bpOne, BddPair.map]
@[simp] lemma bpNeg_map (p : BddPair R) : (bpNeg p).map φ = bpNeg (p.map φ) := by
  simp [bpNeg, BddPair.map]
@[simp] lemma bpMul_map (p q : BddPair R) : (bpMul p q).map φ = bpMul (p.map φ) (q.map φ) := by
  simp [bpMul, BddPair.map]
@[simp] lemma bpAdd_map (p q : BddPair R) : (bpAdd p q).map φ = bpAdd (p.map φ) (q.map φ) := by
  simp [bpAdd, BddPair.map]
@[simp] lemma bpSub_map (p q : BddPair R) : (bpSub p q).map φ = bpSub (p.map φ) (q.map φ) := by
  simp [bpSub, BddPair.map]
@[simp] lemma bpPow_map (p : BddPair R) (n : ℕ) : (bpPow p n).map φ = bpPow (p.map φ) n := by
  simp [bpPow, BddPair.map]
@[simp] lemma bpByPivot_map (piv h : BddPair R) :
    (bpByPivot piv h).map φ = bpByPivot (piv.map φ) (h.map φ) := by
  simp [bpByPivot, BddPair.map]
@[simp] lemma bpPairStep_map (hd hp hp₁ hp₂ hq hq₁ hq₂ : BddPair R) :
    (bpPairStep hd hp hp₁ hp₂ hq hq₁ hq₂).map φ =
      bpPairStep (hd.map φ) (hp.map φ) (hp₁.map φ) (hp₂.map φ)
        (hq.map φ) (hq₁.map φ) (hq₂.map φ) := by
  simp [bpPairStep]
@[simp] lemma bpWardStep_map (hd he hf a b c d u v w x : BddPair R) :
    (bpWardStep hd he hf a b c d u v w x).map φ =
      bpWardStep (hd.map φ) (he.map φ) (hf.map φ) (a.map φ) (b.map φ) (c.map φ) (d.map φ)
        (u.map φ) (v.map φ) (w.map φ) (x.map φ) := by
  simp [bpWardStep]

end PairOps

/-! ## Section 2: `ValidPair` Invariant Mirroring `Height.Bdd` -/

section ValidPairSec

variable {ι K R A : Type*} [Field K] [CommRing R] [AddCommGroup A]
  {V : Vars ι K R} {σ : R →+* K} {F : Frame A R}

/-- Exact specification of a computable `BddPair R` witnessing `Bdd V σ d x`. -/
structure ValidPair (V : Vars ι K R) (σ : R →+* K) (d : ℕ) (x : R) (p : BddPair R) : Prop where
  den_ne : σ p.1 ≠ 0
  den_poly : Poly V d p.1
  num_poly : Poly V d p.2
  eq_mul : p.2 = p.1 * x

namespace ValidPair

theorem toBdd {d : ℕ} {x : R} {p : BddPair R} (h : ValidPair V σ d x p) : Bdd V σ d x :=
  ⟨p.1, h.den_ne, h.den_poly, h.eq_mul ▸ h.num_poly⟩

theorem mono {d e : ℕ} {x : R} {p : BddPair R} (h : ValidPair V σ d x p) (hle : d ≤ e) :
    ValidPair V σ e x p :=
  ⟨h.den_ne, h.den_poly.mono hle, h.num_poly.mono hle, h.eq_mul⟩

theorem poly {d : ℕ} {x : R} (hx : Poly V d x) : ValidPair V σ d x (bpPoly x) :=
  ⟨by simp [bpPoly], Poly.one, hx, by simp [bpPoly]⟩

theorem one {d : ℕ} : ValidPair V σ d 1 bpOne := poly Poly.one
theorem zero {d : ℕ} : ValidPair V σ d 0 bpZero := poly Poly.zero

theorem neg {d : ℕ} {x : R} {p : BddPair R} (h : ValidPair V σ d x p) :
    ValidPair V σ d (-x) (bpNeg p) :=
  ⟨h.den_ne, h.den_poly, h.num_poly.neg, by simp [bpNeg, h.eq_mul]⟩

theorem mul {d e : ℕ} {x y : R} {p q : BddPair R}
    (hp : ValidPair V σ d x p) (hq : ValidPair V σ e y q) :
    ValidPair V σ (d + e) (x * y) (bpMul p q) :=
  ⟨by simp [bpMul, hp.den_ne, hq.den_ne], hp.den_poly.mul hq.den_poly,
    hp.num_poly.mul hq.num_poly, by simp [bpMul, hp.eq_mul, hq.eq_mul]; ring⟩

theorem add {d e : ℕ} {x y : R} {p q : BddPair R}
    (hp : ValidPair V σ d x p) (hq : ValidPair V σ e y q) :
    ValidPair V σ (d + e) (x + y) (bpAdd p q) :=
  ⟨by simp [bpAdd, hp.den_ne, hq.den_ne], hp.den_poly.mul hq.den_poly,
    (hp.num_poly.mul hq.den_poly).add (hp.den_poly.mul hq.num_poly),
    by simp [bpAdd, hp.eq_mul, hq.eq_mul]; ring⟩

theorem sub {d e : ℕ} {x y : R} {p q : BddPair R}
    (hp : ValidPair V σ d x p) (hq : ValidPair V σ e y q) :
    ValidPair V σ (d + e) (x - y) (bpSub p q) :=
  ⟨by simp [bpSub, hp.den_ne, hq.den_ne], hp.den_poly.mul hq.den_poly,
    (hp.num_poly.mul hq.den_poly).sub (hp.den_poly.mul hq.num_poly),
    by simp [bpSub, hp.eq_mul, hq.eq_mul]; ring⟩

theorem pow {d : ℕ} {x : R} {p : BddPair R} (hp : ValidPair V σ d x p) (n : ℕ) :
    ValidPair V σ (d * n) (x ^ n) (bpPow p n) :=
  ⟨by simp [bpPow, pow_ne_zero n hp.den_ne], hp.den_poly.pow n, hp.num_poly.pow n,
    by simp [bpPow, hp.eq_mul, mul_pow]⟩

theorem by_pivot {d e : ℕ} {f g : R} {piv h : BddPair R}
    (hpiv : ValidPair V σ e g piv) (hg : σ g ≠ 0) (hh : ValidPair V σ d (f * g) h) :
    ValidPair V σ (d + e) f (bpByPivot piv h) := by
  refine ⟨?_, hh.den_poly.mul hpiv.num_poly, hh.num_poly.mul hpiv.den_poly, ?_⟩
  · simp only [bpByPivot, map_mul, hpiv.eq_mul]
    exact mul_ne_zero hh.den_ne (mul_ne_zero hpiv.den_ne hg)
  · simp only [bpByPivot, hh.eq_mul, hpiv.eq_mul]; ring

theorem pair_step {p q : A} {m n : ℕ} (hmn : m < n)
    {bd bp bp₁ bp₂ bq bq₁ bq₂ : BddPair R}
    (hden : σ (F.W (p - q)) ≠ 0)
    (hd : ValidPair V σ (cap m) (F.W (p - q)) bd)
    (hp : ValidPair V σ (cap m) (F.W p) bp)
    (hp₁ : ValidPair V σ (cap m) (F.W (p + F.e)) bp₁)
    (hp₂ : ValidPair V σ (cap m) (F.W (p - F.e)) bp₂)
    (hq : ValidPair V σ (cap m) (F.W q) bq)
    (hq₁ : ValidPair V σ (cap m) (F.W (q + F.e)) bq₁)
    (hq₂ : ValidPair V σ (cap m) (F.W (q - F.e)) bq₂) :
    ValidPair V σ (cap n) (F.W (p + q)) (bpPairStep bd bp bp₁ bp₂ bq bq₁ bq₂) := by
  have ht := (((hq₁.mul hq₂).neg).mul (hp.pow 2)).sub (((hp₁.mul hp₂).neg).mul (hq.pow 2))
  have he := F.polar p q
  rw [Frame.X, Frame.X] at he
  rw [← he] at ht
  exact (hd.by_pivot hden ht).mono (by have := cap_step hmn; omega)

theorem ward_step {p q r s : A} {m n : ℕ} (hmn : m < n)
    {bd be bf ba bb bc bd' bu bv bw bx : BddPair R}
    (h₁ : σ (F.W (p - q)) ≠ 0) (h₂ : σ (F.W (r + s)) ≠ 0) (h₃ : σ (F.W r) ≠ 0)
    (hd : ValidPair V σ (cap m) (F.W (p - q)) bd)
    (he : ValidPair V σ (cap m) (F.W (r + s)) be)
    (hf : ValidPair V σ (cap m) (F.W r) bf)
    (ha : ValidPair V σ (cap m) (F.W (q + r + s)) ba)
    (hb : ValidPair V σ (cap m) (F.W (q - r)) bb)
    (hc : ValidPair V σ (cap m) (F.W (p + s)) bc)
    (hd' : ValidPair V σ (cap m) (F.W p) bd')
    (hu : ValidPair V σ (cap m) (F.W (r + p + s)) bu)
    (hv : ValidPair V σ (cap m) (F.W (r - p)) bv)
    (hw : ValidPair V σ (cap m) (F.W (q + s)) bw)
    (hx : ValidPair V σ (cap m) (F.W q) bx) :
    ValidPair V σ (cap n) (F.W (p + q + s)) (bpWardStep bd be bf ba bb bc bd' bu bv bw bx) := by
  have ht := ((((ha.mul hb).mul hc).mul hd').add (((hu.mul hv).mul hw).mul hx)).neg
  have hi : F.W (p + q + s) * F.W (p - q) * F.W (r + s) * F.W r =
      -(F.W (q + r + s) * F.W (q - r) * F.W (p + s) * F.W p +
        F.W (r + p + s) * F.W (r - p) * F.W (q + s) * F.W q) := by
    linear_combination F.law p q r s
  rw [← hi] at ht
  exact (hd.by_pivot h₁ (he.by_pivot h₂ (hf.by_pivot h₃ ht))).mono
    (by have := cap_step hmn; omega)

end ValidPair
end ValidPairSec

/-! ## Section 3: Explicit Computable Recursion for `axis`, `row`, `pair`, `block`, `denomCommon` -/

section ComputableRecursion

variable {ι R : Type*} [CommRing R]

/-- Base cases `W(k • e)` for `0 ≤ k ≤ 4`. -/
def bpAxisSmall (rd : RingData ι R) (k : ℕ) : BddPair R :=
  match k with
  | 0 => bpZero
  | 1 => bpOne
  | 2 => bpPoly rd.a
  | 3 => bpPoly (rd.s * rd.a ^ 2)
  | _ => bpPoly (rd.a ^ 4 * (rd.r * rd.s - rd.a))

/-- `W(k • e)` for `k : ℕ` by strong halving recursion mirroring `Anchor.axis_pos`. -/
def bpAxisNat (rd : RingData ι R) (k : ℕ) : BddPair R :=
  if h4 : k ≤ 4 then
    bpAxisSmall rd k
  else
    let i := k / 2 + 1
    let j := k - i
    bpPairStep (bpAxisNat rd (i - j))
      (bpAxisNat rd i) (bpAxisNat rd (i + 1)) (bpAxisNat rd (i - 1))
      (bpAxisNat rd j) (bpAxisNat rd (j + 1)) (bpAxisNat rd (j - 1))
termination_by k
decreasing_by all_goals omega

/-- `W(k • e)` for any `k : ℤ`. -/
def bpAxis (rd : RingData ι R) (k : ℤ) : BddPair R :=
  if 0 ≤ k then bpAxisNat rd k.toNat else bpNeg (bpAxisNat rd (-k).toNat)

/-- Base cases `W(axis i + k • e)` for `|k| ≤ 2` (`i ≠ o`). -/
def bpAxisRowBase (rd : RingData ι R) (i : ι) (k : ℤ) : BddPair R :=
  if k = -2 then bpPoly (rd.a * (-rd.y i - rd.r * rd.X i - rd.a))
  else if k = -1 then bpPoly (-rd.X i)
  else if k = 0 then bpOne
  else if k = 1 then bpOne
  else (rd.X i ^ 2, rd.a * rd.y i)

/-- Signed base row `W(s • axis i + k • e)` for `s ∈ {1, -1}` (`pos : Bool`) and `|k| ≤ 2`. -/
def bpSignedRowBase (rd : RingData ι R) (i : ι) (pos : Bool) (k : ℤ) : BddPair R :=
  if pos then bpAxisRowBase rd i k else bpNeg (bpAxisRowBase rd i (-k))

/-- `W(s • axis i + k • e)` for any `k : ℤ`, mirroring `Height.by_row`. -/
def bpRow (rd : RingData ι R) (i : ι) (pos : Bool) (k : ℤ) : BddPair R :=
  if h2 : k.natAbs ≤ 2 then
    bpSignedRowBase rd i pos k
  else
    let a := if k < 0 then (k + 1) / 2 else k / 2
    let b := k - a
    bpPairStep (bpSignedRowBase rd i pos (a - b))
      (bpRow rd i pos a) (bpRow rd i pos (a + 1)) (bpRow rd i pos (a - 1))
      (bpAxis rd b) (bpAxis rd (b + 1)) (bpAxis rd (b - 1))
termination_by k.natAbs
decreasing_by all_goals split_ifs <;> omega

/-- Cross pair `W(s₁ • axis i - s₂ • axis j)` for `i ≠ j`, mirroring `Positions.signed`. -/
def bpCross (rd : RingData ι R) (i j : ι) (pos₁ pos₂ : Bool) : BddPair R :=
  match pos₁, pos₂ with
  | true, true => bpPoly (rd.X j - rd.X i)
  | true, false => bpOne
  | false, true => bpNeg bpOne
  | false, false => bpPoly (rd.X i - rd.X j)

/-- `W(s₁ • axis i + s₂ • axis j + k • e)` for `i ≠ j`, mirroring `Height.by_pair`. -/
def bpPair (rd : RingData ι R) (i j : ι) (pos₁ pos₂ : Bool) (k : ℤ) : BddPair R :=
  let a := k / 2
  let l := k % 2
  bpWardStep (bpCross rd i j pos₁ pos₂) (bpAxis rd (l + 1)) bpOne
    (bpRow rd j pos₂ (a + 1 + l)) (bpRow rd j pos₂ (a - 1))
    (bpRow rd i pos₁ (a + l)) (bpRow rd i pos₁ a)
    (bpRow rd i pos₁ (a + 1 + l)) (bpNeg (bpRow rd i pos₁ (a - 1)))
    (bpRow rd j pos₂ (a + l)) (bpRow rd j pos₂ a)

/-- Convert a list of signed indices `List (ι × Bool)` plus anchor shift `k : ℤ` to `ι → ℤ`. -/
def signedVec [DecidableEq ι] (o : ι) (l : List (ι × Bool)) (k : ℤ) : ι → ℤ :=
  (l.map fun p => (if p.2 then (1 : ℤ) else -1) • axis p.1).sum + k • axis o

/-- `W(signedVec o l k)` mirroring `Height.block`, using destination-only oracle `nz`
for `select_pivot`! -/
def bpBlock [DecidableEq ι] (rd : RingData ι R) (o : ι) (nz : (ι → ℤ) → Bool)
    (l : List (ι × Bool)) (k : ℤ) : BddPair R :=
  match l with
  | [] => bpAxis rd k
  | [(i, p)] => bpRow rd i p k
  | [(i, p₁), (j, p₂)] => bpPair rd i j p₁ p₂ k
  | (i, p₁) :: (j, p₂) :: rest =>
    let sVec := signedVec o rest k
    let t : ℤ := if nz (axis o - sVec) then 1 else 2
    let hd := bpCross rd i j p₁ p₂
    let he := bpAxis rd t
    let hf := bpNeg (bpBlock rd o nz rest (k - t))
    let ha := bpRow rd j p₂ t
    let hb := bpBlock rd o nz ((j, p₂) :: rest) (k - t)
    let hc := bpBlock rd o nz ((i, p₁) :: rest) k
    let hd' := bpRow rd i p₁ 0
    let hu := bpRow rd i p₁ t
    let hv := bpNeg (bpBlock rd o nz ((i, p₁) :: rest) (k - t))
    let hw := bpBlock rd o nz ((j, p₂) :: rest) k
    let hx := bpRow rd j p₂ 0
    bpWardStep hd he hf ha hb hc hd' hu hv hw hx
termination_by l.length

/-- Extract the sorted list of signed nonzero off-anchor entries of `v : ι → ℤ`
(with `|v i| ≤ 1` for `i ≠ o`) from a fixed listing `axes : List ι`. -/
def supportList [DecidableEq ι] (o : ι) (axes : List ι) (v : ι → ℤ) : List (ι × Bool) :=
  axes.filterMap fun i =>
    if i ≠ o ∧ v i ≠ 0 then some (i, decide (0 < v i)) else none

/-- Computable `BddPair` for a short vector `v ∈ shorts o`. -/
def bpShort [DecidableEq ι] (rd : RingData ι R) (o : ι) (axes : List ι)
    (nz : (ι → ℤ) → Bool) (v : ι → ℤ) : BddPair R :=
  bpBlock rd o nz (supportList o axes v) (v o)

/-- `atom_pair` denominator factor for a single short vector `v`. -/
def bpAtomDen [DecidableEq ι] (rd : RingData ι R) (o : ι) (axes : List ι)
    (nz : (ι → ℤ) → Bool) (v : ι → ℤ) : R :=
  let p := bpShort rd o axes nz v
  if nz v then p.1 * p.2 else p.1

/-- Explicit RingHom-natural common denominator `D₀ = ∏_{v ∈ shorts o} atomDen(v)`! -/
def denomCommon [Fintype ι] [DecidableEq ι] (rd : RingData ι R) (o : ι) (axes : List ι)
    (nz : (ι → ℤ) → Bool) : R :=
  ∏ v ∈ QuotientHalve.shorts o, bpAtomDen rd o axes nz v

/-! ### RingHom Naturality Lemmas -/

section Naturality

variable {R' : Type*} [CommRing R'] (φ : R →+* R')

lemma bpAxisSmall_map (rd : RingData ι R) (k : ℕ) :
    (bpAxisSmall rd k).map φ = bpAxisSmall (rd.map φ) k := by
  cases k with
  | zero => simp [bpAxisSmall]
  | succ k => cases k with
    | zero => simp [bpAxisSmall]
    | succ k => cases k with
      | zero => simp [bpAxisSmall, RingData.map]
      | succ k => cases k with
        | zero => simp [bpAxisSmall, RingData.map]
        | succ k => simp [bpAxisSmall, RingData.map]

lemma bpAxisNat_map (rd : RingData ι R) (k : ℕ) :
    (bpAxisNat rd k).map φ = bpAxisNat (rd.map φ) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    unfold bpAxisNat
    split_ifs with h4
    · exact bpAxisSmall_map φ rd k
    · simp only [bpPairStep_map]
      rw [ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega),
        ih _ (by omega), ih _ (by omega), ih _ (by omega)]

lemma bpAxis_map (rd : RingData ι R) (k : ℤ) :
    (bpAxis rd k).map φ = bpAxis (rd.map φ) k := by
  unfold bpAxis
  split_ifs
  · exact bpAxisNat_map φ rd _
  · rw [bpNeg_map, bpAxisNat_map]

lemma bpAxisRowBase_map (rd : RingData ι R) (i : ι) (k : ℤ) :
    (bpAxisRowBase rd i k).map φ = bpAxisRowBase (rd.map φ) i k := by
  unfold bpAxisRowBase
  split_ifs <;> simp [bpPoly, bpOne, BddPair.map, RingData.map]

lemma bpSignedRowBase_map (rd : RingData ι R) (i : ι) (pos : Bool) (k : ℤ) :
    (bpSignedRowBase rd i pos k).map φ = bpSignedRowBase (rd.map φ) i pos k := by
  unfold bpSignedRowBase
  split_ifs
  · exact bpAxisRowBase_map φ rd i k
  · rw [bpNeg_map, bpAxisRowBase_map]

lemma bpRow_map (rd : RingData ι R) (i : ι) (pos : Bool) (k : ℤ) :
    (bpRow rd i pos k).map φ = bpRow (rd.map φ) i pos k := by
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    unfold bpRow
    by_cases h2 : k.natAbs ≤ 2
    · rw [dif_pos h2, dif_pos h2]; exact bpSignedRowBase_map φ rd i pos k
    · rw [dif_neg h2, dif_neg h2]
      simp only [bpPairStep_map, bpSignedRowBase_map, bpAxis_map]
      have ha1 : (if k < 0 then (k + 1) / 2 else k / 2).natAbs < n := by split_ifs <;> omega
      have ha2 : ((if k < 0 then (k + 1) / 2 else k / 2) + 1).natAbs < n := by split_ifs <;> omega
      have ha3 : ((if k < 0 then (k + 1) / 2 else k / 2) - 1).natAbs < n := by split_ifs <;> omega
      rw [ih _ ha1 _ rfl, ih _ ha2 _ rfl, ih _ ha3 _ rfl]

lemma bpCross_map (rd : RingData ι R) (i j : ι) (p₁ p₂ : Bool) :
    (bpCross rd i j p₁ p₂).map φ = bpCross (rd.map φ) i j p₁ p₂ := by
  cases p₁ <;> cases p₂ <;> simp [bpCross, RingData.map]

lemma bpPair_map (rd : RingData ι R) (i j : ι) (p₁ p₂ : Bool) (k : ℤ) :
    (bpPair rd i j p₁ p₂ k).map φ = bpPair (rd.map φ) i j p₁ p₂ k := by
  unfold bpPair
  simp only [bpWardStep_map, bpCross_map, bpAxis_map, bpOne_map, bpRow_map, bpNeg_map]

lemma bpBlock_map [DecidableEq ι] (rd : RingData ι R) (o : ι) (nz : (ι → ℤ) → Bool)
    (l : List (ι × Bool)) (k : ℤ) :
    (bpBlock rd o nz l k).map φ = bpBlock (rd.map φ) o nz l k := by
  induction hn : l.length using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    match l with
    | [] => simp [bpBlock, bpAxis_map]
    | [(i, p)] => simp [bpBlock, bpRow_map]
    | [(i, p₁), (j, p₂)] => simp [bpBlock, bpPair_map]
    | (i, p₁) :: (j, p₂) :: r₀ :: rest' =>
      set rest := r₀ :: rest'
      set t : ℤ := if nz (axis o - signedVec o rest k) then 1 else 2
      have hL : bpBlock rd o nz ((i, p₁) :: (j, p₂) :: rest) k =
          bpWardStep (bpCross rd i j p₁ p₂) (bpAxis rd t)
            (bpNeg (bpBlock rd o nz rest (k - t))) (bpRow rd j p₂ t)
            (bpBlock rd o nz ((j, p₂) :: rest) (k - t)) (bpBlock rd o nz ((i, p₁) :: rest) k)
            (bpRow rd i p₁ 0) (bpRow rd i p₁ t)
            (bpNeg (bpBlock rd o nz ((i, p₁) :: rest) (k - t)))
            (bpBlock rd o nz ((j, p₂) :: rest) k) (bpRow rd j p₂ 0) := by
        dsimp only [rest, t]; rw [bpBlock]; simp
      have hR : bpBlock (rd.map φ) o nz ((i, p₁) :: (j, p₂) :: rest) k =
          bpWardStep (bpCross (rd.map φ) i j p₁ p₂) (bpAxis (rd.map φ) t)
            (bpNeg (bpBlock (rd.map φ) o nz rest (k - t))) (bpRow (rd.map φ) j p₂ t)
            (bpBlock (rd.map φ) o nz ((j, p₂) :: rest) (k - t)) (bpBlock (rd.map φ) o nz ((i, p₁) :: rest) k)
            (bpRow (rd.map φ) i p₁ 0) (bpRow (rd.map φ) i p₁ t)
            (bpNeg (bpBlock (rd.map φ) o nz ((i, p₁) :: rest) (k - t)))
            (bpBlock (rd.map φ) o nz ((j, p₂) :: rest) k) (bpRow (rd.map φ) j p₂ 0) := by
        dsimp only [rest, t]; rw [bpBlock]; simp
      have hlen_n : n = rest.length + 2 := by
        have : ((i, p₁) :: (j, p₂) :: rest).length = rest.length + 2 := by simp
        omega
      rw [hL, hR]
      simp only [bpWardStep_map, bpCross_map, bpAxis_map, bpNeg_map, bpRow_map]
      have h1 : (bpBlock rd o nz rest (k - t)).map φ = bpBlock (rd.map φ) o nz rest (k - t) :=
        ih rest.length (by omega) rest (k - t) rfl
      have h2 : (bpBlock rd o nz ((j, p₂) :: rest) (k - t)).map φ =
          bpBlock (rd.map φ) o nz ((j, p₂) :: rest) (k - t) :=
        ih ((j, p₂) :: rest).length (by simp only [List.length_cons]; omega) _ _ rfl
      have h3 : (bpBlock rd o nz ((i, p₁) :: rest) k).map φ =
          bpBlock (rd.map φ) o nz ((i, p₁) :: rest) k :=
        ih ((i, p₁) :: rest).length (by simp only [List.length_cons]; omega) _ _ rfl
      have h4 : (bpBlock rd o nz ((i, p₁) :: rest) (k - t)).map φ =
          bpBlock (rd.map φ) o nz ((i, p₁) :: rest) (k - t) :=
        ih ((i, p₁) :: rest).length (by simp only [List.length_cons]; omega) _ _ rfl
      have h5 : (bpBlock rd o nz ((j, p₂) :: rest) k).map φ =
          bpBlock (rd.map φ) o nz ((j, p₂) :: rest) k :=
        ih ((j, p₂) :: rest).length (by simp only [List.length_cons]; omega) _ _ rfl
      rw [h1, h2, h3, h4, h5]

lemma bpShort_map [DecidableEq ι] (rd : RingData ι R) (o : ι) (axes : List ι)
    (nz : (ι → ℤ) → Bool) (v : ι → ℤ) :
    (bpShort rd o axes nz v).map φ = bpShort (rd.map φ) o axes nz v :=
  bpBlock_map φ rd o nz _ _

lemma bpAtomDen_map [DecidableEq ι] (rd : RingData ι R) (o : ι) (axes : List ι)
    (nz : (ι → ℤ) → Bool) (v : ι → ℤ) :
    φ (bpAtomDen rd o axes nz v) = bpAtomDen (rd.map φ) o axes nz v := by
  unfold bpAtomDen
  have h := bpShort_map φ rd o axes nz v
  have h1 : φ (bpShort rd o axes nz v).1 = (bpShort (rd.map φ) o axes nz v).1 :=
    congrArg Prod.fst h
  have h2 : φ (bpShort rd o axes nz v).2 = (bpShort (rd.map φ) o axes nz v).2 :=
    congrArg Prod.snd h
  split_ifs
  · rw [map_mul, h1, h2]
  · exact h1

/-- **RingHom Naturality of `denomCommon`**: commuting with `dst`, `branch ε`, and `cut K`! -/
theorem denomCommon_map [Fintype ι] [DecidableEq ι] (rd : RingData ι R) (o : ι)
    (axes : List ι) (nz : (ι → ℤ) → Bool) :
    φ (denomCommon rd o axes nz) = denomCommon (rd.map φ) o axes nz := by
  unfold denomCommon
  rw [map_prod]
  exact Finset.prod_congr rfl fun v _ => bpAtomDen_map φ rd o axes nz v

end Naturality

end ComputableRecursion

/-! ## Section 4: Correctness of `denomCommon` on `ECSolve.Family.Data` -/

section Correctness

variable {ι K : Type*} [Field K] [LinearOrder ι] [Fintype ι] (T : Family.Data ι K)

/-- Canonical `RingData` extracted from `T : Family.Data ι K` in `Project.Ring ι K`. -/
noncomputable def familyRingData : RingData ι (Project.Ring ι K) where
  a := T.frame.a
  r := T.frame.r
  s := T.frame.s
  X := T.X
  y := T.vars.y

/-- Destination `RingData` in `K`. -/
def destRingData : RingData ι K where
  a := T.F.a
  r := T.F.r
  s := T.F.s
  X := T.x
  y := T.y₀

/-- Destination `RingData` equals `(familyRingData T).map (Family.Data.dst ι K)`. -/
theorem destRingData_eq :
    destRingData T = (familyRingData T).map (Family.Data.dst ι K) := rfl

/-- Branch `ε` `RingData` in `PowerSeries K`. -/
noncomputable def branchRingData (ε : ι → Bool) : RingData ι (PowerSeries K) where
  a := (T.frame.a).2 ε
  r := (T.frame.r).2 ε
  s := (T.frame.s).2 ε
  X := fun i => (T.X i).2 ε
  y := fun i => T.Y i (ε i)

theorem branchRingData_eq (ε : ι → Bool) :
    branchRingData T ε = (familyRingData T).map
      ((Pi.evalRingHom (fun _ : ι → Bool => PowerSeries K) ε).comp (RingHom.snd _ _)) := rfl

section Proofs

variable {T} (H : T.Positions)
include H

omit H in
private lemma bpAxisSmall_valid {k : ℕ} (hk : k ≤ 4) :
    ValidPair T.vars (Family.Data.dst ι K) 16 (T.frame.W ((k : ℤ) • T.frame.e))
      (bpAxisSmall (familyRingData T) k) := by
  have ha := T.poly_a
  have hr := T.poly_r
  have hs := T.poly_s
  match k with
  | 0 =>
    rw [Nat.cast_zero, zero_zsmul, T.frame.origin]; exact ValidPair.zero
  | 1 =>
    rw [Nat.cast_one, one_zsmul, T.frame.one]; exact ValidPair.one
  | 2 =>
    rw [Nat.cast_ofNat, show (2 : ℤ) • T.frame.e = T.frame.e + T.frame.e by abel, T.frame.two]
    exact ValidPair.poly (ha.mono (by decide))
  | 3 =>
    rw [Nat.cast_ofNat, show (3 : ℤ) • T.frame.e = T.frame.e + T.frame.e + T.frame.e by abel,
      T.frame.three]
    exact ValidPair.poly ((hs.mul (ha.pow 2)).mono (by decide))
  | 4 =>
    rw [Nat.cast_ofNat,
      show (4 : ℤ) • T.frame.e = T.frame.e + T.frame.e + T.frame.e + T.frame.e by abel,
      T.frame.four]
    exact ValidPair.poly (((ha.pow 4).mul ((hr.mul hs).sub (ha.mono (by decide)))).mono (by decide))

omit H in
private lemma bpAxisNat_valid (k : ℕ) :
    ValidPair T.vars (Family.Data.dst ι K) (cap k) (T.frame.W ((k : ℤ) • T.frame.e))
      (bpAxisNat (familyRingData T) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    unfold bpAxisNat
    split_ifs with h4
    · exact (bpAxisSmall_valid h4).mono cap_zero
    · set i := k / 2 + 1
      set j := k - i
      have ht : (i : ℤ) + (j : ℤ) = (k : ℤ) := by omega
      have hd : i - j = 1 ∨ i - j = 2 := by omega
      have step : ∀ l < k, ValidPair T.vars (Family.Data.dst ι K) (cap (k - 1))
          (T.frame.W ((l : ℤ) • T.frame.e)) (bpAxisNat (familyRingData T) l) :=
        fun l hl => (ih l hl).mono (cap_mono (by omega))
      have hp : Family.Data.dst ι K (T.frame.W (((i : ℤ) - (j : ℤ)) • T.frame.e)) ≠ 0 := by
        rcases hd with h1 | h2
        · rw [show (i : ℤ) - (j : ℤ) = 1 by omega, one_zsmul, T.frame.one, map_one]
          exact one_ne_zero
        · rw [show (i : ℤ) - (j : ℤ) = 2 by omega,
            show (2 : ℤ) • T.frame.e = T.frame.e + T.frame.e by abel, T.frame.two]
          exact T.F.ha
      have hcast_ij : ((i - j : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := by omega
      have hcast_i1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
      have hcast_im1 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      have hcast_j1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
      have hcast_jm1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      have hsub_ij : (i : ℤ) • T.frame.e - (j : ℤ) • T.frame.e = ((i - j : ℕ) : ℤ) • T.frame.e := by
        rw [hcast_ij, sub_zsmul]; abel
      rw [← ht, add_zsmul]
      apply ValidPair.pair_step (m := k - 1) (by omega)
      · rw [hsub_ij, hcast_ij]; exact hp
      · rw [hsub_ij]; exact step (i - j) (by omega)
      · exact step i (by omega)
      · rw [show (i : ℤ) • T.frame.e + T.frame.e = ((i + 1 : ℕ) : ℤ) • T.frame.e by
          rw [hcast_i1, add_zsmul, one_zsmul]]
        exact step (i + 1) (by omega)
      · rw [show (i : ℤ) • T.frame.e - T.frame.e = ((i - 1 : ℕ) : ℤ) • T.frame.e by
          rw [hcast_im1, sub_zsmul, one_zsmul]; abel]
        exact step (i - 1) (by omega)
      · exact step j (by omega)
      · rw [show (j : ℤ) • T.frame.e + T.frame.e = ((j + 1 : ℕ) : ℤ) • T.frame.e by
          rw [hcast_j1, add_zsmul, one_zsmul]]
        exact step (j + 1) (by omega)
      · rw [show (j : ℤ) • T.frame.e - T.frame.e = ((j - 1 : ℕ) : ℤ) • T.frame.e by
          rw [hcast_jm1, sub_zsmul, one_zsmul]; abel]
        exact step (j - 1) (by omega)

omit H in
private lemma bpAxis_valid (k : ℤ) :
    ValidPair T.vars (Family.Data.dst ι K) (cap k.natAbs) (T.frame.W (k • T.frame.e))
      (bpAxis (familyRingData T) k) := by
  unfold bpAxis
  split_ifs with h0
  · have hkn : k.toNat = k.natAbs := by omega
    have hkc : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg h0
    rw [← hkn]
    simpa only [hkc] using bpAxisNat_valid (T := T) k.toNat
  · have hkn : (-k).toNat = k.natAbs := by omega
    have hkc : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hneg : T.frame.W (k • T.frame.e) = -(T.frame.W ((((-k).toNat : ℕ) : ℤ) • T.frame.e)) := by
      rw [hkc, neg_zsmul, T.frame.odd, neg_neg]
    rw [← hkn, hneg]
    exact (bpAxisNat_valid (T := T) (-k).toNat).neg

private lemma bpAxisRowBase_valid {i : ι} (hi : i ≠ T.o) {k : ℤ} (hk : k.natAbs ≤ 2) :
    ValidPair T.vars (Family.Data.dst ι K) 16 (T.frame.W (axis i + k • T.frame.e))
      (bpAxisRowBase (familyRingData T) i k) := by
  have hm := T.marked hi
  have hp := T.safe_x H.distinct hi
  have hy : Poly T.vars 2 (T.vars.y i) := Poly.ord i
  rcases (show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl | rfl | rfl
  · simp only [bpAxisRowBase, ↓reduceIte]
    rw [show axis i + (-2 : ℤ) • T.frame.e = axis i - T.frame.e - T.frame.e by abel, T.minus_two hi]
    have t := (hy.neg.sub (T.poly_r.mul (T.poly_x i))).sub (T.poly_a.mono (by decide))
    exact ValidPair.poly ((T.poly_a.mul t).mono (by decide))
  · simp only [bpAxisRowBase, Int.reduceNeg, show (-1 : ℤ) ≠ -2 by decide, ↓reduceIte]
    rw [show axis i + (-1 : ℤ) • T.frame.e = axis i - T.frame.e by abel, hm.minus]
    exact ValidPair.poly ((T.poly_x i).neg.mono (by decide))
  · simp only [bpAxisRowBase, Int.reduceNeg, show (0 : ℤ) ≠ -2 by decide,
      show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
    rw [zero_zsmul, add_zero, hm.1]
    exact ValidPair.one
  · simp only [bpAxisRowBase, Int.reduceNeg, show (1 : ℤ) ≠ -2 by decide,
      show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
    rw [one_zsmul, hm.2.1]
    exact ValidPair.one
  · simp only [bpAxisRowBase, Int.reduceNeg, show (2 : ℤ) ≠ -2 by decide,
      show (2 : ℤ) ≠ -1 by decide, show (2 : ℤ) ≠ 0 by decide,
      show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
    rw [show axis i + (2 : ℤ) • T.frame.e = axis i + T.frame.e + T.frame.e by abel]
    refine ⟨?_, ((T.poly_x i).pow 2).mono (by decide), (T.poly_a.mul hy).mono (by decide), ?_⟩
    · change Family.Data.dst ι K (T.X i ^ 2) ≠ 0
      rw [map_pow]; exact pow_ne_zero 2 hp
    · change T.frame.a * T.vars.y i = T.X i ^ 2 * T.frame.W (axis i + T.frame.e + T.frame.e)
      exact hm.plus_two.symm.trans (mul_comm _ _)

private lemma bpSignedRowBase_valid {i : ι} (hi : i ≠ T.o) (pos : Bool) {k : ℤ}
    (hk : k.natAbs ≤ 2) :
    ValidPair T.vars (Family.Data.dst ι K) 16
      (T.frame.W ((if pos then (1 : ℤ) else -1) • axis i + k • T.frame.e))
      (bpSignedRowBase (familyRingData T) i pos k) := by
  cases pos
  · simp only [bpSignedRowBase, Bool.false_eq_true, ↓reduceIte, neg_zsmul, one_zsmul]
    rw [show -axis i + k • T.frame.e = -(axis i + (-k) • T.frame.e) by rw [neg_zsmul]; abel,
      T.frame.odd]
    exact (bpAxisRowBase_valid H hi (by omega)).neg
  · simp only [bpSignedRowBase, ↓reduceIte, one_zsmul]
    exact bpAxisRowBase_valid H hi hk

private lemma signed_row_nz {i : ι} (hi : i ≠ T.o) (pos : Bool) {k : ℤ} (hk : k.natAbs ≤ 1) :
    Family.Data.dst ι K (T.frame.W ((if pos then (1 : ℤ) else -1) • axis i + k • T.frame.e)) ≠ 0 := by
  have hrow := T.axis_row H.distinct hi
  cases pos
  · simpa only [Bool.false_eq_true, ↓reduceIte, neg_zsmul, one_zsmul] using hrow.neg.nz k hk
  · simpa only [↓reduceIte, one_zsmul] using hrow.nz k hk

private lemma bpRow_valid {i : ι} (hi : i ≠ T.o) (pos : Bool) (k : ℤ) :
    ValidPair T.vars (Family.Data.dst ι K) (cap (k.natAbs + 1))
      (T.frame.W ((if pos then (1 : ℤ) else -1) • axis i + k • T.frame.e))
      (bpRow (familyRingData T) i pos k) := by
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    unfold bpRow
    by_cases h2 : k.natAbs ≤ 2
    · rw [dif_pos h2]
      exact (bpSignedRowBase_valid H hi pos h2).mono cap_zero
    · rw [dif_neg h2]
      set u : ι → ℤ := (if pos then (1 : ℤ) else -1) • axis i
      set a := if k < 0 then (k + 1) / 2 else k / 2
      set b := k - a
      have hi' : (a - b).natAbs ≤ 1 ∧ a.natAbs < n ∧ (a + 1).natAbs < n ∧ (a - 1).natAbs < n ∧
          b.natAbs ≤ n ∧ (b + 1).natAbs ≤ n ∧ (b - 1).natAbs ≤ n := by
        dsimp only [b, a]; split_ifs <;> omega
      obtain ⟨hd, ha0, ha1, ha2, hb0, hb1, hb2⟩ := hi'
      have sub_row : ∀ l : ℤ, l.natAbs < n →
          ValidPair T.vars (Family.Data.dst ι K) (cap n) (T.frame.W (u + l • T.frame.e))
            (bpRow (familyRingData T) i pos l) :=
        fun l hl => (ih l.natAbs hl l rfl).mono (cap_mono (by omega))
      rw [show (if pos then (1 : ℤ) else -1) • axis i + k • T.frame.e =
          (u + a • T.frame.e) + b • T.frame.e by
        dsimp only [u]; rw [add_assoc, ← add_zsmul, show a + b = k by dsimp only [b]; omega]]
      have he : u + a • T.frame.e - b • T.frame.e = u + (a - b) • T.frame.e := by
        rw [sub_zsmul T.frame.e a b]; abel
      apply ValidPair.pair_step (m := n) (Nat.lt_succ_self n)
      · rw [he]; exact signed_row_nz H hi pos hd
      · rw [he]; exact (bpSignedRowBase_valid H hi pos (by omega)).mono cap_zero
      · exact sub_row a ha0
      · rw [shift_plus]; exact sub_row (a + 1) ha1
      · rw [shift_minus]; exact sub_row (a - 1) ha2
      · exact (bpAxis_valid (T := T) b).mono (cap_mono hb0)
      · rw [show b • T.frame.e + T.frame.e = (b + 1) • T.frame.e by rw [add_zsmul, one_zsmul]]
        exact (bpAxis_valid (T := T) (b + 1)).mono (cap_mono hb1)
      · rw [show b • T.frame.e - T.frame.e = (b - 1) • T.frame.e by
          rw [sub_zsmul T.frame.e b 1, one_zsmul]; abel]
        exact (bpAxis_valid (T := T) (b - 1)).mono (cap_mono hb2)

private lemma bpCross_valid {i j : ι} (hij : i ≠ j) (p₁ p₂ : Bool) :
    Family.Data.dst ι K
      (T.frame.W ((if p₁ then (1 : ℤ) else -1) • axis i -
                  (if p₂ then (1 : ℤ) else -1) • axis j)) ≠ 0 ∧
    ValidPair T.vars (Family.Data.dst ι K) 16
      (T.frame.W ((if p₁ then (1 : ℤ) else -1) • axis i -
                  (if p₂ then (1 : ℤ) else -1) • axis j))
      (bpCross (familyRingData T) i j p₁ p₂) := by
  cases p₁ <;> cases p₂
  · simp only [bpCross, Bool.false_eq_true, ↓reduceIte, neg_zsmul, one_zsmul]
    rw [show -axis i - -axis j = axis j - axis i by abel, H.axis_diff hij.symm]
    exact ⟨by rw [map_sub]; exact sub_ne_zero.mpr (fun he => hij (H.distinct he)),
      ValidPair.poly (((T.poly_x i).sub (T.poly_x j)).mono (by decide))⟩
  · simp only [bpCross, Bool.false_eq_true, ↓reduceIte, neg_zsmul, one_zsmul]
    rw [show -axis i - axis j = -(axis i + axis j) by abel, T.frame.odd, H.axis_pair hij]
    exact ⟨by simp, ValidPair.one.neg⟩
  · simp only [bpCross, Bool.false_eq_true, ↓reduceIte, neg_zsmul, one_zsmul, sub_neg_eq_add,
      H.axis_pair hij]
    exact ⟨by simp, ValidPair.one⟩
  · simp only [bpCross, ↓reduceIte, one_zsmul, H.axis_diff hij]
    exact ⟨by rw [map_sub]; exact sub_ne_zero.mpr (fun he => hij.symm (H.distinct he)),
      ValidPair.poly (((T.poly_x j).sub (T.poly_x i)).mono (by decide))⟩

private lemma bpPair_valid {i j : ι} (hi : i ≠ T.o) (hj : j ≠ T.o) (hij : i ≠ j)
    (p₁ p₂ : Bool) (k : ℤ) :
    ValidPair T.vars (Family.Data.dst ι K) (cap (k.natAbs + 4))
      (T.frame.W ((if p₁ then (1 : ℤ) else -1) • axis i +
                  (if p₂ then (1 : ℤ) else -1) • axis j + k • T.frame.e))
      (bpPair (familyRingData T) i j p₁ p₂ k) := by
  unfold bpPair
  set u : ι → ℤ := (if p₁ then (1 : ℤ) else -1) • axis i
  set v : ι → ℤ := (if p₂ then (1 : ℤ) else -1) • axis j
  set a := k / 2
  set l := k % 2
  set p := u + a • T.frame.e
  set q := v + a • T.frame.e
  set s := l • T.frame.e
  have Hk : k = a + a + l := by dsimp only [a, l]; omega
  have hl : l = 0 ∨ l = 1 := by dsimp only [l]; omega
  have ht : u + v + k • T.frame.e = p + q + s := by
    dsimp only [p, q, s]; rw [Hk, add_zsmul T.frame.e (a + a) l, add_zsmul T.frame.e a a]; abel
  have hdif : p - q = u - v := by dsimp only [p, q]; abel
  have he : T.frame.e + s = (l + 1) • T.frame.e := by
    dsimp only [s]; rw [add_zsmul, one_zsmul, add_comm]
  have hs : Family.Data.dst ι K (T.frame.W (T.frame.e + s)) ≠ 0 := by
    rw [he]
    rcases hl with hl | hl
    · rw [hl, zero_add, one_zsmul, T.frame.one, map_one]; exact one_ne_zero
    · rw [hl, add_zsmul T.frame.e 1 1, one_zsmul, T.frame.two]; exact T.F.ha
  have lo : (a + 1 + l).natAbs ≤ k.natAbs + 2 ∧ (a - 1).natAbs ≤ k.natAbs + 2 ∧
      (a + l).natAbs ≤ k.natAbs + 2 ∧ a.natAbs ≤ k.natAbs + 2 := by dsimp only [a, l]; omega
  obtain ⟨hcr_nz, hcr_vp⟩ := bpCross_valid H hij p₁ p₂
  rw [ht]
  apply ValidPair.ward_step (m := k.natAbs + 3) (r := T.frame.e) (by omega)
  · rw [hdif]; exact hcr_nz
  · exact hs
  · rw [T.frame.one, map_one]; exact one_ne_zero
  · rw [hdif]; exact hcr_vp.mono cap_zero
  · rw [he]; exact (bpAxis_valid (T := T) (l + 1)).mono (cap_mono (by omega))
  · rw [T.frame.one]; exact ValidPair.one
  · change ValidPair _ _ _ (T.frame.W (v + a • T.frame.e + T.frame.e + l • T.frame.e)) _
    rw [shift_plus, add_assoc, ← add_zsmul]
    exact (bpRow_valid H hj p₂ (a + 1 + l)).mono (cap_mono (by omega))
  · dsimp only [q]; rw [shift_minus]
    exact (bpRow_valid H hj p₂ (a - 1)).mono (cap_mono (by omega))
  · dsimp only [p, s]; rw [add_assoc, ← add_zsmul]
    exact (bpRow_valid H hi p₁ (a + l)).mono (cap_mono (by omega))
  · exact (bpRow_valid H hi p₁ a).mono (cap_mono (by omega))
  · rw [add_comm T.frame.e p]; dsimp only [p, s]; rw [shift_plus, add_assoc, ← add_zsmul]
    exact (bpRow_valid H hi p₁ (a + 1 + l)).mono (cap_mono (by omega))
  · rw [← neg_sub p T.frame.e, T.frame.odd]; dsimp only [p]; rw [shift_minus]
    exact ((bpRow_valid H hi p₁ (a - 1)).mono (cap_mono (by omega))).neg
  · dsimp only [q, s]; rw [add_assoc, ← add_zsmul]
    exact (bpRow_valid H hj p₂ (a + l)).mono (cap_mono (by omega))
  · exact (bpRow_valid H hj p₂ a).mono (cap_mono (by omega))

private lemma bpBlock_valid (nz : (ι → ℤ) → Bool)
    (hnz : ∀ v, nz v = true ↔ T.F.W v ≠ 0)
    (l : List (ι × Bool)) (hno : ∀ p ∈ l, p.1 ≠ T.o)
    (hnodup : (l.map Prod.fst).Nodup) (k : ℤ) :
    ValidPair T.vars (Family.Data.dst ι K) (cap (4 * l.length + k.natAbs))
      (T.frame.W (signedVec T.o l k))
      (bpBlock (familyRingData T) T.o nz l k) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    match l with
    | [] =>
      rw [← hn]
      simp only [bpBlock, signedVec, List.map_nil, List.sum_nil, zero_add, List.length_nil,
        mul_zero, ← T.frame_e]
      exact bpAxis_valid (T := T) k
    | [(i, p)] =>
      rw [← hn]
      have hi : i ≠ T.o := hno (i, p) (by simp)
      simp only [bpBlock, signedVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.length_singleton, ← T.frame_e]
      exact (bpRow_valid H hi p k).mono (cap_mono (by omega))
    | [(i, p₁), (j, p₂)] =>
      rw [← hn]
      have hi : i ≠ T.o := hno (i, p₁) (by simp)
      have hj : j ≠ T.o := hno (j, p₂) (by simp)
      have hij : i ≠ j := by simpa using hnodup
      simp only [bpBlock, signedVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, List.length_cons, List.length_nil, ← T.frame_e]
      exact (bpPair_valid H hi hj hij p₁ p₂ k).mono (cap_mono (by omega))
    | (i, p₁) :: (j, p₂) :: r₀ :: rest' =>
      rw [← hn]
      set rest := r₀ :: rest'
      have hi : i ≠ T.o := hno (i, p₁) (by simp)
      have hj : j ≠ T.o := hno (j, p₂) (by simp)
      have hij : i ≠ j := by
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
        exact hnodup.1.1
      have hno_rest : ∀ q ∈ rest, q.1 ≠ T.o := fun q hq => hno q (by simp [hq])
      have hno_i : ∀ q ∈ (i, p₁) :: rest, q.1 ≠ T.o := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'; exact hi; exact hno_rest q hq'
      have hno_j : ∀ q ∈ (j, p₂) :: rest, q.1 ≠ T.o := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'; exact hj; exact hno_rest q hq'
      have hnd_rest : (rest.map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons] at hnodup
        exact hnodup.2.2
      have hnd_i : (((i, p₁) :: rest).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup ⊢
        exact ⟨hnodup.1.2, hnodup.2.2⟩
      have hnd_j : (((j, p₂) :: rest).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons] at hnodup ⊢
        exact hnodup.2
      set sVec := signedVec T.o rest k
      set t : ℤ := if nz (axis T.o - sVec) then 1 else 2
      have ht_val : t = 1 ∨ t = 2 := by dsimp only [t]; split_ifs <;> simp
      have hden_nz : Family.Data.dst ι K (T.frame.W (t • T.frame.e - sVec)) ≠ 0 := by
        change T.F.W (t • axis T.o - sVec) ≠ 0
        dsimp only [t]
        split_ifs with h1
        · rw [one_zsmul]; exact (hnz _).mp h1
        · have h1' : T.F.W (axis T.o - sVec) = 0 := by
            by_contra hne
            exact h1 ((hnz _).mpr hne)
          rcases H.escape (axis T.o - sVec) with ha | hb
          · exact (ha h1').elim
          · rwa [show (2 : ℤ) • axis T.o - sVec = axis T.o - sVec + axis T.o by abel]
      set p := (if p₁ then (1 : ℤ) else -1) • axis i
      set q := (if p₂ then (1 : ℤ) else -1) • axis j
      set r := t • T.frame.e - sVec
      have h₁ : r + sVec = t • T.frame.e := sub_add_cancel _ _
      have h₂ : Family.Data.dst ι K (T.frame.W (t • T.frame.e)) ≠ 0 := by
        rcases ht_val with ht1 | ht2
        · rw [ht1, one_zsmul, T.frame.one, map_one]; exact one_ne_zero
        · rw [ht2, show (2 : ℤ) • T.frame.e = T.frame.e + T.frame.e by abel, T.frame.two]
          exact T.F.ha
      have h₃ : r = -signedVec T.o rest (k - t) := by
        dsimp only [r, sVec, signedVec]
        rw [T.frame_e, sub_zsmul]; abel
      have h₄_p : p - r = signedVec T.o ((i, p₁) :: rest) (k - t) := by
        rw [h₃]; dsimp only [p, signedVec]; simp only [List.map_cons, List.sum_cons]; abel
      have h₄_q : q - r = signedVec T.o ((j, p₂) :: rest) (k - t) := by
        rw [h₃]; dsimp only [q, signedVec]; simp only [List.map_cons, List.sum_cons]; abel
      have hp_s : p + sVec = signedVec T.o ((i, p₁) :: rest) k := by
        dsimp only [p, sVec, signedVec]; simp only [List.map_cons, List.sum_cons]; abel
      have hq_s : q + sVec = signedVec T.o ((j, p₂) :: rest) k := by
        dsimp only [q, sVec, signedVec]; simp only [List.map_cons, List.sum_cons]; abel
      have hgoal_vec : signedVec T.o ((i, p₁) :: (j, p₂) :: rest) k = p + q + sVec := by
        dsimp only [p, q, sVec, signedVec]; simp only [List.map_cons, List.sum_cons]; abel
      have hlen_n : n = rest.length + 2 := by
        have : ((i, p₁) :: (j, p₂) :: rest).length = rest.length + 2 := by simp
        omega
      set m := 4 * (rest.length + 1) + k.natAbs + 2
      have hm_lt : m < 4 * ((i, p₁) :: (j, p₂) :: rest).length + k.natAbs := by
        dsimp only [m]; simp only [List.length_cons]; omega
      have hkt_le : (k - t).natAbs ≤ k.natAbs + 2 := by
        rcases ht_val with ht1 | ht2 <;> omega
      obtain ⟨hcr_nz, hcr_vp⟩ := bpCross_valid H hij p₁ p₂
      have ih_rest := (ih rest.length (by omega) rest hno_rest hnd_rest (k - t) rfl).mono
        (cap_mono (n := m) (by omega))
      have ih_i_kt := (ih ((i, p₁) :: rest).length (by simp only [List.length_cons]; omega)
        ((i, p₁) :: rest) hno_i hnd_i (k - t) rfl).mono
        (cap_mono (n := m) (by simp only [List.length_cons]; omega))
      have ih_j_kt := (ih ((j, p₂) :: rest).length (by simp only [List.length_cons]; omega)
        ((j, p₂) :: rest) hno_j hnd_j (k - t) rfl).mono
        (cap_mono (n := m) (by simp only [List.length_cons]; omega))
      have ih_i_k := (ih ((i, p₁) :: rest).length (by simp only [List.length_cons]; omega)
        ((i, p₁) :: rest) hno_i hnd_i k rfl).mono
        (cap_mono (n := m) (by simp only [List.length_cons]; omega))
      have ih_j_k := (ih ((j, p₂) :: rest).length (by simp only [List.length_cons]; omega)
        ((j, p₂) :: rest) hno_j hnd_j k rfl).mono
        (cap_mono (n := m) (by simp only [List.length_cons]; omega))
      have hbp : bpBlock (familyRingData T) T.o nz ((i, p₁) :: (j, p₂) :: rest) k =
          bpWardStep (bpCross (familyRingData T) i j p₁ p₂)
            (bpAxis (familyRingData T) t)
            (bpNeg (bpBlock (familyRingData T) T.o nz rest (k - t)))
            (bpRow (familyRingData T) j p₂ t)
            (bpBlock (familyRingData T) T.o nz ((j, p₂) :: rest) (k - t))
            (bpBlock (familyRingData T) T.o nz ((i, p₁) :: rest) k)
            (bpRow (familyRingData T) i p₁ 0)
            (bpRow (familyRingData T) i p₁ t)
            (bpNeg (bpBlock (familyRingData T) T.o nz ((i, p₁) :: rest) (k - t)))
            (bpBlock (familyRingData T) T.o nz ((j, p₂) :: rest) k)
            (bpRow (familyRingData T) j p₂ 0) := by
        dsimp only [rest, t, sVec]; rw [bpBlock]; simp
      rw [hgoal_vec, hbp]
      apply ValidPair.ward_step (m := m) (r := r) hm_lt
      · exact hcr_nz
      · rw [h₁]; exact h₂
      · exact hden_nz
      · exact hcr_vp.mono cap_zero
      · rw [h₁]; exact (bpAxis_valid (T := T) t).mono (cap_mono (by dsimp only [m]; rcases ht_val with ht1 | ht2 <;> omega))
      · rw [h₃, T.frame.odd]; exact ih_rest.neg
      · rw [add_assoc, h₁]
        exact (bpRow_valid H hj p₂ t).mono (cap_mono (by dsimp only [m]; rcases ht_val with ht1 | ht2 <;> omega))
      · rw [h₄_q]; exact ih_j_kt
      · rw [hp_s]; exact ih_i_k
      · simpa only [zero_zsmul, add_zero] using
          (bpRow_valid H hi p₁ 0).mono (cap_mono (by dsimp only [m]; omega))
      · rw [add_comm r, add_assoc, h₁]
        exact (bpRow_valid H hi p₁ t).mono (cap_mono (by dsimp only [m]; rcases ht_val with ht1 | ht2 <;> omega))
      · rw [← neg_sub p r, T.frame.odd, h₄_p]; exact ih_i_kt.neg
      · rw [hq_s]; exact ih_j_k
      · simpa only [zero_zsmul, add_zero] using
          (bpRow_valid H hj p₂ 0).mono (cap_mono (by dsimp only [m]; omega))

/-- For any listing `axes : List ι` covering `Finset.univ` without duplicates,
`bpShort` produces a `ValidPair` of degree `≤ cap (4 * Fintype.card ι + 6)` for every `v ∈ shorts T.o`! -/
theorem bpShort_valid (axes : List ι) (haxes_nd : axes.Nodup)
    (haxes_mem : ∀ i : ι, i ∈ axes)
    (nz : (ι → ℤ) → Bool) (hnz : ∀ v, nz v = true ↔ T.F.W v ≠ 0)
    (v : ι → ℤ) (hv : QuotientHalve.Short T.o v) :
    ValidPair T.vars (Family.Data.dst ι K) (cap (4 * Fintype.card ι + 6))
      (T.frame.W v) (bpShort (familyRingData T) T.o axes nz v) := by
  unfold bpShort
  set l := supportList T.o axes v
  have hno : ∀ p ∈ l, p.1 ≠ T.o := by
    intro p hp
    simp only [l, supportList, List.mem_filterMap] at hp
    obtain ⟨i, _, hi⟩ := hp
    split_ifs at hi with hcond
    · have := Option.some.inj hi; subst this; exact hcond.1
  have hnd : (l.map Prod.fst).Nodup := by
    have hsub : ∀ as : List ι,
        (supportList T.o as v).map Prod.fst = as.filter (fun i => decide (i ≠ T.o ∧ v i ≠ 0)) := by
      intro as
      induction as with
      | nil => simp [supportList]
      | cons a as ih =>
        simp only [supportList, List.filterMap_cons, List.filter_cons] at ih ⊢
        by_cases hc : a ≠ T.o ∧ v a ≠ 0
        · rw [if_pos hc]; simp [hc, ih]
        · rw [if_neg hc]; simp [hc, ih]
    rw [hsub axes]
    exact haxes_nd.filter _
  have hlen : l.length ≤ Fintype.card ι := by
    have h1 : l.length = (l.map Prod.fst).length := (List.length_map _).symm
    rw [h1]
    exact hnd.length_le_card
  have hexpand : signedVec T.o l (v T.o) = v := by
    have hsub : ∀ as : List ι,
        (supportList T.o as v).map (fun p => (if p.2 then (1 : ℤ) else -1) • axis p.1) =
        as.filterMap (fun i => if i ≠ T.o ∧ v i ≠ 0 then some (v i • axis i) else none) := by
      intro as
      induction as with
      | nil => simp [supportList]
      | cons a as ih =>
        simp only [supportList, List.filterMap_cons] at ih ⊢
        by_cases hc : a ≠ T.o ∧ v a ≠ 0
        · rw [if_pos hc, if_pos hc]
          simp only [List.map_cons, ih]
          congr 1
          have hva := hv.1 a hc.1
          have hsign : (if decide (0 < v a) = true then (1 : ℤ) else -1) = v a := by
            by_cases h0 : 0 < v a <;> simp [h0] <;> omega
          rw [hsign]
        · rw [if_neg hc, if_neg hc]; exact ih
    funext j
    unfold signedVec
    rw [hsub axes, Pi.add_apply]
    have hsum_eval : ∀ (as : List ι), as.Nodup →
        ((as.filterMap (fun i => if i ≠ T.o ∧ v i ≠ 0 then some (v i • axis i) else none)).sum) j =
          if j ∈ as ∧ j ≠ T.o ∧ v j ≠ 0 then v j else 0 := by
      intro as hand
      induction as with
      | nil => simp
      | cons a as ih =>
        obtain ⟨ha_not, hand'⟩ := List.nodup_cons.mp hand
        simp only [List.filterMap_cons]
        by_cases hc : a ≠ T.o ∧ v a ≠ 0
        · rw [if_pos hc, List.sum_cons, Pi.add_apply, ih hand']
          by_cases hja : j = a
          · subst hja
            simp [axis, hc, ha_not]
          · simp [axis, hja]
        · rw [if_neg hc, ih hand']
          by_cases hja : j = a
          · subst hja; simp [hc, ha_not]
          · simp [hja]
    rw [hsum_eval axes haxes_nd]
    by_cases hj : j = T.o
    · subst hj; simp [axis]
    · simp only [hj, haxes_mem j, true_and, ne_eq, not_false_eq_true, axis, Pi.smul_apply,
        Pi.single_eq_of_ne hj, smul_zero, add_zero]
      by_cases hvj : v j = 0
      · simp [hvj]
      · simp [hvj]
  have hblk := bpBlock_valid H nz hnz l hno hnd (v T.o)
  rw [hexpand] at hblk
  exact hblk.mono (cap_mono (by have := hv.2; omega))

/-- The degree budget `L₀ = 2 * cap (4 * s + 6) * (13 * 3 ^ (s - 1))` for `denomCommon`. -/
def denomDegree (s : ℕ) : ℕ :=
  2 * cap (4 * s + 6) * (13 * 3 ^ (s - 1))

/-- **Master Correctness Theorem for `denomCommon`**:
`D₀ = denomCommon (familyRingData T) T.o axes nz` satisfies:
1. `D₀.1 ≠ 0` (nonzero at destination `K`),
2. `Poly T.vars (denomDegree s) D₀`,
3. For EVERY `H_box ≥ 1` and `v` with `∀ i, |v i| ≤ H_box`:
   `Poly T.vars (denomDegree s * (8 * H_box^2)) (D₀^(8 * H_box^2) * T.frame.W v)`,
4. For EVERY `H_box ≥ 1`, odd `b`, and `v` with `∀ i, |v i| ≤ H_box`:
   `Poly T.vars ((denomDegree s * (8 * (H_box + 1)^2) + 1) * (b^2 - 1))
     (D₀^(8 * (H_box + 1)^2 * (b^2 - 1)) * T.frame.C b v)`. -/
theorem denomCommon_spec (axes : List ι) (haxes_nd : axes.Nodup)
    (haxes_mem : ∀ i : ι, i ∈ axes)
    (nz : (ι → ℤ) → Bool) (hnz : ∀ v, nz v = true ↔ T.F.W v ≠ 0) :
    let D₀ := denomCommon (familyRingData T) T.o axes nz
    let L₀ := denomDegree (Fintype.card ι)
    D₀.1 ≠ 0 ∧
    Poly T.vars L₀ D₀ ∧
    (∀ H_box : ℕ, 1 ≤ H_box → ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ H_box) →
      Poly T.vars (L₀ * (8 * H_box ^ 2)) (D₀ ^ (8 * H_box ^ 2) * T.frame.W v)) ∧
    (∀ H_box : ℕ, 1 ≤ H_box → ∀ b : ℕ, Odd b → ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ H_box) →
      Poly T.vars ((L₀ * (8 * (H_box + 1) ^ 2) + 1) * (b ^ 2 - 1))
        (D₀ ^ (8 * (H_box + 1) ^ 2 * (b ^ 2 - 1)) *
          ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 b v)) := by
  intro D₀ L₀
  set d := cap (4 * Fintype.card ι + 6)
  set S := QuotientHalve.shorts T.o
  have hcard : S.card = 13 * 3 ^ (Fintype.card ι - 1) := QuotientHalve.card_shorts T.o
  have hL₀ : L₀ = 2 * d * S.card := by simp only [L₀, denomDegree, d, hcard]
  have hatom : ∀ v ∈ S,
      (Family.Data.dst ι K (bpAtomDen (familyRingData T) T.o axes nz v) ≠ 0) ∧
      Poly T.vars (2 * d) (bpAtomDen (familyRingData T) T.o axes nz v) ∧
      Poly T.vars (2 * d) (bpAtomDen (familyRingData T) T.o axes nz v * T.frame.W v) ∧
      (Family.Data.dst ι K (T.frame.W v) ≠ 0 →
        ∃ m, T.frame.W v * m = bpAtomDen (familyRingData T) T.o axes nz v ∧ Poly T.vars (2 * d) m) := by
    intro v hv
    have hvp := bpShort_valid H axes haxes_nd haxes_mem nz hnz v (QuotientHalve.mem_shorts.mp hv)
    set p := bpShort (familyRingData T) T.o axes nz v
    unfold bpAtomDen
    dsimp only
    change _ ∧ _ ∧ _ ∧ _
    by_cases hnzv : nz v = true
    · rw [if_pos hnzv]
      have hw_ne : Family.Data.dst ι K (T.frame.W v) ≠ 0 := (hnz v).mp hnzv
      refine ⟨?_, ?_, ?_, fun _ => ⟨p.1 * p.1, ?_, ?_⟩⟩
      · rw [map_mul, hvp.eq_mul, map_mul]
        exact mul_ne_zero hvp.den_ne (mul_ne_zero hvp.den_ne hw_ne)
      · rw [two_mul]; exact hvp.den_poly.mul hvp.num_poly
      · rw [two_mul, show p.1 * p.2 * T.frame.W v = p.2 * p.2 by rw [hvp.eq_mul]; ring]
        exact hvp.num_poly.mul hvp.num_poly
      · rw [hvp.eq_mul]; ring
      · rw [two_mul]; exact hvp.den_poly.mul hvp.den_poly
    · rw [if_neg hnzv]
      have hw_eq : Family.Data.dst ι K (T.frame.W v) = 0 := by
        by_contra hne; exact hnzv ((hnz v).mpr hne)
      refine ⟨hvp.den_ne, hvp.den_poly.mono (by omega), ?_, fun hne => (hne hw_eq).elim⟩
      rw [← hvp.eq_mul]; exact hvp.num_poly.mono (by omega)
  have hD_ne : D₀.1 ≠ 0 := by
    change Family.Data.dst ι K D₀ ≠ 0
    unfold D₀ denomCommon
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => (hatom v hv).1
  have hD_poly : Poly T.vars L₀ D₀ := by
    rw [hL₀]
    exact Poly.prod (s := S) (fun v hv => (hatom v hv).2.1)
  have hW_short : ∀ v, QuotientHalve.Short T.o v → Poly T.vars L₀ (D₀ * T.frame.W v) := by
    intro v hv
    have hvS : v ∈ S := QuotientHalve.mem_shorts.mpr hv
    have hf := (hatom v hvS).2.2.1
    have hg := Poly.prod (s := S.erase v) (d := 2 * d)
      (fun w hw => (hatom w (Finset.mem_of_mem_erase hw)).2.1)
    have hmul := hg.mul hf
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Finset.card_erase_add_one hvS] at hmul
    rw [hL₀]
    convert hmul using 1
    unfold D₀ denomCommon
    rw [← Finset.prod_erase_mul _ _ hvS, mul_assoc]
  have hm_short : ∀ v, QuotientHalve.Short T.o v → Family.Data.dst ι K (T.frame.W v) ≠ 0 →
      ∃ m, T.frame.W v * m = D₀ ∧ Poly T.vars L₀ m := by
    intro v hv hne
    have hvS : v ∈ S := QuotientHalve.mem_shorts.mpr hv
    obtain ⟨m, hm_eq, hm_poly⟩ := (hatom v hvS).2.2.2 hne
    refine ⟨(∏ w ∈ S.erase v, bpAtomDen (familyRingData T) T.o axes nz w) * m, ?_, ?_⟩
    · rw [mul_left_comm, hm_eq, Finset.prod_erase_mul _ _ hvS]; rfl
    · have hg := Poly.prod (s := S.erase v) (d := 2 * d)
        (fun w hw => (hatom w (Finset.mem_of_mem_erase hw)).2.1)
      have hmul := hg.mul hm_poly
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Finset.card_erase_add_one hvS] at hmul
      rw [hL₀]
      exact hmul
  have hall : ∀ H_box : ℕ, 1 ≤ H_box → ∀ v : ι → ℤ, (∀ i, (v i).natAbs ≤ H_box) →
      Poly T.vars (L₀ * (8 * H_box ^ 2)) (D₀ ^ (8 * H_box ^ 2) * T.frame.W v) :=
    fun H_box hH v hv =>
      QuotientHalve.all_poly T.frame_e H.escape₂ hD_poly hW_short hm_short hH v hv
  refine ⟨hD_ne, hD_poly, hall, ?_⟩
  intro H_box hH b hb v hv
  have hv0 : ∀ i, (v i).natAbs ≤ H_box + 1 := fun i => (hv i).trans (Nat.le_succ _)
  have hvp : ∀ i, ((v + T.frame.e) i).natAbs ≤ H_box + 1 := fun i => by
    rw [T.frame_e, Pi.add_apply]
    by_cases hi : i = T.o
    · subst hi; simp only [axis, Pi.single_eq_same]; have := hv T.o; omega
    · simp only [axis, Pi.single_eq_of_ne hi, add_zero]; exact (hv i).trans (Nat.le_succ _)
  have hvm : ∀ i, ((v - T.frame.e) i).natAbs ≤ H_box + 1 := fun i => by
    rw [T.frame_e, Pi.sub_apply]
    by_cases hi : i = T.o
    · subst hi; simp only [axis, Pi.single_eq_same]; have := hv T.o; omega
    · simp only [axis, Pi.single_eq_of_ne hi, sub_zero]; exact (hv i).trans (Nat.le_succ _)
  have hC := Degree.frame_regular T.poly_a T.poly_r T.poly_s hb
    (hall (H_box + 1) (by omega) v hv0)
    (hall (H_box + 1) (by omega) (v + T.frame.e) hvp)
    (hall (H_box + 1) (by omega) (v - T.frame.e) hvm)
  rwa [← pow_mul] at hC

end Proofs
end Correctness

end Sqrt12.ExplicitDenom

#print axioms Sqrt12.ExplicitDenom.denomCommon_map
#print axioms Sqrt12.ExplicitDenom.denomCommon_spec
