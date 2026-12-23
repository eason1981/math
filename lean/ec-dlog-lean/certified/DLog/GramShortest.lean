/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/GramShortest.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import Mathlib.LinearAlgebra.Matrix.DotProduct
import DLog.RationalCenters
import DLog.GramMatrix
import DLog.RationalCoordinates

/-!
# Shortest nonzero coefficients from a rational Gram matrix

Start with the first unit vector and enumerate the closed ball of that
squared length. The traversal uses integer interval endpoints and a
depth-first fold. No set of complete vectors is constructed.
-/

namespace DLog.GramShortest

open Matrix DLog.Triangular
open DLog.RationalGeometry (QMat QV castMatrix castVec)
open DLog.RationalCenters (blockCenter blockSq)

variable {n : ℕ}

/-- Rational squared norm in the original order of the basis columns. -/
def normSq (G : QMat n) (z : Z n) : ℚ :=
  let x : QV n := fun i => (z i : ℚ)
  x ⬝ᵥ (G *ᵥ x)

/-- The first unit vector, or the empty vector in rank zero. -/
def first (n : ℕ) : Z n := fun i => if i.val = 0 then 1 else 0

def vector (n : ℕ) (z : List ℤ) : Z n := fun i => z[i.val]?.getD 0

/-- `(a, d)` encodes the interval of `d` consecutive integers starting at `a`.
The integer square root rule is the one verified in `ExactBall`. -/
def bounds (c q E : ℚ) : ℤ × ℕ :=
  if E < 0 then (0, 0) else
    let d : ℤ := c.den
    let m : ℤ := Nat.sqrt ⌊E / q * (c.den : ℚ) ^ 2⌋₊
    let lo := -((m - c.num) / d)
    let hi := (m + c.num) / d
    (lo, (hi + 1 - lo).toNat)

/-- Iterate from the largest coefficient down, keeping a single incumbent. -/
def sweep (lo : ℤ) (step : ℤ → List ℤ → List ℤ) : ℕ → List ℤ → List ℤ
  | 0, best => best
  | d + 1, best => sweep lo step d (step (lo + d) best)

def consider (G : QMat n) (z : List ℤ) (best : List ℤ) : List ℤ :=
  let x := vector n z
  if x ≠ 0 ∧ normSq G x < normSq G (vector n best) then z else best

/-- Each prefix stores its most recently fixed coefficient first. At depth
`n` the list is already in original column order. -/
def visit (G : QMat n) (center : List ℤ → ℚ) :
    List ℚ → ℚ → List ℤ → List ℤ → List ℤ
  | [], _, z, best => consider G z best
  | q :: t, E, z, best =>
    let c := center z
    let (lo, count) := bounds c q E
    sweep lo (fun i => visit G center t (E - q * ((i : ℚ) - c) ^ 2) (i :: z)) count best

/-- A strict improvement is necessary to displace the first unit vector. -/
@[macro_inline] def search {n : ℕ} (G : QMat n) : Fin n → ℤ :=
  let e := first n
  vector n (visit G (blockCenter G 0 (fun _ => 0)) (blockSq G) (normSq G e) [] (List.ofFn e))

/-- The original seed is kept on every tie. -/
def Progress (G : QMat n) (b x : Z n) : Prop :=
  x ≠ 0 ∧ (x = b ∨ normSq G x < normSq G b)

private theorem Progress.le {G : QMat n} {b x : Z n} (h : Progress G b x) :
    normSq G x ≤ normSq G b :=
  h.2.elim (fun he => he ▸ le_rfl) LT.lt.le

private theorem Progress.trans {G : QMat n} {a b x : Z n}
    (h : Progress G a b) (g : Progress G b x) : Progress G a x := by
  refine ⟨g.1, ?_⟩
  rcases g.2 with rfl | hl
  · exact h.2
  · exact Or.inr (hl.trans_le h.le)

private theorem sweep_spec (G : QMat n) (lo : ℤ) (step : ℤ → List ℤ → List ℤ)
    (P : ℤ → List ℤ → Prop)
    (hstep : ∀ i b, vector n b ≠ 0 →
      Progress G (vector n b) (vector n (step i b)) ∧ P i (step i b))
    (hmono : ∀ i b x, P i b → normSq G (vector n x) ≤ normSq G (vector n b) → P i x)
    (d : ℕ) (b : List ℤ) (hb : vector n b ≠ 0) :
    Progress G (vector n b) (vector n (sweep lo step d b)) ∧
      ∀ j : ℕ, j < d → P (lo + j) (sweep lo step d b) := by
  induction d generalizing b with
  | zero => exact ⟨⟨hb, Or.inl rfl⟩, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ d ih =>
    rw [sweep]
    obtain ⟨h, hp⟩ := hstep (lo + d) b hb
    obtain ⟨g, hq⟩ := ih _ h.1
    refine ⟨h.trans g, ?_⟩
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hlt
    · exact hmono _ _ _ hp g.le
    · exact hq j hlt

private theorem mem_bounds {c q E : ℚ} {i : ℤ} (hi : i ∈ ExactBall.rationalInterval c q E) :
    ∃ j : ℕ, j < (bounds c q E).2 ∧ (bounds c q E).1 + j = i := by
  rw [ExactBall.rationalInterval] at hi
  rw [bounds]
  split at hi <;> rename_i h
  · exact (Finset.notMem_empty _ hi).elim
  · rw [if_neg h]
    simpa only [ExactBall.integerInterval, Finset.mem_map, Finset.mem_range,
      Function.Embedding.trans_apply, addLeftEmbedding_apply, Nat.castEmbedding_apply] using hi

/-- Every complete assignment admitted by the rational traversal is compared
against the incumbent. An assignment is stored newest first at each node. -/
private theorem visit_spec (G : QMat n) (c : List ℤ → ℚ) (sq : List ℚ) (B : ℚ)
    {t : List ℚ} {E : ℚ} {z : List ℤ} (hz : ExactBall.rationalState c sq B z = (t, E))
    {b : List ℤ} (hb : vector n b ≠ 0) :
    Progress G (vector n b) (vector n (visit G c t E z b)) ∧
    ∀ xs ∈ ExactBall.paths (ExactBall.rationalChoices c sq B) t.length z,
      let x := vector n (xs.reverse ++ z)
      x ≠ 0 → normSq G (vector n (visit G c t E z b)) ≤ normSq G x := by
  induction t generalizing z E b with
  | nil =>
    simp only [visit, consider, ExactBall.paths, List.length_nil, Finset.mem_singleton,
      forall_eq, List.reverse_nil, List.nil_append]
    split
    · rename_i h
      exact ⟨⟨h.1, Or.inr h.2⟩, fun _ => le_rfl⟩
    · rename_i h
      exact ⟨⟨hb, Or.inl rfl⟩, fun hx => le_of_not_gt fun hlt => h ⟨hx, hlt⟩⟩
  | cons q t ih =>
    let branch := ExactBall.rationalChoices c sq B
    let P (i : ℤ) (w : List ℤ) :=
      ∀ xs ∈ ExactBall.paths branch t.length (i :: z),
        let x := vector n (xs.reverse ++ i :: z)
        x ≠ 0 → normSq G (vector n w) ≤ normSq G x
    let step (i : ℤ) := visit G c t (E - q * ((i : ℚ) - c z) ^ 2) (i :: z)
    have hstep (i : ℤ) (w : List ℤ) (hw : vector n w ≠ 0) :
        Progress G (vector n w) (vector n (step i w)) ∧ P i (step i w) :=
      ih (by rw [ExactBall.rationalState, hz]) hw
    have hm (i : ℤ) (w x : List ℤ) (hp : P i w)
        (hle : normSq G (vector n x) ≤ normSq G (vector n w)) : P i x :=
      fun xs hx hne => hle.trans (hp xs hx hne)
    let r := bounds (c z) q E
    obtain ⟨hg, hp⟩ := sweep_spec G r.1 step P hstep hm r.2 b hb
    refine ⟨hg, ?_⟩
    intro xs hx
    rw [List.length_cons, ExactBall.paths, Finset.mem_map] at hx
    obtain ⟨⟨i, ys⟩, hys, rfl⟩ := hx
    obtain ⟨hi, hy⟩ := Finset.mem_sigma.mp hys
    change i ∈ ExactBall.rationalChoices c sq B z at hi
    rw [ExactBall.rationalChoices, hz] at hi
    obtain ⟨j, hj, he⟩ := mem_bounds hi
    have hh := hp j hj
    change P (r.1 + j) _ at hh
    change r.1 + j = i at he
    rw [he] at hh
    change vector n ((i :: ys).reverse ++ z) ≠ 0 →
      normSq G (vector n (sweep r.1 step r.2 b)) ≤ normSq G (vector n ((i :: ys).reverse ++ z))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hh ys hy

theorem first_ne_zero (hn : 0 < n) : first n ≠ 0 := by
  intro he
  have := congrFun he ⟨0, hn⟩
  simp [first] at this

theorem normSq_first (G : QMat (n + 1)) : normSq G (first (n + 1)) = G 0 0 := by
  simp [normSq, first, dotProduct, mulVec]

theorem normSq_cast {G : QMat n} {F : Mat n} (hg : castMatrix G = Fᵀ * F) (z : Z n) :
    (normSq G z : ℝ) = SplitGeometry.squared (point F z) := by
  rw [normSq, RationalGeometry.cast_dot, RationalGeometry.cast_mulVec, hg,
    RationalGeometry.cast_int, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose]
  rfl

private theorem triangular {G : QMat n} (hg : GramMatrix.Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨U, hu, hp⟩ := triangularize hf
  exact ⟨U * F, hp, by rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hu, Matrix.one_mul]⟩

private theorem ball_transport {s t : List ℝ} (he : s = t) (c : List ℤ → ℝ)
    (hs : ∀ h ∈ s, 0 < h) (ht : ∀ h ∈ t, 0 < h) (R : ℝ) :
    (ExactBall.ball c hs R).map (ExactBall.encode s) =
      (ExactBall.ball c ht R).map (ExactBall.encode t) := by
  subst t
  rfl

/-- If a vector is short enough, its coefficients read from last to first
are a complete path of the integer traversal. -/
theorem mem_ball {G : QMat n} (hg : GramMatrix.Valid G) (z : Z n) {B : ℚ}
    (hb : normSq G z ≤ B) :
    (List.ofFn z).reverse ∈ ExactBall.rationalBall (blockCenter G 0 (fun _ => 0)) (blockSq G) B := by
  obtain ⟨R, hr, he⟩ := triangular hg
  obtain ⟨hp, hlen⟩ := RationalCenters.blockSq_spec hr he
  have hc : (fun x => (blockCenter G 0 (fun _ => 0) x : ℝ)) =
      SplitGeometry.triangularCenter R 0 (fun _ => 0) := by
    have hv : castVec (0 : QV n) = Rᵀ *ᵥ 0 := by ext; simp [castVec]
    simpa only [Rat.cast_zero] using RationalCenters.blockCenter_eq hr he hv (fun _ => 0)
  have hl : ∀ x ∈ (SplitGeometry.lengths R).reverse, 0 < x := by
    rw [← hlen]
    exact ExactBall.lengths_pos hp
  have hbr : SplitGeometry.squared (point R z) ≤ (B : ℝ) := by
    rw [← normSq_cast he]
    exact_mod_cast hb
  have hB : 0 ≤ (B : ℝ) := by
    apply le_trans _ hbr
    rw [SplitGeometry.squared, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [ExactBall.rationalBall_eq _ hp (by exact_mod_cast hB), hc, ball_transport hlen _ _ hl]
  let p := (SplitGeometry.blockEquiv R).symm z
  have heq : SplitGeometry.blockEquiv R p = z := Equiv.apply_symm_apply _ _
  refine Finset.mem_map.mpr ⟨p, ?_, ?_⟩
  · rw [ExactBall.mem_ball, SplitGeometry.blockEnergy_eq hr, heq, add_zero, Real.sq_sqrt hB]
    exact hbr
  · exact (RationalSum.block_coordinates R p).trans (by rw [heq])

private theorem vector_ofFn (z : Z n) : vector n (List.ofFn z) = z := by
  funext i
  rw [vector, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

theorem search_zero_dim (G : QMat 0) : search G = 0 := by
  funext i
  exact Fin.elim0 i

/-- The answer is nonzero and is either the first unit vector or a strictly
shorter vector. These claims even hold without a definiteness assumption. -/
theorem search_progress (G : QMat n) (hn : 0 < n) :
    search G ≠ 0 ∧ (search G = first n ∨ normSq G (search G) < normSq G (first n)) := by
  have hb : vector n (List.ofFn (first n)) ≠ 0 := by rw [vector_ofFn]; exact first_ne_zero hn
  have h := (visit_spec G (blockCenter G 0 (fun _ => 0)) (blockSq G) (normSq G (first n))
    (z := []) (t := blockSq G) (E := normSq G (first n)) rfl hb).1
  rw [vector_ofFn] at h
  exact h

/-- Global optimality in every positive rank. The validity hypothesis says
that the rational input is the Gram matrix of a nonsingular real basis. -/
theorem search_spec {G : QMat n} (hg : GramMatrix.Valid G) (hn : 0 < n) :
    search G ≠ 0 ∧ ∀ z : Z n, z ≠ 0 → normSq G (search G) ≤ normSq G z := by
  have h : Progress G (first n) (search G) := search_progress G hn
  refine ⟨h.1, ?_⟩
  intro z hz
  by_cases hle : normSq G z ≤ normSq G (first n)
  · have hb : vector n (List.ofFn (first n)) ≠ 0 := by rw [vector_ofFn]; exact first_ne_zero hn
    have hw := (visit_spec G (blockCenter G 0 (fun _ => 0)) (blockSq G) (normSq G (first n))
      (z := []) (t := blockSq G) (E := normSq G (first n)) rfl hb).2 _ (mem_ball hg z hle)
    simp only [List.reverse_reverse, List.append_nil, vector_ofFn] at hw
    exact hw hz
  · exact h.le.trans (le_of_not_ge hle)

/-- In particular, a tie with the first unit vector leaves it unchanged. -/
theorem search_eq_first_iff {G : QMat n} (hg : GramMatrix.Valid G) (hn : 0 < n) :
    search G = first n ↔ ∀ z : Z n, z ≠ 0 → normSq G (first n) ≤ normSq G z := by
  constructor
  · intro h
    simpa only [h] using (search_spec hg hn).2
  · intro h
    have hp := search_progress G hn
    exact hp.2.resolve_right (not_lt.mpr (h _ hp.1))

theorem normSq_pos {G : QMat n} (hg : GramMatrix.Valid G) {z : Z n} (hz : z ≠ 0) :
    0 < normSq G z := by
  obtain ⟨F, hf, he⟩ := hg
  rw [← Rat.cast_pos (K := ℝ), normSq_cast he, SplitGeometry.squared]
  apply lt_of_le_of_ne
  · rw [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · intro h
    have hzero := dotProduct_self_eq_zero.mp h.symm
    have hu := (isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hf)
    have hv := mulVec_injective_of_isUnit hu (hzero.trans (mulVec_zero F).symm)
    apply hz
    funext i
    have hi : (z i : ℝ) = 0 := congrFun hv i
    change z i = 0
    exact_mod_cast hi

theorem normSq_scale (G : QMat n) (d : ℤ) (z : Z n) :
    normSq G (fun i => d * z i) = (d : ℚ) ^ 2 * normSq G z := by
  have he : (fun i => ((d * z i : ℤ) : ℚ)) = (d : ℚ) • (fun i => (z i : ℚ)) := by
    funext i
    simp
  simp only [normSq, he, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq,
    mul_assoc]

/-- The returned coefficients are primitive, as required to extend a shortest
column to an integral basis. -/
theorem search_primitive {G : QMat n} (hg : GramMatrix.Valid G) (hn : 0 < n)
    (d : ℤ) (hd : ∀ i, d ∣ search G i) : IsUnit d := by
  choose z hz using hd
  have he : search G = fun i => d * z i := funext hz
  obtain ⟨hne, hmin⟩ := search_spec hg hn
  have hd0 : d ≠ 0 := by
    intro h
    exact hne (he.trans (by funext i; simp [h]))
  have hz0 : z ≠ 0 := by
    intro h
    exact hne (he.trans (by funext i; simp [h]))
  by_contra hu
  have hgt : 1 < |d| := lt_of_le_of_ne (Int.one_le_abs hd0)
    (fun h => hu (Int.isUnit_iff_abs_eq.mpr h.symm))
  have hsq : 1 < (d : ℚ) ^ 2 := (one_lt_sq_iff_one_lt_abs _).mpr (by exact_mod_cast hgt)
  have h := hmin z hz0
  rw [he, normSq_scale] at h
  exact (lt_mul_of_one_lt_left (normSq_pos hg hz0) hsq).not_ge h

end DLog.GramShortest
