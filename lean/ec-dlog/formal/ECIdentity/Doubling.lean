import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Normalized theta doubling on all half-translates of a lattice

A lattice basis is encoded by the additive map `F` whose value on the
integer coordinate vector `z` is half of the usual basis matrix times z.
The inverse change of variables is an exact equivalence, including the
carry in the XOR coordinate. The complex identity has a character on
only *one* factor of the parent product, and on both child factors.

The recurrence is first established for any summable positive Gaussian.
The shell lemmas derive absolute summability from a common denominator,
a positive shortest-vector bound, and the parallelogram law. The finite
tables need only certified bounds on rounding. No assertion about a closest-vector algorithm,
its bit complexity, or an implementation of real arithmetic is made.
-/

open Finset

namespace ECIdentity.Doubling

variable {ι V : Type*}
abbrev Grid (ι : Type*) := ι → ℤ
abbrev Bits (ι : Type*) := ι → Bool

def digit (x : Bool) : ℤ := if x then 1 else 0

def plusBits (a b : Bits ι) : Bits ι := fun i => a i ^^ b i

def code (a : Bits ι) (k : Grid ι) : Grid ι := fun i => 2 * k i + digit (a i)

/-- The integer coordinates of x = u+w and y = u-w, including a carry. -/
def indices (a b : Bits ι) (m n : Grid ι) : Grid ι × Grid ι :=
  (fun i => m i + n i + digit (b i) * (1 - digit (a i)),
   fun i => m i - n i - digit (b i) * digit (a i))

def splitBits (k l : Grid ι) : Bits ι := fun i => decide ((k i - l i) % 2 = 1)

def splitIndices (a : Bits ι) (k l : Grid ι) : Bits ι × Grid ι × Grid ι :=
  let b := splitBits k l
  let n := fun i => (k i - l i) / 2
  (b, fun i => k i - n i - digit (b i) * (1 - digit (a i)), n)

lemma split_indices_bits (a b : Bits ι) (m n : Grid ι) :
    splitBits (indices a b m n).1 (indices a b m n).2 = b := by
  ext i
  apply Bool.eq_iff_iff.mpr
  simp only [indices, splitBits, decide_eq_true_eq]
  rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;> rcases Bool.eq_false_or_eq_true (b i) with hb | hb <;> simp [digit, ha, hb] <;> omega

theorem split_indices (a b : Bits ι) (m n : Grid ι) :
    splitIndices a (indices a b m n).1 (indices a b m n).2 = (b, m, n) := by
  unfold splitIndices
  dsimp only
  rw [split_indices_bits]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i
    simp only [indices]
    cases ha : a i <;> cases hb : b i <;> simp [digit] <;> omega
  · ext i
    simp only [indices]
    cases ha : a i <;> cases hb : b i <;> simp [digit] <;> omega

theorem indices_split (a : Bits ι) (k l : Grid ι) :
    let d := splitIndices a k l
    indices a d.1 d.2.1 d.2.2 = (k,l) := by
  dsimp only [splitIndices]
  refine Prod.ext ?_ ?_
  · ext i
    simp only [indices]
    ring
  · ext i
    simp only [indices, splitBits, digit, decide_eq_true_eq]
    split <;> split <;> omega

/-- This equivalence points from disjoint child pairs to all parent pairs. -/
def pairEquiv (a : Bits ι) : (Bits ι × Grid ι × Grid ι) ≃ Grid ι × Grid ι where
  toFun p := indices a p.1 p.2.1 p.2.2
  invFun p := splitIndices a p.1 p.2
  left_inv p := split_indices a p.1 p.2.1 p.2.2
  right_inv p := indices_split a p.1 p.2

variable [AddCommGroup V]

def point (F : Grid ι →+ V) (h : V) (a : Bits ι) (k : Grid ι) : V :=
  h + F (code a k)

/-- Midpoint and half-difference lie in precisely the two translates
indexed by the XOR and by the parity carried by the difference. -/
theorem point_pair (F : Grid ι →+ V) (h : V) (a b : Bits ι) (m n : Grid ι) :
    let x := indices a b m n
    let u := point F h (plusBits a b) m
    let w := point F 0 b n
    point F h a x.1 = u + w ∧ point F h a x.2 = u - w := by
  have hp : code a (indices a b m n).1 = code (plusBits a b) m + code b n := by
    ext i
    simp only [code, indices, plusBits, Pi.add_apply]
    cases ha : a i <;> cases hb : b i <;> simp [digit] <;> omega
  have hm : code a (indices a b m n).2 = code (plusBits a b) m - code b n := by
    ext i
    simp only [code, indices, plusBits, Pi.sub_apply]
    cases ha : a i <;> cases hb : b i <;> simp [digit] <;> omega
  dsimp only [point]
  rw [hp, hm, map_add, map_sub, zero_add]
  constructor <;> abel

/-- Abstract hypotheses on the squared length and on its minima. -/
def Parallelogram (Q : V → ℝ) : Prop :=
  ∀ x y, Q (x + y) + Q (x - y) = 2 * (Q x + Q y)

def MinAt (F : Grid ι →+ V) (Q : V → ℝ) (h : V) (a : Bits ι) (δ : ℝ) : Prop :=
  (∀ k, δ ≤ Q (point F h a k)) ∧ ∃ k, Q (point F h a k) = δ

section Coordinates

/-- The concrete matrix realization of the half-basis map in this file. -/
noncomputable def halfBasis [Fintype ι] (F : ι → ι → ℝ) : Grid ι →+ (ι → ℝ) where
  toFun z := fun i => ∑ j, F i j * (z j : ℝ) / 2
  map_zero' := by ext; simp
  map_add' k l := by
    ext
    simp only [Pi.add_apply, Int.cast_add, mul_add, add_div, Finset.sum_add_distrib]

theorem point_matrix [Fintype ι] (F : ι → ι → ℝ) (h : ι → ℝ) (a : Bits ι)
    (k : Grid ι) (i : ι) :
    point (halfBasis F) h a k i =
      h i + ∑ j, F i j * ((k j : ℝ) + (digit (a j) : ℝ) / 2) := by
  simp only [point, Pi.add_apply, halfBasis, AddMonoidHom.coe_mk, ZeroHom.coe_mk, code]
  congr 1
  apply sum_congr rfl
  intro j _
  push_cast
  ring

def matrixQ [Fintype ι] (G : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * G i j * x j

theorem matrix_parallelogram [Fintype ι] (G : ι → ι → ℝ) :
    Parallelogram (matrixQ G) := by
  intro x y
  simp only [matrixQ, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl ?_)
  intro j _
  ring

end Coordinates

variable {F : Grid ι →+ V} {Q : V → ℝ} {h : V} {a b : Bits ι}
  {δ δ₁ δ₂ τ : ℝ}

/-- Applying the inverse change of variables to two child minima suffices.
No assertion that either child point is individually a parent minimizer. -/
theorem minimum_gap (hQ : Parallelogram Q) (hp : MinAt F Q h a δ)
    (hu : MinAt F Q h (plusBits a b) δ₁) (hw : MinAt F Q 0 b δ₂) :
    0 ≤ δ₁ + δ₂ - δ := by
  obtain ⟨m, hm⟩ := hu.2
  obtain ⟨n, hn⟩ := hw.2
  have h₁ := hp.1 (indices a b m n).1
  have h₂ := hp.1 (indices a b m n).2
  rw [(point_pair F h a b m n).1] at h₁
  rw [(point_pair F h a b m n).2] at h₂
  have h₃ := hQ (point F h (plusBits a b) m) (point F 0 b n)
  rw [hm, hn] at h₃
  linarith

noncomputable def weight (τ δ δ₁ δ₂ : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * τ) * (δ₁ + δ₂ - δ))

theorem weight_bounds (ht : 0 ≤ τ) (hQ : Parallelogram Q) (hp : MinAt F Q h a δ)
    (hu : MinAt F Q h (plusBits a b) δ₁) (hw : MinAt F Q 0 b δ₂) :
    0 < weight τ δ δ₁ δ₂ ∧ weight τ δ δ₁ δ₂ ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (minimum_gap hQ hp hu hw)

/-! ## Normalized summands and their absolutely convergent series -/

noncomputable def massTerm (F : Grid ι →+ V) (Q : V → ℝ)
    (h : V) (a : Bits ι) (δ τ : ℝ) (k : Grid ι) : ℝ :=
  Real.exp (-(Real.pi * τ) * (Q (point F h a k) - δ))

noncomputable def phase (ξ : V →+ ℝ) (u : V) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ u : ℝ) : ℂ) * Complex.I)

noncomputable def waveTerm (F : Grid ι →+ V) (Q : V → ℝ) (ξ : V →+ ℝ)
    (h : V) (a : Bits ι) (δ τ : ℝ) (k : Grid ι) : ℂ :=
  (massTerm F Q h a δ τ k : ℂ) * phase ξ (point F h a k)

noncomputable def mass (F : Grid ι →+ V) (Q : V → ℝ)
    (h : V) (a : Bits ι) (δ τ : ℝ) : ℝ :=
  ∑' k, massTerm F Q h a δ τ k

noncomputable def wave (F : Grid ι →+ V) (Q : V → ℝ) (ξ : V →+ ℝ)
    (h : V) (a : Bits ι) (δ τ : ℝ) : ℂ :=
  ∑' k, waveTerm F Q ξ h a δ τ k

theorem phase_norm (ξ : V →+ ℝ) (u : V) : ‖phase ξ u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_add (ξ : V →+ ℝ) (u w : V) :
    phase ξ (u+w) = phase ξ u * phase ξ w := by
  unfold phase
  rw [map_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem mass_pos (F : Grid ι →+ V) (Q : V → ℝ)
    (h : V) (a : Bits ι) (δ τ : ℝ) (k : Grid ι) :
    0 < massTerm F Q h a δ τ k := Real.exp_pos _

theorem wave_norm (ξ : V →+ ℝ) (k : Grid ι) :
    ‖waveTerm F Q ξ h a δ τ k‖ = massTerm F Q h a δ τ k := by
  rw [waveTerm, norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mass_pos _ _ _ _ _ _ _)]

theorem summable_wave_norm (ξ : V →+ ℝ) (hs : Summable (massTerm F Q h a δ τ)) :
    Summable fun k => ‖waveTerm F Q ξ h a δ τ k‖ :=
  hs.congr fun k => (wave_norm ξ k).symm

theorem mass_lower (hp : MinAt F Q h a δ) (hs : Summable (massTerm F Q h a δ τ)) :
    1 ≤ mass F Q h a δ τ := by
  obtain ⟨k,hk⟩ := hp.2
  calc
    (1:ℝ) = massTerm F Q h a δ τ k := by
      rw [massTerm, hk, sub_self, mul_zero, Real.exp_zero]
    _ ≤ _ := hs.le_tsum k (fun _ _ => (mass_pos _ _ _ _ _ _ _).le)

theorem wave_bound (ξ : V →+ ℝ) (hs : Summable (massTerm F Q h a δ τ)) :
    ‖wave F Q ξ h a δ τ‖ ≤ mass F Q h a δ τ := by
  simpa only [wave_norm, mass, wave] using
    norm_tsum_le_tsum_norm (summable_wave_norm ξ hs)

theorem zero_wave :
    wave F Q 0 h a δ τ = (mass F Q h a δ τ : ℂ) := by
  unfold wave mass
  rw [Complex.ofReal_tsum]
  refine tsum_congr ?_
  intro k
  simp [waveTerm, phase]

theorem split_massTerm (hQ : Parallelogram Q) (h : V) (a b : Bits ι)
    (δ δ₁ δ₂ τ : ℝ) (m n : Grid ι) :
    let p := indices a b m n
    massTerm F Q h a δ τ p.1 * massTerm F Q h a δ τ p.2 =
      weight τ δ δ₁ δ₂ *
        (massTerm F Q h (plusBits a b) δ₁ (2*τ) m *
          massTerm F Q 0 b δ₂ (2*τ) n) := by
  dsimp only [massTerm, weight]
  rw [(point_pair F h a b m n).1, (point_pair F h a b m n).2, ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hx := hQ (point F h (plusBits a b) m) (point F 0 b n)
  linear_combination -(Real.pi * τ) * hx

/-- Placing the character on x alone keeps exactly the same frequency
on u and w. The normalization also works when the sum of phases is zero. -/
theorem split_mixedTerm (hQ : Parallelogram Q) (ξ : V →+ ℝ)
    (h : V) (a b : Bits ι) (δ δ₁ δ₂ τ : ℝ) (m n : Grid ι) :
    let p := indices a b m n
    (massTerm F Q h a δ τ p.2 : ℂ) * waveTerm F Q ξ h a δ τ p.1 =
      (weight τ δ δ₁ δ₂ : ℂ) *
        (waveTerm F Q ξ h (plusBits a b) δ₁ (2*τ) m *
          waveTerm F Q ξ 0 b δ₂ (2*τ) n) := by
  dsimp only [waveTerm]
  rw [(point_pair F h a b m n).1, phase_add]
  have he := congrArg Complex.ofReal (split_massTerm (F := F) hQ h a b δ δ₁ δ₂ τ m n)
  simp only [Complex.ofReal_mul] at he
  linear_combination (phase ξ (point F h (plusBits a b) m) *
      phase ξ (point F 0 b n)) * he

/-- Fubini and the child-index equivalence for absolutely summable
parents. The algebraic splitting hypothesis is supplied by
`split_mixedTerm` for the normalized theta series. -/
theorem sum_pairs [Fintype ι] [DecidableEq ι] (a : Bits ι)
    (x y : Grid ι → ℂ) (u w : Bits ι → Grid ι → ℂ) (c : Bits ι → ℂ)
    (hx : Summable fun k => ‖x k‖) (hy : Summable fun k => ‖y k‖)
    (hu : ∀ b, Summable fun k => ‖u b k‖) (hw : ∀ b, Summable fun k => ‖w b k‖)
    (hsplit : ∀ b m n, y (indices a b m n).2 * x (indices a b m n).1 =
      c b * (u b m * w b n)) :
    (∑' l, y l) * (∑' k, x k) =
      ∑ b, c b * ((∑' m, u b m) * ∑' n, w b n) := by
  let g : Grid ι × Grid ι → ℂ := fun p => x p.1 * y p.2
  have hs : Summable g := (hx.mul_norm hy).of_norm
  have hpair := (pairEquiv a).summable_iff.mpr hs
  rw [mul_comm, tsum_mul_tsum_of_summable_norm hx hy]
  change (∑' p, g p) = _
  rw [← (pairEquiv a).tsum_eq g]
  change (∑' p, (g ∘ pairEquiv a) p) = _
  rw [hpair.tsum_prod, tsum_fintype]
  refine sum_congr rfl ?_
  intro b _
  rw [tsum_mul_tsum_of_summable_norm (hu b) (hw b), ← tsum_mul_left]
  refine tsum_congr ?_
  intro p
  change x (indices a b p.1 p.2).1 * y (indices a b p.1 p.2).2 = _
  rw [mul_comm, hsplit]

section Recurrence

variable [Fintype ι] [DecidableEq ι]

/-- Both child coordinates carry the same phase character. The hypotheses
are convergence of the real Gaussian at each requested table entry,
with no assumption on its phase or on cancellation. -/
theorem mixed_double (hQ : Parallelogram Q) (ξ : V →+ ℝ)
    (d₁ d₂ : Bits ι → ℝ)
    (hs : Summable (massTerm F Q h a δ τ))
    (hu : ∀ b, Summable (massTerm F Q h (plusBits a b) (d₁ b) (2*τ)))
    (hw : ∀ b, Summable (massTerm F Q 0 b (d₂ b) (2*τ))) :
    (mass F Q h a δ τ : ℂ) * wave F Q ξ h a δ τ =
      ∑ b : Bits ι, (weight τ δ (d₁ b) (d₂ b) : ℂ) *
        (wave F Q ξ h (plusBits a b) (d₁ b) (2*τ) *
          wave F Q ξ 0 b (d₂ b) (2*τ)) := by
  unfold mass wave
  rw [Complex.ofReal_tsum]
  apply sum_pairs a
  · exact summable_wave_norm ξ hs
  · apply hs.congr
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mass_pos _ _ _ _ _ _ _)]
  · exact fun b => summable_wave_norm ξ (hu b)
  · exact fun b => summable_wave_norm ξ (hw b)
  · exact fun b m n => split_mixedTerm (F := F) hQ ξ h a b δ _ _ τ m n

theorem positive_double (hQ : Parallelogram Q) (d₁ d₂ : Bits ι → ℝ)
    (hs : Summable (massTerm F Q h a δ τ))
    (hu : ∀ b, Summable (massTerm F Q h (plusBits a b) (d₁ b) (2*τ)))
    (hw : ∀ b, Summable (massTerm F Q 0 b (d₂ b) (2*τ))) :
    mass F Q h a δ τ ^ 2 =
      ∑ b : Bits ι, weight τ δ (d₁ b) (d₂ b) *
        (mass F Q h (plusBits a b) (d₁ b) (2*τ) *
          mass F Q 0 b (d₂ b) (2*τ)) := by
  apply Complex.ofReal_injective
  simpa only [zero_wave, Complex.ofReal_sum, Complex.ofReal_mul, pow_two] using
    mixed_double hQ 0 d₁ d₂ hs hu hw

end Recurrence

/-! ## Shell counts by congruence classes

On a fixed shell of index j, reducing coordinates modulo 2(j+1) is
injective. This elementary estimate avoids the use of volumes. -/

theorem quadratic_nsmul (hQ : Parallelogram Q) (x : V) (n : ℕ) :
    Q (n • x) = (n:ℝ)^2 * Q x := by
  have hz : Q 0 = 0 := by
    have h0 := hQ 0 0
    simp only [add_zero, sub_zero] at h0
    linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [hz]
  | one => simp
  | more n ih₀ ih₁ =>
    have h := hQ ((n+1) • x) x
    rw [show (n+1) • x - x = n • x by rw [succ_nsmul, add_sub_cancel_right],
      ← succ_nsmul, ih₀, ih₁] at h
    push_cast at h ⊢
    linear_combination h

theorem point_step (F : Grid ι →+ V) (h : V) (a : Bits ι) (k t : Grid ι) :
    point F h a (k+t) = point F h a k + (F t+F t) := by
  have hs : code a (k+t) = code a k + (t+t) := by
    ext i
    simp only [code, Pi.add_apply]
    ring
  rw [point, hs, map_add, map_add, ← add_assoc]
  rfl

variable {R : ℝ} {idx : Grid ι → ℕ}

/-- `sep` is just the lower bound on squared lengths of nonzero lattice
vectors in units of 1/R. The shift's squared norms differ from their
minimum by integer multiples of the same 1/R. -/
structure Shells (F : Grid ι →+ V) (Q : V → ℝ) (h : V) (a : Bits ι) (δ R : ℝ)
    (idx : Grid ι → ℕ) : Prop where
  pos : 0 < R
  sep : ∀ t, t ≠ 0 → 1 ≤ R * Q (F t + F t)
  least : MinAt F Q h a δ
  gap : ∀ k, R * (Q (point F h a k) - δ) = (idx k : ℝ)

theorem shell_injection (hQ : Parallelogram Q) (H : Shells F Q h a δ R idx)
    {j : ℕ} {k l : Grid ι} (hk : idx k = j) (hl : idx l = j)
    (he : ∀ i, (l i : ZMod (2*(j+1))) = (k i : ZMod (2*(j+1)))) : k = l := by
  have hh : ∀ i, ∃ v : ℤ, k i - l i = (↑(2*(j+1) : ℕ) : ℤ) * v := by
    intro i
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he i)
  choose t ht using hh
  have hkl : k = l + (j+1) • t + (j+1) • t := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    have hi := ht i
    push_cast at hi ⊢
    linear_combination hi
  by_contra hneq
  have ht0 : t ≠ 0 := by
    intro heq
    apply hneq
    simpa only [heq, smul_zero, add_zero] using hkl
  let T := (j+1) • t
  have pq := hQ (point F h a (l+T)) (F T+F T)
  rw [← point_step, ← hkl,
    show point F h a (l+T) - (F T + F T) = point F h a l by
      rw [point_step, add_sub_cancel_right]] at pq
  have hd : R * Q (F T + F T) ≤ (j:ℝ) := by
    have hx := H.gap k
    have hy := H.gap l
    rw [hk] at hx
    rw [hl] at hy
    have hm := mul_le_mul_of_nonneg_left (H.least.1 (l+T)) H.pos.le
    linarith [congrArg (fun x => R*x) pq]
  dsimp only [T] at hd
  rw [map_nsmul, ← smul_add, quadratic_nsmul hQ, mul_left_comm] at hd
  have hb := (mul_le_mul_of_nonneg_left (H.sep t ht0)
    (sq_nonneg ((↑(j+1):ℝ)))).trans hd
  push_cast at hb
  nlinarith [sq_nonneg (j:ℝ)]

theorem shell_card [Fintype ι] (hQ : Parallelogram Q) (H : Shells F Q h a δ R idx)
    {s : Finset (Grid ι)} {j : ℕ} (hj : ∀ k ∈ s, idx k = j) :
    s.card ≤ (2*(j+1)) ^ Fintype.card ι := by
  classical
  let m := 2*(j+1)
  haveI : NeZero m := ⟨by unfold m; omega⟩
  let red : Grid ι → ι → ZMod m := fun k i => k i
  have hsub : Set.MapsTo red (s : Set (Grid ι)) ↑(Finset.univ : Finset (ι → ZMod m)) :=
    fun _ _ => mem_univ _
  have hinj : Set.InjOn red ↑s := fun _ hk _ hl he =>
    shell_injection hQ H (hj _ hk) (hj _ hl) (fun i => congrFun he.symm i)
  have hcard := Finset.card_le_card_of_injOn red hsub hinj
  rw [card_univ, Fintype.card_fun, ZMod.card] at hcard
  exact hcard

/-- Multiplying every square by R gives a natural number. This
hypothesis and separation are the lattice-specific input to the bounds. -/
theorem shell_certificate
    (hR : 0 < R) (hsep : ∀ t, t ≠ 0 → 1 ≤ R * Q (F t + F t))
    (hint : ∀ k, ∃ n : ℕ, R * Q (point F h a k) = n) :
    ∃ d labels, Shells F Q h a d R labels := by
  classical
  choose n hn using hint
  have hex : ∃ m, ∃ k, n k = m := ⟨n 0,0,rfl⟩
  obtain ⟨k₀,hk₀⟩ := Nat.find_spec hex
  have hmin (k : Grid ι) : n k₀ ≤ n k := by
    rw [hk₀]
    exact Nat.find_min' hex ⟨k,rfl⟩
  refine ⟨Q (point F h a k₀), fun k => n k - n k₀, hR, hsep, ⟨?_,⟨k₀,rfl⟩⟩,?_⟩
  · intro k
    apply le_of_mul_le_mul_left _ hR
    rw [hn,hn]
    exact_mod_cast hmin k
  · intro k
    rw [mul_sub,hn,hn,Nat.cast_sub (hmin k)]

theorem finite_shell (hQ : Parallelogram Q) (H : Shells F Q h a δ R idx)
    [Fintype ι] (j : ℕ) :
    ∃ s : Finset (Grid ι), (∀ k, k ∈ s ↔ idx k = j) ∧
      s.card ≤ (2*(j+1)) ^ Fintype.card ι := by
  classical
  let m := 2*(j+1)
  haveI : NeZero m := ⟨by unfold m; omega⟩
  let red : Grid ι → ι → ZMod m := fun k i => k i
  have hinj : Set.InjOn red {k | idx k = j} :=
    fun _ hk _ hl he => shell_injection hQ H hk hl (fun i => congrFun he.symm i)
  have hfin : Set.Finite {k | idx k = j} :=
    Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
  refine ⟨hfin.toFinset, ?_, shell_card hQ H ?_⟩
  · intro k
    simp
  · intro k hk
    exact hfin.mem_toFinset.mp hk

/-- This bound uses the congruence estimate 2^r (j+1)^r. -/
noncomputable def massCap (r : ℕ) (R : ℝ) : ℝ :=
  (2:ℝ)^r * (r.factorial : ℝ) * (1 + R)^(r+1)

lemma geometric_ratio (hR : 0 < R) :
    ‖Real.exp (-Real.pi / R)‖ < 1 ∧
    1 / (1 - Real.exp (-Real.pi / R)) ≤ 1 + R := by
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hsmall : Real.exp (-Real.pi / R) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hR)
  constructor
  · rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · rw [div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-Real.pi / R))]
    have hpos := Real.exp_pos (Real.pi / R)
    have hbase := Real.add_one_le_exp (Real.pi / R)
    have hmul : 1 + R ≤ Real.exp (Real.pi / R) * R := by
      have h' := mul_le_mul_of_nonneg_right hbase hR.le
      rw [add_mul, div_mul_cancel₀ _ hR.ne', one_mul] at h'
      linarith
    rw [neg_div, Real.exp_neg]
    field_simp
    linarith

lemma mass_geometric (H : Shells F Q h a δ R idx) (ht : 1 ≤ τ) (k : Grid ι) :
    massTerm F Q h a δ τ k ≤ Real.exp (-Real.pi / R) ^ idx k := by
  rw [massTerm, ← Real.exp_nat_mul, Real.exp_le_exp, ← H.gap k]
  have h0 := H.pos
  calc
    _ ≤ -(Real.pi * 1) * (Q (point F h a k) - δ) := by
      gcongr
      · exact sub_nonneg.mpr (H.least.1 k)
    _ = _ := by field_simp

theorem mass_summable_bound [Fintype ι] (hQ : Parallelogram Q)
    (H : Shells F Q h a δ R idx) (ht : 1 ≤ τ) :
    Summable (massTerm F Q h a δ τ) ∧ mass F Q h a δ τ ≤ massCap (Fintype.card ι) R := by
  classical
  let r := Fintype.card ι
  let y := Real.exp (-Real.pi / R)
  let C := (2:ℝ)^r * (r.factorial : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hy, hfrac⟩ := geometric_ratio H.pos
  have hnonneg : 0 ≤ massTerm F Q h a δ τ := fun _ => (mass_pos _ _ _ _ _ _ _).le
  have hall (s : Finset (Grid ι)) :
      ∑ k ∈ s, massTerm F Q h a δ τ k ≤ massCap r R := by
    let J := s.image idx
    have hcov : ∀ i ∈ s, idx i ∈ J := fun _ hi => mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to hcov]
    calc
      _ ≤ ∑ j ∈ J, C * (((j + r).choose r : ℝ) * y ^ j) := by
        refine sum_le_sum ?_
        intro j _
        let t := {k ∈ s | idx k = j}
        have htj : ∀ k ∈ t, idx k = j := fun _ hk => (mem_filter.mp hk).2
        have hb : t.card ≤ 2^r * (r.factorial * (j + r).choose r) := by
          have hc := shell_card hQ H htj
          rw [mul_pow] at hc
          rw [← Nat.ascFactorial_eq_factorial_mul_choose]
          exact hc.trans (Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _))
        calc
          _ ≤ ∑ _k ∈ t, y^j := by
            refine sum_le_sum ?_
            intro k hk
            simpa only [y, htj k hk] using mass_geometric H ht k
          _ = (t.card:ℝ) * y^j := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((2:ℝ)^r * ((r.factorial : ℝ) * ((j + r).choose r : ℝ))) * y^j := by
            apply mul_le_mul_of_nonneg_right _ (by unfold y; positivity)
            exact_mod_cast hb
          _ = _ := by dsimp [C]; ring
      _ ≤ ∑' j : ℕ, C * (((j + r).choose r : ℝ) * y ^ j) := by
        apply Summable.sum_le_tsum
        · intro j _
          unfold y
          positivity
        · exact (summable_choose_mul_geometric_of_norm_lt_one r hy).mul_left C
      _ = C * (1 / (1 - y))^(r+1) := by
        rw [tsum_mul_left, one_div_pow]
        rw [tsum_choose_mul_geometric_of_norm_lt_one r hy]
      _ ≤ massCap r R := by
        have hy' : y < 1 := (le_abs_self y).trans_lt hy
        have hnn : 0 ≤ 1 / (1 - y) := by
          have hlt := sub_pos.mpr hy'
          positivity
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hfrac (r+1)) hC
  exact ⟨summable_of_sum_le hnonneg hall, Real.tsum_le_of_sum_le hnonneg hall⟩

theorem tail_ratio (H : Shells F Q h a δ R idx) (ht : 1 ≤ τ)
    {k : Grid ι} (hk : idx k ≠ 0) :
    massTerm F Q h a δ τ k ≤
      Real.exp (-(Real.pi * (τ-1)) / R) * massTerm F Q h a δ 1 k := by
  have hgap : 1 / R ≤ Q (point F h a k) - δ := by
    rw [div_le_iff₀ H.pos, mul_comm, H.gap]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have ht' : 0 ≤ Real.pi * (τ-1) := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)
  rw [massTerm, massTerm, ← Real.exp_add, Real.exp_le_exp]
  have hb := mul_le_mul_of_nonneg_left hgap ht'
  rw [neg_div, div_eq_mul_one_div]
  linarith

theorem wave_tail [Fintype ι] (ξ : V →+ ℝ) (hQ : Parallelogram Q)
    (H : Shells F Q h a δ R idx) (ht : 1 ≤ τ)
    (near : Finset (Grid ι)) (hn : ∀ k, k ∈ near ↔ idx k = 0) :
    ‖wave F Q ξ h a δ τ - ∑ k ∈ near, phase ξ (point F h a k)‖ ≤
      Real.exp (-(Real.pi * (τ-1)) / R) * massCap (Fintype.card ι) R := by
  have hsame (k) (hk : k ∈ near) :
      waveTerm F Q ξ h a δ τ k = phase ξ (point F h a k) := by
    have hv := H.gap k
    rw [(hn k).mp hk, Nat.cast_zero] at hv
    have hz := (mul_eq_zero.mp hv).resolve_left H.pos.ne'
    simp only [waveTerm, massTerm, hz, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  let C := Real.exp (-(Real.pi * (τ-1)) / R)
  let f := fun k => if k ∈ near then phase ξ (point F h a k) else 0
  let e := fun k => waveTerm F Q ξ h a δ τ k - f k
  have hpoint (k) : ‖e k‖ ≤ C * massTerm F Q h a δ 1 k := by
    dsimp only [e,f]
    split
    · next hk =>
      rw [hsame _ hk, sub_self, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (mass_pos _ _ _ _ _ _ _).le
    · next hk =>
      rw [sub_zero, wave_norm]
      exact tail_ratio H ht (mt (hn k).mpr hk)
  have hs := (mass_summable_bound hQ H ht).1
  have hf : Summable f :=
    summable_of_ne_finset_zero (s := near) fun k hk => by simp [f,hk]
  have hzero : ∑' k, f k = ∑ k ∈ near, phase ξ (point F h a k) := by
    rw [tsum_eq_sum (s := near) (fun k hk => by simp [f,hk])]
    exact sum_congr rfl fun k hk => by simp [f,hk]
  obtain ⟨hbase,hU⟩ := mass_summable_bound hQ H le_rfl
  have hc := hbase.mul_left C
  have hnorm := Summable.of_nonneg_of_le (fun k => norm_nonneg (e k)) hpoint hc
  unfold wave
  rw [← hzero, ← ((summable_wave_norm ξ hs).of_norm.tsum_sub hf)]
  calc
    _ ≤ ∑' k, ‖e k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, C * massTerm F Q h a δ 1 k :=
      hnorm.tsum_le_tsum hpoint hc
    _ ≤ _ := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le

theorem mass_tail [Fintype ι] (hQ : Parallelogram Q)
    (H : Shells F Q h a δ R idx) (ht : 1 ≤ τ)
    (near : Finset (Grid ι)) (hn : ∀ k, k ∈ near ↔ idx k = 0) :
    |mass F Q h a δ τ - near.card| ≤
      Real.exp (-(Real.pi * (τ-1)) / R) * massCap (Fintype.card ι) R := by
  have hb := wave_tail 0 hQ H ht near hn
  simp only [zero_wave, phase, AddMonoidHom.zero_apply, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hb
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using hb

/-! ## Error propagation for a single doubling level

We only bound the arithmetic errors. All finite sums of products are
exact before taking the square root and dividing. -/

section Numerics

variable {κ : Type*} {U E η : ℝ}

theorem weighted_product_error {K : Type*} [NormedField K]
    (hu : 1 ≤ U) (he : 0 ≤ E) (he' : E ≤ 1)
    {x y p q w v : K} (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U)
    (hp : ‖p - x‖ ≤ E) (hq : ‖q - y‖ ≤ E)
    (hv : ‖v‖ ≤ 1) (hw : ‖v - w‖ ≤ E) :
    ‖v * (p*q) - w * (x*y)‖ ≤ 4 * U^2 * E := by
  have hu0 : 0 ≤ U := by linarith
  have hb : ‖q‖ ≤ 2 * U := by
    linarith [norm_sub_norm_le q y]
  have hpq : ‖p*q - x*y‖ ≤ 3 * U * E := by
    rw [show p*q-x*y = (p-x)*q + x*(q-y) by ring]
    calc
      _ ≤ ‖(p-x)*q‖ + ‖x*(q-y)‖ := norm_add_le _ _
      _ ≤ E * (2 * U) + U * E := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul hp hb (norm_nonneg _) he)
          (mul_le_mul hx hq (norm_nonneg _) hu0)
      _ = _ := by ring
  rw [show v*(p*q)-w*(x*y) = v*(p*q-x*y) + (v-w)*(x*y) by ring]
  calc
    _ ≤ ‖v*(p*q-x*y)‖ + ‖(v-w)*(x*y)‖ := norm_add_le _ _
    _ ≤ 1 * (3 * U * E) + E * (U * U) := by
      rw [norm_mul, norm_mul (v-w), norm_mul x]
      exact add_le_add (mul_le_mul hv hpq (norm_nonneg _) zero_le_one)
        (mul_le_mul hw (mul_le_mul hx hy (norm_nonneg _) hu0)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) he)
    _ ≤ _ := by
      have hh : U ≤ U^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hh he]

theorem weighted_sum_error {K : Type*} [NormedField K]
    (hu : 1 ≤ U) (he : 0 ≤ E) (he' : E ≤ 1)
    (s : Finset κ) (x y p q w v : κ → K)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ U) (hy : ∀ i ∈ s, ‖y i‖ ≤ U)
    (hp : ∀ i ∈ s, ‖p i - x i‖ ≤ E) (hq : ∀ i ∈ s, ‖q i - y i‖ ≤ E)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) (hw : ∀ i ∈ s, ‖v i - w i‖ ≤ E) :
    ‖(∑ i ∈ s, v i * (p i*q i)) - ∑ i ∈ s, w i * (x i*y i)‖ ≤
      4 * s.card * U^2 * E := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ s, (4 * U^2 * E) :=
      norm_sum_le_of_le s (fun i hi =>
        weighted_product_error hu he he' (hx i hi) (hy i hi) (hp i hi) (hq i hi)
          (hv i hi) (hw i hi))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Clamp to the interval [1,U] after rounding. -/
def clamp (U x : ℝ) : ℝ := max 1 (min U x)

lemma clamp_bounds {m : ℝ} (hu : 1 ≤ U) : 1 ≤ clamp U m ∧ clamp U m ≤ U :=
  ⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩

lemma clamp_error {x m : ℝ} (hm : 1 ≤ m) (hm' : m ≤ U) :
    |clamp U x - m| ≤ |x - m| := by
  unfold clamp
  rcases le_total U x with h | h
  · rw [min_eq_left h, max_eq_right (hm.trans hm'),
      abs_of_nonneg (sub_nonneg.mpr hm'), abs_of_nonneg (sub_nonneg.mpr (hm'.trans h))]
    linarith
  · rw [min_eq_right h]
    rcases le_total 1 x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (sub_nonpos.mpr hm),
        abs_of_nonpos (sub_nonpos.mpr (h'.trans hm))]
      linarith

theorem root_error {y m : ℝ} (hy : 0 ≤ y) (hm : 1 ≤ m) :
    |Real.sqrt y - m| ≤ |y - m^2| := by
  have hp : 1 ≤ Real.sqrt y + m := by linarith [Real.sqrt_nonneg y]
  calc
    _ ≤ |Real.sqrt y - m| * (Real.sqrt y + m) :=
      le_mul_of_one_le_right (abs_nonneg _) hp
    _ = |(Real.sqrt y - m) * (Real.sqrt y + m)| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt y + m)]
    _ = _ := by rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hy]

theorem rounded_mass_error {y m approx : ℝ} (hy : 0 ≤ y) (hm : 1 ≤ m)
    (hm' : m ≤ U) (hr : |approx - Real.sqrt y| ≤ η) :
    |clamp U approx - m| ≤ |y - m^2| + η := by
  apply (clamp_error hm hm').trans
  have h := abs_sub_le approx (Real.sqrt y) m
  linarith [root_error hy hm]

theorem quotient_error {z val : ℂ} {m den : ℝ} (hd : 1 ≤ den) (hz : ‖z‖ ≤ U) :
    ‖val / (den : ℂ) - z‖ ≤ ‖val - (m : ℂ)*z‖ + U * |den - m| := by
  have hpos : 0 < den := by linarith
  have hne : (den:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [div_sub' hne, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  calc
    _ ≤ ‖val - (den : ℂ)*z‖ := div_le_self (norm_nonneg _) hd
    _ = ‖(val - (m:ℂ)*z) - ((den-m:ℝ):ℂ)*z‖ := by
      congr 1
      rw [Complex.ofReal_sub]
      ring
    _ ≤ ‖val - (m:ℂ)*z‖ + ‖((den-m:ℝ):ℂ)*z‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm U]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (abs_nonneg _))

lemma growth (N : ℝ) (hn : 1 ≤ N) (hu : 1 ≤ U) :
    4*N*U^2 + U * (4*N*U^2+1) + 1 ≤ 10*N*U^3 := by
  have hu0 : 0 ≤ U := by linarith
  have hn0 : 0 ≤ N := by linarith
  have h₁ : N*U^2 ≤ N*U^3 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 2 ≤ 3)) hn0
  have h₂ : U ≤ N*U^2 := by
    exact le_trans (show U ≤ U^2 by nlinarith)
      (le_mul_of_one_le_left (sq_nonneg _) hn)
  linarith

/-- The exact parent has mass m ≥ 1. Its estimated mass comes from a
rounded square root, clamped to [1,U]. The final argument bounds rounding
of the complex quotient itself. -/
theorem level_error {N Y m v : ℝ} {z rhs out : ℂ} (hn : 1 ≤ N)
    (hm : 1 ≤ m) (hU : m ≤ U) (hz : ‖z‖ ≤ U)
    (he : 0 ≤ E) (hη : η ≤ E)
    (hnn : 0 ≤ Y) (h1 : |Y - m^2| ≤ 4*N*U^2*E)
    (h2 : ‖rhs - (m:ℂ)*z‖ ≤ 4*N*U^2*E)
    (h3 : |v - Real.sqrt Y| ≤ η)
    (h4 : ‖out - rhs / (clamp U v : ℂ)‖ ≤ η) :
    (1 ≤ clamp U v ∧ clamp U v ≤ U) ∧
    |clamp U v - m| ≤ 10*N*U^3*E ∧ ‖out-z‖ ≤ 10*N*U^3*E := by
  have hu := hm.trans hU
  have hb := clamp_bounds (m := v) hu
  have hmerr : |clamp U v - m| ≤ (4*N*U^2+1)*E := by
    linarith [rounded_mass_error hnn hm hU h3]
  have hbound := mul_le_mul_of_nonneg_right (growth N hn hu) he
  have hUE : (4*N*U^2+1)*E ≤ U*((4*N*U^2+1)*E) :=
    le_mul_of_one_le_left ((abs_nonneg _).trans hmerr) hu
  refine ⟨hb, ?_, ?_⟩
  · linarith [(abs_nonneg _).trans h1]
  · have hq := quotient_error (val := rhs) (m := m) hb.1 hz
    have hcl := mul_le_mul_of_nonneg_left hmerr (by linarith : 0 ≤ U)
    have ht := norm_sub_le_norm_sub_add_norm_sub out (rhs / (clamp U v : ℂ)) z
    linarith

/-- A complete row of the real and complex recurrences. Inputs in the
two child families need not be independent and their frequencies do not
change. The upper bound on the children is on the true values only. -/
theorem row_error (s : Finset κ) (hs : s.Nonempty)
    (m₁ m₂ p₁ p₂ w v : κ → ℝ) (z₁ z₂ q₁ q₂ : κ → ℂ)
    (m approx : ℝ) (z out : ℂ)
    (hm : 1 ≤ m) (hU : m ≤ U) (hz : ‖z‖ ≤ U)
    (he : 0 ≤ E) (he' : E ≤ 1) (hη : η ≤ E)
    (hm₁ : ∀ i ∈ s, |m₁ i| ≤ U) (hm₂ : ∀ i ∈ s, |m₂ i| ≤ U)
    (hz₁ : ∀ i ∈ s, ‖z₁ i‖ ≤ U) (hz₂ : ∀ i ∈ s, ‖z₂ i‖ ≤ U)
    (hp₁ : ∀ i ∈ s, |p₁ i - m₁ i| ≤ E) (hp₂ : ∀ i ∈ s, |p₂ i - m₂ i| ≤ E)
    (hq₁ : ∀ i ∈ s, ‖q₁ i - z₁ i‖ ≤ E) (hq₂ : ∀ i ∈ s, ‖q₂ i - z₂ i‖ ≤ E)
    (hv : ∀ i ∈ s, |v i| ≤ 1) (hw : ∀ i ∈ s, |v i - w i| ≤ η)
    (hpos : ∀ i ∈ s, 0 ≤ v i ∧ 0 ≤ p₁ i ∧ 0 ≤ p₂ i)
    (hM : m^2 = ∑ i ∈ s, w i * (m₁ i*m₂ i))
    (hZ : (m:ℂ)*z = ∑ i ∈ s, (w i:ℂ) * (z₁ i*z₂ i))
    (hr : |approx - Real.sqrt (∑ i ∈ s, v i * (p₁ i*p₂ i))| ≤ η)
    (ho : ‖out - (∑ i ∈ s, (v i:ℂ) * (q₁ i*q₂ i)) /
        (clamp U approx : ℂ)‖ ≤ η) :
    (1 ≤ clamp U approx ∧ clamp U approx ≤ U) ∧
    |clamp U approx - m| ≤ 10*s.card*U^3*E ∧ ‖out-z‖ ≤ 10*s.card*U^3*E := by
  have hn : (1:ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr hs
  refine level_error hn hm hU hz he hη ?_ ?_ ?_ hr ho
  · refine sum_nonneg ?_
    intro i hi
    obtain ⟨hv₀,hp₁₀,hp₂₀⟩ := hpos i hi
    exact mul_nonneg hv₀ (mul_nonneg hp₁₀ hp₂₀)
  · rw [hM, ← Real.norm_eq_abs]
    apply weighted_sum_error (hm.trans hU) he he'
    · simpa only [Real.norm_eq_abs] using hm₁
    · simpa only [Real.norm_eq_abs] using hm₂
    · simpa only [Real.norm_eq_abs] using hp₁
    · simpa only [Real.norm_eq_abs] using hp₂
    · simpa only [Real.norm_eq_abs] using hv
    · exact fun i hi => by rw [Real.norm_eq_abs]; exact (hw i hi).trans hη
  · rw [hZ]
    apply weighted_sum_error (hm.trans hU) he he' s z₁ z₂ q₁ q₂
      (fun i => (w i:ℂ)) (fun i => (v i:ℂ)) hz₁ hz₂ hq₁ hq₂
    · intro i hi
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hv i hi
    · intro i hi
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hw i hi).trans hη

end Numerics

/-! ## Precision schedule -/

theorem growth_bits (r u : ℕ) :
    (10:ℝ) * 2^r * ((2:ℝ)^u)^3 ≤ 2^(r + 3*u + 12) := by
  rw [pow_add, pow_add, Nat.mul_comm 3 u, pow_mul]
  calc
    _ ≤ (2:ℝ)^12 * 2^r * ((2:ℝ)^u)^3 := by gcongr; norm_num
    _ = _ := by ring

noncomputable def budget (t J v i : ℕ) : ℝ :=
  (2:ℝ)^(i*v) / 2^(t+(J+5)*v)

theorem budget_zero (t J v : ℕ) :
    budget t J v 0 = 1 / (2:ℝ)^(t+(J+5)*v) := by simp [budget]

theorem budget_one (t J v : ℕ) {i : ℕ} (hi : i ≤ J) :
    budget t J v i ≤ 1 := by
  rw [budget, div_le_iff₀ (by positivity), one_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.mul_le_mul_right _ (by omega : i ≤ J + 5)).trans (Nat.le_add_left _ _)

theorem budget_mono (t J v i : ℕ) :
    0 < budget t J v 0 ∧ budget t J v 0 ≤ budget t J v i := by
  unfold budget
  constructor
  · positivity
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Nat.zero_mul, pow_zero]
    exact one_le_pow₀ (by norm_num)

theorem budget_succ (t J v i : ℕ) :
    budget t J v (i+1) = (2:ℝ)^v * budget t J v i := by
  unfold budget
  rw [Nat.succ_mul, pow_add]
  ring

theorem budget_final (t J v : ℕ) :
    budget t J v J = 1 / (2:ℝ)^(t+5*v) := by
  unfold budget
  rw [show t+(J+5)*v = J*v+(t+5*v) by ring, pow_add]
  field_simp

/-- The proposed terminal level suffices for the one-sided truncation
error. The shell bound may use 2^r in place of 10^r. -/
theorem decay_budget {R U : ℝ} {J p u : ℕ} (hR : 0 < R)
    (hU : U ≤ 2^u)
    (hJ : (1:ℝ) + R*((p:ℝ)+u+4) ≤ 2^J) :
    Real.exp (-(Real.pi * ((2:ℝ)^J-1)) / R) * U ≤
      (1 / (2:ℝ)^p) / 16 := by
  let N := p+u+4
  have hN : (N:ℝ) = (p:ℝ)+u+4 := by dsimp [N]; push_cast; rfl
  have hbound : (N:ℝ) ≤ (Real.pi * ((2:ℝ)^J-1)) / R := by
    rw [le_div_iff₀ hR, hN]
    have hp : 0 ≤ (2:ℝ)^J-1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have ha := le_mul_of_one_le_left hp (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
    linarith
  have hpow : (2:ℝ)^N ≤ Real.exp ((Real.pi * ((2:ℝ)^J-1)) / R) := by
    calc
      _ ≤ (Real.exp 1)^N := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp (N:ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hbound
  rw [neg_div, Real.exp_neg]
  calc
    _ ≤ ((2:ℝ)^N)⁻¹ * (2:ℝ)^u := by
      apply mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr (Real.exp_pos _).le) |>.trans
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hpow |>
        (fun h => by simpa only [one_div] using h)) (by positivity)
    _ = _ := by
      unfold N
      rw [pow_add, pow_add]
      field_simp
      ring

section Tables

/-- The two choices of shift and the binary label specify one table row. -/
def anchor (h : V) (c : Bool) : V := if c then h else 0

structure Family (F : Grid ι →+ V) (Q : V → ℝ) (h : V) (R : ℝ) where
  d : Bool → Bits ι → ℝ
  labels : Bool → Bits ι → Grid ι → ℕ
  cert : ∀ c a, Shells F Q (anchor h c) a (d c a) R (labels c a)

theorem family_exists (hR : 0 < R)
    (hsep : ∀ t, t ≠ 0 → 1 ≤ R * Q (F t + F t))
    (hint : ∀ c a k, ∃ n : ℕ, R * Q (point F (anchor h c) a k) = n) :
    Nonempty (Family F Q h R) := by
  have hs := fun c a => shell_certificate hR hsep (hint c a)
  choose d idx hd using hs
  exact ⟨d, idx, hd⟩

/-- Entries at index 0 are computed at 2^J; the entries at J are at 1. -/
noncomputable def time (J i : ℕ) : ℝ := 2^(J-i)

theorem time_lower (J i : ℕ) : 1 ≤ time J i := one_le_pow₀ (by norm_num)

theorem time_succ {J i : ℕ} (hi : i < J) :
    2 * time J (i+1) = time J i := by
  unfold time
  rw [← pow_succ', show J - (i+1) + 1 = J - i by omega]

noncomputable def entryM (S : Family F Q h R) (J i : ℕ) (c : Bool) (a : Bits ι) : ℝ :=
  mass F Q (anchor h c) a (S.d c a) (time J i)

noncomputable def entryZ (S : Family F Q h R) (ξ : V →+ ℝ) (J i : ℕ)
    (c : Bool) (a : Bits ι) : ℂ :=
  wave F Q ξ (anchor h c) a (S.d c a) (time J i)

noncomputable def edge (S : Family F Q h R) (J i : ℕ)
    (c : Bool) (a b : Bits ι) : ℝ :=
  weight (time J (i+1)) (S.d c a) (S.d c (plusBits a b)) (S.d false b)

theorem edge_bounds (S : Family F Q h R) (hQ : Parallelogram Q)
    (J i : ℕ) (c : Bool) (a b : Bits ι) :
    0 < edge S J i c a b ∧ edge S J i c a b ≤ 1 := by
  exact weight_bounds (zero_le_one.trans (time_lower J (i+1))) hQ
    (S.cert c a).least (S.cert c (plusBits a b)).least (S.cert false b).least

variable [Fintype ι]

theorem entry_bounds (S : Family F Q h R) (ξ : V →+ ℝ) (hQ : Parallelogram Q)
    (J i : ℕ) (c : Bool) (a : Bits ι) :
    1 ≤ entryM S J i c a ∧ entryM S J i c a ≤ massCap (Fintype.card ι) R ∧
      ‖entryZ S ξ J i c a‖ ≤ entryM S J i c a := by
  obtain ⟨hs,hu⟩ := mass_summable_bound hQ (S.cert c a) (time_lower J i)
  exact ⟨mass_lower (S.cert c a).least hs, hu, wave_bound ξ hs⟩

variable [DecidableEq ι]

theorem table_double (S : Family F Q h R) (ξ : V →+ ℝ) (hQ : Parallelogram Q)
    {J i : ℕ} (hi : i < J) (c : Bool) (a : Bits ι) :
    entryM S J (i+1) c a ^ 2 =
      ∑ b : Bits ι, edge S J i c a b *
        (entryM S J i c (plusBits a b) * entryM S J i false b) ∧
    (entryM S J (i+1) c a : ℂ) * entryZ S ξ J (i+1) c a =
      ∑ b : Bits ι, (edge S J i c a b : ℂ) *
        (entryZ S ξ J i c (plusBits a b) * entryZ S ξ J i false b) := by
  have hp := (mass_summable_bound hQ (S.cert c a) (time_lower J (i+1))).1
  have ht : 1 ≤ 2 * time J (i+1) := by rw [time_succ hi]; exact time_lower J i
  have hu := fun b => (mass_summable_bound hQ (S.cert c (plusBits a b)) ht).1
  have hw := fun b => (mass_summable_bound hQ (S.cert false b) ht).1
  have hm := positive_double hQ (fun b => S.d c (plusBits a b)) (S.d false) hp hu hw
  have hz := mixed_double hQ ξ (fun b => S.d c (plusBits a b)) (S.d false) hp hu hw
  rw [time_succ hi] at hm hz
  exact ⟨hm,hz⟩

structure Approx (ι : Type*) where
  m : ℕ → Bool → Bits ι → ℝ
  z : ℕ → Bool → Bits ι → ℂ
  coeff : ℕ → Bool → Bits ι → Bits ι → ℝ

/-- Error predicate on one complete layer. -/
def Accurate (S : Family F Q h R) (ξ : V →+ ℝ) (D : Approx ι) (J i : ℕ) (E : ℝ) : Prop :=
  ∀ c a, 1 ≤ D.m i c a ∧
    |D.m i c a - entryM S J i c a| ≤ E ∧
    ‖D.z i c a - entryZ S ξ J i c a‖ ≤ E

/-- The computed table entries are obtained by two finite sums, a square
root rounded and clamped to [1,U], and a final rounded complex quotient.
There is no assumption about the error of either parent relative to its
true value. -/
def Rounded (S : Family F Q h R) (D : Approx ι) (J i : ℕ) (η U : ℝ) : Prop :=
  ∀ c a, (∀ b, 0 ≤ D.coeff i c a b ∧ D.coeff i c a b ≤ 1 ∧
        |D.coeff i c a b - edge S J i c a b| ≤ η) ∧
    (∃ raw, |raw - Real.sqrt (∑ b, D.coeff i c a b *
      (D.m i c (plusBits a b) * D.m i false b))| ≤ η ∧ D.m (i+1) c a = clamp U raw) ∧
    ‖D.z (i+1) c a - (∑ b, (D.coeff i c a b : ℂ) *
      (D.z i c (plusBits a b) * D.z i false b)) / (D.m (i+1) c a : ℂ)‖ ≤ η

theorem table_one_step {S : Family F Q h R} (hQ : Parallelogram Q)
    {J i : ℕ} {ξ : V →+ ℝ} {D : Approx ι} {E η U : ℝ}
    (hi : i < J) (hU : massCap (Fintype.card ι) R ≤ U)
    (he : 0 ≤ E) (he' : E ≤ 1) (hη : η ≤ E)
    (hc : Accurate S ξ D J i E) (hr : Rounded S D J i η U) :
    Accurate S ξ D J (i+1) (10 * 2^(Fintype.card ι) * U^3 * E) := by
  intro c a
  obtain ⟨hm, hu, hz⟩ := entry_bounds S ξ hQ J (i+1) c a
  obtain ⟨hmul,hzmul⟩ := table_double S ξ hQ hi c a
  obtain ⟨hcoeff, ⟨raw,hraw,hmraw⟩, hout⟩ := hr c a
  rw [hmraw] at hout
  have hcm (c' a') : |entryM S J i c' a'| ≤ U := by
    obtain ⟨hl,hb,_⟩ := entry_bounds S ξ hQ J i c' a'
    rw [abs_of_nonneg (zero_le_one.trans hl)]
    exact hb.trans hU
  have hcz (c' a') : ‖entryZ S ξ J i c' a'‖ ≤ U := by
    obtain ⟨_,hb,hl⟩ := entry_bounds S ξ hQ J i c' a'
    exact hl.trans (hb.trans hU)
  have hrow := row_error (univ : Finset (Bits ι)) univ_nonempty
    (fun b => entryM S J i c (plusBits a b)) (entryM S J i false)
    (fun b => D.m i c (plusBits a b)) (D.m i false)
    (edge S J i c a) (D.coeff i c a)
    (fun b => entryZ S ξ J i c (plusBits a b)) (entryZ S ξ J i false)
    (fun b => D.z i c (plusBits a b)) (D.z i false)
    _ raw _ _ hm (hu.trans hU) (hz.trans (hu.trans hU)) he he' hη
    (fun _ _ => hcm _ _) (fun _ _ => hcm _ _)
    (fun _ _ => hcz _ _) (fun _ _ => hcz _ _)
    (fun _ _ => (hc _ _).2.1) (fun _ _ => (hc _ _).2.1)
    (fun _ _ => (hc _ _).2.2) (fun _ _ => (hc _ _).2.2)
    (fun b _ => (abs_of_nonneg (hcoeff b).1).le.trans (hcoeff b).2.1)
    (fun b _ => (hcoeff b).2.2)
    (fun b _ => ⟨(hcoeff b).1, zero_le_one.trans (hc _ _).1, zero_le_one.trans (hc _ _).1⟩)
    hmul hzmul hraw hout
  have hcard : ((univ : Finset (Bits ι)).card : ℝ) = 2 ^ Fintype.card ι := by
    simp [Bits]
  rw [hcard] at hrow
  rw [hmraw]
  exact ⟨hrow.1.1, hrow.2⟩

/-- Input nearest points are exact. Each phase at that finite set is
known to r+4 extra bits. One final complex rounding can lose 3η/4. -/
def Seeded (S : Family F Q h R) (ξ : V →+ ℝ) (D : Approx ι) (η : ℝ) : Prop :=
  ∀ c a, ∃ (near : Finset (Grid ι)) (values : Grid ι → ℂ),
    (∀ k, k ∈ near ↔ S.labels c a k = 0) ∧ D.m 0 c a = near.card ∧
    (∀ k ∈ near, ‖values k - phase ξ (point F (anchor h c) a k)‖ ≤
      η / (16 * 2^Fintype.card ι)) ∧
    ‖D.z 0 c a - ∑ k ∈ near, values k‖ ≤ 3*η/4

omit [DecidableEq ι] in
theorem table_initial {S : Family F Q h R} (hQ : Parallelogram Q)
    {J p u : ℕ} {ξ : V →+ ℝ} {D : Approx ι}
    (hU : massCap (Fintype.card ι) R ≤ 2^u)
    (hJ : (1:ℝ) + R*((p:ℝ)+u+4) ≤ 2^J) (seed : Seeded S ξ D (1 / (2:ℝ)^p)) :
    Accurate S ξ D J 0 (1 / (2:ℝ)^p) := by
  intro c a
  obtain ⟨near,values,hn,hm,hph,hr⟩ := seed c a
  have H := S.cert c a
  obtain ⟨k₀,hk₀⟩ := H.least.2
  have hne : near.Nonempty := by
    refine ⟨k₀, (hn k₀).mpr ?_⟩
    have he := H.gap k₀
    rw [hk₀,sub_self,mul_zero] at he
    exact_mod_cast he.symm
  have hcard : (near.card:ℝ) ≤ (2:ℝ) ^ Fintype.card ι := by
    have hb := shell_card (s := near) (j := 0) hQ H (fun k hk => (hn k).mp hk)
    simp only [Nat.zero_add, Nat.mul_one] at hb
    exact_mod_cast hb
  have hδ := decay_budget H.pos hU hJ
  have hmass := (mass_tail hQ H (time_lower J 0) near hn).trans hδ
  have hwave := (wave_tail ξ hQ H (time_lower J 0) near hn).trans hδ
  let η := 1 / (2:ℝ)^p
  have hpos : 0 < η := by unfold η; positivity
  have hsum : ‖(∑ k ∈ near, values k) - ∑ k ∈ near, phase ξ (point F (anchor h c) a k)‖
      ≤ η / 16 := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _k ∈ near, η / (16 * 2^Fintype.card ι) := norm_sum_le_of_le _ hph
      _ = (near.card : ℝ) * (η / (16 * 2^Fintype.card ι)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2:ℝ)^Fintype.card ι * (η / (16 * 2^Fintype.card ι)) := by gcongr
      _ = _ := by field_simp
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast Finset.card_pos.mpr hne
  · unfold entryM
    rw [abs_sub_comm]
    exact hmass.trans (by change η / 16 ≤ η; linarith)
  · unfold entryZ
    calc
      _ ≤ ‖D.z 0 c a - ∑ k ∈ near, values k‖ +
          ‖(∑ k ∈ near, values k) - wave F Q ξ (anchor h c) a (S.d c a) (time J 0)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (3*η/4) + (η/16 + η/16) := by
        apply add_le_add hr
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add hsum (by rw [norm_sub_rev]; exact hwave))
      _ ≤ _ := by change 3*η/4 + (η/16 + η/16) ≤ η; linarith

omit [Fintype ι] [DecidableEq ι] in
lemma accurate_mono {S : Family F Q h R} {J i : ℕ} {ξ : V →+ ℝ}
    {D : Approx ι} {e e' : ℝ} (h : Accurate S ξ D J i e) (he : e ≤ e') :
    Accurate S ξ D J i e' := fun c a =>
  ⟨(h c a).1, (h c a).2.1.trans he, (h c a).2.2.trans he⟩

/-- All levels, including the approximate square root and quotient.
The hypotheses only specify the nearest-term initialization and the
local rounding on each transition. No intermediate error is assumed. -/
theorem all_levels {S : Family F Q h R} (hQ : Parallelogram Q)
    {t J u v : ℕ} {ξ : V →+ ℝ} {D : Approx ι}
    (hv : v = Fintype.card ι + 3*u + 12) (hU : massCap (Fintype.card ι) R ≤ 2^u)
    (hJ : (1:ℝ) + R*((↑(t+(J+5)*v):ℝ)+u+4) ≤ 2^J)
    (seed : Seeded S ξ D (budget t J v 0))
    (steps : ∀ i < J, Rounded S D J i (budget t J v 0) (2^u)) :
    ∀ i ≤ J, Accurate S ξ D J i (budget t J v i) := by
  intro i hi
  induction i with
  | zero =>
    rw [budget_zero] at seed ⊢
    exact table_initial hQ hU hJ seed
  | succ i ih =>
    obtain ⟨hη, he⟩ := budget_mono t J v i
    have he₀ := hη.le.trans he
    have hr := table_one_step hQ hi hU he₀ (budget_one t J v (by omega : i ≤ J)) he
      (ih (by omega)) (steps i hi)
    apply accurate_mono hr
    rw [budget_succ]
    apply mul_le_mul_of_nonneg_right _ he₀
    rw [hv]
    exact growth_bits _ _

theorem final_level {S : Family F Q h R} (hQ : Parallelogram Q)
    {t J u v : ℕ} {ξ : V →+ ℝ} {D : Approx ι}
    (hv : v = Fintype.card ι + 3*u + 12) (hU : massCap (Fintype.card ι) R ≤ 2^u)
    (hJ : (1:ℝ) + R*((↑(t+(J+5)*v):ℝ)+u+4) ≤ 2^J)
    (seed : Seeded S ξ D (budget t J v 0))
    (steps : ∀ i < J, Rounded S D J i (budget t J v 0) (2^u)) :
    Accurate S ξ D J J (1 / (2:ℝ)^(t+5*v)) := by
  rw [← budget_final t J v]
  exact all_levels hQ hv hU hJ seed steps J le_rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Restoring the Gaussian normalizing factor at scale one. -/
theorem restore {a : Bits ι} {d : ℝ} (ξ : V →+ ℝ) :
    (Real.exp (-(Real.pi * d)) : ℂ) * wave F Q ξ h a d 1 =
    ∑' k, (Real.exp (-(Real.pi * Q (point F h a k))) : ℂ) *
      phase ξ (point F h a k) := by
  rw [wave, ← tsum_mul_left]
  refine tsum_congr ?_
  intro k
  rw [waveTerm, ← mul_assoc, ← Complex.ofReal_mul, massTerm, ← Real.exp_add]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
lemma restored_budget (t u v : ℕ) (hv : u+3 ≤ 5*v) :
    (1 + (2:ℝ)^u) * (1 / (2:ℝ)^(t+5*v)) ≤
      (1 / (2:ℝ)^t) / 4 := by
  have hl : 1 ≤ (2:ℝ)^u := one_le_pow₀ (by norm_num)
  have hh : 4 * (1 + (2:ℝ)^u) ≤ (2:ℝ)^(5*v) := by
    calc
      _ ≤ (2:ℝ)^(u+3) := by rw [pow_add]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  rw [pow_add (2:ℝ) t]
  field_simp
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma restore_error {out y z : ℂ} {A B E U δ : ℝ}
    (ha : |A| ≤ 1) (hab : |A-B| ≤ E) (hz : ‖z‖ ≤ U)
    (he : ‖y-z‖ ≤ E) (hr : ‖out - (A:ℂ)*y‖ ≤ δ/4)
    (he' : (1+U)*E ≤ δ/4) (hδ : 0 < δ) :
    ‖out - (B:ℂ)*z‖ < δ := by
  have hp : 0 ≤ E := (norm_nonneg _).trans he
  have hq : ‖(A:ℂ)*y - (B:ℂ)*z‖ ≤ (1+U)*E := by
    rw [show (A:ℂ)*y-(B:ℂ)*z = (A:ℂ)*(y-z) + ((A-B:ℝ):ℂ)*z by
      rw [Complex.ofReal_sub]; ring]
    calc
      _ ≤ ‖(A:ℂ)*(y-z)‖ + ‖((A-B:ℝ):ℂ)*z‖ := norm_add_le _ _
      _ ≤ 1 * E + E * U := by
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
            Real.norm_eq_abs,Real.norm_eq_abs]
        exact add_le_add (mul_le_mul ha he (norm_nonneg _) zero_le_one)
          (mul_le_mul hab hz (norm_nonneg _) hp)
      _ = _ := by ring
  linarith [norm_sub_le_norm_sub_add_norm_sub out ((A:ℂ)*y) ((B:ℂ)*z)]

/-- Absolute error guarantee for the unnormalized, linearly twisted
Gaussian. This theorem combines convergence, the exact mixed-phase
duplication, nearest-point truncation, and all numerical row steps. -/
theorem recovered_sum {S : Family F Q h R} (hQ : Parallelogram Q)
    {t J u v : ℕ} {ξ : V →+ ℝ} {D : Approx ι}
    (hv : v = Fintype.card ι + 3*u + 12) (hU : massCap (Fintype.card ι) R ≤ 2^u)
    (hJ : (1:ℝ) + R*((↑(t+(J+5)*v):ℝ)+u+4) ≤ 2^J)
    (seed : Seeded S ξ D (budget t J v 0))
    (steps : ∀ i < J, Rounded S D J i (budget t J v 0) (2^u))
    (c : Bool) (a : Bits ι) (factor : ℝ) (out : ℂ)
    (hfactor : |factor| ≤ 1)
    (happrox : |factor - Real.exp (-(Real.pi * S.d c a))| ≤ budget t J v 0)
    (hfinal : ‖out - (factor:ℂ) * D.z J c a‖ ≤ (1 / (2:ℝ)^t) / 4) :
    ‖out - ∑' k, (Real.exp (-(Real.pi * Q (point F (anchor h c) a k))) : ℂ) *
      phase ξ (point F (anchor h c) a k)‖ < 1 / (2:ℝ)^t := by
  have hacc := (final_level hQ hv hU hJ seed steps c a).2.2
  have hη := (budget_mono t J v J).2
  rw [budget_final] at hη
  obtain ⟨_,hm,hz⟩ := entry_bounds S ξ hQ J J c a
  have hsize := hz.trans (hm.trans hU)
  have hc : entryZ S ξ J J c a = wave F Q ξ (anchor h c) a (S.d c a) 1 := by
    simp [entryZ,time]
  rw [← restore (d := S.d c a), ← hc]
  exact restore_error hfactor (happrox.trans hη) hsize hacc hfinal
    (restored_budget t u v (by omega)) (by positivity)

/-! ## Concrete sufficient hypotheses -/

omit [Fintype ι] [DecidableEq ι] in
/-- Separation follows from integrality of scaled norms, positive
definiteness and injectivity. The shifts include the unshifted lattice. -/
theorem family_of_integral (hR : 0 < R)
    (hint : ∀ c a k, ∃ n : ℕ, R * Q (point F (anchor h c) a k) = n)
    (hinj : Function.Injective F) (hpos : ∀ x : V, x ≠ 0 → 0 < Q x) :
    Nonempty (Family F Q h R) := by
  apply family_exists hR _ hint
  intro t ht
  have hcode : code (fun _ => false) t = t+t := by
    ext i
    simp [code,digit,two_mul]
  have hp : point F (anchor h false) (fun _ => false) t = F t + F t := by
    rw [point, hcode, map_add, show anchor h false = 0 by rfl, zero_add]
  have hn : F t + F t ≠ 0 := by
    intro he
    have h0 : t+t = 0 := hinj (by rw [map_add, he, map_zero])
    apply ht
    ext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    omega
  obtain ⟨n,he⟩ := hint false (fun _ => false) t
  rw [hp] at he
  have hpn := mul_pos hR (hpos _ hn)
  rw [he] at hpn ⊢
  have hn' : (0:ℕ) < n := by exact_mod_cast hpn
  exact_mod_cast (Nat.succ_le_of_lt hn')

omit [DecidableEq ι] in
/-- The common denominator for the half-basis, the shift, and the
metric gives the required discrete labels. -/
theorem matrix_family (B G : ι → ι → ℝ) (shift : ι → ℝ) {d g : ℕ}
    (hd : 0 < d) (hg : 0 < g)
    (hb : ∀ i j, ∃ z : ℤ, (d:ℝ) * (B i j / 2) = z)
    (hc : ∀ i, ∃ z : ℤ, (d:ℝ) * shift i = z)
    (hG : ∀ i j, ∃ z : ℤ, (g:ℝ) * G i j = z)
    (hinj : Function.Injective (halfBasis B))
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < matrixQ G x) :
    Nonempty (Family (halfBasis B) (matrixQ G) shift ((g:ℝ) * d^2)) := by
  refine family_of_integral (by positivity) ?_ hinj hpos
  choose e he using hb
  choose f hf using hG
  intro c a k
  let x := point (halfBasis B) (anchor shift c) a k
  have hx (i : ι) : ∃ z : ℤ, (d:ℝ) * x i = z := by
    obtain ⟨m,hm⟩ : ∃ m : ℤ, (d:ℝ) * anchor shift c i = m := by
      cases c
      · exact ⟨0, by simp [anchor]⟩
      · exact hc i
    refine ⟨m + ∑ j, e i j * code a k j, ?_⟩
    change (d:ℝ) * (anchor shift c i + ∑ j, B i j * (code a k j:ℝ) / 2) = _
    rw [mul_add,hm,Int.cast_add,Int.cast_sum,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul, ← he]
    ring
  choose v hv using hx
  let M := ∑ i, ∑ j, v i * f i j * v j
  have hq : (g:ℝ) * d^2 * matrixQ G x = M := by
    unfold M matrixQ
    rw [Int.cast_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul,Int.cast_mul, ← hv, ← hv, ← hf]
    ring
  have hnn : 0 ≤ matrixQ G x := by
    by_cases hx0 : x = 0
    · simp [hx0,matrixQ]
    · exact (hpos x hx0).le
  have hn : 0 ≤ (M:ℝ) := by rw [← hq]; positivity
  have hmn : 0 ≤ M := by exact_mod_cast hn
  refine ⟨M.toNat, hq.trans ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg hmn).symm

lemma linear_dominated {j : ℕ} (h : 3 ≤ j) : 2*j+1 ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    omega

/-- An explicit logarithmic recursion depth suffices even though p
contains the depth itself. -/
theorem depth_bound (t u v q : ℕ) :
    let j := max 3 (Nat.clog 2 (1 + q*(t+u+5*v+4)))
    let J := 2*j
    1 + (q:ℝ) * ((↑(t+(J+5)*v):ℝ) + u + 4) ≤ (2:ℝ)^J := by
  let j := max 3 (Nat.clog 2 (1 + q*(t+u+5*v+4)))
  have hx : 2*j+1 ≤ 2^j := linear_dominated (le_max_left _ _)
  have hy : 1 + q*(t+u+5*v+4) ≤ 2^j :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))
  have hz : 1 + q*(t+(2*j+5)*v+u+4) ≤ 2^(2*j) := by
    rw [two_mul j, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul hx hy)
    let r := t + u + 4*v + 4
    have ha : 1 + q*(t+(j+j+5)*v+u+4) +
        (2*j + 2*j*q*r) = (2*j+1) * (1 + q*(t+u+5*v+4)) := by
      dsimp [r]
      ring
    exact ha ▸ Nat.le_add_right _ _
  exact_mod_cast hz

end Tables

#print axioms pairEquiv
#print axioms point_pair
#print axioms point_matrix
#print axioms matrix_parallelogram
#print axioms minimum_gap
#print axioms weight_bounds
#print axioms mass_lower
#print axioms wave_bound
#print axioms mixed_double
#print axioms positive_double
#print axioms shell_injection
#print axioms shell_card
#print axioms shell_certificate
#print axioms finite_shell
#print axioms mass_summable_bound
#print axioms wave_tail
#print axioms mass_tail
#print axioms weighted_product_error
#print axioms weighted_sum_error
#print axioms level_error
#print axioms row_error
#print axioms growth_bits
#print axioms decay_budget
#print axioms family_exists
#print axioms family_of_integral
#print axioms matrix_family
#print axioms depth_bound
#print axioms edge_bounds
#print axioms entry_bounds
#print axioms table_double
#print axioms table_one_step
#print axioms table_initial
#print axioms all_levels
#print axioms final_level
#print axioms restore
#print axioms recovered_sum

end ECIdentity.Doubling

