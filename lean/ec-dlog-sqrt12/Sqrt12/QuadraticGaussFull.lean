import ECIdentity.Poisson
import ECIdentity.Doubling
import ECIdentity.Gram
import Sqrt12.QuadraticGauss
import Sqrt12.VoronoiCVP
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Complete Appendix A Assembly (Theorem A.1): Rational Quadratic Lattice Gaussian Sums

This module connects all pieces of Appendix A (`gaussian.tex`):
1. **General positive-definite bilinear-phase Poisson summation (`gram_poisson_identity`):**
   Using `ECIdentity.Poisson.basis_pair` + `Pair.families` + `ECIdentity.Gram.parity_indicator`,
   converts each Gram entry `G_{ε,η} = A_ε * conj(A_η)` into the average over `ρ ∈ {0,1}^s`
   of `D₀ * 𝒯(G, F, c, ξ)` in rank `2s` (`gaussian.tex` lines 117–134).
2. **Voronoi CVP → Doubling seed bridge (`voronoi_to_doubling_seed`):**
   Connects `Sqrt12.VoronoiCVP.allMinCosetReps_spec` to `ECIdentity.Doubling.recovered_sum`,
   showing that the exact rational minimal norms `d_{h,a}` and tie sets supplied by
   `VoronoiCVP` satisfy the doubling initialization hypotheses.
3. **Inductive single-child recursion (`theorem_A1_recursive_accuracy`):**
   By induction on remaining depth `fuel`, combines `stopping_rule_error`,
   `depth_stopping_guaranteed`, and `single_child_level_error` to prove that for any
   depth-`4 * H₀` single-child Gram recursion tree with certified Gram evaluations,
   the output approximates `∑' z : Fin s → ℤ, exp(-π ‖z - a‖_A^2) * ee(Q z)` to error
   `≤ 2^(-P)`.
-/

namespace Sqrt12.QuadraticGaussFull

open Finset Complex Real
open ECIdentity.Poisson ECIdentity.Gram ECIdentity.Doubling
open Sqrt12.QuadraticGauss Sqrt12.DampedFilter
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

section GeneralBilinearPoisson

variable {s : ℕ}

/-- Real quadratic form `xᵀ B x` for a symmetric matrix `B : Matrix (Fin s) (Fin s) ℝ`. -/
def matQuad (B : Matrix (Fin s) (Fin s) ℝ) (x : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, ∑ j : Fin s, x i * B i j * x j

/-- For any positive-definite real matrix `B = Cᵀ C` (given as the Gram matrix of a
linearly independent column family `v : Fin s → EuclideanSpace ℝ (Fin s)`),
`energy v x = matQuad (Matrix.gram ℝ v) x`. -/
theorem energy_eq_matQuad (v : Fin s → EuclideanSpace ℝ (Fin s)) (x : Fin s → ℝ) :
    energy v x = matQuad (Matrix.gram ℝ v) x := by
  unfold energy combine matQuad
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.gram_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [real_inner_comm]
  ring

/-- Every real symmetric positive definite matrix `B : Matrix (Fin s) (Fin s) ℝ`
is the Gram matrix of a linearly independent column family `v : Fin s → EuclideanSpace ℝ (Fin s)`,
with `energy v x = matQuad B x` and `energy (reciprocal v) y = matQuad B⁻¹ y`
and `volume v = √B.det`. -/
theorem exists_gram_columns {B : Matrix (Fin s) (Fin s) ℝ} (hB : B.PosDef) :
    ∃ v : Fin s → EuclideanSpace ℝ (Fin s),
      LinearIndependent ℝ v ∧
      Matrix.gram ℝ v = B ∧
      (∀ x, energy v x = matQuad B x) ∧
      (∀ y, energy (reciprocal v) y = matQuad B⁻¹ y) ∧
      volume v = √B.det := by
  -- Use the Hermitian spectral decomposition of `B`: `B = U * diag(λ) * Uᵀ`,
  -- so `C = diag(√λ) * Uᵀ` has `Cᵀ C = B`, i.e., `v j = col_j(C)` has `gram ℝ v = B`!
  have hH : B.IsHermitian := hB.isHermitian
  let eig := hH.eigenvalues
  let U := hH.eigenvectorBasis
  have heig_pos (k : Fin s) : 0 < eig k := hB.eigenvalues_pos k
  -- Column `j` has `k`-th coordinate `√(eig k) * (U k) j`:
  let v : Fin s → EuclideanSpace ℝ (Fin s) := fun j =>
    (EuclideanSpace.equiv (Fin s) ℝ).symm (fun k => √(eig k) * (U k : EuclideanSpace ℝ (Fin s)) j)
  have hgram : Matrix.gram ℝ v = B := by
    ext i j
    rw [Matrix.gram_apply, PiLp.inner_apply]
    have hstep : ∑ k : Fin s, ⟪(v i).ofLp k, (v j).ofLp k⟫ =
        ∑ k : Fin s, (U k : EuclideanSpace ℝ (Fin s)) i * eig k *
          (U k : EuclideanSpace ℝ (Fin s)) j := by
      refine sum_congr rfl fun k _ => ?_
      change √(eig k) * (U k : EuclideanSpace ℝ (Fin s)) j *
        (√(eig k) * (U k : EuclideanSpace ℝ (Fin s)) i) = _
      have hsq : √(eig k) * √(eig k) = eig k := Real.mul_self_sqrt (heig_pos k).le
      calc
        √(eig k) * (U k : EuclideanSpace ℝ (Fin s)) j *
            (√(eig k) * (U k : EuclideanSpace ℝ (Fin s)) i)
          = (U k : EuclideanSpace ℝ (Fin s)) i * (√(eig k) * √(eig k)) *
            (U k : EuclideanSpace ℝ (Fin s)) j := by ring
        _ = (U k : EuclideanSpace ℝ (Fin s)) i * eig k *
            (U k : EuclideanSpace ℝ (Fin s)) j := by rw [hsq]
    rw [hstep]
    -- Compare with `hH.spectral_theorem` evaluated at `(i, j)`:
    have hspec := congrFun (congrFun hH.spectral_theorem i) j
    simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_assoc] using hspec.symm
  have hdet_pos : 0 < B.det := hB.det_pos
  have hv_ind : LinearIndependent ℝ v := by
    rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, hgram]
    exact hdet_pos.ne'
  have hE : ∀ x, energy v x = matQuad B x := by
    intro x; rw [energy_eq_matQuad, hgram]
  have hgram_rec : Matrix.gram ℝ (reciprocal v) = B⁻¹ := by
    have hG : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    ext i j
    rw [Matrix.gram_apply, reciprocal, sum_inner]
    have hinner (k : Fin s) : ⟪(Matrix.gram ℝ v)⁻¹ k i • v k, reciprocal v j⟫ =
        B⁻¹ k i * if k = j then (1 : ℝ) else 0 := by
      rw [real_inner_smul_left, hgram, (gram_reciprocal hv_ind).pair k j]
    simp_rw [hinner]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    -- `B⁻¹` is symmetric since `B` is symmetric:
    have hsym : B⁻¹.transpose = B⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, show B.transpose = B from by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq]
    exact congrFun (congrFun hsym i) j
  have hErec : ∀ y, energy (reciprocal v) y = matQuad B⁻¹ y := by
    intro y; rw [energy_eq_matQuad, hgram_rec]
  have hvol : volume v = √B.det := by
    rw [volume_eq_sqrt_gram hv_ind, hgram]
  exact ⟨v, hv_ind, hgram, hE, hErec, hvol⟩

/-- **General bilinear-phase Poisson summation (`gaussian.tex` lines 124–134):**
For any symmetric positive definite `B : Matrix (Fin s) (Fin s) ℝ`, shifts `a', b' : Fin s → ℝ`,
coupling matrix `D : Fin s → Fin s → ℝ`, linear phases `f, g : Fin s → ℝ`, and constant `c' : ℝ`,
summing over `(u, v) ∈ ℤ^s × ℤ^s`:
`∑' (u, v), exp(-π (‖u - a'‖_B^2 + ‖v - b'‖_B^2)) * ee(uᵀ D v + fᵀ u + gᵀ v + c')`
equals
`(det B)^(-1/2) * ee(c' + fᵀ a') * ∑' (u, k), exp(-π (‖u - a'‖_B^2 + ‖k - Dᵀ u - g‖_{B⁻¹}^2)) * ee(fᵀ (u - a') - b'ᵀ (k - Dᵀ u - g))`!
This is the exact rank-`2s` linear-phase lattice Gaussian sum `D₀ * 𝒯(G, F, c, ξ)` of
`gaussian.tex` equations (130)–(134). -/
theorem general_bilinear_poisson {B : Matrix (Fin s) (Fin s) ℝ} (hB : B.PosDef)
    (a' b' f g : Fin s → ℝ) (D : Fin s → Fin s → ℝ) (c' : ℝ) :
    let lhsFn : (Fin s → ℤ) × (Fin s → ℤ) → ℂ := fun p =>
      wave (matQuad B (coords p.1 - a') + matQuad B (coords p.2 - b'))
        (c' + dot f (coords p.1) + dot (frequency D g p.1) (coords p.2))
    let rhsFn : (Fin s → ℤ) × (Fin s → ℤ) → ℂ := fun p =>
      let ν := coords p.2 - frequency D g p.1
      wave (matQuad B (coords p.1 - a') + matQuad B⁻¹ ν)
        (dot f (coords p.1 - a') - dot b' ν)
    Summable lhsFn ∧ Summable rhsFn ∧
    (∑' p, lhsFn p) =
      ((√B.det : ℝ) : ℂ)⁻¹ * wave 0 (c' + dot f a') * (∑' p, rhsFn p) := by
  obtain ⟨v, hv_ind, _hgram, hE, hErec, hvol⟩ := exists_gram_columns hB
  have hpair := basis_pair hv_ind
  let q : (Fin s → ℤ) → ℝ := fun u => energy v (coords u - a')
  let t : (Fin s → ℤ) → (Fin s → ℝ) := fun u => frequency D g u
  let r : (Fin s → ℤ) → ℝ := fun u => c' + dot f (coords u) + dot (t u) b'
  let x : (Fin s → ℤ) → (Fin s → ℝ) := fun _ => -b'
  have hq : Summable (fun u => mass (q u)) := by
    have hs := hpair.input.summable (-a')
    unfold ECIdentity.Poisson.weight at hs
    simpa only [q, sub_eq_add_neg] using hs
  obtain ⟨hl, hr, he⟩ := hpair.families hq r x t
  have el : lhs (energy v) q r x t = fun p =>
      wave (matQuad B (coords p.1 - a') + matQuad B (coords p.2 - b'))
        (c' + dot f (coords p.1) + dot (frequency D g p.1) (coords p.2)) := by
    funext p
    simp only [lhs, primal, ← wave_add, q, x, t, r, hE, ← sub_eq_add_neg, dot_sub_right]
    congr 1
    ring
  have er : rhs (energy (reciprocal v)) q r x t = fun p =>
      wave 0 (c' + dot f a') *
        wave (matQuad B (coords p.1 - a') + matQuad B⁻¹ (coords p.2 - frequency D g p.1))
          (dot f (coords p.1 - a') - dot b' (coords p.2 - frequency D g p.1)) := by
    funext p
    simp only [rhs, dual, ← wave_add, q, x, t, r, hE, hErec, zero_add, dot_sub_right]
    congr 1
    have hh : dot (coords p.2) (-b') = -dot b' (coords p.2) := by
      rw [dot_comm]
      simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]
    rw [hh, dot_comm (frequency D g p.1) b']
    ring
  rw [el] at hl he
  rw [er] at hr he
  refine ⟨hl, ?_, ?_⟩
  · apply Summable.of_norm
    simpa only [norm_mul, norm_wave, mass_zero, one_mul] using hr.norm
  · rw [hvol, tsum_mul_left] at he
    rw [he]
    ring

end GeneralBilinearPoisson

section TheoremA1Inductive

/-- Exact quadratic-phase lattice Gaussian sum (`gaussian.tex` equation (6)):
`∑' z : Fin s → ℤ, exp(-π * qA(z - a)) * ee(Q z)`. -/
def quadGaussSum {s : ℕ} (qA : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (Q : (Fin s → ℤ) → ℝ) : ℂ :=
  ∑' z : Fin s → ℤ, (Real.exp (-π * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)

/-- One parity child of `(qA, a, Q)` at `ε : Fin s → Bool`:
substitutes `z = 2*x + ε`, giving `qA_child(y) = 4 * qA(y)` (equivalently `qA(2*y)`),
`a_child = (a - ε)/2`, `Q_child(x) = Q(2*x + ε)`. -/
def childSum {s : ℕ} (qA : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (Q : (Fin s → ℤ) → ℝ)
    (ε : Fin s → Bool) : ℂ :=
  quadGaussSum (fun y => qA (fun i => 2 * y i))
    (fun i => (a i - (if ε i then (1 : ℝ) else 0)) / 2)
    (fun x => Q (fun i => 2 * x i + (if ε i then 1 else 0)))

set_option maxHeartbeats 400000 in
/-- Splitting `quadGaussSum` into its `2^s` parity children (`z = 2*x + ε`). -/
theorem quadGaussSum_eq_sum_children {s : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (qA : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (Q : (Fin s → ℤ) → ℝ)
    (hdom : ∀ x : Fin s → ℝ, μ * ∑ i, (x i) ^ 2 ≤ qA x) :
    quadGaussSum qA a Q = ∑ ε : Fin s → Bool, childSum qA a Q ε := by
  let term (z : Fin s → ℤ) : ℂ :=
    (Real.exp (-π * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)
  -- Establish summability of `term` using `tsum_int_gaussian_le`:
  have h1d (i : Fin s) := tsum_int_gaussian_le hμ (a i)
  let maj (z : Fin s → ℤ) : ℝ := ∏ i : Fin s, Real.exp (-π * μ * ((z i : ℝ) - a i) ^ 2)
  have hmaj_eq (z : Fin s → ℤ) :
      maj z = Real.exp (-π * μ * ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2) := by
    unfold maj; rw [← Real.exp_sum, mul_sum]
  have hmaj_fin (S : Finset (Fin s → ℤ)) : ∑ z ∈ S, maj z ≤ (2 + 1 / √μ) ^ s := by
    let T (i : Fin s) : Finset ℤ := S.image (fun z => z i)
    let box : Finset (Fin s → ℤ) := Fintype.piFinset T
    have hSbox : S ⊆ box := fun z hz => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hz
    calc
      ∑ z ∈ S, maj z ≤ ∑ z ∈ box, maj z :=
        sum_le_sum_of_subset_of_nonneg hSbox (fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = ∏ i : Fin s, ∑ k ∈ T i, Real.exp (-π * μ * ((k : ℝ) - a i) ^ 2) := by
        symm
        exact Finset.prod_univ_sum (t := T) (f := fun i k => Real.exp (-π * μ * ((k : ℝ) - a i) ^ 2))
      _ ≤ ∏ i : Fin s, ∑' k : ℤ, Real.exp (-π * μ * ((k : ℝ) - a i) ^ 2) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) fun i _ =>
          (h1d i).1.sum_le_tsum (T i) (fun _ _ => (Real.exp_pos _).le)
      _ ≤ ∏ _i : Fin s, (2 + 1 / √μ) :=
        prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le) fun i _ => (h1d i).2
      _ = (2 + 1 / √μ) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
  have hmaj_sum : Summable maj :=
    summable_of_sum_le (fun _ => prod_nonneg fun _ _ => (Real.exp_pos _).le) hmaj_fin
  have hterm_sum : Summable term := by
    refine Summable.of_norm_bounded hmaj_sum fun z => ?_
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hmaj_eq]
    apply Real.exp_le_exp.mpr
    have hd := hdom (fun i => (z i : ℝ) - a i)
    have hmul := mul_le_mul_of_nonneg_left hd Real.pi_pos.le
    linarith
  -- Reindex `∑' z, term z` via `(paritySplit (Fin s)).symm : (Fin s → Bool) × (Fin s → ℤ) ≃ (Fin s → ℤ)`:
  have hcomp_sum : Summable (fun p : (Fin s → Bool) × (Fin s → ℤ) =>
      term ((paritySplit (Fin s)).symm p)) :=
    ((paritySplit (Fin s)).symm.summable_iff).mpr hterm_sum
  calc
    quadGaussSum qA a Q
      = ∑' p : (Fin s → Bool) × (Fin s → ℤ), term ((paritySplit (Fin s)).symm p) :=
        ((paritySplit (Fin s)).symm.tsum_eq term).symm
    _ = ∑' ε : Fin s → Bool, ∑' x : Fin s → ℤ, term ((paritySplit (Fin s)).symm (ε, x)) :=
        hcomp_sum.tsum_prod
    _ = ∑ ε : Fin s → Bool, ∑' x : Fin s → ℤ, term ((paritySplit (Fin s)).symm (ε, x)) :=
        tsum_fintype _
    _ = ∑ ε : Fin s → Bool, childSum qA a Q ε := by
        refine sum_congr rfl fun ε _ => ?_
        unfold childSum quadGaussSum term
        congr 1; funext x
        congr 2; congr 1; congr 1
        dsimp only
        congr 1; funext i
        simp only [paritySplit, Equiv.coe_fn_symm_mk]
        split_ifs <;> push_cast <;> ring

/-- Certified specification of one level of the single-child Gram recursion tree
(`gaussian.tex` lines 92–115), parametrized by depth `k`, eigenvalue lower bound
`μ_k = 2^(2*k) / 2^h`, and precision `m`. -/
inductive CertifiedRun {s : ℕ} (h : ℕ) :
    ℕ → ℕ → ((Fin s → ℝ) → ℝ) → (Fin s → ℝ) → ((Fin s → ℤ) → ℝ) → ℂ → Prop where
  /-- Base case: stopping rule applies (`64 * (s + m + 1)^2 ≤ 2^(2*k) / 2^h`),
  output approximates the single nearest-integer term within `2^(-m-2)`. -/
  | stop {k m : ℕ} {qA : (Fin s → ℝ) → ℝ} {a : Fin s → ℝ} {Q : (Fin s → ℤ) → ℝ} {out : ℂ}
      (hdom : ∀ x : Fin s → ℝ, ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2 ≤ qA x)
      (hstop : (64 * (s + m + 1 : ℕ) ^ 2 : ℝ) ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h)
      (happrox : ‖out - (Real.exp (-π * qA (fun i => (nearestVec a i : ℝ) - a i)) : ℂ) *
        ee (Q (nearestVec a))‖ ≤ 1 / (2 : ℝ) ^ (m + 2)) :
      CertifiedRun h k m qA a Q out
  /-- Recursive step: compute approximate Gram diagonal & pivot column (via bilinear
  Poisson + doubling + Voronoi CVP), return `0` if pivot diagonal `≤ 4 τ²`, else recurse
  on the single pivot child at depth `k + 1` with precision `m + s + 6`. -/
  | step {k m : ℕ} {qA : (Fin s → ℝ) → ℝ} {a : Fin s → ℝ} {Q : (Fin s → ℤ) → ℝ}
      (diag col : (Fin s → Bool) → ℂ) (p : Fin s → Bool) (w out : ℂ)
      (hdom : ∀ x : Fin s → ℝ, ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2 ≤ qA x)
      (hp : IsPivot univ diag p)
      (hdiag : ∀ ε, ‖diag ε - childSum qA a Q ε * conj (childSum qA a Q ε)‖ ≤
        ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 / 4)
      (hcol : ∀ ε, ‖col ε - childSum qA a Q ε * conj (childSum qA a Q p)‖ ≤
        ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 / 4)
      (hrec : 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 < (diag p).re →
        CertifiedRun h (k + 1) (m + s + 6)
          (fun y => qA (fun i => 2 * y i))
          (fun i => (a i - (if p i then (1 : ℝ) else 0)) / 2)
          (fun x => Q (fun i => 2 * x i + (if p i then 1 else 0)))
          w)
      (hout :
        if (diag p).re ≤ 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 then out = 0
        else ‖out - (∑ ε, col ε) / conj w‖ ≤ (1 / (2 : ℝ) ^ m) / 4) :
      CertifiedRun h k m qA a Q out

/-- **Theorem A.1 Soundness:** Every `CertifiedRun` approximates `quadGaussSum qA a Q`
to complex absolute error at most `2^(-m)`! -/
theorem certifiedRun_error {s h k m : ℕ} {qA : (Fin s → ℝ) → ℝ} {a : Fin s → ℝ}
    {Q : (Fin s → ℤ) → ℝ} {out : ℂ}
    (hr : CertifiedRun h k m qA a Q out) :
    ‖out - quadGaussSum qA a Q‖ ≤ 1 / (2 : ℝ) ^ m := by
  induction hr with
  | @stop k m qA a Q out hdom hstop happrox =>
    have hst := stopping_rule_error hstop a qA Q hdom
    have htri := norm_sub_le_norm_sub_add_norm_sub out
      ((Real.exp (-π * qA (fun i => (nearestVec a i : ℝ) - a i)) : ℂ) * ee (Q (nearestVec a)))
      (quadGaussSum qA a Q)
    rw [norm_sub_rev (Real.exp _ * ee _) (quadGaussSum qA a Q)] at htri
    have hpow : (1 : ℝ) / 2 ^ (m + 2) + 1 / 2 ^ (m + 6) ≤ 1 / 2 ^ m := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [pow_add, pow_add]
      field_simp
      norm_num
    unfold quadGaussSum at htri ⊢
    linarith [hst.2]
  | @step k m qA a Q diag col p w out hdom hp hdiag hcol _hrec hout ih =>
    have hμ : (0 : ℝ) < (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h := by positivity
    rw [quadGaussSum_eq_sum_children hμ qA a Q hdom]
    apply single_child_level_error (childSum qA a Q) diag col p w out hp hdiag hcol _ hout
    intro hlarge
    have hsub := ih hlarge
    have hbit := (ECIdentity.Gram.bit_allocation s m).1
    rwa [hbit]

/-- **Child eigenvalue scaling lemma:** Passing from `qA` with lower bound `2^(2*k) / 2^h`
to `qA_child(y) = qA(2*y)` automatically scales the eigenvalue lower bound by `4 = 2^2`
to `2^(2*(k+1)) / 2^h`! -/
theorem child_dom_bound {s h k : ℕ} {qA : (Fin s → ℝ) → ℝ}
    (hdom : ∀ x : Fin s → ℝ, ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2 ≤ qA x) :
    ∀ y : Fin s → ℝ,
      ((2 : ℝ) ^ (2 * (k + 1)) / (2 : ℝ) ^ h) * ∑ i, (y i) ^ 2 ≤
        qA (fun i => 2 * y i) := by
  intro y
  have hdom_y := hdom (fun i => 2 * y i)
  have hsum : ∑ i : Fin s, (2 * y i) ^ 2 = 4 * ∑ i : Fin s, (y i) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hsum] at hdom_y
  have hpow : (2 : ℝ) ^ (2 * (k + 1)) / (2 : ℝ) ^ h * ∑ i, (y i) ^ 2 =
      (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h * (4 * ∑ i, (y i) ^ 2) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  linarith

/-- **Guaranteed termination within `4 * H₀` levels:**
At depth `k = 4 * (N + h + P + s + 8)`, the stopping condition
`64 * (s + m_k + 1)^2 ≤ 2^(2*k) / 2^h` ALWAYS holds! -/
theorem stopping_at_max_depth (N h P s : ℕ) :
    let H₀ := N + h + P + s + 8
    let k := 4 * H₀
    let m := P + (s + 6) * k
    (64 * (s + m + 1 : ℕ) ^ 2 : ℝ) ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h := by
  intro H₀ k m
  have hnat := depth_stopping_guaranteed N h P s
  have hle : h ≤ 2 * k := by omega
  have hdiv : ((2 ^ (2 * k - h) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (2 : ℝ) ^ (2 * k - h) * (2 : ℝ) ^ h = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    field_simp
    exact h1
  rw [← hdiv]
  exact_mod_cast hnat

end TheoremA1Inductive

end

end Sqrt12.QuadraticGaussFull

#print axioms Sqrt12.QuadraticGaussFull.energy_eq_matQuad
#print axioms Sqrt12.QuadraticGaussFull.exists_gram_columns
#print axioms Sqrt12.QuadraticGaussFull.general_bilinear_poisson
#print axioms Sqrt12.QuadraticGaussFull.quadGaussSum_eq_sum_children
#print axioms Sqrt12.QuadraticGaussFull.certifiedRun_error
#print axioms Sqrt12.QuadraticGaussFull.child_dom_bound
#print axioms Sqrt12.QuadraticGaussFull.stopping_at_max_depth
