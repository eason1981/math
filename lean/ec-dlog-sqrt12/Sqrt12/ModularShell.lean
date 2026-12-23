import ECIdentity.Residue
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne
import Mathlib.NumberTheory.ModularForms.NormTrace
import Sqrt12.ThetaSeries
import Sqrt12.WeilModule

/-!
# Modular-form Sturm bound for common residue-shell weights

This file formalizes Section 6.1 Lemma 6.1 (common weights on simultaneous residue shells):
for `A : ℕ`, `B = A^2 + 1`, `N₀ = 4 * B`, `h : ℕ`, and `H_h = ⌊h * N₀^2 / 12⌋`, let
`shellCount A h z j : ℚ` be the number of `(v, w) : (Fin h → ℤ) × (Fin h → ℤ)` such that
`v i + A * w i ≡ z i [ZMOD B]` for all `i : Fin h` and `∑ i, (v i)^2 + (w i)^2 = j`.

## Main results

* `Sqrt12.ModularShell.index_Gamma1_le`: `Nat.card (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma1 N) ≤ N ^ 2`.
* `Sqrt12.ModularShell.sturm_vanishing`: any linear combination `F = ∑ z, b z • θ_{δ_z}` whose
  coefficients vanish through degree `H_h` is identically zero on `ℍ`.
* `Sqrt12.ModularShell.shellCount_compatible`: `ECIdentity.Residue.Compatible (shellCount A h)`.
* `Sqrt12.ModularShell.exists_common_shell_weights`: existence of rational weights
  `c : Fin (shellCutoff A h + 1) → ℚ` with `∑ j, c j * shellCount A h z j = 1` for every `z`.
-/

noncomputable section

namespace Sqrt12.ModularShell

open Complex Real Filter Topology ModularForm SlashAction Function CongruenceSubgroup
open UpperHalfPlane hiding I
open Sqrt12.Weil Sqrt12.Theta
open scoped Real UpperHalfPlane ModularForm MatrixGroups Manifold

/-! ### Public definitions -/

/-- Cutoff degree `H_h = ⌊h * N₀^2 / 12⌋` where `N₀ = 4 * (A^2 + 1)`. -/
def shellCutoff (A h : ℕ) : ℕ :=
  h * (4 * (A ^ 2 + 1)) ^ 2 / 12

/-- Shell count `a_j(z)` over `ℚ`: number of pairs `(v, w) : (Fin h → ℤ) × (Fin h → ℤ)`
with `v i + A * w i ≡ z i [ZMOD (A^2 + 1)]` and `∑ i, (v i)^2 + (w i)^2 = j`. -/
def shellCount (A h : ℕ) (z : Fin h → ZMod (A ^ 2 + 1))
    (j : Fin (shellCutoff A h + 1)) : ℚ :=
  (shellCountNat A h z j.val : ℚ)

/-- Explicit set characterization of `shellCount`. -/
theorem shellCount_eq_card (A h : ℕ) (z : Fin h → ZMod (A ^ 2 + 1))
    (j : Fin (shellCutoff A h + 1)) :
    shellCount A h z j = ((shellSet A h z j.val).card : ℚ) := rfl

theorem mem_shellSet_iff (A h : ℕ) (z : Fin h → ZMod (A ^ 2 + 1)) (j : ℕ)
    (vw : (Fin h → ℤ) × (Fin h → ℤ)) :
    vw ∈ shellSet A h z j ↔
      (∀ i : Fin h, ((vw.1 i + (A : ℤ) * vw.2 i : ℤ) : ZMod (A ^ 2 + 1)) = z i) ∧
      (∑ i : Fin h, (vw.1 i ^ 2 + vw.2 i ^ 2)) = (j : ℤ) :=
  mem_shellSet A h z j vw

/-! ### Index bound `[SL(2, ℤ) : Γ₁(N)] ≤ N²` -/

private def bottomRowMod (N : ℕ) (M : SL(2, ℤ)) : ZMod N × ZMod N :=
  ((M 1 0 : ZMod N), (M 1 1 : ZMod N))

/-- The index `[SL(2, ℤ) : Γ₁(N)]` is at most `N ^ 2`, because the bottom row modulo `N`
injects `Γ₁(N) \ SL(2, ℤ)` into `ZMod N × ZMod N`. -/
theorem index_Gamma1_le (N : ℕ) [NeZero N] :
    Nat.card (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma1 N) ≤ N ^ 2 := by
  let φ : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma1 N) → ZMod N × ZMod N :=
    fun q => Quotient.liftOn' q (fun g => bottomRowMod N g⁻¹) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma1 N :=
        QuotientGroup.leftRel_apply.mp hrel
      have hinv : (g₁⁻¹ * g₂)⁻¹ ∈ CongruenceSubgroup.Gamma1 N :=
        (CongruenceSubgroup.Gamma1 N).inv_mem hmem
      rw [CongruenceSubgroup.Gamma1_mem] at hinv
      have hg2 : g₂⁻¹ = (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹ := by group
      rw [hg2]
      ext
      · simp only [bottomRowMod, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hinv.2.2, hinv.2.1, zero_mul, one_mul,
          zero_add]
      · simp only [bottomRowMod, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hinv.2.2, hinv.2.1, zero_mul, one_mul,
          zero_add])
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hEq
    induction q₁ using Quotient.inductionOn' with
    | h g₁ =>
      induction q₂ using Quotient.inductionOn' with
      | h g₂ =>
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have hrow : bottomRowMod N g₁⁻¹ = bottomRowMod N g₂⁻¹ := hEq
        have hc : ((g₁⁻¹ 1 0 : ℤ) : ZMod N) = ((g₂⁻¹ 1 0 : ℤ) : ZMod N) :=
          congrArg Prod.fst hrow
        have hd : ((g₁⁻¹ 1 1 : ℤ) : ZMod N) = ((g₂⁻¹ 1 1 : ℤ) : ZMod N) :=
          congrArg Prod.snd hrow
        set A := g₁⁻¹
        set B := g₂⁻¹
        have hdetA : ((A 0 0 : ℤ) : ZMod N) * ((A 1 1 : ℤ) : ZMod N) -
            ((A 0 1 : ℤ) : ZMod N) * ((A 1 0 : ℤ) : ZMod N) = 1 := by
          have h := congrArg (Int.cast : ℤ → ZMod N) A.prop
          rw [Matrix.det_fin_two] at h
          simpa using h
        have hdetB : ((B 0 0 : ℤ) : ZMod N) * ((B 1 1 : ℤ) : ZMod N) -
            ((B 0 1 : ℤ) : ZMod N) * ((B 1 0 : ℤ) : ZMod N) = 1 := by
          have h := congrArg (Int.cast : ℤ → ZMod N) B.prop
          rw [Matrix.det_fin_two] at h
          simpa using h
        have hBinv : g₂ = B⁻¹ := by simp [B]
        rw [hBinv, CongruenceSubgroup.Gamma1_mem]
        have hBmat : (B⁻¹ : SL(2, ℤ)).1 = !![B 1 1, -B 0 1; -B 1 0, B 0 0] := by
          rw [Matrix.SpecialLinearGroup.SL2_inv_expl B]
          rfl
        simp only [Matrix.SpecialLinearGroup.coe_mul, hBmat, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add, Int.cast_mul, Int.cast_neg]
        refine ⟨?_, ?_, ?_⟩
        · rw [← hc, ← hd]
          linear_combination hdetA
        · rw [hc, hd]
          linear_combination hdetB
        · rw [hc, hd]
          ring
  have hle := Nat.card_le_card_of_injective φ hinj
  simpa [Nat.card_prod, Nat.card_zmod, sq] using hle

/-! ### Slash-action and boundedness helpers -/

private lemma pow_slash_SL2 (f : ℍ → ℂ) (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) :
    (fun τ => f τ ^ n) ∣[(n : ℤ) * k] γ = fun τ => ((f ∣[k] γ) τ) ^ n := by
  ext τ
  simp only [ModularForm.SL_slash_apply]
  rw [mul_pow, ← zpow_natCast (UpperHalfPlane.denom γ τ ^ (-k)) n, ← zpow_mul]
  congr 2
  ring

private lemma isBoundedAtImInfty_mul {f g : ℍ → ℂ}
    (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun τ => f τ * g τ) := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter] at hf hg ⊢
  have h := hf.mul hg
  refine h.congr_right fun _ => by simp

private lemma isBoundedAtImInfty_pow {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (n : ℕ) :
    IsBoundedAtImInfty (fun τ => f τ ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact isBoundedAtImInfty_of_tendsto (L := (1 : ℂ)) tendsto_const_nhds
  | succ n ih =>
    simp_rw [pow_succ]
    exact isBoundedAtImInfty_mul ih hf

private lemma isBoundedAtImInfty_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, IsBoundedAtImInfty (f i)) :
    IsBoundedAtImInfty (fun τ => ∏ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isBoundedAtImInfty_of_tendsto (L := (1 : ℂ)) tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact isBoundedAtImInfty_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma SL2Z_S_pow_four : (ModularGroup.S : SL(2, ℤ)) ^ 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma SL2Z_ST_cube :
    (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) ^ 3 = ModularGroup.S ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-! ### Sturm vanishing theorem via `ModularForm.discriminant` -/

/-- If `F = ∑ z, b z • θ_{δ_z}` vanishes through degree `H_h = ⌊h * N₀^2 / 12⌋`,
then `F = 0` on `ℍ`. -/
theorem sturm_vanishing (A h : ℕ) (b : (Fin h → ZMod (A ^ 2 + 1)) → ℂ)
    (hvan : ∀ j ≤ shellCutoff A h,
      ∑ z : Fin h → ZMod (A ^ 2 + 1), b z * (shellCountNat A h z j : ℂ) = 0) :
    (∑ z : Fin h → ZMod (A ^ 2 + 1), b z • theta A h (deltaZ A h z)) = 0 := by
  classical
  let F : ℍ → ℂ := ∑ z : Fin h → ZMod (A ^ 2 + 1), b z • theta A h (deltaZ A h z)
  by_contra hFne
  have hF_holo : MDiff F := by
    refine MDifferentiable.sum fun z _ => ?_
    exact (mdifferentiable_theta A h (deltaZ A h z)).const_smul (b z)
  have hF_bdd : ∀ M : SL(2, ℤ), IsBoundedAtImInfty (F ∣[(h : ℤ)] M) := by
    intro M
    change IsBoundedAtImInfty ((∑ z, b z • theta A h (deltaZ A h z)) ∣[(h : ℤ)] M)
    rw [SlashAction.sum_slash, IsBoundedAtImInfty, Filter.BoundedAtFilter]
    apply Asymptotics.IsBigO.sum
    intro z _
    rw [ModularForm.SL_smul_slash]
    exact (isBoundedAtImInfty_theta_slash A h (deltaZ A h z) M).const_smul_left (b z)
  -- Quotient `Q = SL(2, ℤ) ⧸ Γ₁(N₀)` and representatives with `rep q1 = 1`
  let Q := SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma1 (N0 A)
  letI : Fintype Q := Fintype.ofFinite Q
  let m₀ : ℕ := Fintype.card Q
  have hm₀_le : m₀ ≤ (N0 A) ^ 2 := by
    change Fintype.card Q ≤ (N0 A) ^ 2
    rw [← Nat.card_eq_fintype_card]
    exact index_Gamma1_le (N0 A)
  let q1 : Q := ((1 : SL(2, ℤ)) : Q)
  let rep : Q → SL(2, ℤ) := fun q => if q = q1 then 1 else Quotient.out q
  have hrep_one : rep q1 = 1 := by simp [rep]
  have hrep_mk : ∀ q : Q, ((rep q : SL(2, ℤ)) : Q) = q := by
    intro q
    by_cases hq : q = q1
    · subst hq; simp [rep, q1]
    · simp only [rep, hq, ↓reduceIte]
      exact Quotient.out_eq q
  -- Product `P` of translates of `F` over `Q`
  have hF_slash_holo : ∀ M : SL(2, ℤ), MDiff (F ∣[(h : ℤ)] M) := fun M =>
    hF_holo.slash (h : ℤ) (M : GL (Fin 2) ℝ)
  let P : ℍ → ℂ := ∏ q : Q, (F ∣[(h : ℤ)] (rep q)⁻¹)
  have hP_holo : MDiff P :=
    MDifferentiable.prod fun q _ => hF_slash_holo (rep q)⁻¹
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hmem := (UpperHalfPlane.prod_eq_zero_iff (fun q _ => hF_slash_holo (rep q)⁻¹)).mp hP0
    obtain ⟨q, _, hq0⟩ := hmem
    exact hFne ((SlashAction.slash_eq_zero_iff (h : ℤ) (rep q)⁻¹ F).mp hq0)
  -- `P` transforms under `SL(2, ℤ)` by a nonzero scalar character
  have hP_slash : ∀ g : SL(2, ℤ), ∃ c : ℂ, c ≠ 0 ∧ P ∣[(h : ℤ) * (m₀ : ℤ)] g = c • P := by
    intro g
    have hgamma : ∀ q : Q, (rep q)⁻¹ * g * rep (g⁻¹ • q) ∈ CongruenceSubgroup.Gamma1 (N0 A) := by
      intro q
      have hmk : ((g⁻¹ * rep q : SL(2, ℤ)) : Q) = ((rep (g⁻¹ • q) : SL(2, ℤ)) : Q) := by
        rw [hrep_mk]
        change (g⁻¹ : SL(2, ℤ)) • ((rep q : SL(2, ℤ)) : Q) = g⁻¹ • q
        rw [hrep_mk]
      have hrel := QuotientGroup.eq.mp hmk
      simpa [mul_assoc] using hrel
    have hχ : ∀ q : Q, ∃ c : ℂ, c ≠ 0 ∧
        F ∣[(h : ℤ)] ((rep q)⁻¹ * g) = c • (F ∣[(h : ℤ)] (rep (g⁻¹ • q))⁻¹) := by
      intro q
      obtain ⟨c, hc0, hc⟩ := linearComb_Gamma1_slash A h b (hgamma q)
      refine ⟨c, hc0, ?_⟩
      have h1 := congrArg (· ∣[(h : ℤ)] (rep (g⁻¹ • q))⁻¹) hc
      simp [F, ← SlashAction.slash_mul, mul_assoc, ModularForm.SL_smul_slash] at h1 ⊢
      exact h1
    choose χ hχ0 hχeq using hχ
    refine ⟨∏ q : Q, χ q, Finset.prod_ne_zero_iff.mpr fun q _ => hχ0 q, ?_⟩
    have hprod := ModularForm.prod_slash (ι := Q) (k := (h : ℤ))
      (g := (g : GL (Fin 2) ℝ)) (f := fun q => F ∣[(h : ℤ)] (rep q)⁻¹) (s := Finset.univ)
    have hdet : |((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
      have hg1 : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g).prop
      rw [hg1, abs_one]
    simp only [Finset.card_univ, Matrix.GeneralLinearGroup.val_det_apply, hdet, one_zpow] at hprod
    change P ∣[(h : ℤ) * (m₀ : ℤ)] (g : GL (Fin 2) ℝ) = _
    rw [show P = ∏ q : Q, (F ∣[(h : ℤ)] (rep q)⁻¹) from rfl, hprod]
    ext τ
    simp only [Pi.smul_apply, real_smul, Complex.ofReal_one, one_mul, Finset.prod_apply, smul_eq_mul]
    have hstep : ∀ q : Q, ((F ∣[(h : ℤ)] (rep q)⁻¹) ∣[(h : ℤ)] (g : GL (Fin 2) ℝ)) τ =
        χ q * (F ∣[(h : ℤ)] (rep (g⁻¹ • q))⁻¹) τ := by
      intro q
      have h' : (F ∣[(h : ℤ)] (rep q)⁻¹) ∣[(h : ℤ)] g = F ∣[(h : ℤ)] ((rep q)⁻¹ * g) :=
        (SlashAction.slash_mul (h : ℤ) (rep q)⁻¹ g F).symm
      change ((F ∣[(h : ℤ)] (rep q)⁻¹) ∣[(h : ℤ)] g) τ = _
      rw [h', hχeq q]
      rfl
    simp_rw [hstep, Finset.prod_mul_distrib]
    have hperm : (∏ q : Q, (F ∣[(h : ℤ)] (rep (g⁻¹ • q))⁻¹) τ) =
        ∏ q : Q, (F ∣[(h : ℤ)] (rep q)⁻¹) τ :=
      Equiv.prod_comp (MulAction.toPerm g⁻¹) (fun q => (F ∣[(h : ℤ)] (rep q)⁻¹) τ)
    rw [hperm]
  choose χP hχP0 hχPeq using hP_slash
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, P τ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP_ne (funext hall)
  have hχP_mul : ∀ g₁ g₂ : SL(2, ℤ), χP (g₁ * g₂) = χP g₁ * χP g₂ := by
    intro g₁ g₂
    have h1 := hχPeq (g₁ * g₂)
    rw [SlashAction.slash_mul, hχPeq g₁, ModularForm.SL_smul_slash, hχPeq g₂, smul_smul] at h1
    have h2 := congrFun h1 τ₀
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    exact mul_right_cancel₀ hτ₀ h2.symm
  have hχP_one : χP 1 = 1 := by
    have h1 := hχPeq 1
    rw [SlashAction.slash_one] at h1
    have h2 := congrFun h1 τ₀
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    exact mul_right_cancel₀ hτ₀ (by simpa using h2.symm)
  have hχP_pow : ∀ (g : SL(2, ℤ)) (n : ℕ), χP (g ^ n) = χP g ^ n := by
    intro g n
    induction n with
    | zero => simp [hχP_one]
    | succ n ih => rw [pow_succ, pow_succ, hχP_mul, ih]
  have hχS4 : χP ModularGroup.S ^ 4 = 1 := by
    rw [← hχP_pow, SL2Z_S_pow_four, hχP_one]
  have hχS12 : χP ModularGroup.S ^ 12 = 1 := by
    calc χP ModularGroup.S ^ 12 = (χP ModularGroup.S ^ 4) ^ 3 := by ring
      _ = 1 := by rw [hχS4, one_pow]
  have hχT12 : χP ModularGroup.T ^ 12 = 1 := by
    have hST3 : (χP ModularGroup.S * χP ModularGroup.T) ^ 3 = χP ModularGroup.S ^ 2 := by
      rw [← hχP_mul, ← hχP_pow, SL2Z_ST_cube, hχP_pow]
    have hrel : χP ModularGroup.S * χP ModularGroup.T ^ 3 = 1 := by
      have h2 : χP ModularGroup.S ^ 2 * (χP ModularGroup.S * χP ModularGroup.T ^ 3) =
          χP ModularGroup.S ^ 2 * 1 := by
        linear_combination hST3
      exact mul_left_cancel₀ (pow_ne_zero 2 (hχP0 ModularGroup.S)) h2
    have h4 : (χP ModularGroup.S * χP ModularGroup.T ^ 3) ^ 4 = 1 := by rw [hrel, one_pow]
    calc χP ModularGroup.T ^ 12 = χP ModularGroup.S ^ 4 * χP ModularGroup.T ^ 12 := by
          rw [hχS4, one_mul]
      _ = (χP ModularGroup.S * χP ModularGroup.T ^ 3) ^ 4 := by ring
      _ = 1 := h4
  -- `P ^ 12` is `SL(2, ℤ)`-invariant of weight `12 * (h * m₀)`
  let P12 : ℍ → ℂ := fun τ => P τ ^ 12
  have hP12_S : P12 ∣[(12 : ℤ) * ((h : ℤ) * (m₀ : ℤ))] ModularGroup.S = P12 := by
    change (fun τ => P τ ^ 12) ∣[((12 : ℕ) : ℤ) * ((h : ℤ) * (m₀ : ℤ))] ModularGroup.S = P12
    rw [pow_slash_SL2 P ((h : ℤ) * (m₀ : ℤ)) 12 ModularGroup.S, hχPeq ModularGroup.S]
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hχS12, one_mul, P12]
  have hP12_T : P12 ∣[(12 : ℤ) * ((h : ℤ) * (m₀ : ℤ))] ModularGroup.T = P12 := by
    change (fun τ => P τ ^ 12) ∣[((12 : ℕ) : ℤ) * ((h : ℤ) * (m₀ : ℤ))] ModularGroup.T = P12
    rw [pow_slash_SL2 P ((h : ℤ) * (m₀ : ℤ)) 12 ModularGroup.T, hχPeq ModularGroup.T]
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hχT12, one_mul, P12]
  have hP12_inv : ∀ γ : SL(2, ℤ), P12 ∣[(12 : ℤ) * ((h : ℤ) * (m₀ : ℤ))] γ = P12 :=
    SlashInvariantForm.slash_action_generators_SL2Z hP12_S hP12_T
  -- Quotient `Gfun = P ^ 12 / Δ ^ (h * m₀ + 1)` as a weight `-12` level-1 modular form
  let kΔ : ℕ := h * m₀ + 1
  let Gfun : ℍ → ℂ := fun τ => P12 τ / (ModularForm.discriminant τ) ^ kΔ
  have hΔ_inv : ∀ γ : SL(2, ℤ), ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant :=
    SlashInvariantForm.slash_action_generators_SL2Z
      ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant
  have hG_inv : ∀ γ : SL(2, ℤ), Gfun ∣[(-12 : ℤ)] γ = Gfun := by
    intro γ
    have hΔk_inv : (fun τ => ModularForm.discriminant τ ^ kΔ) ∣[(kΔ : ℤ) * (12 : ℤ)] γ =
        fun τ => ModularForm.discriminant τ ^ kΔ := by
      rw [pow_slash_SL2 ModularForm.discriminant 12 kΔ γ, hΔ_inv γ]
    ext τ
    have hPγ := congrFun (hP12_inv γ) τ
    have hΔpow := congrFun hΔk_inv τ
    simp only [ModularForm.SL_slash_apply] at hPγ hΔpow ⊢
    have hden0 : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
    have hexp : (UpperHalfPlane.denom γ τ) ^ (-(-12 : ℤ)) =
        (UpperHalfPlane.denom γ τ) ^ (-((12 : ℤ) * ((h : ℤ) * (m₀ : ℤ)))) /
        (UpperHalfPlane.denom γ τ) ^ (-((kΔ : ℤ) * (12 : ℤ))) := by
      rw [← zpow_sub₀ hden0]
      congr 1
      simp only [kΔ]
      push_cast
      ring
    simp only [Gfun]
    rw [hexp]
    calc
      P12 (γ • τ) / ModularForm.discriminant (γ • τ) ^ kΔ *
          (UpperHalfPlane.denom γ τ ^ (-((12 : ℤ) * ((h : ℤ) * (m₀ : ℤ)))) /
            UpperHalfPlane.denom γ τ ^ (-((kΔ : ℤ) * (12 : ℤ))))
          = (P12 (γ • τ) * UpperHalfPlane.denom γ τ ^ (-((12 : ℤ) * ((h : ℤ) * (m₀ : ℤ))))) /
            (ModularForm.discriminant (γ • τ) ^ kΔ *
              UpperHalfPlane.denom γ τ ^ (-((kΔ : ℤ) * (12 : ℤ)))) := by ring
      _ = P12 τ / ModularForm.discriminant τ ^ kΔ := by rw [hPγ, hΔpow]
  have hG_holo : MDiff Gfun := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hP12_diff : DifferentiableOn ℂ (P12 ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet := by
      have hP_diff := UpperHalfPlane.mdifferentiable_iff.mp hP_holo
      exact hP_diff.pow 12
    have hΔ_diff : DifferentiableOn ℂ ((fun τ => ModularForm.discriminant τ ^ kΔ) ∘ UpperHalfPlane.ofComplex)
        UpperHalfPlane.upperHalfPlaneSet := by
      have h1 := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
      exact h1.pow kΔ
    refine hP12_diff.div hΔ_diff fun z hz => ?_
    exact pow_ne_zero kΔ (ModularForm.discriminant_ne_zero (UpperHalfPlane.ofComplex z))
  -- Boundedness of `Gfun` at `∞` via `linearComb_factor_qPow` and `discriminant_bounded_factor`
  have hG_bdd : IsBoundedAtImInfty Gfun := by
    obtain ⟨Ftilde, hFtilde_bdd, hF_eq⟩ := linearComb_factor_qPow A h (shellCutoff A h) b hvan
    let Rprod : ℍ → ℂ := fun τ => ∏ q ∈ Finset.univ.erase q1, (F ∣[(h : ℤ)] (rep q)⁻¹) τ
    have hRprod_bdd : IsBoundedAtImInfty Rprod :=
      isBoundedAtImInfty_finsetProd _ _ fun q _ => hF_bdd (rep q)⁻¹
    have hP_split : ∀ τ : ℍ, P τ = (Periodic.qParam 1 τ) ^ (shellCutoff A h + 1) * (Ftilde τ * Rprod τ) := by
      intro τ
      have hPτ : P τ = (F ∣[(h : ℤ)] (rep q1)⁻¹) τ * Rprod τ := by
        simp only [P, Rprod, Finset.prod_apply]
        exact (Finset.mul_prod_erase Finset.univ (fun q => (F ∣[(h : ℤ)] (rep q)⁻¹) τ)
          (Finset.mem_univ q1)).symm
      rw [hPτ, hrep_one, inv_one, SlashAction.slash_one]
      have hFτ : F τ = (Periodic.qParam 1 τ) ^ (shellCutoff A h + 1) * Ftilde τ := by
        have h2 := hF_eq τ
        simp [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
        exact h2
      rw [hFτ]
      ring
    have hkΔ_le : kΔ ≤ 12 * (shellCutoff A h + 1) := by
      have h1 : h * m₀ ≤ h * (4 * (A ^ 2 + 1)) ^ 2 := by
        exact Nat.mul_le_mul_left h (by simpa [N0_eq, Bval_eq] using hm₀_le)
      have h2 : h * (4 * (A ^ 2 + 1)) ^ 2 < 12 * (h * (4 * (A ^ 2 + 1)) ^ 2 / 12 + 1) := by
        omega
      change h * m₀ + 1 ≤ 12 * (h * (4 * (A ^ 2 + 1)) ^ 2 / 12 + 1)
      omega
    let d : ℕ := 12 * (shellCutoff A h + 1) - kΔ
    have hd_eq : 12 * (shellCutoff A h + 1) = kΔ + d := (Nat.add_sub_of_le hkΔ_le).symm
    let E : ℍ → ℂ := fun τ => ∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24
    have hE_inv_bdd : IsBoundedAtImInfty (fun τ => (E τ ^ kΔ)⁻¹) := by
      have h1 : Tendsto (fun τ => (E τ ^ kΔ)⁻¹) atImInfty (𝓝 ((1 : ℂ) ^ kΔ)⁻¹) :=
        ((ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.pow kΔ).inv₀ (by norm_num))
      exact isBoundedAtImInfty_of_tendsto h1
    have hqd_bdd : IsBoundedAtImInfty (fun τ : ℍ => (Periodic.qParam 1 τ) ^ d) := by
      rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
      refine ⟨1, Filter.Eventually.of_forall fun τ => ?_⟩
      simp only [Pi.one_apply, norm_one, mul_one, norm_pow]
      have hq_le1 : ‖Periodic.qParam 1 τ‖ ≤ 1 := by
        have hlt := (Periodic.norm_qParam_lt_iff Real.zero_lt_one 0 (τ : ℂ)).mpr τ.im_pos
        simpa using hlt.le
      exact pow_le_one₀ (norm_nonneg _) hq_le1
    have hG_eq : Gfun = fun (τ : ℍ) => (Periodic.qParam 1 (τ : ℂ)) ^ d *
        ((Ftilde τ * Rprod τ) ^ 12 * (E τ ^ kΔ)⁻¹) := by
      ext τ
      have hqne : Periodic.qParam 1 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hnum : P12 τ = (Periodic.qParam 1 (τ : ℂ)) ^ kΔ *
          ((Periodic.qParam 1 (τ : ℂ)) ^ d * (Ftilde τ * Rprod τ) ^ 12) := by
        simp only [P12, hP_split τ, mul_pow, ← pow_mul]
        rw [mul_comm (shellCutoff A h + 1) 12, hd_eq, pow_add, mul_assoc]
      have hden : (ModularForm.discriminant τ) ^ kΔ =
          (Periodic.qParam 1 (τ : ℂ)) ^ kΔ * E τ ^ kΔ := by
        rw [ModularForm.discriminant_eq_q_prod τ, mul_pow]
      show P12 τ / (ModularForm.discriminant τ) ^ kΔ = _
      rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero kΔ hqne), div_eq_mul_inv, mul_assoc]
    rw [hG_eq]
    exact isBoundedAtImInfty_mul hqd_bdd
      (isBoundedAtImInfty_mul (isBoundedAtImInfty_pow (isBoundedAtImInfty_mul hFtilde_bdd hRprod_bdd) 12)
        hE_inv_bdd)
  -- Assemble `G : ModularForm 𝒮ℒ (-12)` and conclude `G = 0`
  let G : ModularForm 𝒮ℒ (-12) :=
    { toFun := Gfun
      slash_action_eq' := fun γ hγ => by
        obtain ⟨M, rfl⟩ := hγ
        exact hG_inv M
      holo' := hG_holo
      bdd_at_cusps' := fun hc => by
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hG_inv γ]
        exact hG_bdd }
  have hG0 : G = 0 := ModularForm.isZero_of_neg_weight (by norm_num : (-12 : ℤ) < 0) G
  have hP0 : P = 0 := by
    ext τ
    have hτ : Gfun τ = 0 := by
      have := congrArg (fun f : ModularForm 𝒮ℒ (-12) => f τ) hG0
      exact this
    have h12 : P τ ^ 12 = 0 :=
      (div_eq_zero_iff.mp hτ).resolve_right (pow_ne_zero kΔ (ModularForm.discriminant_ne_zero τ))
    exact eq_zero_of_pow_eq_zero h12
  exact hP_ne hP0

/-! ### Compatibility and existence of common rational shell weights -/

/-- Every rational linear relation among the truncated shell-count columns annihilates
the all-ones row. -/
theorem shellCount_compatible (A h : ℕ) :
    ECIdentity.Residue.Compatible (shellCount A h) := by
  intro b hb
  let bC : (Fin h → ZMod (A ^ 2 + 1)) → ℂ := fun z => (b z : ℂ)
  have hvan : ∀ j ≤ shellCutoff A h,
      ∑ z : Fin h → ZMod (A ^ 2 + 1), bC z * (shellCountNat A h z j : ℂ) = 0 := by
    intro j hj
    have hq := hb ⟨j, Nat.lt_succ_of_le hj⟩
    have hcast := congrArg (Rat.cast : ℚ → ℂ) hq
    simpa [bC, shellCount] using hcast
  have hF0 := sturm_vanishing A h bC hvan
  have hFS0 : (∑ z : Fin h → ZMod (A ^ 2 + 1), bC z • theta A h (deltaZ A h z)) ∣[(h : ℤ)]
      ModularGroup.S = 0 := by
    rw [hF0, SlashAction.zero_slash]
  have hlim0 : Tendsto ((∑ z : Fin h → ZMod (A ^ 2 + 1), bC z • theta A h (deltaZ A h z)) ∣[(h : ℤ)]
      ModularGroup.S) atImInfty (𝓝 0) := by
    rw [hFS0]
    exact tendsto_const_nhds
  have hlim1 : Tendsto ((∑ z : Fin h → ZMod (A ^ 2 + 1), bC z • theta A h (deltaZ A h z)) ∣[(h : ℤ)]
      ModularGroup.S) atImInfty
      (𝓝 ((∑ z : Fin h → ZMod (A ^ 2 + 1), bC z) * ((-I) ^ h / (2 * Bval A : ℂ) ^ h))) := by
    rw [SlashAction.sum_slash]
    have h1 : Tendsto (fun τ : ℍ => ∑ z : Fin h → ZMod (A ^ 2 + 1),
        bC z * (theta A h (deltaZ A h z) ∣[(h : ℤ)] ModularGroup.S) τ) atImInfty
        (𝓝 (∑ z : Fin h → ZMod (A ^ 2 + 1), bC z * ((-I) ^ h / (2 * Bval A : ℂ) ^ h))) :=
      tendsto_finsetSum Finset.univ fun z _ => (tendsto_theta_deltaZ_S A h z).const_mul (bC z)
    rw [← Finset.sum_mul] at h1
    refine h1.congr fun τ => ?_
    simp [Finset.sum_apply, ModularForm.SL_smul_slash, Pi.smul_apply, smul_eq_mul]
  have hEq : (∑ z : Fin h → ZMod (A ^ 2 + 1), bC z) * ((-I) ^ h / (2 * Bval A : ℂ) ^ h) = 0 :=
    tendsto_nhds_unique hlim1 hlim0
  have hfac_ne : (-I) ^ h / (2 * Bval A : ℂ) ^ h ≠ 0 :=
    div_ne_zero (pow_ne_zero h (neg_ne_zero.mpr Complex.I_ne_zero))
      (pow_ne_zero h (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Bval_pos A).ne')))
  have hsumC : ∑ z : Fin h → ZMod (A ^ 2 + 1), (b z : ℂ) = 0 :=
    (mul_eq_zero.mp hEq).resolve_right hfac_ne
  exact_mod_cast hsumC

/-- Lemma 6.1 (Common weights): for every `A, h : ℕ` (in particular even `A ≥ 2` and `h ≥ 1`),
there exist rational weights `c_0, ..., c_{H_h}` with `∑ j, c j * shellCount A h z j = 1`
for every simultaneous residue vector `z : Fin h → ZMod (A^2 + 1)`. -/
theorem exists_common_shell_weights (A h : ℕ) :
    ∃ c : Fin (shellCutoff A h + 1) → ℚ,
      ∀ z : Fin h → ZMod (A ^ 2 + 1), ∑ j, c j * shellCount A h z j = 1 :=
  ECIdentity.Residue.common_weights (shellCount_compatible A h)

/-- Direct bridge to `ECIdentity.Residue.coefficients` for any active coordinate schedule `S`
with cutoff `M t = shellCutoff A (S t).card` and quadratic form `ε = 0`, digit multiplier `u = A`,
base `B = A^2 + 1`. -/
theorem residue_coefficients_compatible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (S : ℕ → Finset ι) (t : ℕ) :
    ECIdentity.Residue.Compatible
      (ECIdentity.Residue.coefficients ℚ 0 (A ^ 2 + 1) (A : ℤ) S
        (fun n => shellCutoff A (S n).card) t) := by
  classical
  let h := (S t).card
  let e : (S t) ≃ Fin h := (S t).equivFin
  have hcard : ∀ (w : S t → ZMod (A ^ 2 + 1)) (j : Fin (shellCutoff A h + 1)),
      ECIdentity.Residue.coefficients ℚ 0 (A ^ 2 + 1) (A : ℤ) S
        (fun n => shellCutoff A (S n).card) t w j =
      shellCount A h (w ∘ e.symm) j := by
    intro w j
    simp only [ECIdentity.Residue.coefficients, ECIdentity.Residue.fiberCount, shellCount,
      shellCountNat]
    congr 1
    let lhs := ((ECIdentity.Residue.layer 0 (S t) (shellCutoff A h)).filter fun x =>
      (ECIdentity.Residue.quadratic 0 S (fun n => shellCutoff A (S n).card)).digitResidue
        (A ^ 2 + 1) (A : ℤ) t x = w).filter fun x =>
      ECIdentity.Residue.tag 0 (shellCutoff A h) x = j
    have hbij : Finset.card lhs = (shellSet A h (w ∘ e.symm) j.val).card := by
      refine Finset.card_bij
        (fun d _ => (fun k : Fin h => d.1 (e.symm k).val, fun k : Fin h => d.2 (e.symm k).val))
        ?_ ?_ ?_
      · intro d hd
        obtain ⟨h0, hw, hE⟩ := (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
          S (fun n => shellCutoff A (S n).card) t w j d).mp hd
        refine (mem_shellSet_iff A h (w ∘ e.symm) j.val _).mpr ⟨fun k => hw (e.symm k), ?_⟩
        rw [← hE, ECIdentity.Residue.energy]
        have hsum_active : (∑ i : ι, ECIdentity.Residue.Q 0 (d.1 i) (d.2 i)) =
            ∑ i ∈ S t, (d.1 i ^ 2 + d.2 i ^ 2) := by
          rw [← Finset.sum_subset (Finset.subset_univ (S t))]
          · refine Finset.sum_congr rfl fun i _ => by simp [ECIdentity.Residue.Q]
          · intro i _ hi
            obtain ⟨h1, h2⟩ := h0 i hi
            simp [ECIdentity.Residue.Q, h1, h2]
        rw [hsum_active, ← Finset.sum_coe_sort (S t)]
        exact Equiv.sum_comp e.symm (fun i : S t => d.1 i.val ^ 2 + d.2 i.val ^ 2)
      · intro d₁ hd₁ d₂ hd₂ hEq
        obtain ⟨h0₁, _, _⟩ := (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
          S (fun n => shellCutoff A (S n).card) t w j d₁).mp hd₁
        obtain ⟨h0₂, _, _⟩ := (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
          S (fun n => shellCutoff A (S n).card) t w j d₂).mp hd₂
        have hEq1 : ∀ k : Fin h, d₁.1 (e.symm k).val = d₂.1 (e.symm k).val :=
          fun k => congrFun (congrArg Prod.fst hEq) k
        have hEq2 : ∀ k : Fin h, d₁.2 (e.symm k).val = d₂.2 (e.symm k).val :=
          fun k => congrFun (congrArg Prod.snd hEq) k
        apply Prod.ext <;> funext i
        · by_cases hi : i ∈ S t
          · simpa using hEq1 (e ⟨i, hi⟩)
          · rw [(h0₁ i hi).1, (h0₂ i hi).1]
        · by_cases hi : i ∈ S t
          · simpa using hEq2 (e ⟨i, hi⟩)
          · rw [(h0₁ i hi).2, (h0₂ i hi).2]
      · intro vw hvw
        obtain ⟨hw, hsum⟩ := (mem_shellSet_iff A h (w ∘ e.symm) j.val vw).mp hvw
        let d : ECIdentity.Residue.Digit ι :=
          (fun i => if hi : i ∈ S t then vw.1 (e ⟨i, hi⟩) else 0,
           fun i => if hi : i ∈ S t then vw.2 (e ⟨i, hi⟩) else 0)
        refine ⟨d, ?_, ?_⟩
        · apply (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
            S (fun n => shellCutoff A (S n).card) t w j d).mpr
          refine ⟨fun i hi => by simp [d, hi], fun i => ?_, ?_⟩
          · have h1 := hw (e i)
            simpa [d, i.property] using h1
          · rw [ECIdentity.Residue.energy]
            have hsum_active : (∑ i : ι, ECIdentity.Residue.Q 0 (d.1 i) (d.2 i)) =
                ∑ i ∈ S t, (d.1 i ^ 2 + d.2 i ^ 2) := by
              rw [← Finset.sum_subset (Finset.subset_univ (S t))]
              · refine Finset.sum_congr rfl fun i _ => by simp [ECIdentity.Residue.Q]
              · intro i _ hi
                simp [ECIdentity.Residue.Q, d, hi]
            rw [hsum_active, ← Finset.sum_coe_sort (S t)]
            have hstep : (∑ i : S t, (d.1 i.val ^ 2 + d.2 i.val ^ 2)) =
                ∑ k : Fin h, (vw.1 k ^ 2 + vw.2 k ^ 2) := by
              rw [← Equiv.sum_comp e (fun k : Fin h => vw.1 k ^ 2 + vw.2 k ^ 2)]
              refine Finset.sum_congr rfl fun i _ => by simp [d, i.property]
            rw [hstep, hsum]
        · apply Prod.ext <;> funext k <;> simp [d, (e.symm k).property]
    convert hbij <;> first | rfl | exact Iff.rfl
  intro b hb
  let eqv : (S t → ZMod (A ^ 2 + 1)) ≃ (Fin h → ZMod (A ^ 2 + 1)) :=
    Equiv.arrowCongr e (Equiv.refl _)
  have hcomp := shellCount_compatible A h (fun z => b (eqv.symm z)) (by
    intro j
    have h0 := hb j
    rw [← eqv.sum_comp (fun z => b (eqv.symm z) * shellCount A h z j)]
    refine (Finset.sum_congr rfl fun w _ => ?_).trans h0
    simp only [Equiv.symm_apply_apply]
    rw [hcard w j]
    rfl)
  rw [← eqv.sum_comp (fun z => b (eqv.symm z))] at hcomp
  simpa using hcomp

end Sqrt12.ModularShell

#print axioms Sqrt12.ModularShell.index_Gamma1_le
#print axioms Sqrt12.ModularShell.sturm_vanishing
#print axioms Sqrt12.ModularShell.shellCount_compatible
#print axioms Sqrt12.ModularShell.exists_common_shell_weights
#print axioms Sqrt12.ModularShell.residue_coefficients_compatible
