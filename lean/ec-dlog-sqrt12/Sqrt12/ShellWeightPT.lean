import ECSolve.DetPoly
import ECSolve.ScalarLists
import Sqrt12.ModularShell
import Sqrt12.PTKit

/-!
# Constructive Polynomial-Time Algorithm for Common Residue-Shell Weights

This file formalizes the constructive algorithm and deterministic polynomial-time
(`BinaryPT.P`) complexity proof for Section 6.1 Lemma 6.1 (`shells.tex`, "Constructing
the weights"):

1. **1-coordinate truncated shell polynomials (`oneCoordCount`, `oneCoordVec`, `oneCoordPoly`):**
   For `A, h : ℕ` with `B = A^2 + 1` and `H = ModularShell.shellCutoff A h`, enumerates
   pairs `(v, w) ∈ [-√H, √H]^2` with `v + A w ≡ b (mod B)` and `v^2 + w^2 = j`, and proves
   that the `h`-fold product in `ℚ[X]/(X^{H+1})` has `j`-th coefficient equal to
   `ModularShell.shellCount A h z j`.
2. **Compressed actual-product basis (`tryAddRow`, `compress`, `compressStages`):**
   Maintains a maximal linearly independent sublist of actual integer product rows
   `(v, 1)` together with pivot columns whose square minor has nonzero determinant.
   Uses `ECIdentity.Residue.product_compression` to prove the final compressed list spans
   `productRows ℚ (oneCoordTrunc A H) h`, while every retained entry is bounded by
   `(2√H + 1)^(2h)` (preventing rational blowup across stages).
3. **Constructive cleared integer weights (`solveBasis`, `computeShellWeights`):**
   Uses Cramer's rule / integer adjugate on the nonsingular pivot minor (setting non-pivot
   variables to `0`) to produce `(D_w, c_int) : ℕ × List ℤ` with `0 < D_w`,
   `c_int.length = H + 1`, `∑ j, c_int[j]! * shellCount A h z j = D_w` for all `z`,
   and explicit polynomial bit-length bounds on `D_w`, `c_int`, and `(encode (D_w, c_int)).width`.
4. **Polynomial-time `BinaryPT.P` theorem (`computeShellWeights_P`):**
   Proves `P X (fun i => computeShellWeights (A i) (h i))` given `P` and `Small` bounds
   on `A` and `h`.
-/

namespace Sqrt12.ShellWeightPT

open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Det ECSolve.Scalar
open Sqrt12.ModularShell Sqrt12.Theta Sqrt12.Weil Sqrt12.PTKit

/-! ## Section 1: 1-Coordinate Truncated Shell Polynomials -/

/-- Exact count of pairs `(v, w) ∈ [-√H, √H]^2` with `(v + A * w) % (A^2 + 1) = b`
and `v^2 + w^2 = j`. -/
def oneCoordCount (A H b j : ℕ) : ℕ :=
  let R := Nat.sqrt H
  let side := 2 * R + 1
  let B : ℤ := ((A ^ 2 + 1 : ℕ) : ℤ)
  ((List.range side).flatMap fun iv : ℕ =>
    (List.range side).map fun iw : ℕ =>
      let v : ℤ := (iv : ℤ) - (R : ℤ)
      let w : ℤ := (iw : ℤ) - (R : ℤ)
      if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j : ℤ) then 1 else 0).sum

/-- Computable 1-coordinate truncated coefficient vector of length `H + 1` over `ℤ`. -/
def oneCoordVec (A H b : ℕ) : List ℤ :=
  List.ofFn fun j : Fin (H + 1) => (oneCoordCount A H b j.val : ℤ)

/-- Computable 1-coordinate truncated shell polynomial over `ℚ`. -/
def oneCoordPoly (A H : ℕ) (b : Fin (A ^ 2 + 1)) : Fin (H + 1) → ℚ :=
  fun j => (oneCoordCount A H b.val j.val : ℚ)

/-- Table of all `B = A^2 + 1` one-coordinate vectors of length `H + 1`. -/
def oneCoordTable (A H : ℕ) : List (List ℤ) :=
  List.ofFn fun b : Fin (A ^ 2 + 1) => oneCoordVec A H b.val

theorem oneCoordVec_length (A H b : ℕ) : (oneCoordVec A H b).length = H + 1 := by
  simp [oneCoordVec]

theorem oneCoordTable_length (A H : ℕ) : (oneCoordTable A H).length = A ^ 2 + 1 := by
  simp [oneCoordTable]

theorem oneCoordVec_getD (A H b j : ℕ) (hj : j ≤ H) :
    (oneCoordVec A H b).getD j 0 = (oneCoordCount A H b j : ℤ) := by
  have hj' : j < (oneCoordVec A H b).length := by rw [oneCoordVec_length]; omega
  rw [List.getD_eq_getElem _ _ hj']
  simp only [oneCoordVec, List.getElem_ofFn]

theorem oneCoordVec_nonneg (A H b : ℕ) : ∀ x ∈ oneCoordVec A H b, 0 ≤ x := by
  intro x hx
  simp only [oneCoordVec, List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact Int.natCast_nonneg _

private lemma int_emod_eq_iff_zmod {m : ℕ} (hm : 0 < m) (x : ℤ) (b : ℕ) (hb : b < m) :
    x % (m : ℤ) = (b : ℤ) ↔ ((x : ℤ) : ZMod m) = (b : ZMod m) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hm0 : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x hm0.ne'
  have hlt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x hm0
  have hmod_cast : ((x % (m : ℤ) : ℤ) : ZMod m) = ((x : ℤ) : ZMod m) := by
    have hdiv := Int.emod_add_mul_ediv x (m : ℤ)
    have hc := congrArg (Int.cast : ℤ → ZMod m) hdiv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at hc
    exact hc
  constructor
  · intro h
    rw [← hmod_cast, h, Int.cast_natCast]
  · intro h
    rw [← hmod_cast] at h
    set r : ℕ := (x % (m : ℤ)).toNat
    have hr_cast : (r : ℤ) = x % (m : ℤ) := Int.toNat_of_nonneg h0
    have hr_lt : r < m := by omega
    rw [← hr_cast, Int.cast_natCast] at h
    have heq : r = b := by
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast_of_lt hb] at h1
      exact h1
    rw [← hr_cast, heq]

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_map_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem oneCoordCount_eq_card (A H b j : ℕ) (hb : b < A ^ 2 + 1) (hj : j ≤ H) :
    oneCoordCount A H b j =
      shellCountNat A 1 (fun _ => (b : ZMod (A ^ 2 + 1))) j := by
  classical
  set R := Nat.sqrt H
  set side := 2 * R + 1
  set B : ℤ := ((A ^ 2 + 1 : ℕ) : ℤ)
  have hBpos : 0 < A ^ 2 + 1 := Nat.succ_pos _
  -- Rewrite the nested list sum as a Finset.card over `range side ×ˢ range side`
  have hsum_flat :
      ((List.range side).flatMap fun iv : ℕ =>
        (List.range side).map fun iw : ℕ =>
          let v : ℤ := (iv : ℤ) - (R : ℤ)
          let w : ℤ := (iw : ℤ) - (R : ℤ)
          if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j : ℤ) then 1 else 0).sum =
      ((Finset.range side ×ˢ Finset.range side).filter fun p : ℕ × ℕ =>
        let v : ℤ := (p.1 : ℤ) - (R : ℤ)
        let w : ℤ := (p.2 : ℤ) - (R : ℤ)
        (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j : ℤ)).card := by
    rw [list_sum_flatMap, list_map_range_sum]
    simp_rw [list_map_range_sum]
    rw [Finset.card_filter, Finset.sum_product]
  change _ = (shellSet A 1 (fun _ => (b : ZMod (A ^ 2 + 1))) j).card
  rw [oneCoordCount]
  dsimp only
  change ((List.range side).flatMap fun iv : ℕ =>
    (List.range side).map fun iw : ℕ =>
      let v : ℤ := (iv : ℤ) - (R : ℤ)
      let w : ℤ := (iw : ℤ) - (R : ℤ)
      if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j : ℤ) then 1 else 0).sum = _
  rw [hsum_flat]
  refine Finset.card_bij
    (fun p _ => (fun _ : Fin 1 => (p.1 : ℤ) - (R : ℤ), fun _ : Fin 1 => (p.2 : ℤ) - (R : ℤ)))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    erw [mem_shellSet]
    refine ⟨fun _ => ?_, ?_⟩
    · have hmod := (int_emod_eq_iff_zmod hBpos ((p.1 : ℤ) - (R : ℤ) + (A : ℤ) * ((p.2 : ℤ) - (R : ℤ))) b hb).mp hp.2.1
      exact hmod
    · simpa [sq] using hp.2.2
  · intro p₁ _ p₂ _ hEq
    have h1 : ((p₁.1 : ℤ) - (R : ℤ)) = ((p₂.1 : ℤ) - (R : ℤ)) :=
      congrFun (congrArg Prod.fst hEq) 0
    have h2 : ((p₁.2 : ℤ) - (R : ℤ)) = ((p₂.2 : ℤ) - (R : ℤ)) :=
      congrFun (congrArg Prod.snd hEq) 0
    exact Prod.ext (by omega) (by omega)
  · intro vw hvw
    erw [mem_shellSet] at hvw
    obtain ⟨hres, hsq⟩ := hvw
    simp only [Fin.sum_univ_one] at hsq
    have hv_le : (vw.1 0).natAbs ≤ R := by
      rw [Nat.le_sqrt]
      have h1 : (vw.1 0) ^ 2 ≤ (j : ℤ) := by nlinarith [sq_nonneg (vw.2 0)]
      have h2 : ((vw.1 0).natAbs : ℤ) ^ 2 = (vw.1 0) ^ 2 := Int.natAbs_sq _
      have h3 : (vw.1 0).natAbs * (vw.1 0).natAbs ≤ j := by
        have h4 : ((vw.1 0).natAbs * (vw.1 0).natAbs : ℤ) ≤ (j : ℤ) := by nlinarith
        exact_mod_cast h4
      exact h3.trans hj
    have hw_le : (vw.2 0).natAbs ≤ R := by
      rw [Nat.le_sqrt]
      have h1 : (vw.2 0) ^ 2 ≤ (j : ℤ) := by nlinarith [sq_nonneg (vw.1 0)]
      have h2 : ((vw.2 0).natAbs : ℤ) ^ 2 = (vw.2 0) ^ 2 := Int.natAbs_sq _
      have h3 : (vw.2 0).natAbs * (vw.2 0).natAbs ≤ j := by
        have h4 : ((vw.2 0).natAbs * (vw.2 0).natAbs : ℤ) ≤ (j : ℤ) := by nlinarith
        exact_mod_cast h4
      exact h3.trans hj
    have hv_ge : -(R : ℤ) ≤ vw.1 0 ∧ vw.1 0 ≤ (R : ℤ) := by
      have : (vw.1 0).natAbs ≤ R := hv_le
      omega
    have hw_ge : -(R : ℤ) ≤ vw.2 0 ∧ vw.2 0 ≤ (R : ℤ) := by
      have : (vw.2 0).natAbs ≤ R := hw_le
      omega
    have h1 : (((vw.1 0 + (R : ℤ)).toNat : ℤ) - (R : ℤ)) = vw.1 0 := by omega
    have h2 : (((vw.2 0 + (R : ℤ)).toNat : ℤ) - (R : ℤ)) = vw.2 0 := by omega
    refine ⟨((vw.1 0 + (R : ℤ)).toNat, (vw.2 0 + (R : ℤ)).toNat), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · rw [h1, h2]
        exact (int_emod_eq_iff_zmod hBpos _ b hb).mpr (hres 0)
      · rw [h1, h2]
        simpa [sq] using hsq
    · apply Prod.ext <;> funext i
      · fin_cases i; exact h1
      · fin_cases i; exact h2

theorem oneCoordVec_sum_le (A H b : ℕ) :
    (oneCoordVec A H b).sum ≤ ((2 * Nat.sqrt H + 1) ^ 2 : ℤ) := by
  set R := Nat.sqrt H
  set side := 2 * R + 1
  set B : ℤ := ((A ^ 2 + 1 : ℕ) : ℤ)
  have h1 : (oneCoordVec A H b).sum =
      ((∑ j : Fin (H + 1), oneCoordCount A H b j.val : ℕ) : ℤ) := by
    rw [oneCoordVec, List.sum_ofFn, Nat.cast_sum]
  rw [h1]
  suffices hnat : ∑ j : Fin (H + 1), oneCoordCount A H b j.val ≤ side ^ 2 by
    exact_mod_cast hnat
  have hterm : ∀ j : Fin (H + 1),
      oneCoordCount A H b j.val =
        ∑ iv ∈ Finset.range side, ∑ iw ∈ Finset.range side,
          let v : ℤ := (iv : ℤ) - (R : ℤ)
          let w : ℤ := (iw : ℤ) - (R : ℤ)
          if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j.val : ℤ) then 1 else 0 := by
    intro j
    unfold oneCoordCount
    dsimp only
    rw [list_sum_flatMap, list_map_range_sum]
    simp_rw [list_map_range_sum]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc
    ∑ iv ∈ Finset.range side, ∑ j : Fin (H + 1), ∑ iw ∈ Finset.range side,
        (let v : ℤ := (iv : ℤ) - (R : ℤ)
         let w : ℤ := (iw : ℤ) - (R : ℤ)
         if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j.val : ℤ) then 1 else 0)
      = ∑ iv ∈ Finset.range side, ∑ iw ∈ Finset.range side, ∑ j : Fin (H + 1),
          (let v : ℤ := (iv : ℤ) - (R : ℤ)
           let w : ℤ := (iw : ℤ) - (R : ℤ)
           if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j.val : ℤ) then 1 else 0) := by
        refine Finset.sum_congr rfl fun iv _ => Finset.sum_comm
    _ ≤ ∑ _iv ∈ Finset.range side, ∑ _iw ∈ Finset.range side, 1 := by
        refine Finset.sum_le_sum fun iv _ => Finset.sum_le_sum fun iw _ => ?_
        set v : ℤ := (iv : ℤ) - (R : ℤ)
        set w : ℤ := (iw : ℤ) - (R : ℤ)
        by_cases hfit : ∃ j0 : Fin (H + 1), v * v + w * w = (j0.val : ℤ)
        · obtain ⟨j0, hj0⟩ := hfit
          rw [Finset.sum_eq_single j0]
          · dsimp only
            split_ifs <;> omega
          · intro j _ hne
            have hne' : v * v + w * w ≠ (j.val : ℤ) := by
              rw [hj0]
              exact fun he => hne (Fin.ext (Int.ofNat.inj he).symm)
            simp [hne']
          · intro h; exact (h (Finset.mem_univ j0)).elim
        · push Not at hfit
          have h0 : ∀ j : Fin (H + 1),
              (if (v + (A : ℤ) * w) % B = (b : ℤ) ∧ v * v + w * w = (j.val : ℤ) then 1 else 0) = 0 :=
            fun j => if_neg (fun hc => hfit j hc.2)
          simp [h0]
    _ = side ^ 2 := by
        simp [sq]

/-! ### Truncated Polynomial Ring `ℚ[X]/(X^{H+1})` and Convolution -/

/-- The ideal `(X^{H+1})` in `ℚ[X]`. -/
noncomputable abbrev truncIdeal (H : ℕ) : Ideal (Polynomial ℚ) :=
  Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (H + 1)}

/-- The truncated polynomial ring `ℚ[X]/(X^{H+1})`. -/
noncomputable abbrev TruncQ (H : ℕ) := Polynomial ℚ ⧸ truncIdeal H

/-- Polynomial of degree `≤ H` built from an integer coefficient list. -/
noncomputable def polyOfList (H : ℕ) (v : List ℤ) : Polynomial ℚ :=
  ∑ j : Fin (H + 1), Polynomial.C (v.getD j.val 0 : ℚ) * Polynomial.X ^ j.val

/-- Projection of an integer coefficient list into `ℚ[X]/(X^{H+1})`. -/
noncomputable def truncOfList (H : ℕ) (v : List ℤ) : TruncQ H :=
  Ideal.Quotient.mk (truncIdeal H) (polyOfList H v)

/-- The 1-coordinate element `V_b ∈ ℚ[X]/(X^{H+1})` for `b : ZMod (A^2 + 1)`. -/
noncomputable def oneCoordTrunc (A H : ℕ) (b : ZMod (A ^ 2 + 1)) : TruncQ H :=
  truncOfList H (oneCoordVec A H b.val)

/-- Unit vector `[1, 0, ..., 0]` of length `H + 1`. -/
def unitVec (H : ℕ) : List ℤ :=
  List.ofFn fun k : Fin (H + 1) => if k.val = 0 then (1 : ℤ) else 0

/-- Truncated polynomial multiplication mod `X^{H+1}` on integer coefficient lists. -/
def truncMul (H : ℕ) (u v : List ℤ) : List ℤ :=
  List.ofFn fun k : Fin (H + 1) =>
    ((List.range (k.val + 1)).map fun i =>
      u.getD i 0 * v.getD (k.val - i) 0).sum

theorem unitVec_length (H : ℕ) : (unitVec H).length = H + 1 := by
  simp [unitVec]

theorem truncMul_length (H : ℕ) (u v : List ℤ) : (truncMul H u v).length = H + 1 := by
  simp [truncMul]

theorem truncMul_getD (H : ℕ) (u v : List ℤ) (k : ℕ) (hk : k ≤ H) :
    (truncMul H u v).getD k 0 =
      ∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 := by
  have hk' : k < (truncMul H u v).length := by rw [truncMul_length]; omega
  rw [List.getD_eq_getElem _ _ hk']
  simp only [truncMul, List.getElem_ofFn]
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]

theorem polyOfList_coeff (H : ℕ) (v : List ℤ) (j : ℕ) (hj : j ≤ H) :
    (polyOfList H v).coeff j = (v.getD j 0 : ℚ) := by
  unfold polyOfList
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro k _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (fun he => hne (Fin.ext he.symm)),
      mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem polyOfList_coeff_gt (H : ℕ) (v : List ℤ) (j : ℕ) (hj : H < j) :
    (polyOfList H v).coeff j = 0 := by
  unfold polyOfList
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

theorem truncQuot_eq_iff (H : ℕ) (p q : Polynomial ℚ) :
    Ideal.Quotient.mk (truncIdeal H) p = Ideal.Quotient.mk (truncIdeal H) q ↔
      ∀ j ≤ H, p.coeff j = q.coeff j := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h j hj
    have h0 := h j (Nat.lt_succ_of_le hj)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  · intro h j hj
    rw [Polynomial.coeff_sub, h j (Nat.lt_succ_iff.mp hj), sub_self]

theorem truncOfList_unitVec (H : ℕ) : truncOfList H (unitVec H) = 1 := by
  change Ideal.Quotient.mk (truncIdeal H) (polyOfList H (unitVec H)) =
    Ideal.Quotient.mk (truncIdeal H) 1
  rw [truncQuot_eq_iff]
  intro j hj
  rw [polyOfList_coeff H (unitVec H) j hj]
  have hj' : j < (unitVec H).length := by rw [unitVec_length]; omega
  rw [List.getD_eq_getElem _ _ hj']
  simp only [unitVec, List.getElem_ofFn, Polynomial.coeff_one]
  split_ifs <;> simp

theorem truncOfList_truncMul (H : ℕ) (u v : List ℤ) :
    truncOfList H (truncMul H u v) = truncOfList H u * truncOfList H v := by
  change Ideal.Quotient.mk (truncIdeal H) (polyOfList H (truncMul H u v)) =
    Ideal.Quotient.mk (truncIdeal H) (polyOfList H u * polyOfList H v)
  rw [truncQuot_eq_iff]
  intro k hk
  rw [polyOfList_coeff H (truncMul H u v) k hk, truncMul_getD H u v k hk]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (polyOfList H u).coeff i * (polyOfList H v).coeff j) k]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [polyOfList_coeff H u i (hi_le.trans hk), polyOfList_coeff H v (k - i) (by omega),
    Int.cast_mul]

theorem truncMul_nonneg (H : ℕ) {u v : List ℤ}
    (hu : ∀ x ∈ u, 0 ≤ x) (hv : ∀ x ∈ v, 0 ≤ x) :
    ∀ x ∈ truncMul H u v, 0 ≤ x := by
  have hget : ∀ (l : List ℤ), (∀ x ∈ l, 0 ≤ x) → ∀ i, 0 ≤ l.getD i 0 := by
    intro l hl i
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hl _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]
  intro x hx
  simp only [truncMul, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hget u hu i) (hget v hv (k.val - i))

theorem truncMul_sum_le (H : ℕ) {u v : List ℤ}
    (hu_len : u.length = H + 1) (hv_len : v.length = H + 1)
    (hu : ∀ x ∈ u, 0 ≤ x) (hv : ∀ x ∈ v, 0 ≤ x) :
    (truncMul H u v).sum ≤ u.sum * v.sum := by
  have hget : ∀ (l : List ℤ), (∀ x ∈ l, 0 ≤ x) → ∀ i, 0 ≤ l.getD i 0 := by
    intro l hl i
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hl _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]
  have hsum_eq : ∀ (l : List ℤ), l.length = H + 1 →
      l.sum = ∑ i ∈ Finset.range (H + 1), l.getD i 0 := by
    intro l hlen
    have hl : l = List.ofFn (fun i : Fin (H + 1) => l.getD i.val 0) := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
    conv_lhs => rw [hl, List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun i => l.getD i 0) (H + 1)
  rw [hsum_eq (truncMul H u v) (truncMul_length H u v), hsum_eq u hu_len, hsum_eq v hv_len,
    Finset.sum_mul_sum]
  have hterm : ∀ k ∈ Finset.range (H + 1),
      (truncMul H u v).getD k 0 = ∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 :=
    fun k hk => truncMul_getD H u v k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Finset.sum_congr rfl hterm]
  -- Embed `(k, i)` with `i ≤ k ≤ H` injectively into `(i, k - i) ∈ range (H + 1) ×ˢ range (H + 1)`
  let S := (Finset.range (H + 1)).sigma (fun k => Finset.range (k + 1))
  let g : (Σ _k : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  have hS : ∑ k ∈ Finset.range (H + 1), ∑ i ∈ Finset.range (k + 1), u.getD i 0 * v.getD (k - i) 0 =
      ∑ p ∈ S, u.getD (g p).1 0 * v.getD (g p).2 0 := by
    rw [Finset.sum_sigma]
  rw [hS, ← Finset.sum_product']
  have hinj : Set.InjOn g ↑S := by
    intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only [g] at h1 h2
    have hk : p₁.1 = p₂.1 := by omega
    cases p₁; cases p₂
    dsimp only at hk h1
    subst hk; subst h1; rfl
  rw [← Finset.sum_image (f := fun q : ℕ × ℕ => u.getD q.1 0 * v.getD q.2 0) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => mul_nonneg (hget u hu q.1) (hget v hv q.2)
  intro q hq
  rw [Finset.mem_image] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
  simp only [g, Finset.mem_product, Finset.mem_range]
  omega

/-- Convolution recursion for `shellCountNat`: splitting off coordinate `0`. -/
private lemma shellCountNat_succ (A m : ℕ) (z : Fin (m + 1) → ZMod (A ^ 2 + 1)) (j : ℕ) :
    shellCountNat A (m + 1) z j =
      ∑ k ∈ Finset.range (j + 1),
        shellCountNat A 1 (fun _ => z 0) k * shellCountNat A m (fun i => z i.succ) (j - k) := by
  classical
  change (shellSet A (m + 1) z j).card =
    ∑ k ∈ Finset.range (j + 1),
      (shellSet A 1 (fun _ => z 0) k).card * (shellSet A m (fun i => z i.succ) (j - k)).card
  simp_rw [← Finset.card_product]
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun vw hvw =>
      let k := (vw.1 0 ^ 2 + vw.2 0 ^ 2).toNat
      ⟨k, ((fun _ : Fin 1 => vw.1 0, fun _ : Fin 1 => vw.2 0),
           (fun i : Fin m => vw.1 i.succ, fun i : Fin m => vw.2 i.succ))⟩)
    ?_ ?_ ?_
  · intro vw hvw
    erw [mem_shellSet] at hvw
    obtain ⟨hres, hsum⟩ := hvw
    rw [Fin.sum_univ_succ] at hsum
    have h0_nn : 0 ≤ vw.1 0 ^ 2 + vw.2 0 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hrest_nn : 0 ≤ ∑ i : Fin m, (vw.1 i.succ ^ 2 + vw.2 i.succ ^ 2) :=
      Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    set k := (vw.1 0 ^ 2 + vw.2 0 ^ 2).toNat
    have hk_cast : (k : ℤ) = vw.1 0 ^ 2 + vw.2 0 ^ 2 := Int.toNat_of_nonneg h0_nn
    have hk_le : k ≤ j := by omega
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
    refine ⟨Nat.lt_succ_of_le hk_le, ?_, ?_⟩
    · erw [mem_shellSet]
      refine ⟨fun _ => hres 0, ?_⟩
      simp only [Fin.sum_univ_one]
      exact hk_cast.symm
    · erw [mem_shellSet]
      refine ⟨fun i => hres i.succ, ?_⟩
      dsimp only
      omega
  · intro vw₁ _ vw₂ _ hEq
    have hpair :
        ((fun _ : Fin 1 => vw₁.1 0, fun _ : Fin 1 => vw₁.2 0),
         (fun i : Fin m => vw₁.1 i.succ, fun i : Fin m => vw₁.2 i.succ)) =
        ((fun _ : Fin 1 => vw₂.1 0, fun _ : Fin 1 => vw₂.2 0),
         (fun i : Fin m => vw₂.1 i.succ, fun i : Fin m => vw₂.2 i.succ)) := by
      simpa using Sigma.mk.inj_iff.mp hEq |>.2
    apply Prod.ext <;> funext i
    · refine Fin.cases ?_ ?_ i
      · exact congrFun (congrArg (fun p => p.1.1) hpair) 0
      · intro r; exact congrFun (congrArg (fun p => p.2.1) hpair) r
    · refine Fin.cases ?_ ?_ i
      · exact congrFun (congrArg (fun p => p.1.2) hpair) 0
      · intro r; exact congrFun (congrArg (fun p => p.2.2) hpair) r
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
    obtain ⟨hk_lt, h1, h2⟩ := hx
    erw [mem_shellSet] at h1 h2
    obtain ⟨hres1, hsum1⟩ := h1
    obtain ⟨hres2, hsum2⟩ := h2
    simp only [Fin.sum_univ_one] at hsum1
    let vw : (Fin (m + 1) → ℤ) × (Fin (m + 1) → ℤ) :=
      (Fin.cons (x.2.1.1 0) x.2.2.1, Fin.cons (x.2.1.2 0) x.2.2.2)
    refine ⟨vw, ?_, ?_⟩
    · erw [mem_shellSet]
      refine ⟨fun i => Fin.cases (by simpa [vw] using hres1 0) (fun r => by simpa [vw] using hres2 r) i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [vw, Fin.cons_zero, Fin.cons_succ]
      rw [hsum1, hsum2]
      omega
    · refine Sigma.ext ?_ ?_
      · simp only [vw, Fin.cons_zero, hsum1, Int.toNat_natCast]
      · refine heq_of_eq ?_
        apply Prod.ext
        · apply Prod.ext <;> funext i <;> fin_cases i <;> simp [vw]
        · apply Prod.ext <;> funext i <;> simp [vw]

/-- For every `m : ℕ`, `z : Fin m → ZMod (A^2 + 1)`, and `j ≤ H`, the `j`-th coefficient of the
`m`-fold product of 1-coordinate truncated polynomials equals `shellCountNat A m z j`. -/
theorem prod_oneCoord_coeff (A H m : ℕ) (z : Fin m → ZMod (A ^ 2 + 1)) (j : ℕ) (hj : j ≤ H) :
    (∏ i : Fin m, polyOfList H (oneCoordVec A H (z i).val)).coeff j =
      (shellCountNat A m z j : ℚ) := by
  induction m generalizing j with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
    change (if j = 0 then (1 : ℚ) else 0) = ((shellSet A 0 z j).card : ℚ)
    by_cases hj0 : j = 0
    · subst hj0
      have hcard : (shellSet A 0 z 0).card = 1 := by
        have huniq : shellSet A 0 z 0 = {(Fin.elim0, Fin.elim0)} := by
          ext vw
          erw [mem_shellSet, Finset.mem_singleton]
          constructor
          · intro _; apply Prod.ext <;> funext i <;> exact Fin.elim0 i
          · rintro rfl; exact ⟨fun i => Fin.elim0 i, by simp⟩
        rw [huniq, Finset.card_singleton]
      simp [hcard]
    · have hempty : shellSet A 0 z j = ∅ := by
        ext vw
        erw [mem_shellSet]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨_, hsum⟩
        simp at hsum
        exact hj0 (by omega)
      simp [hj0, hempty]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (polyOfList H (oneCoordVec A H (z 0).val)).coeff a *
          (∏ i : Fin m, polyOfList H (oneCoordVec A H (z i.succ).val)).coeff b) j]
    rw [shellCountNat_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [polyOfList_coeff H _ k (hk_le.trans hj), oneCoordVec_getD A H _ k (hk_le.trans hj)]
    rw [ih (fun i => z i.succ) (j - k) (by omega)]
    have hz_lt : (z 0).val < A ^ 2 + 1 := ZMod.val_lt (z 0)
    have hcount := oneCoordCount_eq_card A H (z 0).val k hz_lt (hk_le.trans hj)
    have hz_cast : ((z 0).val : ZMod (A ^ 2 + 1)) = z 0 := ZMod.natCast_zmod_val (z 0)
    rw [hz_cast] at hcount
    rw [hcount, Int.cast_natCast, Nat.cast_mul]

/-- The `h`-fold product of `oneCoordTrunc A H (z i)` in `ℚ[X]/(X^{H+1})` agrees with
the truncated generating polynomial of `ModularShell.shellCount A h z`. -/
theorem prod_oneCoordTrunc_eq_shellCount (A h : ℕ) (z : Fin h → ZMod (A ^ 2 + 1)) :
    let H := ModularShell.shellCutoff A h
    (∏ i : Fin h, oneCoordTrunc A H (z i)) =
      Ideal.Quotient.mk (truncIdeal H)
        (∑ j : Fin (H + 1), Polynomial.C (ModularShell.shellCount A h z j) * Polynomial.X ^ j.val) := by
  intro H
  have hprod : (∏ i : Fin h, oneCoordTrunc A H (z i)) =
      Ideal.Quotient.mk (truncIdeal H) (∏ i : Fin h, polyOfList H (oneCoordVec A H (z i).val)) := by
    rw [map_prod]
    rfl
  rw [hprod, truncQuot_eq_iff]
  intro j hj
  rw [prod_oneCoord_coeff A H h z j hj, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    rfl
  · intro k _ hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg (fun he => hne (Fin.ext he.symm)), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-! ## Section 2: Computable Integer Determinant, Adjugate, and Compressed Basis -/

/-- Computable exact integer determinant via `ECSolve.Det.Eliminate.evaluate`. -/
def detInt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (ECSolve.Det.Eliminate.evaluate (M.map (fun z : ℤ => (z : ℚ)))).num

theorem detInt_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : detInt M = M.det := by
  unfold detInt
  rw [ECSolve.Det.Eliminate.evaluate_eq, ← Int.cast_det, Rat.num_intCast]

/-- Computable exact integer adjugate via `detInt`. -/
def adjugateInt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => detInt (M.updateRow j (Pi.single i 1))

theorem adjugateInt_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : adjugateInt M = M.adjugate := by
  ext i j
  simp only [adjugateInt, Matrix.of_apply, detInt_eq, Matrix.adjugate_apply]

/-- Square integer minor extracted from `rows` at column indices `cols`. -/
def minorMat (rows : List (List ℤ)) (cols : List ℕ) :
    Matrix (Fin rows.length) (Fin rows.length) ℤ :=
  Matrix.of fun i j => (rows.getD i.val []).getD (cols.getD j.val 0) 0

/-- State maintained during basis compression: retained actual integer rows and pivot column indices. -/
abbrev BasisState := List (List ℤ) × List ℕ

/-- Attempt to append candidate row `w` to `st`, accepting it with the first column `c < N`
making the extended square minor nonsingular. -/
def tryAddRow (N : ℕ) (st : BasisState) (w : List ℤ) : BasisState :=
  let rows' := st.1 ++ [w]
  match (List.range N).find? (fun c => decide (detInt (minorMat rows' (st.2 ++ [c])) ≠ 0)) with
  | some c => (rows', st.2 ++ [c])
  | none => st

/-- Compress a list of integer rows in ambient dimension `N` to a maximal linearly independent
sublist with nonsingular pivot minor. -/
def compress (N : ℕ) (cands : List (List ℤ)) : BasisState :=
  cands.foldl (tryAddRow N) ([], [])

/-- Rational coordinate vector of length `N` associated to an integer list. -/
def vecOfRow (N : ℕ) (r : List ℤ) : Fin N → ℚ :=
  fun j => (r.getD j.val 0 : ℚ)

/-- Invariant for a compressed basis state in ambient dimension `N`. -/
structure ValidBasis (N : ℕ) (st : BasisState) : Prop where
  len_eq : st.1.length = st.2.length
  cols_lt : ∀ c ∈ st.2, c < N
  det_ne : (minorMat st.1 st.2).det ≠ 0

theorem ValidBasis.empty (N : ℕ) : ValidBasis N ([], []) where
  len_eq := rfl
  cols_lt := fun _ h => by simp at h
  det_ne := by simp

theorem ValidBasis.cols_nodup {N : ℕ} {st : BasisState} (hv : ValidBasis N st) :
    st.2.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hEq
  by_contra hne
  have hne' : j₁ ≠ j₂ := fun h => hne (Fin.ext h)
  have hj₁' : j₁ < st.1.length := by rw [hv.len_eq]; exact hj₁
  have hj₂' : j₂ < st.1.length := by rw [hv.len_eq]; exact hj₂
  have hcol : ∀ i : Fin st.1.length,
      minorMat st.1 st.2 i ⟨j₁, hj₁'⟩ = minorMat st.1 st.2 i ⟨j₂, hj₂'⟩ := by
    intro i
    simp only [minorMat, Matrix.of_apply, List.getD_eq_getElem _ _ hj₁,
      List.getD_eq_getElem _ _ hj₂]
    exact congrArg (fun c => (st.1.getD i.val []).getD c 0) hEq
  have hdet0 : (minorMat st.1 st.2).det = 0 :=
    Matrix.det_zero_of_column_eq (show (⟨j₁, hj₁'⟩ : Fin st.1.length) ≠ ⟨j₂, hj₂'⟩ from
      fun h => hne' (congrArg Fin.val h)) hcol
  exact hv.det_ne hdet0

theorem ValidBasis.length_le {N : ℕ} {st : BasisState} (hv : ValidBasis N st) :
    st.1.length ≤ N := by
  rw [hv.len_eq]
  have hsub : st.2.toFinset ⊆ Finset.range N := by
    intro c hc
    rw [Finset.mem_range]
    exact hv.cols_lt c (List.mem_toFinset.mp hc)
  calc
    st.2.length = st.2.toFinset.card := (List.toFinset_card_of_nodup hv.cols_nodup).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

private lemma minorMat_append_castSucc_castSucc {rows : List (List ℤ)} {cols : List ℕ}
    (hlen : rows.length = cols.length) (w : List ℤ) (c : ℕ)
    (i j : Fin rows.length) :
    minorMat (rows ++ [w]) (cols ++ [c])
      ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ =
    minorMat rows cols i j := by
  simp only [minorMat, Matrix.of_apply]
  have hi : i.val < rows.length := i.isLt
  have hj : j.val < cols.length := by rw [← hlen]; exact j.isLt
  have hi' : i.val < (rows ++ [w]).length := by simp
  have hj' : j.val < (cols ++ [c]).length := by simp [← hlen]
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj,
    List.getElem_append_left hi, List.getElem_append_left hj]

private lemma minorMat_append_castSucc_last {rows : List (List ℤ)} {cols : List ℕ}
    (hlen : rows.length = cols.length) (w : List ℤ) (c : ℕ) (i : Fin rows.length) :
    minorMat (rows ++ [w]) (cols ++ [c])
      ⟨i.val, by simp⟩ ⟨rows.length, by simp⟩ =
    (rows.getD i.val []).getD c 0 := by
  simp only [minorMat, Matrix.of_apply]
  have hi : i.val < rows.length := i.isLt
  have hi' : i.val < (rows ++ [w]).length := by simp
  have hc' : rows.length < (cols ++ [c]).length := by simp [hlen]
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hc', List.getElem_append_left hi]
  have hidx : (cols ++ [c])[rows.length]'hc' = c := by
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  rw [hidx]

private lemma minorMat_append_last_castSucc {rows : List (List ℤ)} {cols : List ℕ}
    (hlen : rows.length = cols.length) (w : List ℤ) (c : ℕ) (j : Fin rows.length) :
    minorMat (rows ++ [w]) (cols ++ [c])
      ⟨rows.length, by simp⟩ ⟨j.val, by simp⟩ =
    w.getD (cols.getD j.val 0) 0 := by
  simp only [minorMat, Matrix.of_apply]
  have hj : j.val < cols.length := by rw [← hlen]; exact j.isLt
  have hj' : j.val < (cols ++ [c]).length := by simp [← hlen]
  have hr' : rows.length < (rows ++ [w]).length := by simp
  rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hj',
    List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]
  have hidx : (rows ++ [w])[rows.length]'hr' = w := by
    rw [List.getElem_append_right le_rfl]
    simp
  rw [hidx]

private lemma minorMat_append_last_last {rows : List (List ℤ)} {cols : List ℕ}
    (hlen : rows.length = cols.length) (w : List ℤ) (c : ℕ) :
    minorMat (rows ++ [w]) (cols ++ [c])
      ⟨rows.length, by simp⟩ ⟨rows.length, by simp⟩ =
    w.getD c 0 := by
  simp only [minorMat, Matrix.of_apply]
  have hr' : rows.length < (rows ++ [w]).length := by simp
  have hc' : rows.length < (cols ++ [c]).length := by simp [hlen]
  rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hc']
  have h1 : (rows ++ [w])[rows.length]'hr' = w := by
    rw [List.getElem_append_right le_rfl]; simp
  have h2 : (cols ++ [c])[rows.length]'hc' = c := by
    rw [List.getElem_append_right (by omega)]; simp [hlen]
  rw [h1, h2]

/-- Core Schur-complement lemma: if `(st.1, st.2)` has nonsingular `m × m` minor and every
extension by `(w, c)` for `c < K` has zero determinant, then `w` agrees on all coordinates `< K`
with a unique `ℚ`-linear combination of the rows in `st.1`. -/
theorem mem_span_of_all_det_zero {N K : ℕ} {st : BasisState} (hv : ValidBasis N st)
    (w : List ℤ) (hdet : ∀ c < K, (minorMat (st.1 ++ [w]) (st.2 ++ [c])).det = 0) :
    ∃ u : Fin st.1.length → ℚ, ∀ c < K,
      (w.getD c 0 : ℚ) = ∑ i : Fin st.1.length, u i * ((st.1.getD i.val []).getD c 0 : ℚ) := by
  set m := st.1.length
  let A : Matrix (Fin m) (Fin m) ℚ := (minorMat st.1 st.2).map (fun z : ℤ => (z : ℚ))
  have hAdet : A.det ≠ 0 := by
    have h1 : A.det = ((minorMat st.1 st.2).det : ℚ) := by
      simp [A, Int.cast_det]
    rw [h1]
    exact Int.cast_ne_zero.mpr hv.det_ne
  let w_piv : Fin m → ℚ := fun j => (w.getD (st.2.getD j.val 0) 0 : ℚ)
  let u : Fin m → ℚ := Matrix.vecMul w_piv A⁻¹
  have huA : ∀ j : Fin m, ∑ i : Fin m, u i * A i j = w_piv j := by
    intro j
    have hmul : Matrix.vecMul (Matrix.vecMul w_piv A⁻¹) A = w_piv := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet),
        Matrix.vecMul_one]
    exact congrFun hmul j
  refine ⟨u, fun c hc => ?_⟩
  let eqv : Fin (m + 1) ≃ Fin (st.1 ++ [w]).length :=
    finCongr (by simp [m])
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of fun i j => ((minorMat (st.1 ++ [w]) (st.2 ++ [c]) (eqv i) (eqv j) : ℤ) : ℚ)
  have hMdet : M.det = 0 := by
    have h1 : M.det = ((minorMat (st.1 ++ [w]) (st.2 ++ [c])).det : ℚ) := by
      have hsub : M = ((minorMat (st.1 ++ [w]) (st.2 ++ [c])).map (fun z : ℤ => (z : ℚ))).submatrix
          eqv eqv := by
        ext i j; rfl
      rw [hsub, Matrix.det_submatrix_equiv_self, ← Int.cast_det]
    rw [h1, hdet c hc, Int.cast_zero]
  -- Lower unitriangular row-operation matrix `L` subtracting `∑ i, u i • row i` from row `m`
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of fun i j =>
      Fin.lastCases (Fin.lastCases 1 (fun j' => -u j') j) (fun i' => if Fin.castSucc i' = j then 1 else 0) i
  have hLlow : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    refine Fin.lastCases ?_ (fun i' => ?_) i hlt
    · intro h; exact absurd h (not_lt.mpr (Fin.le_last j))
    · intro h
      simp only [L, Matrix.of_apply, Fin.lastCases_castSucc]
      exact if_neg h.ne
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hLlow]
    refine Finset.prod_eq_one fun i _ => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [L]
    · simp [L]
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := L * M
  have hM'det : M'.det = 0 := by
    rw [Matrix.det_mul, hLdet, hMdet, mul_zero]
  -- Compute top-left `m × m` block of `M'`
  have hM'_tl : M'.submatrix Fin.castSucc Fin.castSucc = A := by
    ext i j
    simp only [M', Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.castSucc i)]
    · simp only [L, Matrix.of_apply, Fin.lastCases_castSucc, ↓reduceIte, one_mul, M, A, eqv,
        finCongr_apply, Matrix.map_apply]
      exact congrArg Int.cast (minorMat_append_castSucc_castSucc hv.len_eq w c i j)
    · intro k _ hne
      simp [L, hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Compute last row of `M'` at columns `Fin.castSucc j`
  have hM'_last_castSucc : ∀ j : Fin m, M' (Fin.last m) (Fin.castSucc j) = 0 := by
    intro j
    simp only [M', Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast_entry : L (Fin.last m) (Fin.last m) = 1 := by simp [L]
    have hcast_entry : ∀ i : Fin m, L (Fin.last m) (Fin.castSucc i) = -u i := by
      intro i; simp [L]
    rw [hlast_entry, one_mul]
    simp_rw [hcast_entry, neg_mul, Finset.sum_neg_distrib]
    have hterm : ∀ i : Fin m, u i * M (Fin.castSucc i) (Fin.castSucc j) = u i * A i j := by
      intro i
      congr 1
      simp only [M, A, Matrix.of_apply, Matrix.map_apply, eqv, finCongr_apply]
      exact congrArg Int.cast (minorMat_append_castSucc_castSucc hv.len_eq w c i j)
    have hlastM : M (Fin.last m) (Fin.castSucc j) = w_piv j := by
      simp only [M, w_piv, Matrix.of_apply, eqv, finCongr_apply]
      exact congrArg Int.cast (minorMat_append_last_castSucc hv.len_eq w c j)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), huA j, hlastM, neg_add_cancel]
  -- Compute bottom-right entry of `M'`
  have hM'_last_last :
      M' (Fin.last m) (Fin.last m) =
        (w.getD c 0 : ℚ) - ∑ i : Fin m, u i * ((st.1.getD i.val []).getD c 0 : ℚ) := by
    simp only [M', Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast_entry : L (Fin.last m) (Fin.last m) = 1 := by simp [L]
    have hcast_entry : ∀ i : Fin m, L (Fin.last m) (Fin.castSucc i) = -u i := by
      intro i; simp [L]
    rw [hlast_entry, one_mul]
    simp_rw [hcast_entry, neg_mul, Finset.sum_neg_distrib]
    have hterm : ∀ i : Fin m,
        u i * M (Fin.castSucc i) (Fin.last m) = u i * ((st.1.getD i.val []).getD c 0 : ℚ) := by
      intro i
      congr 1
      simp only [M, Matrix.of_apply, eqv, finCongr_apply]
      exact congrArg Int.cast (minorMat_append_castSucc_last hv.len_eq w c i)
    have hlastM : M (Fin.last m) (Fin.last m) = (w.getD c 0 : ℚ) := by
      simp only [M, Matrix.of_apply, eqv, finCongr_apply]
      exact congrArg Int.cast (minorMat_append_last_last hv.len_eq w c)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), hlastM, neg_add_eq_sub]
  -- Expand `M'.det` along the last row `Fin.last m`
  rw [Matrix.det_succ_row M' (Fin.last m)] at hM'det
  rw [Finset.sum_eq_single (Fin.last m)] at hM'det
  · rw [Fin.succAbove_last, hM'_tl] at hM'det
    have hsign : (-1 : ℚ) ^ ((Fin.last m).val + (Fin.last m).val) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul] at hM'det
    have hdelta0 : M' (Fin.last m) (Fin.last m) = 0 :=
      (mul_eq_zero.mp hM'det).resolve_right hAdet
    rw [hM'_last_last] at hdelta0
    exact sub_eq_zero.mp hdelta0
  · intro j _ hne
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    rw [hM'_last_castSucc j', mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- If `w` is a `ℚ`-linear combination of `st.1` on all columns in `st.2` AND at column `c`,
then extending `(st.1, st.2)` by `(w, c)` yields zero determinant. -/
private lemma det_append_eq_zero_of_lincomb {st : BasisState} (hlen : st.1.length = st.2.length)
    (w : List ℤ) (c : ℕ) (u : Fin st.1.length → ℚ)
    (hpiv : ∀ j : Fin st.1.length,
      (w.getD (st.2.getD j.val 0) 0 : ℚ) =
        ∑ i : Fin st.1.length, u i * ((st.1.getD i.val []).getD (st.2.getD j.val 0) 0 : ℚ))
    (hc : (w.getD c 0 : ℚ) =
      ∑ i : Fin st.1.length, u i * ((st.1.getD i.val []).getD c 0 : ℚ)) :
    (minorMat (st.1 ++ [w]) (st.2 ++ [c])).det = 0 := by
  let m := st.1.length
  let eqv : Fin (m + 1) ≃ Fin (st.1 ++ [w]).length := finCongr (by simp [m])
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of fun i j => ((minorMat (st.1 ++ [w]) (st.2 ++ [c]) (eqv i) (eqv j) : ℤ) : ℚ)
  suffices hM0 : M.det = 0 by
    have h1 : M.det = ((minorMat (st.1 ++ [w]) (st.2 ++ [c])).det : ℚ) := by
      have hsub : M = ((minorMat (st.1 ++ [w]) (st.2 ++ [c])).map (fun z : ℤ => (z : ℚ))).submatrix
          eqv eqv := by ext i j; rfl
      rw [hsub, Matrix.det_submatrix_equiv_self, ← Int.cast_det]
    exact Int.cast_eq_zero.mp (h1.symm.trans hM0)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of fun i j =>
      Fin.lastCases (Fin.lastCases 1 (fun j' => -u j') j) (fun i' => if Fin.castSucc i' = j then 1 else 0) i
  have hLlow : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    refine Fin.lastCases ?_ (fun i' => ?_) i hlt
    · intro h; exact absurd h (not_lt.mpr (Fin.le_last j))
    · intro h
      simp only [L, Matrix.of_apply, Fin.lastCases_castSucc]
      exact if_neg h.ne
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hLlow]
    refine Finset.prod_eq_one fun i _ => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [L]
    · simp [L]
  have hrow0 : ∀ j : Fin (m + 1), (L * M) (Fin.last m) j = 0 := by
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast_entry : L (Fin.last m) (Fin.last m) = 1 := by simp [L]
    have hcast_entry : ∀ i : Fin m, L (Fin.last m) (Fin.castSucc i) = -u i := by
      intro i; simp [L]
    rw [hlast_entry, one_mul]
    simp_rw [hcast_entry, neg_mul, Finset.sum_neg_distrib]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have hterm : ∀ i : Fin m,
          u i * M (Fin.castSucc i) (Fin.last m) = u i * ((st.1.getD i.val []).getD c 0 : ℚ) := by
        intro i; congr 1
        simp only [M, Matrix.of_apply, eqv, finCongr_apply]
        exact congrArg Int.cast (minorMat_append_castSucc_last hlen w c i)
      have hlastM : M (Fin.last m) (Fin.last m) = (w.getD c 0 : ℚ) := by
        simp only [M, Matrix.of_apply, eqv, finCongr_apply]
        exact congrArg Int.cast (minorMat_append_last_last hlen w c)
      rw [Finset.sum_congr rfl (fun i _ => hterm i), hlastM, hc, neg_add_cancel]
    · have hterm : ∀ i : Fin m,
          u i * M (Fin.castSucc i) (Fin.castSucc j') =
            u i * ((st.1.getD i.val []).getD (st.2.getD j'.val 0) 0 : ℚ) := by
        intro i; congr 1
        simp only [M, Matrix.of_apply, eqv, finCongr_apply]
        exact congrArg Int.cast (minorMat_append_castSucc_castSucc hlen w c i j')
      have hlastM : M (Fin.last m) (Fin.castSucc j') = (w.getD (st.2.getD j'.val 0) 0 : ℚ) := by
        simp only [M, Matrix.of_apply, eqv, finCongr_apply]
        exact congrArg Int.cast (minorMat_append_last_castSucc hlen w c j')
      rw [Finset.sum_congr rfl (fun i _ => hterm i), hlastM, hpiv j', neg_add_cancel]
  have hLM0 : (L * M).det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) hrow0
  rw [Matrix.det_mul, hLdet, one_mul] at hLM0
  exact hLM0

theorem tryAddRow_spec {N : ℕ} {st : BasisState} (hv : ValidBasis N st) (w : List ℤ) :
    ValidBasis N (tryAddRow N st w) ∧
    (∀ r ∈ (tryAddRow N st w).1, r ∈ st.1 ∨ r = w) ∧
    (∀ r ∈ st.1, r ∈ (tryAddRow N st w).1) ∧
    vecOfRow N w ∈ Submodule.span ℚ (vecOfRow N '' {r | r ∈ (tryAddRow N st w).1}) := by
  unfold tryAddRow
  dsimp only
  cases hfind : (List.range N).find? (fun c => decide (detInt (minorMat (st.1 ++ [w]) (st.2 ++ [c])) ≠ 0)) with
  | none =>
    refine ⟨hv, fun r hr => Or.inl hr, fun r hr => hr, ?_⟩
    have hdet : ∀ c < N, (minorMat (st.1 ++ [w]) (st.2 ++ [c])).det = 0 := by
      intro c hc
      have hnone := List.find?_eq_none.mp hfind c (List.mem_range.mpr hc)
      simp only [detInt_eq, decide_eq_true_eq, ne_eq, not_not] at hnone
      exact hnone
    obtain ⟨u, hu⟩ := mem_span_of_all_det_zero hv w hdet
    have hveq : vecOfRow N w = ∑ i : Fin st.1.length, u i • vecOfRow N (st.1.getD i.val []) := by
      ext j
      simp only [vecOfRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hu j.val j.isLt
    rw [hveq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨st.1.getD i.val [], ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem i.isLt
  | some c =>
    have hc_mem : c ∈ List.range N := List.mem_of_find?_eq_some hfind
    have hc_lt : c < N := List.mem_range.mp hc_mem
    have hc_det : (minorMat (st.1 ++ [w]) (st.2 ++ [c])).det ≠ 0 := by
      have hs := List.find?_some hfind
      simpa [detInt_eq] using hs
    have hv' : ValidBasis N (st.1 ++ [w], st.2 ++ [c]) :=
      { len_eq := by simp [hv.len_eq]
        cols_lt := fun x hx => by
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hv.cols_lt x hx
          · exact hc_lt
        det_ne := hc_det }
    refine ⟨hv', fun r hr => by simpa using hr, fun r hr => by simp [hr], ?_⟩
    exact Submodule.subset_span ⟨w, by simp, rfl⟩

theorem compress_spec (N : ℕ) (cands : List (List ℤ)) :
    ValidBasis N (compress N cands) ∧
    (∀ r ∈ (compress N cands).1, r ∈ cands) ∧
    Submodule.span ℚ (vecOfRow N '' {r | r ∈ (compress N cands).1}) =
      Submodule.span ℚ (vecOfRow N '' {r | r ∈ cands}) := by
  unfold compress
  induction cands using List.reverseRecOn with
  | nil =>
    exact ⟨ValidBasis.empty N, fun _ h => h, rfl⟩
  | append_singleton xs w ih =>
    obtain ⟨hv, hsub, hspan⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := xs.foldl (tryAddRow N) ([], [])
    obtain ⟨hv', hmem_or, hmon, hw_mem⟩ := tryAddRow_spec hv w
    refine ⟨hv', fun r hr => ?_, ?_⟩
    · rcases hmem_or r hr with h1 | rfl
      · exact List.mem_append_left _ (hsub r h1)
      · exact List.mem_append_right _ (List.mem_singleton_self r)
    · apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨r, hr, rfl⟩
        rcases hmem_or r hr with h1 | rfl
        · exact Submodule.subset_span ⟨r, List.mem_append_left _ (hsub r h1), rfl⟩
        · exact Submodule.subset_span ⟨r, List.mem_append_right _ (List.mem_singleton_self r), rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨r, hr, rfl⟩
        simp only [Set.mem_setOf_eq, List.mem_append, List.mem_singleton] at hr
        rcases hr with hxs | rfl
        · have h1 : vecOfRow N r ∈ Submodule.span ℚ (vecOfRow N '' {r | r ∈ st.1}) := by
            rw [hspan]
            exact Submodule.subset_span ⟨r, hxs, rfl⟩
          refine Submodule.span_mono ?_ h1
          rintro _ ⟨r', hr', rfl⟩
          exact ⟨r', hmon r' hr', rfl⟩
        · exact hw_mem

/-- If all candidate rows satisfy a consistent functional `r[H + 1] = ∑_{j < H + 1} c* j * r[j]`,
then `compress (H + 2) cands` NEVER selects column `H + 1` as a pivot. -/
theorem compress_cols_lt_of_consistent (H : ℕ) (cands : List (List ℤ))
    (cstar : Fin (H + 1) → ℚ)
    (hcons : ∀ r ∈ cands, (r.getD (H + 1) 0 : ℚ) = ∑ j : Fin (H + 1), cstar j * (r.getD j.val 0 : ℚ)) :
    ∀ col ∈ (compress (H + 2) cands).2, col < H + 1 := by
  unfold compress
  suffices hinv : ∀ l : List (List ℤ),
      (∀ r ∈ l, (r.getD (H + 1) 0 : ℚ) = ∑ j : Fin (H + 1), cstar j * (r.getD j.val 0 : ℚ)) →
      let st := l.foldl (tryAddRow (H + 2)) ([], [])
      ValidBasis (H + 2) st ∧
      (∀ r ∈ st.1, (r.getD (H + 1) 0 : ℚ) = ∑ j : Fin (H + 1), cstar j * (r.getD j.val 0 : ℚ)) ∧
      (∀ col ∈ st.2, col < H + 1) by
    exact (hinv cands hcons).2.2
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨ValidBasis.empty (H + 2), fun _ h => by simp at h, fun _ h => by simp at h⟩
  | append_singleton xs w ih =>
    intro hl
    have hxs : ∀ r ∈ xs, (r.getD (H + 1) 0 : ℚ) = ∑ j : Fin (H + 1), cstar j * (r.getD j.val 0 : ℚ) :=
      fun r hr => hl r (List.mem_append_left _ hr)
    have hw : (w.getD (H + 1) 0 : ℚ) = ∑ j : Fin (H + 1), cstar j * (w.getD j.val 0 : ℚ) :=
      hl w (List.mem_append_right _ (List.mem_singleton_self w))
    obtain ⟨hv, hst_cons, hst_lt⟩ := ih hxs
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := xs.foldl (tryAddRow (H + 2)) ([], [])
    obtain ⟨hv', hmem_or, _, _⟩ := tryAddRow_spec hv w
    refine ⟨hv', fun r hr => ?_, ?_⟩
    · rcases hmem_or r hr with h1 | rfl
      · exact hst_cons r h1
      · exact hw
    · unfold tryAddRow
      dsimp only
      cases hfind : (List.range (H + 2)).find? (fun c => decide (detInt (minorMat (st.1 ++ [w]) (st.2 ++ [c])) ≠ 0)) with
      | none => exact hst_lt
      | some c =>
        intro col hcol
        simp only [List.mem_append, List.mem_singleton] at hcol
        rcases hcol with h1 | rfl
        · exact hst_lt col h1
        · have hc_lt : col < H + 2 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
          by_contra hc_not_lt
          have hc_eq : col = H + 1 := by omega
          subst hc_eq
          -- Every `j < H + 1` appeared before `H + 1` in `List.range (H + 2)`, so its det was 0!
          have hdet_lt : ∀ j < H + 1, (minorMat (st.1 ++ [w]) (st.2 ++ [j])).det = 0 := by
            intro j hj
            rw [List.find?_eq_some_iff_append] at hfind
            obtain ⟨_, l₁, l₂, heq, hbefore⟩ := hfind
            have hj_mem : j ∈ l₁ := by
              have hlen : (List.range (H + 2)).length = H + 2 := List.length_range
              have hj_lt : j < H + 2 := by omega
              have hsplit : List.range (H + 2) = List.range (H + 1) ++ (H + 1) :: [] := by
                rw [List.range_succ]
              have hl1 : l₁ = List.range (H + 1) := by
                have hlen_l1 : l₁.length = H + 1 := by
                  have hidx := congrArg (fun l : List ℕ => l[l₁.length]?) heq
                  have hlt1 : l₁.length < (List.range (H + 2)).length := by
                    rw [heq]; simp
                  rw [List.getElem?_eq_getElem hlt1, List.getElem_range] at hidx
                  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hidx
                  simp at hidx
                  exact hidx
                have htake := congrArg (List.take (H + 1)) heq
                rw [List.take_range, Nat.min_eq_left (by omega), List.take_left' hlen_l1] at htake
                exact htake.symm
              rw [hl1]
              exact List.mem_range.mpr hj
            have hfalse := hbefore j hj_mem
            simpa [detInt_eq] using hfalse
          obtain ⟨u, hu⟩ := mem_span_of_all_det_zero hv w hdet_lt
          have hlast : (w.getD (H + 1) 0 : ℚ) =
              ∑ i : Fin st.1.length, u i * ((st.1.getD i.val []).getD (H + 1) 0 : ℚ) := by
            rw [hw]
            have hstep : ∀ j : Fin (H + 1),
                cstar j * (w.getD j.val 0 : ℚ) =
                  ∑ i : Fin st.1.length, u i * (cstar j * ((st.1.getD i.val []).getD j.val 0 : ℚ)) := by
              intro j
              rw [hu j.val j.isLt, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            simp_rw [hstep]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            have hi_mem : st.1.getD i.val [] ∈ st.1 := by
              rw [List.getD_eq_getElem _ _ i.isLt]
              exact List.getElem_mem i.isLt
            exact (hst_cons _ hi_mem).symm
          have hpiv : ∀ j : Fin st.1.length,
              (w.getD (st.2.getD j.val 0) 0 : ℚ) =
                ∑ i : Fin st.1.length, u i * ((st.1.getD i.val []).getD (st.2.getD j.val 0) 0 : ℚ) := by
            intro j
            have hj_lt : j.val < st.2.length := by rw [← hv.len_eq]; exact j.isLt
            have hcol_mem : st.2.getD j.val 0 ∈ st.2 := by
              rw [List.getD_eq_getElem _ _ hj_lt]
              exact List.getElem_mem hj_lt
            exact hu _ (hst_lt _ hcol_mem)
          have hdet0 := det_append_eq_zero_of_lincomb hv.len_eq w (H + 1) u hpiv hlast
          have hdet_ne : (minorMat (st.1 ++ [w]) (st.2 ++ [H + 1])).det ≠ 0 := by
            simpa [detInt_eq] using List.find?_some hfind
          exact hdet_ne hdet0

/-! ### Multi-Stage Compression and `ECIdentity.Residue.product_compression` -/

/-- Append the target coordinate `1` to a length-`(H + 1)` polynomial vector. -/
def rowOfPoly (v : List ℤ) : List ℤ := v ++ [1]

/-- Extract the polynomial prefix of length `H + 1` from a row vector. -/
def polyPart (H : ℕ) (r : List ℤ) : List ℤ := r.take (H + 1)

/-- Candidate rows at the next stage: multiply each retained row's polynomial part by every
1-coordinate vector in `table`, keeping target coordinate `1`. -/
def stageCandidates (H : ℕ) (table : List (List ℤ)) (rows : List (List ℤ)) : List (List ℤ) :=
  rows.flatMap fun r =>
    table.map fun v =>
      rowOfPoly (truncMul H (polyPart H r) v)

/-- Iterate basis compression for `s` stages starting from `([unitVec H ++ [1]], [0])`. -/
def compressStages (H : ℕ) (table : List (List ℤ)) : ℕ → BasisState
  | 0 => ([rowOfPoly (unitVec H)], [0])
  | s + 1 =>
    let prev := compressStages H table s
    compress (H + 2) (stageCandidates H table prev.1)

/-- Coefficient extraction `ℚ`-linear map on `TruncQ H`. -/
noncomputable def truncCoeff (H : ℕ) (j : Fin (H + 1)) : TruncQ H →ₗ[ℚ] ℚ where
  toFun x := Quotient.liftOn' x (fun p : Polynomial ℚ => p.coeff j.val) fun p q hpq =>
    (truncQuot_eq_iff H p q).mp (Quotient.sound hpq) j.val (Nat.lt_succ_iff.mp j.isLt)
  map_add' x y := Quotient.inductionOn₂' x y fun p q => Polynomial.coeff_add p q j.val
  map_smul' a x := Quotient.inductionOn' x fun p => by
    change (a • p).coeff j.val = a * p.coeff j.val
    rw [Polynomial.coeff_smul, smul_eq_mul]

/-- Linear equivalence between `Fin (H + 2) → ℚ` and `TruncQ H × ℚ`. -/
noncomputable def rowToTruncPair (H : ℕ) : (Fin (H + 2) → ℚ) ≃ₗ[ℚ] TruncQ H × ℚ where
  toFun x :=
    (Ideal.Quotient.mk (truncIdeal H)
      (∑ j : Fin (H + 1), Polynomial.C (x j.castSucc) * Polynomial.X ^ j.val),
     x (Fin.last (H + 1)))
  map_add' x y := by
    apply Prod.ext
    · change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
      rw [← map_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [add_mul]
    · rfl
  map_smul' a x := by
    apply Prod.ext
    · change Ideal.Quotient.mk (truncIdeal H) _ = a • Ideal.Quotient.mk (truncIdeal H) _
      change Ideal.Quotient.mkₐ ℚ (truncIdeal H) _ = a • Ideal.Quotient.mkₐ ℚ (truncIdeal H) _
      rw [← map_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by
        simp [Polynomial.C_mul, smul_eq_mul, Polynomial.smul_eq_C_mul, mul_assoc]
    · rfl
  invFun p j := Fin.lastCases p.2 (fun j' => truncCoeff H j' p.1) j
  left_inv x := by
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp
    · simp only [Fin.lastCases_castSucc]
      change (∑ k : Fin (H + 1), Polynomial.C (x k.castSucc) * Polynomial.X ^ k.val).coeff j'.val =
        x j'.castSucc
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j']
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (fun he => hne (Fin.ext he.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  right_inv p := by
    rcases p with ⟨x, c⟩
    refine Quotient.inductionOn' x fun f => ?_
    apply Prod.ext
    · change Ideal.Quotient.mk (truncIdeal H) _ = Ideal.Quotient.mk (truncIdeal H) f
      rw [truncQuot_eq_iff]
      intro j hj
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        change Fin.lastCases c (fun j' => truncCoeff H j' (Ideal.Quotient.mk (truncIdeal H) f))
            (Fin.castSucc ⟨j, Nat.lt_succ_of_le hj⟩) = f.coeff j
        rw [Fin.lastCases_castSucc]
        rfl
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (fun he => hne (Fin.ext he.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp

private lemma rowOfPoly_getD_lt {H : ℕ} {v : List ℤ} (hv : v.length = H + 1)
    {j : ℕ} (hj : j < H + 1) :
    (rowOfPoly v).getD j 0 = v.getD j 0 := by
  have hjv : j < v.length := by rw [hv]; exact hj
  have hjr : j < (rowOfPoly v).length := by simp [rowOfPoly, hv]; omega
  rw [List.getD_eq_getElem _ _ hjr, List.getD_eq_getElem _ _ hjv]
  exact List.getElem_append_left hjv

private lemma rowOfPoly_getD_last {H : ℕ} {v : List ℤ} (hv : v.length = H + 1) :
    (rowOfPoly v).getD (H + 1) 0 = 1 := by
  have hlt : H + 1 < (rowOfPoly v).length := by simp [rowOfPoly, hv]
  rw [List.getD_eq_getElem _ _ hlt]
  change (v ++ [1])[H + 1]'hlt = 1
  erw [List.getElem_append_right (by omega)]
  simp [hv]

private lemma rowToTruncPair_vecOfRow_rowOfPoly (H : ℕ) {v : List ℤ} (hv : v.length = H + 1) :
    rowToTruncPair H (vecOfRow (H + 2) (rowOfPoly v)) = (truncOfList H v, 1) := by
  apply Prod.ext
  · change Ideal.Quotient.mk (truncIdeal H) _ = Ideal.Quotient.mk (truncIdeal H) (polyOfList H v)
    congr 1
    unfold polyOfList
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    change ((rowOfPoly v).getD j.val 0 : ℚ) = (v.getD j.val 0 : ℚ)
    rw [rowOfPoly_getD_lt hv j.isLt]
  · change ((rowOfPoly v).getD (H + 1) 0 : ℚ) = 1
    rw [rowOfPoly_getD_last hv, Int.cast_one]

private lemma polyPart_rowOfPoly (H : ℕ) {v : List ℤ} (hv : v.length = H + 1) :
    polyPart H (rowOfPoly v) = v := by
  simp [polyPart, rowOfPoly, List.take_left' hv]

private lemma row_eq_rowOfPoly_polyPart (H : ℕ) {r : List ℤ}
    (hlen : r.length = H + 2) (hlast : r.getD (H + 1) 0 = 1) :
    r = rowOfPoly (polyPart H r) := by
  have hlen_p : (polyPart H r).length = H + 1 := by simp [polyPart, hlen]
  refine List.ext_getElem (by simp [rowOfPoly, hlen_p, hlen]) fun i hi _ => ?_
  by_cases hi' : i < H + 1
  · change r[i]'hi = (polyPart H r ++ [1])[i]'_
    erw [List.getElem_append_left (by rw [hlen_p]; exact hi')]
    simp [polyPart]
  · have hi_eq : i = H + 1 := by omega
    subst hi_eq
    change r[H + 1]'hi = (polyPart H r ++ [1])[H + 1]'_
    erw [List.getElem_append_right (by rw [hlen_p])]
    rw [List.getD_eq_getElem _ _ hi] at hlast
    simp [hlen_p, hlast]

/-- Structural invariant on `compressStages H (oneCoordTable A H) s`:
every retained row is an actual `s`-fold product row with nonnegative integer coefficients
summing to at most `(2√H + 1)^(2s)`, and the retained rows span `productRows ℚ (oneCoordTrunc A H) s`. -/
structure StageInv (A H s : ℕ) (st : BasisState) : Prop where
  valid : ValidBasis (H + 2) st
  row_len : ∀ r ∈ st.1, r.length = H + 2
  row_last : ∀ r ∈ st.1, r.getD (H + 1) 0 = 1
  row_nonneg : ∀ r ∈ st.1, ∀ x ∈ r, 0 ≤ x
  row_poly_sum : ∀ r ∈ st.1, (polyPart H r).sum ≤ ((2 * Nat.sqrt H + 1) ^ 2 : ℤ) ^ s
  row_actual : ∀ r ∈ st.1,
    rowToTruncPair H (vecOfRow (H + 2) r) ∈
      ECIdentity.Residue.productRows ℚ (oneCoordTrunc A H) s

theorem compressStages_inv (A H s : ℕ) :
    StageInv A H s (compressStages H (oneCoordTable A H) s) := by
  induction s with
  | zero =>
    unfold compressStages
    have hlen_u : (unitVec H).length = H + 1 := unitVec_length H
    refine
      { valid :=
          { len_eq := rfl
            cols_lt := fun c hc => by simp at hc; omega
            det_ne := by
              have h0 : minorMat [rowOfPoly (unitVec H)] [0] 0 0 = 1 := by
                change ([rowOfPoly (unitVec H)].getD 0 []).getD ([0].getD 0 0) 0 = 1
                simp only [List.getD_cons_zero]
                rw [rowOfPoly_getD_lt hlen_u (Nat.zero_lt_succ H)]
                have h0' : 0 < (unitVec H).length := by rw [hlen_u]; omega
                rw [List.getD_eq_getElem _ _ h0']
                simp only [unitVec, List.getElem_ofFn, ↓reduceIte]
              rw [Matrix.det_fin_one, h0]
              decide }
        row_len := fun r hr => by
          simp only [List.mem_singleton] at hr
          subst hr
          simp [rowOfPoly, hlen_u]
        row_last := fun r hr => by
          simp only [List.mem_singleton] at hr
          subst hr
          exact rowOfPoly_getD_last hlen_u
        row_nonneg := fun r hr x hx => by
          simp only [List.mem_singleton] at hr
          subst hr
          simp only [rowOfPoly, List.mem_append, List.mem_singleton, unitVec, List.mem_ofFn] at hx
          rcases hx with ⟨k, rfl⟩ | rfl
          · split_ifs <;> decide
          · decide
        row_poly_sum := fun r hr => by
          simp only [List.mem_singleton] at hr
          subst hr
          rw [polyPart_rowOfPoly H hlen_u, pow_zero]
          rw [unitVec, List.sum_ofFn, Finset.sum_eq_single (0 : Fin (H + 1))]
          · simp
          · intro k _ hne
            have : k.val ≠ 0 := fun h => hne (Fin.ext h)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        row_actual := fun r hr => by
          simp only [List.mem_singleton] at hr
          subst hr
          rw [rowToTruncPair_vecOfRow_rowOfPoly H hlen_u, truncOfList_unitVec]
          exact ⟨Fin.elim0, by simp⟩ }
  | succ s ih =>
    unfold compressStages
    set prev := compressStages H (oneCoordTable A H) s
    set cands := stageCandidates H (oneCoordTable A H) prev.1
    obtain ⟨hv, hsub, _⟩ := compress_spec (H + 2) cands
    have hcand_props : ∀ r ∈ cands,
        r.length = H + 2 ∧
        r.getD (H + 1) 0 = 1 ∧
        (∀ x ∈ r, 0 ≤ x) ∧
        (polyPart H r).sum ≤ ((2 * Nat.sqrt H + 1) ^ 2 : ℤ) ^ (s + 1) ∧
        rowToTruncPair H (vecOfRow (H + 2) r) ∈
          ECIdentity.Residue.productRows ℚ (oneCoordTrunc A H) (s + 1) := by
      intro r hr
      simp only [cands, stageCandidates, List.mem_flatMap, List.mem_map] at hr
      obtain ⟨r0, hr0, v, hv_tab, rfl⟩ := hr
      simp only [oneCoordTable, List.mem_ofFn] at hv_tab
      obtain ⟨b, rfl⟩ := hv_tab
      have hlen_p : (polyPart H r0).length = H + 1 := by
        simp [polyPart, ih.row_len r0 hr0]
      have hlen_v : (oneCoordVec A H b.val).length = H + 1 := oneCoordVec_length A H b.val
      have hlen_m : (truncMul H (polyPart H r0) (oneCoordVec A H b.val)).length = H + 1 :=
        truncMul_length H _ _
      have hnn_p : ∀ x ∈ polyPart H r0, 0 ≤ x :=
        fun x hx => ih.row_nonneg r0 hr0 x (List.mem_of_mem_take hx)
      have hnn_v : ∀ x ∈ oneCoordVec A H b.val, 0 ≤ x := oneCoordVec_nonneg A H b.val
      have hnn_m : ∀ x ∈ truncMul H (polyPart H r0) (oneCoordVec A H b.val), 0 ≤ x :=
        truncMul_nonneg H hnn_p hnn_v
      refine ⟨by simp [rowOfPoly, hlen_m], rowOfPoly_getD_last hlen_m, ?_, ?_, ?_⟩
      · intro x hx
        simp only [rowOfPoly, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hnn_m x h1
        · decide
      · rw [polyPart_rowOfPoly H hlen_m]
        rw [pow_succ (a := ((2 * Nat.sqrt H + 1) ^ 2 : ℤ))]
        have hsum_le := truncMul_sum_le H hlen_p hlen_v hnn_p hnn_v
        have hp_nn : 0 ≤ (polyPart H r0).sum := List.sum_nonneg hnn_p
        have hv_nn : 0 ≤ (oneCoordVec A H b.val).sum := List.sum_nonneg hnn_v
        have h1 := ih.row_poly_sum r0 hr0
        have h2 := oneCoordVec_sum_le A H b.val
        exact hsum_le.trans (mul_le_mul h1 h2 hv_nn (by positivity))
      · rw [rowToTruncPair_vecOfRow_rowOfPoly H hlen_m, truncOfList_truncMul]
        obtain ⟨z, hz⟩ := ih.row_actual r0 hr0
        have hr0_pair : rowToTruncPair H (vecOfRow (H + 2) r0) = (truncOfList H (polyPart H r0), 1) := by
          conv_lhs => rw [row_eq_rowOfPoly_polyPart H (ih.row_len r0 hr0) (ih.row_last r0 hr0)]
          exact rowToTruncPair_vecOfRow_rowOfPoly H hlen_p
        have hp_eq : truncOfList H (polyPart H r0) = ∏ i : Fin s, oneCoordTrunc A H (z i) :=
          congrArg Prod.fst (hr0_pair.symm.trans hz.symm)
        have hb_val : ((b.val : ZMod (A ^ 2 + 1))).val = b.val := ZMod.val_natCast_of_lt b.isLt
        rw [hp_eq]
        refine ⟨Fin.cons (b.val : ZMod (A ^ 2 + 1)) z, ?_⟩
        dsimp only
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, oneCoordTrunc, hb_val, mul_comm]
    exact
      { valid := hv
        row_len := fun r hr => (hcand_props r (hsub r hr)).1
        row_last := fun r hr => (hcand_props r (hsub r hr)).2.1
        row_nonneg := fun r hr => (hcand_props r (hsub r hr)).2.2.1
        row_poly_sum := fun r hr => (hcand_props r (hsub r hr)).2.2.2.1
        row_actual := fun r hr => (hcand_props r (hsub r hr)).2.2.2.2 }

/-- Main spanning theorem via `ECIdentity.Residue.product_compression`:
after `s` compression stages, the retained rows span `productRows ℚ (oneCoordTrunc A H) s`. -/
theorem compressStages_span (A H s : ℕ) :
    Submodule.span ℚ
      ((fun r => rowToTruncPair H (vecOfRow (H + 2) r)) ''
        {r | r ∈ (compressStages H (oneCoordTable A H) s).1}) =
    Submodule.span ℚ (ECIdentity.Residue.productRows ℚ (oneCoordTrunc A H) s) := by
  let S : ℕ → Set (TruncQ H × ℚ) := fun n =>
    (fun r => rowToTruncPair H (vecOfRow (H + 2) r)) ''
      {r | r ∈ (compressStages H (oneCoordTable A H) n).1}
  refine ECIdentity.Residue.product_compression (K := ℚ) (oneCoordTrunc A H) S ?_ ?_ s
  · -- Base case `n = 0`
    have hS0 : S 0 = {(1, 1)} := by
      ext p
      simp only [S, compressStages, Set.mem_image, Set.mem_setOf_eq, List.mem_singleton,
        exists_eq_left, Set.mem_singleton_iff]
      rw [rowToTruncPair_vecOfRow_rowOfPoly H (unitVec_length H), truncOfList_unitVec]
      exact eq_comm
    rw [hS0]
  · -- Step `n → n + 1`
    intro n
    set prev := compressStages H (oneCoordTable A H) n
    set cands := stageCandidates H (oneCoordTable A H) prev.1
    have hinv := compressStages_inv A H n
    have hcomp := (compress_spec (H + 2) cands).2.2
    -- Map `hcomp` through `rowToTruncPair H`
    have hS_eq : Submodule.span ℚ (S (n + 1)) =
        Submodule.span ℚ ((fun r => rowToTruncPair H (vecOfRow (H + 2) r)) '' {r | r ∈ cands}) := by
      have h1 : S (n + 1) = (rowToTruncPair H).toLinearMap '' (vecOfRow (H + 2) '' {r | r ∈ (compress (H + 2) cands).1}) := by
        ext x; simp [S, compressStages, prev, cands]
      have h2 : (fun r => rowToTruncPair H (vecOfRow (H + 2) r)) '' {r | r ∈ cands} =
          (rowToTruncPair H).toLinearMap '' (vecOfRow (H + 2) '' {r | r ∈ cands}) := by
        ext x; simp
      rw [h1, h2, ← Submodule.map_span, ← Submodule.map_span, hcomp]
    rw [hS_eq]
    -- Show the candidate image equals `ECIdentity.Residue.advance (oneCoordTrunc A H) (S n)`!
    have hcand_eq :
        (fun r => rowToTruncPair H (vecOfRow (H + 2) r)) '' {r | r ∈ cands} =
          ECIdentity.Residue.advance (oneCoordTrunc A H) (S n) := by
      ext p
      simp only [ECIdentity.Residue.advance, Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq,
        S, cands, stageCandidates, List.mem_flatMap, List.mem_map, oneCoordTable, List.mem_ofFn,
        LinearMap.prodMap_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
      constructor
      · rintro ⟨_, ⟨r0, hr0, _, ⟨b, rfl⟩, rfl⟩, rfl⟩
        have hlen_p : (polyPart H r0).length = H + 1 := by
          simp [polyPart, hinv.row_len r0 hr0]
        have hlen_m : (truncMul H (polyPart H r0) (oneCoordVec A H b.val)).length = H + 1 :=
          truncMul_length H _ _
        have hr0_pair : rowToTruncPair H (vecOfRow (H + 2) r0) = (truncOfList H (polyPart H r0), 1) := by
          conv_lhs => rw [row_eq_rowOfPoly_polyPart H (hinv.row_len r0 hr0) (hinv.row_last r0 hr0)]
          exact rowToTruncPair_vecOfRow_rowOfPoly H hlen_p
        refine ⟨(b.val : ZMod (A ^ 2 + 1)), rowToTruncPair H (vecOfRow (H + 2) r0), ⟨r0, hr0, rfl⟩, ?_⟩
        rw [hr0_pair, rowToTruncPair_vecOfRow_rowOfPoly H hlen_m, truncOfList_truncMul]
        have hb_val : ((b.val : ZMod (A ^ 2 + 1))).val = b.val := ZMod.val_natCast_of_lt b.isLt
        simp only [oneCoordTrunc, hb_val, mul_comm]
      · rintro ⟨w, _, ⟨r0, hr0, rfl⟩, rfl⟩
        have hlen_p : (polyPart H r0).length = H + 1 := by
          simp [polyPart, hinv.row_len r0 hr0]
        have hlen_m : (truncMul H (polyPart H r0) (oneCoordVec A H w.val)).length = H + 1 :=
          truncMul_length H _ _
        have hr0_pair : rowToTruncPair H (vecOfRow (H + 2) r0) = (truncOfList H (polyPart H r0), 1) := by
          conv_lhs => rw [row_eq_rowOfPoly_polyPart H (hinv.row_len r0 hr0) (hinv.row_last r0 hr0)]
          exact rowToTruncPair_vecOfRow_rowOfPoly H hlen_p
        refine ⟨rowOfPoly (truncMul H (polyPart H r0) (oneCoordVec A H w.val)),
          ⟨r0, hr0, oneCoordVec A H w.val, ⟨⟨w.val, ZMod.val_lt w⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hr0_pair, rowToTruncPair_vecOfRow_rowOfPoly H hlen_m, truncOfList_truncMul]
        simp only [oneCoordTrunc, mul_comm]
    rw [hcand_eq]

/-! ## Section 3: Constructive Cleared Integer Weights (`solveBasis`, `computeShellWeights`) -/

/-- Solve the final compressed basis `st` using Cramer's rule / integer adjugate on the
nonsingular pivot minor, setting non-pivot unknowns to `0`.
Returns `(D_w, c_int)` with `D_w = |det G|` and `c_int.length = H + 1`. -/
def solveBasis (H : ℕ) (st : BasisState) : ℕ × List ℤ :=
  let m := st.1.length
  let G : Matrix (Fin m) (Fin m) ℤ := minorMat st.1 st.2
  let detG : ℤ := detInt G
  let D_w : ℕ := detG.natAbs
  let s : ℤ := detG.sign
  let adj : Matrix (Fin m) (Fin m) ℤ := adjugateInt G
  let x : Fin m → ℤ := fun k => s * (List.ofFn fun i : Fin m => adj k i).sum
  let c_int : List ℤ := List.ofFn fun j : Fin (H + 1) =>
    match (List.finRange m).find? (fun k => decide (st.2.getD k.val 0 = j.val)) with
    | some k => x k
    | none => 0
  (D_w, c_int)

/-- Deterministic constructive algorithm computing `(D_w, c_int) : ℕ × List ℤ` for Lemma 6.1:
`0 < D_w`, `c_int.length = shellCutoff A h + 1`, and for every simultaneous residue vector `z`,
`∑ j, c_int[j]! * shellCount A h z j = D_w`. -/
def computeShellWeights (A h : ℕ) : ℕ × List ℤ :=
  let H := ModularShell.shellCutoff A h
  let table := oneCoordTable A H
  let st := compressStages H table h
  solveBasis H st

theorem computeShellWeights_den_pos (A h : ℕ) : 0 < (computeShellWeights A h).1 := by
  unfold computeShellWeights solveBasis
  dsimp only
  rw [detInt_eq, Int.natAbs_pos]
  exact (compressStages_inv A (ModularShell.shellCutoff A h) h).valid.det_ne

theorem computeShellWeights_length (A h : ℕ) :
    (computeShellWeights A h).2.length = ModularShell.shellCutoff A h + 1 := by
  simp [computeShellWeights, solveBasis]

/-- At the final stage `h`, every pivot column index lies in `{0, ..., H}` (never `H + 1`),
because `ModularShell.exists_common_shell_weights` guarantees consistency of the system. -/
theorem final_cols_lt (A h : ℕ) :
    let H := ModularShell.shellCutoff A h
    ∀ col ∈ (compressStages H (oneCoordTable A H) h).2, col < H + 1 := by
  intro H
  cases h with
  | zero =>
    intro col hcol
    simp only [compressStages, List.mem_singleton] at hcol
    subst hcol
    omega
  | succ h' =>
    obtain ⟨cstar, hcstar⟩ := ModularShell.exists_common_shell_weights A (h' + 1)
    unfold compressStages
    dsimp only
    refine compress_cols_lt_of_consistent H _ cstar ?_
    intro r hr
    set prev := compressStages H (oneCoordTable A H) h'
    have hinv := compressStages_inv A H h'
    simp only [stageCandidates, List.mem_flatMap, List.mem_map, oneCoordTable, List.mem_ofFn] at hr
    obtain ⟨r0, hr0, _, ⟨b, rfl⟩, rfl⟩ := hr
    have hlen_p : (polyPart H r0).length = H + 1 := by
      simp [polyPart, hinv.row_len r0 hr0]
    have hlen_m : (truncMul H (polyPart H r0) (oneCoordVec A H b.val)).length = H + 1 :=
      truncMul_length H _ _
    -- Identify `r` as an actual `(h' + 1)`-fold product row for some `z`
    obtain ⟨z0, hz0⟩ := hinv.row_actual r0 hr0
    have hr0_pair : rowToTruncPair H (vecOfRow (H + 2) r0) = (truncOfList H (polyPart H r0), 1) := by
      conv_lhs => rw [row_eq_rowOfPoly_polyPart H (hinv.row_len r0 hr0) (hinv.row_last r0 hr0)]
      exact rowToTruncPair_vecOfRow_rowOfPoly H hlen_p
    have hp_eq : truncOfList H (polyPart H r0) = ∏ i : Fin h', oneCoordTrunc A H (z0 i) :=
      congrArg Prod.fst (hr0_pair.symm.trans hz0.symm)
    let z : Fin (h' + 1) → ZMod (A ^ 2 + 1) := Fin.cons (b.val : ZMod (A ^ 2 + 1)) z0
    have hb_val : ((b.val : ZMod (A ^ 2 + 1))).val = b.val := ZMod.val_natCast_of_lt b.isLt
    have htrunc_eq : truncOfList H (truncMul H (polyPart H r0) (oneCoordVec A H b.val)) =
        ∏ i : Fin (h' + 1), oneCoordTrunc A H (z i) := by
      rw [truncOfList_truncMul, hp_eq, Fin.prod_univ_succ]
      simp only [z, Fin.cons_zero, Fin.cons_succ, oneCoordTrunc, hb_val, mul_comm]
    rw [prod_oneCoordTrunc_eq_shellCount A (h' + 1) z] at htrunc_eq
    have hcoeff : ∀ j : Fin (H + 1),
        (((rowOfPoly (truncMul H (polyPart H r0) (oneCoordVec A H b.val))).getD j.val 0 : ℤ) : ℚ) =
          ModularShell.shellCount A (h' + 1) z j := by
      intro j
      rw [rowOfPoly_getD_lt hlen_m j.isLt]
      have hq := (truncQuot_eq_iff H _ _).mp htrunc_eq j.val (Nat.lt_succ_iff.mp j.isLt)
      rw [polyOfList_coeff H _ j.val (Nat.lt_succ_iff.mp j.isLt)] at hq
      rw [hq, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (fun he => hne (Fin.ext he.symm)), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hlast : ((rowOfPoly (truncMul H (polyPart H r0) (oneCoordVec A H b.val))).getD (H + 1) 0 : ℚ) = 1 := by
      rw [rowOfPoly_getD_last hlen_m, Int.cast_one]
    rw [hlast]
    simp_rw [hcoeff]
    exact (hcstar z).symm

/-- Main correctness theorem: the cleared integer weights computed by `computeShellWeights A h`
satisfy the common shell-weight identity for every simultaneous residue vector `z`. -/
theorem computeShellWeights_correct (A h : ℕ) (z : Fin h → ZMod (A ^ 2 + 1)) :
    let H := ModularShell.shellCutoff A h
    let res := computeShellWeights A h
    ∑ j : Fin (H + 1), ((res.2[j.val]! : ℤ) : ℚ) * ModularShell.shellCount A h z j =
      (res.1 : ℚ) := by
  intro H res
  set table := oneCoordTable A H
  set st := compressStages H table h
  have hinv := compressStages_inv A H h
  have hcols_lt : ∀ col ∈ st.2, col < H + 1 := final_cols_lt A h
  have hnodup : st.2.Nodup := hinv.valid.cols_nodup
  have hDpos : 0 < res.1 := computeShellWeights_den_pos A h
  have hDne : (res.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  set m := st.1.length
  set G : Matrix (Fin m) (Fin m) ℤ := minorMat st.1 st.2
  set detG : ℤ := detInt G
  set s : ℤ := detG.sign
  set adj : Matrix (Fin m) (Fin m) ℤ := adjugateInt G
  set x : Fin m → ℤ := fun k => s * (List.ofFn fun i : Fin m => adj k i).sum
  -- Define the `ℚ`-linear functional `f : TruncQ H →ₗ[ℚ] ℚ` from `c_int / D_w`
  let f : TruncQ H →ₗ[ℚ] ℚ :=
    ∑ j : Fin (H + 1), (((res.2[j.val]! : ℤ) : ℚ) / (res.1 : ℚ)) • truncCoeff H j
  -- Helper: evaluate `c_int[j]!`
  have hc_get : ∀ j : Fin (H + 1),
      res.2[j.val]! =
        match (List.finRange m).find? (fun k => decide (st.2.getD k.val 0 = j.val)) with
        | some k => x k
        | none => 0 := by
    intro j
    have hlen : j.val < res.2.length := by rw [computeShellWeights_length]; exact j.isLt
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp only [res, computeShellWeights, solveBasis, List.getElem_ofFn, H, table, st, m, G, detG,
      s, adj, x]
  -- Helper: for any `k : Fin m`, the pivot column `c_k = st.2.getD k.val 0` has `c_int[c_k]! = x k`
  have hc_piv : ∀ k : Fin m,
      res.2[st.2.getD k.val 0]! = x k := by
    intro k
    have hk_lt : k.val < st.2.length := by rw [← hinv.valid.len_eq]; exact k.isLt
    have hcol_lt : st.2.getD k.val 0 < H + 1 := by
      rw [List.getD_eq_getElem _ _ hk_lt]
      exact hcols_lt _ (List.getElem_mem hk_lt)
    rw [hc_get ⟨st.2.getD k.val 0, hcol_lt⟩]
    have hfind : (List.finRange m).find? (fun k' => decide (st.2.getD k'.val 0 = st.2.getD k.val 0)) =
        some k := by
      cases hf : (List.finRange m).find? (fun k' => decide (st.2.getD k'.val 0 = st.2.getD k.val 0)) with
      | none =>
        have hnone := List.find?_eq_none.mp hf k (List.mem_finRange k)
        simp at hnone
      | some k' =>
        have hsome := of_decide_eq_true
          (List.find?_some (p := fun k' : Fin m => decide (st.2.getD k'.val 0 = st.2.getD k.val 0)) hf)
        have hk'_lt : k'.val < st.2.length := by rw [← hinv.valid.len_eq]; exact k'.isLt
        rw [List.getD_eq_getElem _ _ hk'_lt, List.getD_eq_getElem _ _ hk_lt] at hsome
        have heq := List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨k'.val, hk'_lt⟩)
          (a₂ := ⟨k.val, hk_lt⟩) hsome
        have hk_eq : k' = k := Fin.ext (congrArg (Fin.val (n := st.2.length)) heq)
        rw [hk_eq]
    rw [hfind]
  -- Helper: if `j : Fin (H + 1)` is not among `st.2`, then `c_int[j]! = 0`
  have hc_nonpiv : ∀ j : Fin (H + 1), (∀ k : Fin m, st.2.getD k.val 0 ≠ j.val) →
      res.2[j.val]! = 0 := by
    intro j hj
    rw [hc_get j]
    have hfind : (List.finRange m).find? (fun k => decide (st.2.getD k.val 0 = j.val)) = none := by
      rw [List.find?_eq_none]
      intro k _
      simpa using hj k
    rw [hfind]
  -- Check `f` on every retained row in `st.1`
  have hf_on_basis : ∀ p ∈ (fun r => rowToTruncPair H (vecOfRow (H + 2) r)) '' {r | r ∈ st.1},
      f p.1 = p.2 := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hr
    let i : Fin m := ⟨i_nat, hi_lt⟩
    have hr_len : (st.1[i_nat]'hi_lt).length = H + 2 := hinv.row_len _ (List.getElem_mem hi_lt)
    have hr_last : (st.1[i_nat]'hi_lt).getD (H + 1) 0 = 1 := hinv.row_last _ (List.getElem_mem hi_lt)
    -- Compute `p.2 = 1`
    have hp2 : (rowToTruncPair H (vecOfRow (H + 2) (st.1[i_nat]'hi_lt))).2 = 1 := by
      change vecOfRow (H + 2) (st.1[i_nat]'hi_lt) (Fin.last (H + 1)) = 1
      simp only [vecOfRow, Fin.val_last, hr_last, Int.cast_one]
    rw [hp2]
    -- Compute `f p.1`
    have hf_eval : f (rowToTruncPair H (vecOfRow (H + 2) (st.1[i_nat]'hi_lt))).1 =
        (∑ j : Fin (H + 1), ((res.2[j.val]! : ℤ) : ℚ) * ((st.1[i_nat]'hi_lt).getD j.val 0 : ℚ)) /
          (res.1 : ℚ) := by
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
        ← Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change (∑ k : Fin (H + 1), Polynomial.C ((st.1[i_nat]'hi_lt).getD k.val 0 : ℚ) *
        Polynomial.X ^ k.val).coeff j.val = _
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          if_neg (fun he => hne (Fin.ext he.symm)), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hf_eval, div_eq_one_iff_eq hDne]
    -- Restrict the sum over `j : Fin (H + 1)` to pivot columns `k : Fin m`
    let pivFin : Fin m → Fin (H + 1) := fun k =>
      ⟨st.2.getD k.val 0, by
        have hk_lt : k.val < st.2.length := by rw [← hinv.valid.len_eq]; exact k.isLt
        rw [List.getD_eq_getElem _ _ hk_lt]
        exact hcols_lt _ (List.getElem_mem hk_lt)⟩
    have hpiv_inj : Function.Injective pivFin := by
      intro k₁ k₂ hEq
      have h1 : st.2.getD k₁.val 0 = st.2.getD k₂.val 0 := congrArg Fin.val hEq
      have hk₁ : k₁.val < st.2.length := by rw [← hinv.valid.len_eq]; exact k₁.isLt
      have hk₂ : k₂.val < st.2.length := by rw [← hinv.valid.len_eq]; exact k₂.isLt
      rw [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂] at h1
      have h2 := List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨k₁.val, hk₁⟩)
        (a₂ := ⟨k₂.val, hk₂⟩) h1
      exact Fin.ext (congrArg (Fin.val (n := st.2.length)) h2)
    have hsum_piv :
        ∑ j : Fin (H + 1), ((res.2[j.val]! : ℤ) : ℚ) * ((st.1[i_nat]'hi_lt).getD j.val 0 : ℚ) =
          ∑ k : Fin m, ((x k : ℤ) : ℚ) * ((G i k : ℤ) : ℚ) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image pivFin) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => hpiv_inj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hGik : G i k = (st.1[i_nat]'hi_lt).getD (st.2.getD k.val 0) 0 := by
          simp only [G, minorMat, Matrix.of_apply, i, List.getD_eq_getElem _ _ hi_lt]
        rw [← hGik]
        change ((res.2[st.2.getD k.val 0]! : ℤ) : ℚ) * _ = _
        rw [hc_piv k]
      · intro j _ hj_not
        have hnot : ∀ k : Fin m, st.2.getD k.val 0 ≠ j.val := by
          intro k hk
          apply hj_not
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Fin.ext hk⟩
        rw [hc_nonpiv j hnot, Int.cast_zero, zero_mul]
    rw [hsum_piv]
    -- Apply `G * G.adjugate = G.det • 1` over `ℤ`!
    have hint_sum : ∑ k : Fin m, x k * G i k = (res.1 : ℤ) := by
      have hx_eq : ∀ k : Fin m, x k = s * ∑ l : Fin m, G.adjugate k l := by
        intro k
        simp only [x, adj, adjugateInt_eq, List.sum_ofFn]
      simp_rw [hx_eq]
      calc
        ∑ k : Fin m, (s * ∑ l : Fin m, G.adjugate k l) * G i k
          = s * ∑ k : Fin m, ∑ l : Fin m, G i k * G.adjugate k l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
        _ = s * ∑ l : Fin m, (G * G.adjugate) i l := by
              rw [Finset.sum_comm]
              rfl
        _ = s * ∑ l : Fin m, (G.det • (1 : Matrix (Fin m) (Fin m) ℤ)) i l := by
              rw [Matrix.mul_adjugate]
        _ = s * G.det := by
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hne; simp [Matrix.one_apply_ne' hne]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
        _ = (res.1 : ℤ) := by
              have hres1 : (res.1 : ℤ) = (G.det.natAbs : ℤ) := by
                simp only [res, computeShellWeights, solveBasis, detInt_eq, H, table, st, m, G]
              have hs_eq : s = G.det.sign := by simp only [s, detG, detInt_eq]
              rw [hres1, hs_eq, Int.sign_mul_self]
    have hcast := congrArg (Int.cast : ℤ → ℚ) hint_sum
    simpa [Int.cast_sum, Int.cast_mul] using hcast
  -- Transfer `f p.1 = p.2` to all of `productRows ℚ (oneCoordTrunc A H) h` via `equations_of_span`!
  have hf_all := ECIdentity.Residue.equations_of_span (compressStages_span A H h) f hf_on_basis
  have hz_mem : (∏ i : Fin h, oneCoordTrunc A H (z i), (1 : ℚ)) ∈
      ECIdentity.Residue.productRows ℚ (oneCoordTrunc A H) h := ⟨z, rfl⟩
  have hfz := hf_all _ hz_mem
  rw [prod_oneCoordTrunc_eq_shellCount A h z] at hfz
  have hfz_eval :
      f (Ideal.Quotient.mk (truncIdeal H)
        (∑ j : Fin (H + 1), Polynomial.C (ModularShell.shellCount A h z j) * Polynomial.X ^ j.val)) =
      (∑ j : Fin (H + 1), ((res.2[j.val]! : ℤ) : ℚ) * ModularShell.shellCount A h z j) /
        (res.1 : ℚ) := by
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change (∑ k : Fin (H + 1), Polynomial.C (ModularShell.shellCount A h z k) *
      Polynomial.X ^ k.val).coeff j.val = _
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (fun he => hne (Fin.ext he.symm)), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hfz_eval, div_eq_one_iff_eq hDne] at hfz
  exact hfz

/-! ### Explicit Polynomial Bit-Length Bounds on `D_w`, `c_int`, and `encode (computeShellWeights A h)` -/

/-- Entry bit-length exponent `E = 2 * h * (2 * √H + 1).size` for retained product rows at stage `s ≤ h`. -/
def stageEntryBits (H h : ℕ) : ℕ :=
  2 * h * (2 * Nat.sqrt H + 1).size

/-- Determinant / adjugate bit-length exponent `(H + 2 + stageEntryBits H h) * (H + 2)`. -/
def weightDetBits (H h : ℕ) : ℕ :=
  (H + 2 + stageEntryBits H h) * (H + 2)

theorem stage_entry_natAbs_le {A H h s : ℕ} (hs : s ≤ h)
    {r : List ℤ} (hr : r ∈ (compressStages H (oneCoordTable A H) s).1)
    {x : ℤ} (hx : x ∈ r) :
    x.natAbs ≤ 2 ^ stageEntryBits H h := by
  have hinv := compressStages_inv A H s
  have hnn : 0 ≤ x := hinv.row_nonneg r hr x hx
  have hle_pow : x ≤ ((2 * Nat.sqrt H + 1) ^ 2 : ℤ) ^ s := by
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hx
    have hrlen := hinv.row_len r hr
    by_cases hlt : idx < H + 1
    · have hmem_take : r[idx]'hidx_lt ∈ polyPart H r := by
        rw [polyPart, List.mem_iff_getElem]
        exact ⟨idx, by simp [hrlen]; omega, by simp⟩
      have hsingle : r[idx]'hidx_lt ≤ (polyPart H r).sum := by
        have hle_sum : ∀ (l : List ℤ) (a : ℤ), a ∈ l → (∀ y ∈ l, 0 ≤ y) → a ≤ l.sum := by
          intro l
          induction l with
          | nil => intro a ha; simp at ha
          | cons b t ih =>
            intro a ha hnn_l
            rw [List.sum_cons]
            have hb : 0 ≤ b := hnn_l b (List.mem_cons_self ..)
            have ht : 0 ≤ t.sum := List.sum_nonneg fun y hy => hnn_l y (List.mem_cons_of_mem _ hy)
            rcases List.mem_cons.mp ha with rfl | hmem
            · linarith
            · have h1 := ih a hmem (fun y hy => hnn_l y (List.mem_cons_of_mem _ hy))
              linarith
        exact hle_sum (polyPart H r) (r[idx]'hidx_lt) hmem_take
          (fun y hy => hinv.row_nonneg r hr y (List.mem_of_mem_take hy))
      exact hsingle.trans (hinv.row_poly_sum r hr)
    · have hidx_eq : idx = H + 1 := by omega
      have hlast := hinv.row_last r hr
      rw [List.getD_eq_getElem _ _ (by omega : H + 1 < r.length)] at hlast
      have hval : r[idx]'hidx_lt = 1 := by simpa [hidx_eq] using hlast
      rw [hval]
      have hsq_nn : (0 : ℤ) ≤ (Nat.sqrt H : ℤ) := Int.natCast_nonneg _
      have hbase : (1 : ℤ) ≤ ((2 * Nat.sqrt H + 1) ^ 2 : ℤ) := by nlinarith
      exact one_le_pow₀ hbase
  have hle_h : ((2 * Nat.sqrt H + 1) ^ 2 : ℕ) ^ s ≤ ((2 * Nat.sqrt H + 1) ^ 2) ^ h :=
    Nat.pow_le_pow_right (by positivity) hs
  have hside_lt : 2 * Nat.sqrt H + 1 ≤ 2 ^ (2 * Nat.sqrt H + 1).size :=
    (Nat.lt_size_self _).le
  have hnat : x.natAbs ≤ ((2 * Nat.sqrt H + 1) ^ 2) ^ s := by
    have : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hnn
    exact_mod_cast (this.symm ▸ hle_pow)
  calc
    x.natAbs ≤ ((2 * Nat.sqrt H + 1) ^ 2) ^ s := hnat
    _ ≤ ((2 * Nat.sqrt H + 1) ^ 2) ^ h := hle_h
    _ = (2 * Nat.sqrt H + 1) ^ (2 * h) := by rw [← pow_mul]
    _ ≤ (2 ^ (2 * Nat.sqrt H + 1).size) ^ (2 * h) := Nat.pow_le_pow_left hside_lt _
    _ = 2 ^ stageEntryBits H h := by rw [← pow_mul, mul_comm, stageEntryBits]

/-- Explicit polynomial bit-length bound on `D_w = (computeShellWeights A h).1`. -/
theorem computeShellWeights_den_bound (A h : ℕ) :
    let H := ModularShell.shellCutoff A h
    (computeShellWeights A h).1 ≤ 2 ^ weightDetBits H h := by
  intro H
  unfold computeShellWeights solveBasis
  dsimp only
  rw [detInt_eq]
  set st := compressStages H (oneCoordTable A H) h
  have hinv := compressStages_inv A H h
  have hm_le : st.1.length ≤ H + 2 := hinv.valid.length_le
  have hG : ∀ i j : Fin st.1.length, (minorMat st.1 st.2 i j).natAbs ≤ 2 ^ stageEntryBits H h := by
    intro i j
    simp only [minorMat, Matrix.of_apply]
    have hr_mem : st.1.getD i.val [] ∈ st.1 := by
      rw [List.getD_eq_getElem _ _ i.isLt]
      exact List.getElem_mem i.isLt
    by_cases hc : st.2.getD j.val 0 < (st.1.getD i.val []).length
    · rw [List.getD_eq_getElem _ _ hc]
      exact stage_entry_natAbs_le le_rfl hr_mem (List.getElem_mem hc)
    · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hc)]
      simp
  have hdet := ECSolve.Det.integer_bound hG
  exact hdet.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.add_le_add_right hm_le _) hm_le))

/-- Explicit polynomial bit-length bound on every entry `|c_int[j]|` of `(computeShellWeights A h).2`. -/
theorem computeShellWeights_coeff_bound (A h : ℕ) :
    let H := ModularShell.shellCutoff A h
    ∀ x ∈ (computeShellWeights A h).2, x.natAbs ≤ 2 ^ (weightDetBits H h + (H + 2)) := by
  intro H x hx
  unfold computeShellWeights solveBasis at hx
  dsimp only at hx
  simp only [List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  set st := compressStages H (oneCoordTable A H) h
  set m := st.1.length
  set G := minorMat st.1 st.2
  have hinv := compressStages_inv A H h
  have hm_le : m ≤ H + 2 := hinv.valid.length_le
  cases hfind : (List.finRange m).find? (fun k => decide (st.2.getD k.val 0 = j.val)) with
  | none =>
    simp only [Int.natAbs_zero]
    exact Nat.zero_le _
  | some k =>
    dsimp only
    rw [Int.natAbs_mul, adjugateInt_eq, List.sum_ofFn]
    have hsign_le : (detInt G).sign.natAbs ≤ 1 := by
      rcases Int.sign_trichotomy (detInt G) with h | h | h <;> rw [h] <;> decide
    have hG : ∀ a b : Fin m, (G a b).natAbs ≤ 2 ^ stageEntryBits H h := by
      intro a b
      simp only [G, minorMat, Matrix.of_apply]
      have hr_mem : st.1.getD a.val [] ∈ st.1 := by
        rw [List.getD_eq_getElem _ _ a.isLt]
        exact List.getElem_mem a.isLt
      by_cases hc : st.2.getD b.val 0 < (st.1.getD a.val []).length
      · rw [List.getD_eq_getElem _ _ hc]
        exact stage_entry_natAbs_le le_rfl hr_mem (List.getElem_mem hc)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hc)]
        simp
    have hadj_le : ∀ i : Fin m, (G.adjugate k i).natAbs ≤ 2 ^ weightDetBits H h := by
      intro i
      rw [Matrix.adjugate_apply]
      have hupd : ∀ a b : Fin m, (G.updateRow i (Pi.single k 1) a b).natAbs ≤ 2 ^ stageEntryBits H h := by
        intro a b
        by_cases ha : a = i
        · subst ha
          rw [Matrix.updateRow_self]
          by_cases hb : b = k
          · subst hb; simp [Nat.one_le_two_pow]
          · simp [Pi.single_eq_of_ne hb]
        · rw [Matrix.updateRow_ne ha]
          exact hG a b
      exact (ECSolve.Det.integer_bound hupd).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.add_le_add_right hm_le _) hm_le))
    have hsum_le : (∑ i : Fin m, G.adjugate k i).natAbs ≤ m * 2 ^ weightDetBits H h := by
      calc
        (∑ i : Fin m, G.adjugate k i).natAbs
          ≤ ∑ i : Fin m, (G.adjugate k i).natAbs := Int.natAbs_sum_le _ _
        _ ≤ ∑ _i : Fin m, 2 ^ weightDetBits H h := Finset.sum_le_sum fun i _ => hadj_le i
        _ = m * 2 ^ weightDetBits H h := by simp
    calc
      (detInt G).sign.natAbs * (∑ i : Fin m, G.adjugate k i).natAbs
        ≤ 1 * (m * 2 ^ weightDetBits H h) := Nat.mul_le_mul hsign_le hsum_le
      _ = m * 2 ^ weightDetBits H h := one_mul _
      _ ≤ (H + 2) * 2 ^ weightDetBits H h := Nat.mul_le_mul_right _ hm_le
      _ ≤ 2 ^ (H + 2) * 2 ^ weightDetBits H h := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (weightDetBits H h + (H + 2)) := by rw [← pow_add, add_comm]

/-- Explicit polynomial width bound on `encode (computeShellWeights A h)` in terms of `H = shellCutoff A h`
and `h` (hence polynomial in `B = A^2 + 1` and `h`). -/
theorem computeShellWeights_width_bound (A h : ℕ) :
    let H := ModularShell.shellCutoff A h
    (encode (computeShellWeights A h)).width ≤
      (weightDetBits H h + 2) + ((H + 1) * ((weightDetBits H h + (H + 2) + 5) + 1) + 1) + 1 := by
  intro H
  rw [width_encode_prod]
  have h1 : (encode (computeShellWeights A h).1).width ≤ weightDetBits H h + 2 :=
    width_nat_of_bound (computeShellWeights_den_bound A h)
  have h2 : (encode (computeShellWeights A h).2).width ≤
      (H + 1) * ((weightDetBits H h + (H + 2) + 5) + 1) + 1 := by
    have hmem : ∀ x ∈ (computeShellWeights A h).2,
        (encode x).width ≤ weightDetBits H h + (H + 2) + 5 := by
      intro x hx
      refine width_int_of_bound ?_
      rw [← Int.natCast_natAbs]
      exact_mod_cast computeShellWeights_coeff_bound A h x hx
    simpa [computeShellWeights_length A h] using width_encode_list_le (computeShellWeights A h).2 hmem
  omega

/-! ## Section 4: Polynomial-Time (`BinaryPT.P`) Proof (`computeShellWeights_P`) -/

section BinaryPTProof

variable {I : Type} {X : I → Tree}

theorem P_oneCoordCount {A H b j : I → ℕ}
    (hA : P X A) (hH : P X H) (hsH : Small X H) (hb : P X b) (hj : P X j) :
    P X (fun i => oneCoordCount (A i) (H i) (b i) (j i)) := by
  have hR : P X (fun i => Nat.sqrt (H i)) := PTKit.P.nsqrt hH
  have hsR : Small X (fun i => Nat.sqrt (H i)) := hsH.mono fun i => Nat.sqrt_le_self (H i)
  have hside : P X (fun i => 2 * Nat.sqrt (H i) + 1) :=
    ((P.const X 2).nmul hR).nadd (P.const X 1)
  have hsside : Small X (fun i => 2 * Nat.sqrt (H i) + 1) :=
    ((Small.const X 2).mul hsR).succ
  have hB : P X (fun i => ((A i ^ 2 + 1 : ℕ) : ℤ)) :=
    (((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)).intCast
  have hflat : P X (fun i =>
      (List.range (2 * Nat.sqrt (H i) + 1)).flatMap fun iv : ℕ =>
        (List.range (2 * Nat.sqrt (H i) + 1)).map fun iw : ℕ =>
          let v : ℤ := (iv : ℤ) - (Nat.sqrt (H i) : ℤ)
          let w : ℤ := (iw : ℤ) - (Nat.sqrt (H i) : ℤ)
          if (v + (A i : ℤ) * w) % ((A i ^ 2 + 1 : ℕ) : ℤ) = (b i : ℤ) ∧
              v * v + w * w = (j i : ℤ) then 1 else 0) := by
    refine (hside.range hsside).flatMap ?_
    intro J Y σ hσ iv _ hiv
    refine ((hside.pull hσ).range (hsside.pull hσ)).map ?_
    intro L Z τ hτ iw _ hiw
    have hσ' := hσ.trans hτ
    have hv : P Z (fun t => (iv (τ t) : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ)) :=
      (hiv.pull hτ).intCast.isub (hR.pull hσ').intCast
    have hw : P Z (fun t => (iw t : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ)) :=
      hiw.intCast.isub (hR.pull hσ').intCast
    have hc1 : P Z (fun t => decide (((iv (τ t) : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ) +
        (A (σ (τ t)) : ℤ) * ((iw t : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ))) %
        ((A (σ (τ t)) ^ 2 + 1 : ℕ) : ℤ) = (b (σ (τ t)) : ℤ))) :=
      ((hv.iadd ((hA.pull hσ').intCast.imul hw)).imod (hB.pull hσ')).eq (hb.pull hσ').intCast
    have hc2 : P Z (fun t => decide (((iv (τ t) : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ)) *
        ((iv (τ t) : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ)) +
        ((iw t : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ)) *
        ((iw t : ℤ) - (Nat.sqrt (H (σ (τ t))) : ℤ)) = (j (σ (τ t)) : ℤ))) :=
      ((hv.imul hv).iadd (hw.imul hw)).eq (hj.pull hσ').intCast
    refine ((hc1.band hc2).bite (P.const Z (1 : ℕ)) (P.const Z (0 : ℕ))).congr fun t => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact (ECSolve.Scalar.list_nsum hflat).congr fun _ => rfl

theorem P_oneCoordVec {A H b : I → ℕ}
    (hA : P X A) (hH : P X H) (hsH : Small X H) (hb : P X b) :
    P X (fun i => oneCoordVec (A i) (H i) (b i)) := by
  unfold oneCoordVec
  refine hH.succ.ofFn hsH.succ ?_
  intro J Y σ hσ j hj
  exact (P_oneCoordCount (hA.pull hσ) (hH.pull hσ) (hsH.pull hσ) (hb.pull hσ) hj.finVal).intCast

theorem P_oneCoordTable {A H : I → ℕ}
    (hA : P X A) (hsA : Small X A) (hH : P X H) (hsH : Small X H) :
    P X (fun i => oneCoordTable (A i) (H i)) := by
  unfold oneCoordTable
  have hB : P X (fun i => A i ^ 2 + 1) :=
    ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hsB : Small X (fun i => A i ^ 2 + 1) :=
    ((hsA.mul hsA).congr fun _ => (sq _).symm).succ
  refine hB.ofFn hsB ?_
  intro J Y σ hσ b hb
  exact P_oneCoordVec (hA.pull hσ) (hH.pull hσ) (hsH.pull hσ) hb.finVal

theorem P_truncMul {H : I → ℕ} {u v : I → List ℤ}
    (hH : P X H) (hsH : Small X H) (hu : P X u) (hv : P X v) :
    P X (fun i => truncMul (H i) (u i) (v i)) := by
  unfold truncMul
  refine hH.succ.ofFn hsH.succ ?_
  intro J Y σ hσ k hk
  have hk1_small : Small Y (fun t => (k t).val + 1) :=
    (hsH.pull hσ).succ.mono fun t => Nat.succ_le_of_lt (k t).isLt
  have hlist : P Y (fun t => (List.range ((k t).val + 1)).map fun j =>
      (u (σ t)).getD j 0 * (v (σ t)).getD ((k t).val - j) 0) := by
    refine (hk.finVal.succ.range hk1_small).map ?_
    intro L Z τ hτ j _ hj
    have hu' := (hu.pull (hσ.trans hτ)).listGetD hj (P.const Z (0 : ℤ))
    have hv' := (hv.pull (hσ.trans hτ)).listGetD ((hk.finVal.pull hτ).nsub hj) (P.const Z (0 : ℤ))
    exact hu'.imul hv'
  exact ECSolve.Scalar.list_isum hlist

theorem P_minorMat_entries {rows : I → List (List ℤ)} {cols : I → List ℕ}
    (hrows : P X rows) (hcols : P X cols) :
    PF₂ X (fun i (a b : Fin (rows i).length) => minorMat (rows i) (cols i) a b) := by
  intro J Y σ hσ a b ha hb
  have hrow := (hrows.pull hσ).listGetD ha.finVal (P.nil (A := fun _ => ℤ))
  have hcol := (hcols.pull hσ).listGetD hb.finVal (P.const Y (0 : ℕ))
  exact hrow.listGetD hcol (P.const Y (0 : ℤ))

theorem P_tryAddRow {N : I → ℕ} {st : I → BasisState} {w : I → List ℤ}
    (hN : P X N) (hsN : Small X N) (hst : P X st) (hw : P X w) :
    P X (fun i => tryAddRow (N i) (st i) (w i)) := by
  unfold tryAddRow
  have hrows' : P X (fun i => (st i).1 ++ [w i]) :=
    hst.fst.append (hw.cons (P.nil (A := fun _ => List ℤ)))
  have hfind : P X (fun i => (List.range (N i)).find? (fun c =>
      decide (detInt (minorMat ((st i).1 ++ [w i]) ((st i).2 ++ [c])) ≠ 0))) := by
    refine (hN.range hsN).find? ?_
    intro J Y σ hσ c _ hc
    have hr := (hrows'.pull hσ).length
    have hsr := (hrows'.pull hσ).length_small
    have hcols' : P Y (fun t => (st (σ t)).2 ++ [c t]) :=
      (hst.snd.pull hσ).append (hc.cons (P.nil (A := fun _ => ℕ)))
    have hdet : P Y (fun t => detInt (minorMat ((st (σ t)).1 ++ [w (σ t)]) ((st (σ t)).2 ++ [c t]))) :=
      (ECSolve.Det.idet_small hr hsr (P_minorMat_entries (hrows'.pull hσ) hcols')).congr
        fun _ => (detInt_eq _).symm
    exact ((hdet.eq (P.const Y (0 : ℤ))).bnot).congr fun t => by simp
  refine (hfind.optionElim (f := fun i c => ((st i).1 ++ [w i], (st i).2 ++ [c])) hst ?_).congr
    fun i => ?_
  · intro J Y σ hσ c hc
    exact (hrows'.pull hσ).pair ((hst.snd.pull hσ).append (hc.cons (P.nil (A := fun _ => ℕ))))
  · dsimp only
    cases (List.range (N i)).find? (fun c =>
      decide (detInt (minorMat ((st i).1 ++ [w i]) ((st i).2 ++ [c])) ≠ 0)) <;> rfl

theorem P_compress {N : I → ℕ} {cands : I → List (List ℤ)}
    (hN : P X N) (hsN : Small X N) (hcands : P X cands) :
    P X (fun i => compress (N i) (cands i)) := by
  unfold compress
  refine hcands.foldl ((P.nil (A := fun _ => List ℤ)).pair (P.nil (A := fun _ => ℕ))) ?_ ?_
  · intro J Y σ hσ st w hst hw
    exact P_tryAddRow (hN.pull hσ) (hsN.pull hσ) hst hw
  · -- Uniform polynomial width bound on every intermediate prefix state of `foldl`
    have hbound : Small X (fun i =>
        (N i * ((encode (cands i)).width + 1) + 1) +
        (N i * ((encode (N i)).width + 1) + 1) + 1) :=
      ((hsN.mul hcands.width.succ).succ.add (hsN.mul hN.width.succ).succ).succ
    obtain ⟨k, hk⟩ := hbound
    refine ⟨k, fun i j _ => ?_⟩
    set st := ((cands i).take j).foldl (tryAddRow (N i)) ([], [])
    obtain ⟨hv0, hsub0, _⟩ := compress_spec (N i) ((cands i).take j)
    have hv : ValidBasis (N i) st := hv0
    have hsub : ∀ r ∈ st.1, r ∈ (cands i).take j := hsub0
    have hlen1 : st.1.length ≤ N i := hv.length_le
    have hlen2 : st.2.length ≤ N i := by rw [← hv.len_eq]; exact hv.length_le
    have hw1 : (encode st.1).width ≤ N i * ((encode (cands i)).width + 1) + 1 := by
      have hmem : ∀ r ∈ st.1, (encode r).width ≤ (encode (cands i)).width := fun r hr =>
        width_encode_of_mem (List.mem_of_mem_take (hsub r hr))
      exact (width_encode_list_le st.1 hmem).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen1) 1)
    have hw2 : (encode st.2).width ≤ N i * ((encode (N i)).width + 1) + 1 := by
      have hmem : ∀ c ∈ st.2, (encode c).width ≤ (encode (N i)).width := fun c hc => by
        rw [width_encode_nat, width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size (hv.cols_lt c hc).le)
      exact (width_encode_list_le st.2 hmem).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen2) 1)
    have hst_w : (encode st).width ≤
        (N i * ((encode (cands i)).width + 1) + 1) +
        (N i * ((encode (N i)).width + 1) + 1) + 1 := by
      rw [width_encode_prod]
      omega
    exact hst_w.trans (hk i)

theorem P_stageCandidates {H : I → ℕ} {table rows : I → List (List ℤ)}
    (hH : P X H) (hsH : Small X H) (htab : P X table) (hrows : P X rows) :
    P X (fun i => stageCandidates (H i) (table i) (rows i)) := by
  unfold stageCandidates
  refine hrows.flatMap ?_
  intro J Y σ hσ r _ hr
  refine (htab.pull hσ).map ?_
  intro L Z τ hτ v _ hv
  have hσ' := hσ.trans hτ
  have hpoly : P Z (fun t => polyPart (H (σ (τ t))) (r (τ t))) :=
    (hr.pull hτ).take (hH.pull hσ').succ
  have hmul := P_truncMul (hH.pull hσ') (hsH.pull hσ') hpoly hv
  exact hmul.append ((P.const Z (1 : ℤ)).cons (P.nil (A := fun _ => ℤ)))

theorem P_compressStages {A H h : I → ℕ}
    (hA : P X A) (hsA : Small X A) (hH : P X H) (hsH : Small X H)
    (hh : P X h) (hsh : Small X h) :
    P X (fun i => compressStages (H i) (oneCoordTable (A i) (H i)) (h i)) := by
  have htab : P X (fun i => oneCoordTable (A i) (H i)) := P_oneCoordTable hA hsA hH hsH
  have hunit : P X (fun i => ([rowOfPoly (unitVec (H i))], [0])) := by
    have hu : P X (fun i => unitVec (H i)) := by
      unfold unitVec
      refine hH.succ.ofFn hsH.succ ?_
      intro J Y σ _ k hk
      exact (hk.finVal.eq (P.const Y 0)).ite (P.const Y (1 : ℤ)) (P.const Y (0 : ℤ))
    have hrow : P X (fun i => rowOfPoly (unitVec (H i))) :=
      hu.append ((P.const X (1 : ℤ)).cons (P.nil (A := fun _ => ℤ)))
    exact (hrow.cons (P.nil (A := fun _ => List ℤ))).pair
      ((P.const X (0 : ℕ)).cons (P.nil (A := fun _ => ℕ)))
  refine hh.loop hsh (fun i s => compressStages (H i) (oneCoordTable (A i) (H i)) s) ?_ hunit ?_
  · -- Uniform polynomial width bound on `compressStages` for every stage `s ≤ h i`
    have hside_sz : Small X (fun i => (2 * Nat.sqrt (H i) + 1).size) :=
      (((P.const X 2).nmul (PTKit.P.nsqrt hH)).nadd (P.const X 1)).bitSize
    have hE : Small X (fun i => stageEntryBits (H i) (h i)) :=
      ((Small.const X 2).mul hsh).mul hside_sz
    have hN : Small X (fun i => H i + 2) := hsH.succ.succ
    have hNw : Small X (fun i => (encode (H i + 2)).width) := hH.succ.succ.width
    have hbound : Small X (fun i =>
        ((H i + 2) * (((H i + 2) * ((stageEntryBits (H i) (h i) + 5) + 1) + 1) + 1) + 1) +
        ((H i + 2) * ((encode (H i + 2)).width + 1) + 1) + 1) :=
      ((hN.mul ((hN.mul (hE.add (Small.const X 5)).succ).succ).succ).succ.add
        (hN.mul hNw.succ).succ).succ
    obtain ⟨k, hk⟩ := hbound
    refine ⟨k, fun i s hs => ?_⟩
    set st := compressStages (H i) (oneCoordTable (A i) (H i)) s
    have hinv := compressStages_inv (A i) (H i) s
    have hlen1 : st.1.length ≤ H i + 2 := hinv.valid.length_le
    have hlen2 : st.2.length ≤ H i + 2 := by rw [← hinv.valid.len_eq]; exact hinv.valid.length_le
    have hw1 : (encode st.1).width ≤
        (H i + 2) * (((H i + 2) * ((stageEntryBits (H i) (h i) + 5) + 1) + 1) + 1) + 1 := by
      have hmem_row : ∀ r ∈ st.1,
          (encode r).width ≤ (H i + 2) * ((stageEntryBits (H i) (h i) + 5) + 1) + 1 := by
        intro r hr
        have hmem_x : ∀ x ∈ r, (encode x).width ≤ stageEntryBits (H i) (h i) + 5 := by
          intro x hx
          refine width_int_of_bound ?_
          rw [← Int.natCast_natAbs]
          exact_mod_cast stage_entry_natAbs_le hs hr hx
        simpa [hinv.row_len r hr] using width_encode_list_le r hmem_x
      exact (width_encode_list_le st.1 hmem_row).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen1) 1)
    have hw2 : (encode st.2).width ≤ (H i + 2) * ((encode (H i + 2)).width + 1) + 1 := by
      have hmem_c : ∀ c ∈ st.2, (encode c).width ≤ (encode (H i + 2)).width := fun c hc => by
        rw [width_encode_nat, width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size (hinv.valid.cols_lt c hc).le)
      exact (width_encode_list_le st.2 hmem_c).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen2) 1)
    have hst_w : (encode st).width ≤
        ((H i + 2) * (((H i + 2) * ((stageEntryBits (H i) (h i) + 5) + 1) + 1) + 1) + 1) +
        ((H i + 2) * ((encode (H i + 2)).width + 1) + 1) + 1 := by
      rw [width_encode_prod]
      omega
    exact hst_w.trans (hk i)
  · intro J Y σ hσ s _ _ hprev
    exact P_compress (hH.pull hσ).succ.succ (hsH.pull hσ).succ.succ
      (P_stageCandidates (hH.pull hσ) (hsH.pull hσ) (htab.pull hσ) hprev.fst)

theorem P_solveBasis {H : I → ℕ} {st : I → BasisState}
    (hH : P X H) (hsH : Small X H) (hst : P X st) :
    P X (fun i => solveBasis (H i) (st i)) := by
  have hm : P X (fun i => (st i).1.length) := hst.fst.length
  have hsm : Small X (fun i => (st i).1.length) := hst.fst.length_small
  have hM : PF₂ X (fun i (a b : Fin (st i).1.length) => minorMat (st i).1 (st i).2 a b) :=
    P_minorMat_entries hst.fst hst.snd
  have hdet : P X (fun i => detInt (minorMat (st i).1 (st i).2)) :=
    (ECSolve.Det.idet_small (M := fun i => minorMat (st i).1 (st i).2) hm hsm hM).congr
      fun _ => (detInt_eq _).symm
  have hDw : P X (fun i => (detInt (minorMat (st i).1 (st i).2)).natAbs) := hdet.natAbs
  have hs : P X (fun i => (detInt (minorMat (st i).1 (st i).2)).sign) := hdet.isign
  have hadj_mat : PF₂ X (fun i (a b : Fin (st i).1.length) =>
      (minorMat (st i).1 (st i).2).adjugate a b) :=
    ECSolve.Det.iadj_small (M := fun i => minorMat (st i).1 (st i).2) hm hsm hM
  have hadj : PF₂ X (fun i (a b : Fin (st i).1.length) =>
      adjugateInt (minorMat (st i).1 (st i).2) a b) := by
    intro J Y σ hσ a b ha hb
    refine (hadj_mat hσ ha hb).congr fun t => ?_
    dsimp only
    rw [adjugateInt_eq]
  have hx : PF X (fun i (k : Fin (st i).1.length) =>
      (detInt (minorMat (st i).1 (st i).2)).sign *
        (List.ofFn fun l : Fin (st i).1.length =>
          adjugateInt (minorMat (st i).1 (st i).2) k l).sum) := by
    intro J Y σ hσ k hk
    have hrow : P Y (fun t => List.ofFn fun l : Fin (st (σ t)).1.length =>
        adjugateInt (minorMat (st (σ t)).1 (st (σ t)).2) (k t) l) := by
      refine (hm.pull hσ).ofFn (hsm.pull hσ) ?_
      intro L Z τ hτ l hl
      exact hadj (hσ.trans hτ) (hk.pull hτ) hl
    exact (hs.pull hσ).imul (ECSolve.Scalar.list_isum hrow)
  have hc_int : P X (fun i => List.ofFn fun j : Fin (H i + 1) =>
      match (List.finRange (st i).1.length).find?
        (fun k => decide ((st i).2.getD k.val 0 = j.val)) with
      | some k =>
        (detInt (minorMat (st i).1 (st i).2)).sign *
          (List.ofFn fun l : Fin (st i).1.length =>
            adjugateInt (minorMat (st i).1 (st i).2) k l).sum
      | none => 0) := by
    refine hH.succ.ofFn hsH.succ ?_
    intro J Y σ hσ j hj
    have hfind : P Y (fun t => (List.finRange (st (σ t)).1.length).find?
        (fun k => decide ((st (σ t)).2.getD k.val 0 = (j t).val))) := by
      refine ((hm.pull hσ).finRange (hsm.pull hσ)).find? ?_
      intro L Z τ hτ k _ hk
      exact ((hst.snd.pull (hσ.trans hτ)).listGetD hk.finVal (P.const Z 0)).eq
        (hj.finVal.pull hτ)
    refine (hfind.optionElim
      (f := fun t k => (detInt (minorMat (st (σ t)).1 (st (σ t)).2)).sign *
        (List.ofFn fun l : Fin (st (σ t)).1.length =>
          adjugateInt (minorMat (st (σ t)).1 (st (σ t)).2) k l).sum)
      (P.const Y (0 : ℤ)) (fun {_ _ _} hτ {_} hk => hx (hσ.trans hτ) hk)).congr fun t => ?_
    dsimp only
    cases (List.finRange (st (σ t)).1.length).find?
      (fun k => decide ((st (σ t)).2.getD k.val 0 = (j t).val)) <;> rfl
  refine (hDw.pair hc_int).congr fun i => ?_
  simp only [solveBasis]
  congr 1
  congr 1
  funext j
  cases (List.finRange (st i).1.length).find?
    (fun k => decide ((st i).2.getD k.val 0 = j.val)) <;> rfl

/-- Main polynomial-time complexity theorem (`BinaryPT.P`):
given polynomial-time computable, polynomially bounded `A` and `h`,
`computeShellWeights (A i) (h i)` is computable in deterministic polynomial time (`BinaryPT.P`). -/
theorem computeShellWeights_P {A h : I → ℕ}
    (hA : P X A) (hsA : Small X A) (hh : P X h) (hsh : Small X h) :
    P X (fun i => computeShellWeights (A i) (h i)) := by
  have hB : P X (fun i => A i ^ 2 + 1) :=
    ((hA.nmul hA).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hsB : Small X (fun i => A i ^ 2 + 1) :=
    ((hsA.mul hsA).congr fun _ => (sq _).symm).succ
  have h4B : P X (fun i => 4 * (A i ^ 2 + 1)) := (P.const X 4).nmul hB
  have hs4B : Small X (fun i => 4 * (A i ^ 2 + 1)) := (Small.const X 4).mul hsB
  have hH : P X (fun i => ModularShell.shellCutoff (A i) (h i)) := by
    unfold ModularShell.shellCutoff
    exact (hh.nmul ((h4B.nmul h4B).congr fun _ => (sq _).symm)).ndiv (P.const X 12)
  have hsH : Small X (fun i => ModularShell.shellCutoff (A i) (h i)) := by
    refine (hsh.mul ((hs4B.mul hs4B).congr fun _ => (sq _).symm)).mono fun i => ?_
    exact Nat.div_le_self _ _
  unfold computeShellWeights
  exact P_solveBasis hH hsH (P_compressStages hA hsA hH hsH hh hsh)

end BinaryPTProof

end Sqrt12.ShellWeightPT

#print axioms Sqrt12.ShellWeightPT.prod_oneCoord_coeff
#print axioms Sqrt12.ShellWeightPT.prod_oneCoordTrunc_eq_shellCount
#print axioms Sqrt12.ShellWeightPT.compressStages_span
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_den_pos
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_length
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_correct
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_den_bound
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_coeff_bound
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_width_bound
#print axioms Sqrt12.ShellWeightPT.computeShellWeights_P
