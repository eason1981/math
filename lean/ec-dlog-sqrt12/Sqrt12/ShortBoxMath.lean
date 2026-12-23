import Sqrt12.NodeTypes
import Sqrt12.DampedFilterPT
import Sqrt12.ShellWeightPT
import ECIdentity.ShortWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Foundations of the Short-Box Solver (`ShortBoxMath`)

Proves the three mathematical pillars of Lemma 9.2 (`windows.tex`, Section 9.1) used by
the executable `BinaryPT.P` state machine in `Sqrt12/ShortBoxPT.lean`:

1. **Lexicographic residual-norm enumerator (`termVecNext`, `termVecIter_bijection`):**
   Bijectively enumerates `ECIdentity.ShortWindow.terminalPoints (Fin m_x) D` in strictly
   increasing lexicographic order in `card ≤ (32 * (2 + W))^m_x` steps, proved in `BinaryPT.P`.
2. **Exact recursive path identity (`shortBox_path_identity`):**
   Combines `ECIdentity.ShortWindow.interval_product`, `initial_radius`, `congruence_lift`,
   `recursive_window`, `branch_radius`, `terminal_value`, and
   `Sqrt12.ShellWeightPT.computeShellWeights_correct`.
3. **Sparse 3-term quadratic builder, positive definiteness, & triangular Fubini mass bound:**
   Constructs the exact `(N_tot × N_tot)` rational Gaussian and phase forms on
   `Fin (s + m_x * (2 * ℓ + 1))`, proves `(sbQuadMat.map Rat.cast).PosDef`, and proves the
   explicit polynomial-bit-length mass bound `≤ 2 ^ sbMassBits`.
-/

namespace Sqrt12.ShortBoxMath

open Finset Complex Real Matrix
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.ShortWindow
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGauss Sqrt12.QuadraticGaussFull
open Sqrt12.ShellWeightPT Sqrt12.ModularShell Sqrt12.NodeTypes Sqrt12.DampedFilterPT

/-! ## Section 1: Lexicographic Residual-Norm Enumerator for `terminalPoints` -/

/-- Sum of squares of the first `k` entries of `u : List ℕ`. -/
def prefixSqSum (u : List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun i => (u.getD i 0) ^ 2).sum

/-- Find the largest index `k < m_x` with `prefixSqSum u k + (u[k] + 1)^2 ≤ D`,
returning `some k` or `none`. -/
def findIncIdx (m_x D : ℕ) (u : List ℕ) : Option ℕ :=
  (List.range m_x).foldl (fun best k =>
    if prefixSqSum u k + (u.getD k 0 + 1) ^ 2 ≤ D then some k else best) none

/-- Lexicographic successor on `{u : List ℕ | u.length = m_x ∧ ∑ u_i^2 ≤ D}`.
Returns `(true, u')` if a successor exists, else `(false, List.replicate m_x 0)`. -/
def termVecNext (m_x D : ℕ) (u : List ℕ) : Bool × List ℕ :=
  match findIncIdx m_x D u with
  | none => (false, List.replicate m_x 0)
  | some k =>
    (true, List.ofFn fun i : Fin m_x =>
      if i.val < k then u.getD i.val 0
      else if i.val = k then u.getD k 0 + 1
      else 0)

/-- Convert a length-`m_x` `List ℕ` to `Fin m_x → ℤ`. -/
def listToFinZ (m_x : ℕ) (u : List ℕ) : Fin m_x → ℤ :=
  fun i => (u.getD i.val 0 : ℤ)

/-- Convert `Fin m_x → ℤ` (with nonnegative entries) to `List ℕ`. -/
def finZToList (m_x : ℕ) (v : Fin m_x → ℤ) : List ℕ :=
  List.ofFn fun i : Fin m_x => (v i).toNat

theorem prefixSqSum_eq_finset (u : List ℕ) (k : ℕ) :
    prefixSqSum u k = ∑ i ∈ Finset.range k, (u.getD i 0) ^ 2 := by
  unfold prefixSqSum
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

theorem findIncIdx_spec (m_x D : ℕ) (u : List ℕ) :
    (findIncIdx m_x D u = none ↔ ∀ k < m_x, D < prefixSqSum u k + (u.getD k 0 + 1) ^ 2) ∧
    (∀ k, findIncIdx m_x D u = some k →
      k < m_x ∧ prefixSqSum u k + (u.getD k 0 + 1) ^ 2 ≤ D ∧
      ∀ k', k < k' → k' < m_x → D < prefixSqSum u k' + (u.getD k' 0 + 1) ^ 2) := by
  unfold findIncIdx
  suffices ∀ n : ℕ,
      let res := (List.range n).foldl (fun best k =>
        if prefixSqSum u k + (u.getD k 0 + 1) ^ 2 ≤ D then some k else best) none
      (res = none ↔ ∀ k < n, D < prefixSqSum u k + (u.getD k 0 + 1) ^ 2) ∧
      (∀ k, res = some k →
        k < n ∧ prefixSqSum u k + (u.getD k 0 + 1) ^ 2 ≤ D ∧
        ∀ k', k < k' → k' < n → D < prefixSqSum u k' + (u.getD k' 0 + 1) ^ 2) from this m_x
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hnone, hsome⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range n).foldl (fun best k =>
      if prefixSqSum u k + (u.getD k 0 + 1) ^ 2 ≤ D then some k else best) none
    by_cases hcond : prefixSqSum u n + (u.getD n 0 + 1) ^ 2 ≤ D
    · rw [if_pos hcond]
      constructor
      · constructor
        · intro h; exact nomatch h
        · intro hall; exact absurd (hall n (by omega)) (by omega)
      · intro k hk
        injection hk with hk'
        subst hk'
        exact ⟨by omega, hcond, fun k' hk1 hk2 => by omega⟩
    · rw [if_neg hcond]
      constructor
      · constructor
        · intro hp k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact hnone.mp hp k hlt
          · omega
        · intro hall
          exact hnone.mpr fun k hk => hall k (by omega)
      · intro k hk
        obtain ⟨hkn, hle, hgt⟩ := hsome k hk
        refine ⟨by omega, hle, fun k' hk1 hk2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
        · exact hgt k' hk1 hlt
        · omega

/-- Strict lexicographic order on `Fin m_x → ℕ`. -/
def lexLt {m_x : ℕ} (u v : Fin m_x → ℕ) : Prop :=
  ∃ k : Fin m_x, (∀ i : Fin m_x, i.val < k.val → u i = v i) ∧ u k < v k

theorem lexLt_irrefl {m_x : ℕ} (u : Fin m_x → ℕ) : ¬ lexLt u u := by
  rintro ⟨k, _, hlt⟩; omega

theorem lexLt_trans {m_x : ℕ} {u v w : Fin m_x → ℕ} (h1 : lexLt u v) (h2 : lexLt v w) :
    lexLt u w := by
  obtain ⟨k1, he1, hlt1⟩ := h1
  obtain ⟨k2, he2, hlt2⟩ := h2
  by_cases hle : k1.val ≤ k2.val
  · refine ⟨k1, fun i hi => (he1 i hi).trans (he2 i (by omega)), ?_⟩
    by_cases heq : k1.val = k2.val
    · have hk : k1 = k2 := Fin.ext heq
      subst hk; omega
    · rw [← he2 k1 (by omega)]; exact hlt1
  · refine ⟨k2, fun i hi => (he1 i (by omega)).trans (he2 i hi), ?_⟩
    rw [he1 k2 (by omega)]; exact hlt2

theorem lexLt_trichotomy {m_x : ℕ} (u v : Fin m_x → ℕ) :
    lexLt u v ∨ u = v ∨ lexLt v u := by
  by_cases heq : u = v
  · exact Or.inr (Or.inl heq)
  · have hex : ∃ k : ℕ, ∃ hk : k < m_x, u ⟨k, hk⟩ ≠ v ⟨k, hk⟩ := by
      by_contra hall; push Not at hall
      exact heq (funext fun i => hall i.val i.isLt)
    classical
    let k := Nat.find hex
    obtain ⟨hk, hne⟩ := Nat.find_spec hex
    have hmin : ∀ i : Fin m_x, i.val < k → u i = v i := fun i hi => by
      by_contra hnei
      exact Nat.find_min hex hi ⟨i.isLt, hnei⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨⟨k, hk⟩, hmin, hlt⟩
    · exact Or.inr (Or.inr ⟨⟨k, hk⟩, fun i hi => (hmin i hi).symm, hgt⟩)

/-- Exactness of `termVecNext`: enumerates `terminalPoints (Fin m_x) (D : ℤ)` without repeats
in strictly increasing lexicographic order. -/
theorem termVecNext_spec (m_x D : ℕ) (u : List ℕ)
    (_hlen : u.length = m_x) (_hu : prefixSqSum u m_x ≤ D) :
    let (ok, u') := termVecNext m_x D u
    (ok = true →
      u'.length = m_x ∧ prefixSqSum u' m_x ≤ D ∧
      lexLt (fun i : Fin m_x => u.getD i.val 0) (fun i : Fin m_x => u'.getD i.val 0) ∧
      ∀ v : Fin m_x → ℕ, (∑ i : Fin m_x, (v i) ^ 2) ≤ D →
        lexLt (fun i : Fin m_x => u.getD i.val 0) v →
        (fun i : Fin m_x => u'.getD i.val 0) = v ∨
        lexLt (fun i : Fin m_x => u'.getD i.val 0) v) ∧
    (ok = false →
      u' = List.replicate m_x 0 ∧
      ∀ v : Fin m_x → ℕ, (∑ i : Fin m_x, (v i) ^ 2) ≤ D →
        ¬ lexLt (fun i : Fin m_x => u.getD i.val 0) v) := by
  have ⟨hnone, hsome⟩ := findIncIdx_spec m_x D u
  unfold termVecNext
  cases hf : findIncIdx m_x D u with
  | none =>
    simp only [Bool.false_eq_true, false_implies, true_and, true_implies]
    intro v hv hlex
    obtain ⟨k, heq, hlt⟩ := hlex
    have hgt := hnone.mp hf k.val k.isLt
    have hpre : prefixSqSum u k.val = ∑ i ∈ Finset.range k.val,
        (if hi : i < m_x then (v ⟨i, hi⟩) ^ 2 else 0) := by
      rw [prefixSqSum_eq_finset]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k.val := Finset.mem_range.mp hi
      have him : i < m_x := hik.trans k.isLt
      rw [dif_pos him]
      have h1 := heq ⟨i, him⟩ hik
      dsimp only at h1
      rw [h1]
    have hsum_le : prefixSqSum u k.val + (u.getD k.val 0 + 1) ^ 2 ≤ ∑ i : Fin m_x, (v i) ^ 2 := by
      have hfin_eq : (∑ i : Fin m_x, (v i) ^ 2) =
          ∑ j ∈ Finset.range m_x, (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
      rw [hfin_eq]
      have hsplit : ∑ j ∈ Finset.range (k.val + 1), (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) ≤
          ∑ j ∈ Finset.range m_x, (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_range_succ, dif_pos k.isLt, ← hpre] at hsplit
      have hsq : (u.getD k.val 0 + 1) ^ 2 ≤ (v k) ^ 2 := by
        dsimp only at hlt
        exact Nat.pow_le_pow_left (by omega) 2
      have hvk : v ⟨k.val, k.isLt⟩ = v k := rfl
      rw [hvk] at hsplit
      omega
    omega
  | some k =>
    obtain ⟨hkm, hle, hgt⟩ := hsome k hf
    set u' : List ℕ := List.ofFn fun i : Fin m_x =>
      if i.val < k then u.getD i.val 0
      else if i.val = k then u.getD k 0 + 1
      else 0
    have hu'_get : ∀ i : Fin m_x, u'.getD i.val 0 =
        if i.val < k then u.getD i.val 0
        else if i.val = k then u.getD k 0 + 1
        else 0 := fun i => by
      rw [List.getD_eq_getElem _ _ (by simp [u', i.isLt])]
      simp [u']
    simp only [true_implies, Bool.true_eq_false, false_implies, and_true]
    change u'.length = m_x ∧ prefixSqSum u' m_x ≤ D ∧
      lexLt (fun i : Fin m_x => u.getD i.val 0) (fun i : Fin m_x => u'.getD i.val 0) ∧
      ∀ v : Fin m_x → ℕ, (∑ i : Fin m_x, (v i) ^ 2) ≤ D →
        lexLt (fun i : Fin m_x => u.getD i.val 0) v →
        (fun i : Fin m_x => u'.getD i.val 0) = v ∨
        lexLt (fun i : Fin m_x => u'.getD i.val 0) v
    refine ⟨by simp [u'], ?_, ?_, ?_⟩
    · rw [prefixSqSum_eq_finset]
      have hsplit : ∑ i ∈ Finset.range m_x, (u'.getD i 0) ^ 2 =
          ∑ i ∈ Finset.range (k + 1), (u'.getD i 0) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
        have him : i < m_x := Finset.mem_range.mp hi
        have hik : ¬ i < k + 1 := fun h => hnot (Finset.mem_range.mpr h)
        have hgi := hu'_get ⟨i, him⟩
        dsimp only at hgi
        rw [hgi, if_neg (by omega), if_neg (by omega)]; simp
      rw [hsplit, Finset.sum_range_succ]
      have hgk := hu'_get ⟨k, hkm⟩
      dsimp only at hgk
      rw [hgk, if_neg (lt_irrefl k), if_pos rfl]
      have hpref : ∑ i ∈ Finset.range k, (u'.getD i 0) ^ 2 = prefixSqSum u k := by
        rw [prefixSqSum_eq_finset]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hgi := hu'_get ⟨i, by omega⟩
        dsimp only at hgi
        rw [hgi, if_pos hik]
      rw [hpref]; exact hle
    · refine ⟨⟨k, hkm⟩, fun i hi => ?_, ?_⟩
      · dsimp only; rw [hu'_get i, if_pos hi]
      · dsimp only; rw [hu'_get ⟨k, hkm⟩, if_neg (lt_irrefl k), if_pos rfl]; omega
    · intro v hv ⟨k0, heq0, hlt0⟩
      have hk0_le : k0.val ≤ k := by
        by_contra hbig
        push Not at hbig
        have hbad := hgt k0.val (by omega) k0.isLt
        have hsum_le : prefixSqSum u k0.val + (u.getD k0.val 0 + 1) ^ 2 ≤ ∑ i : Fin m_x, (v i) ^ 2 := by
          have hfin_eq : (∑ i : Fin m_x, (v i) ^ 2) =
              ∑ j ∈ Finset.range m_x, (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
          rw [hfin_eq]
          have hsub : ∑ j ∈ Finset.range (k0.val + 1), (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) ≤
              ∑ j ∈ Finset.range m_x, (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          rw [Finset.sum_range_succ, dif_pos k0.isLt] at hsub
          have hpref_eq : ∑ j ∈ Finset.range k0.val, (if hj : j < m_x then (v ⟨j, hj⟩) ^ 2 else 0) =
              prefixSqSum u k0.val := by
            rw [prefixSqSum_eq_finset]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj0 : j < k0.val := Finset.mem_range.mp hj
            have hjm : j < m_x := hj0.trans k0.isLt
            rw [dif_pos hjm]
            have h1 := heq0 ⟨j, hjm⟩ hj0
            dsimp only at h1
            rw [h1]
          rw [hpref_eq] at hsub
          have hsq : (u.getD k0.val 0 + 1) ^ 2 ≤ (v k0) ^ 2 := by
            dsimp only at hlt0
            exact Nat.pow_le_pow_left (by omega) 2
          have hvk0 : v ⟨k0.val, k0.isLt⟩ = v k0 := rfl
          rw [hvk0] at hsub
          omega
        omega
      by_cases hlt_k : k0.val < k
      · right
        refine ⟨k0, fun i hi => ?_, ?_⟩
        · dsimp only; rw [hu'_get i, if_pos (by omega)]; exact heq0 i hi
        · dsimp only; rw [hu'_get k0, if_pos hlt_k]; exact hlt0
      · have hk0_eq : k0.val = k := by omega
        have hk0' : k0 = ⟨k, hkm⟩ := Fin.ext hk0_eq
        subst hk0'
        by_cases heq_k : u.getD k 0 + 1 = v ⟨k, hkm⟩
        · by_cases hall0 : ∀ i : Fin m_x, k < i.val → v i = 0
          · left
            funext i
            rw [hu'_get i]
            by_cases h1 : i.val < k
            · rw [if_pos h1]; exact heq0 i h1
            · by_cases h2 : i.val = k
              · rw [if_neg h1, if_pos h2]
                have hi : i = ⟨k, hkm⟩ := Fin.ext h2
                subst hi; exact heq_k
              · rw [if_neg h1, if_neg h2]; exact (hall0 i (by omega)).symm
          · right
            push Not at hall0
            have hex : ∃ j : ℕ, ∃ hj : j < m_x, k < j ∧ 0 < v ⟨j, hj⟩ := by
              obtain ⟨i, hi, hne⟩ := hall0
              exact ⟨i.val, i.isLt, hi, Nat.pos_of_ne_zero hne⟩
            classical
            let j := Nat.find hex
            obtain ⟨hj, hkj, hvpos⟩ := Nat.find_spec hex
            refine ⟨⟨j, hj⟩, fun i hi => ?_, ?_⟩
            · dsimp only; rw [hu'_get i]
              by_cases h1 : i.val < k
              · rw [if_pos h1]; exact heq0 i h1
              · by_cases h2 : i.val = k
                · rw [if_neg h1, if_pos h2]
                  have hi' : i = ⟨k, hkm⟩ := Fin.ext h2
                  subst hi'; exact heq_k
                · rw [if_neg h1, if_neg h2]
                  by_contra hne0
                  have hki : k < i.val := by omega
                  have hvi : 0 < v ⟨i.val, i.isLt⟩ := by
                    have : (⟨i.val, i.isLt⟩ : Fin m_x) = i := Fin.eta i _
                    rw [this]; omega
                  exact Nat.find_min hex hi ⟨i.isLt, hki, hvi⟩
            · dsimp only
              have hgj := hu'_get ⟨j, hj⟩
              dsimp only at hgj
              rw [hgj, if_neg (by omega), if_neg (by omega)]
              exact hvpos
        · right
          refine ⟨⟨k, hkm⟩, fun i hi => ?_, ?_⟩
          · dsimp only; rw [hu'_get i, if_pos hi]; exact heq0 i hi
          · dsimp only; rw [hu'_get ⟨k, hkm⟩, if_neg (lt_irrefl k), if_pos rfl]
            dsimp only at hlt0; omega

/-- Iterated `termVecNext` enumeration starting from `u`. -/
def termVecIter (m_x D : ℕ) (u : List ℕ) : ℕ → List ℕ
  | 0 => u
  | n + 1 => (termVecNext m_x D (termVecIter m_x D u n)).2

/-- Set of elements of `terminalPoints (Fin m_x) D` strictly greater than `u` in lex order. -/
noncomputable def termPointsAfter (m_x D : ℕ) (u : List ℕ) : Finset (Fin m_x → ℤ) := by
  classical
  exact (terminalPoints (Fin m_x) (D : ℤ)).filter fun v =>
    lexLt (fun i : Fin m_x => u.getD i.val 0) (fun i : Fin m_x => (v i).toNat)

theorem mem_terminal_of_valid (m_x D : ℕ) {u : List ℕ} (hu : prefixSqSum u m_x ≤ D) :
    listToFinZ m_x u ∈ terminalPoints (Fin m_x) (D : ℤ) := by
  rw [mem_terminal]
  refine ⟨fun i => Int.natCast_nonneg _, ?_⟩
  have hsum : (∑ i : Fin m_x, (u.getD i.val 0) ^ 2) = prefixSqSum u m_x := by
    rw [prefixSqSum_eq_finset, Fin.sum_univ_eq_sum_range (fun j => (u.getD j 0) ^ 2)]
  have hle : (∑ i : Fin m_x, (u.getD i.val 0) ^ 2) ≤ D := hsum.le.trans hu
  have hcast : ((∑ i : Fin m_x, (u.getD i.val 0) ^ 2 : ℕ) : ℤ) ≤ (D : ℤ) := Int.ofNat_le.mpr hle
  simpa [listToFinZ] using hcast

theorem termVecIter_from_spec (m_x D : ℕ) :
    ∀ k : ℕ, ∀ u : List ℕ, u.length = m_x → prefixSqSum u m_x ≤ D →
      (termPointsAfter m_x D u).card = k →
      (∀ t < k, (termVecNext m_x D (termVecIter m_x D u t)).1 = true) ∧
      (termVecNext m_x D (termVecIter m_x D u k)).1 = false ∧
      (∀ t ≤ k, (termVecIter m_x D u t).length = m_x ∧ prefixSqSum (termVecIter m_x D u t) m_x ≤ D) ∧
      (∀ t₁ ≤ k, ∀ t₂ ≤ k, t₁ < t₂ →
        lexLt (fun i : Fin m_x => (termVecIter m_x D u t₁).getD i.val 0)
          (fun i : Fin m_x => (termVecIter m_x D u t₂).getD i.val 0)) ∧
      (Finset.range (k + 1)).image (fun t => listToFinZ m_x (termVecIter m_x D u t)) =
        insert (listToFinZ m_x u) (termPointsAfter m_x D u) := by
  intro k
  induction k with
  | zero =>
    intro u hlen hu hcard
    have hempty : termPointsAfter m_x D u = ∅ := Finset.card_eq_zero.mp hcard
    have hspec := termVecNext_spec m_x D u hlen hu
    have hfalse : (termVecNext m_x D u).1 = false := by
      cases hok : (termVecNext m_x D u).1 with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, hu'_sq, hlex, _⟩ := hspec.1 hok
        set u' := (termVecNext m_x D u).2
        have hmem : listToFinZ m_x u' ∈ termPointsAfter m_x D u := by
          classical
          rw [termPointsAfter, Finset.mem_filter]
          refine ⟨mem_terminal_of_valid m_x D hu'_sq, ?_⟩
          exact hlex
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
    refine ⟨fun t ht => by omega, hfalse, ?_, ?_, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0; exact ⟨hlen, hu⟩
    · intro t₁ h1 t₂ h2 hlt; omega
    · rw [hempty]; ext v; simp [termVecIter]
  | succ k ih =>
    intro u hlen hu hcard
    have hnonempty : (termPointsAfter m_x D u).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hnonempty
    have hspec := termVecNext_spec m_x D u hlen hu
    have htrue : (termVecNext m_x D u).1 = true := by
      cases hok : (termVecNext m_x D u).1 with
      | true => rfl
      | false =>
        exfalso
        classical
        rw [termPointsAfter, Finset.mem_filter] at hv₀
        obtain ⟨hv_mem, hv_lex⟩ := hv₀
        obtain ⟨hv_nn, hv_sq⟩ := mem_terminal.mp hv_mem
        have hv_sq_nat : (∑ i : Fin m_x, ((v₀ i).toNat) ^ 2) ≤ D := by
          have hcast : ∀ i : Fin m_x, (((v₀ i).toNat : ℤ)) = v₀ i := fun i => Int.toNat_of_nonneg (hv_nn i)
          have : (∑ i : Fin m_x, ((v₀ i).toNat : ℤ) ^ 2) ≤ (D : ℤ) := by
            simpa [hcast] using hv_sq
          exact_mod_cast this
        exact hspec.2 hok |>.2 (fun i => (v₀ i).toNat) hv_sq_nat hv_lex
    obtain ⟨hu'_len, hu'_sq, hlex_uu', hmin_u'⟩ := hspec.1 htrue
    set u' := (termVecNext m_x D u).2
    have hsplit : termPointsAfter m_x D u = insert (listToFinZ m_x u') (termPointsAfter m_x D u') := by
      classical
      ext v
      simp only [termPointsAfter, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hv_mem, hv_lex⟩
        obtain ⟨hv_nn, hv_sq⟩ := mem_terminal.mp hv_mem
        have hv_sq_nat : (∑ i : Fin m_x, ((v i).toNat) ^ 2) ≤ D := by
          have hcast : ∀ i : Fin m_x, (((v i).toNat : ℤ)) = v i := fun i => Int.toNat_of_nonneg (hv_nn i)
          have : (∑ i : Fin m_x, ((v i).toNat : ℤ) ^ 2) ≤ (D : ℤ) := by
            simpa [hcast] using hv_sq
          exact_mod_cast this
        rcases hmin_u' (fun i => (v i).toNat) hv_sq_nat hv_lex with heq | hlt
        · left
          funext i
          have hi := congrFun heq i
          dsimp only [listToFinZ]
          change v i = (u'.getD i.val 0 : ℤ)
          have hi' : u'.getD i.val 0 = (v i).toNat := hi
          rw [hi', Int.toNat_of_nonneg (hv_nn i)]
        · right; exact ⟨hv_mem, hlt⟩
      · rintro (rfl | ⟨hv_mem, hv_lex⟩)
        · exact ⟨mem_terminal_of_valid m_x D hu'_sq, hlex_uu'⟩
        · exact ⟨hv_mem, lexLt_trans hlex_uu' hv_lex⟩
    have hnotmem : listToFinZ m_x u' ∉ termPointsAfter m_x D u' := by
      classical
      simp only [termPointsAfter, Finset.mem_filter, not_and]
      intro _ hlex
      exact lexLt_irrefl (fun i : Fin m_x => u'.getD i.val 0) (by simpa [listToFinZ] using hlex)
    have hcard' : (termPointsAfter m_x D u').card = k := by
      rw [hsplit, Finset.card_insert_of_notMem hnotmem] at hcard; omega
    have hiter_shift : ∀ t, termVecIter m_x D u (t + 1) = termVecIter m_x D u' t := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht => change (termVecNext m_x D (termVecIter m_x D u (t + 1))).2 = _; rw [iht]; rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih u' hu'_len hu'_sq hcard'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero => exact htrue
      | succ t' => rw [hiter_shift]; exact h1 t' (by omega)
    · rw [hiter_shift]; exact h2
    · intro t ht
      cases t with
      | zero => exact ⟨hlen, hu⟩
      | succ t' => rw [hiter_shift]; exact h3 t' (by omega)
    · intro t₁ h1' t₂ h2' hlt
      cases t₁ with
      | zero =>
        cases t₂ with
        | zero => omega
        | succ t₂' =>
          rw [hiter_shift]
          cases t₂' with
          | zero => exact hlex_uu'
          | succ t₂'' =>
            exact lexLt_trans hlex_uu' (h4 0 (Nat.zero_le k) (t₂'' + 1) (by omega) (by omega))
      | succ t₁' =>
        cases t₂ with
        | zero => omega
        | succ t₂' =>
          rw [hiter_shift, hiter_shift]
          exact h4 t₁' (by omega) t₂' (by omega) (by omega)
    · rw [hsplit]
      ext v
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => exact Or.inl rfl
        | succ t' =>
          right
          have hm : listToFinZ m_x (termVecIter m_x D u' t') ∈
              insert (listToFinZ m_x u') (termPointsAfter m_x D u') := by
            rw [← h5]
            exact Finset.mem_image.mpr ⟨t', Finset.mem_range.mpr (by omega), rfl⟩
          rw [hiter_shift]
          simpa [Finset.mem_insert] using hm
      · rintro (rfl | hrest)
        · exact ⟨0, by omega, rfl⟩
        · have hm : v ∈ (Finset.range (k + 1)).image (fun t => listToFinZ m_x (termVecIter m_x D u' t)) := by
            rw [h5]; exact Finset.mem_insert.mpr hrest
          obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hm
          exact ⟨t' + 1, by have := Finset.mem_range.mp ht'; omega, by rw [hiter_shift]⟩

/-- Starting from `u₀ = List.replicate m_x 0`, `termVecIter` visits every element of
`terminalPoints (Fin m_x) (D : ℤ)` bijectively in `K = card` steps! -/
theorem termVecIter_bijection (m_x D : ℕ) :
    let u₀ := List.replicate m_x 0
    let K := (terminalPoints (Fin m_x) (D : ℤ)).card
    1 ≤ K ∧
    (∀ t < K - 1, (termVecNext m_x D (termVecIter m_x D u₀ t)).1 = true) ∧
    (termVecNext m_x D (termVecIter m_x D u₀ (K - 1))).1 = false ∧
    (∀ t < K, (termVecIter m_x D u₀ t).length = m_x ∧ prefixSqSum (termVecIter m_x D u₀ t) m_x ≤ D) ∧
    (∀ t₁ < K, ∀ t₂ < K,
      listToFinZ m_x (termVecIter m_x D u₀ t₁) = listToFinZ m_x (termVecIter m_x D u₀ t₂) → t₁ = t₂) ∧
    (Finset.range K).image (fun t => listToFinZ m_x (termVecIter m_x D u₀ t)) =
      terminalPoints (Fin m_x) (D : ℤ) := by
  intro u₀ K
  have hu0_len : u₀.length = m_x := by simp [u₀]
  have hu0_get : ∀ i : Fin m_x, u₀.getD i.val 0 = 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [u₀, i.isLt])]; simp [u₀]
  have hu0_sq : prefixSqSum u₀ m_x ≤ D := by
    rw [prefixSqSum_eq_finset]
    have hz : ∑ i ∈ Finset.range m_x, (u₀.getD i 0) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hu0_get ⟨i, Finset.mem_range.mp hi⟩]; simp
    omega
  have h0_mem : listToFinZ m_x u₀ ∈ terminalPoints (Fin m_x) (D : ℤ) :=
    mem_terminal_of_valid m_x D hu0_sq
  have hK1 : 1 ≤ K := Finset.one_le_card.mpr ⟨_, h0_mem⟩
  have hsplit : terminalPoints (Fin m_x) (D : ℤ) =
      insert (listToFinZ m_x u₀) (termPointsAfter m_x D u₀) := by
    classical
    ext v
    simp only [termPointsAfter, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hv
      obtain ⟨hv_nn, _⟩ := mem_terminal.mp hv
      rcases lexLt_trichotomy (fun i : Fin m_x => u₀.getD i.val 0) (fun i : Fin m_x => (v i).toNat)
        with hlt | heq | hgt
      · exact Or.inr ⟨hv, hlt⟩
      · left
        funext i
        have hi := congrFun heq i
        simp only [listToFinZ, hi, Int.toNat_of_nonneg (hv_nn i)]
      · obtain ⟨k, _, hlt'⟩ := hgt
        dsimp only at hlt'
        rw [hu0_get k] at hlt'; omega
    · rintro (rfl | ⟨hv, _⟩)
      · exact h0_mem
      · exact hv
  have h0_not : listToFinZ m_x u₀ ∉ termPointsAfter m_x D u₀ := by
    classical
    simp only [termPointsAfter, Finset.mem_filter, not_and]
    intro _ hlex
    exact lexLt_irrefl (fun i : Fin m_x => u₀.getD i.val 0) (by simpa [listToFinZ] using hlex)
  have hcard : (termPointsAfter m_x D u₀).card = K - 1 := by
    have : K = (termPointsAfter m_x D u₀).card + 1 := by
      dsimp only [K]; rw [hsplit, Finset.card_insert_of_notMem h0_not]
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := termVecIter_from_spec m_x D (K - 1) u₀ hu0_len hu0_sq hcard
  have hKeq : K - 1 + 1 = K := by omega
  rw [hKeq, ← hsplit] at h5
  refine ⟨hK1, h1, h2, fun t ht => h3 t (by omega), ?_, h5⟩
  intro t₁ h1' t₂ h2' heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hlex := h4 t₁ (by omega) t₂ (by omega) hlt
    have hfn : (fun i : Fin m_x => (termVecIter m_x D u₀ t₁).getD i.val 0) =
        (fun i : Fin m_x => (termVecIter m_x D u₀ t₂).getD i.val 0) := by
      funext i
      have hi := congrFun heq i
      simp only [listToFinZ] at hi
      exact_mod_cast hi
    rw [hfn] at hlex
    exact lexLt_irrefl _ hlex
  · rfl
  · exfalso
    have hlex := h4 t₂ (by omega) t₁ (by omega) hgt
    have hfn : (fun i : Fin m_x => (termVecIter m_x D u₀ t₁).getD i.val 0) =
        (fun i : Fin m_x => (termVecIter m_x D u₀ t₂).getD i.val 0) := by
      funext i
      have hi := congrFun heq i
      simp only [listToFinZ] at hi
      exact_mod_cast hi
    rw [hfn] at hlex
    exact lexLt_irrefl _ hlex

/-- Exact sum equivalence: summing over `Fin K` via `termVecIter` equals summing over
`terminalPoints (Fin m_x) (D : ℤ)`. -/
theorem sum_terminalPoints_eq_range {M : Type*} [AddCommMonoid M]
    (m_x D : ℕ) (f : (Fin m_x → ℤ) → M) :
    ∑ v ∈ terminalPoints (Fin m_x) (D : ℤ), f v =
      ∑ t ∈ Finset.range (terminalPoints (Fin m_x) (D : ℤ)).card,
        f (listToFinZ m_x (termVecIter m_x D (List.replicate m_x 0) t)) := by
  obtain ⟨_, _, _, _, hinj, himg⟩ := termVecIter_bijection m_x D
  conv_lhs => rw [← himg]
  exact Finset.sum_image (f := f) (fun t₁ ht₁ t₂ ht₂ heq =>
    hinj t₁ (Finset.mem_range.mp ht₁) t₂ (Finset.mem_range.mp ht₂) heq)

/-- Exact cardinality bound on `terminalPoints (Fin m_x) ((m_x * W^2 : ℕ) : ℤ)` for `1 ≤ W`:
`card ≤ (32 * (2 + W))^m_x`. -/
theorem card_terminalPoints_le (m_x W : ℕ) (hW : 1 ≤ W) :
    (terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ)).card ≤ (32 * (2 + W)) ^ m_x := by
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  set c : ℝ := 1 / (W : ℝ) ^ 2
  have hc : 0 < c := by unfold c; positivity
  have hdom : ∀ x : Fin m_x → ℝ, c * ∑ i, (x i) ^ 2 ≤ c * ∑ i, (x i) ^ 2 := fun _ => le_rfl
  obtain ⟨hsum, hbd⟩ := tsum_gaussian_norm_le hc (fun x => c * ∑ i, (x i) ^ 2) (fun _ => 0) hdom
  have hterm_ge : ∀ u ∈ terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ),
      Real.exp (-Real.pi * (m_x : ℝ)) ≤
        Real.exp (-Real.pi * (c * ∑ i : Fin m_x, ((u i : ℝ) - 0) ^ 2)) := by
    intro u hu
    have hsq := (mem_terminal.mp hu).2
    have hsq_r : ∑ i : Fin m_x, (u i : ℝ) ^ 2 ≤ (m_x : ℝ) * (W : ℝ) ^ 2 := by exact_mod_cast hsq
    apply Real.exp_le_exp.mpr
    simp only [sub_zero]
    have hle : c * ∑ i : Fin m_x, (u i : ℝ) ^ 2 ≤ (m_x : ℝ) := by
      unfold c
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
    linarith
  have hsum_le : ((terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ)).card : ℝ) *
      Real.exp (-Real.pi * (m_x : ℝ)) ≤ (2 + 1 / √c) ^ m_x := by
    calc ((terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ)).card : ℝ) * Real.exp (-Real.pi * (m_x : ℝ))
        = ∑ _u ∈ terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ), Real.exp (-Real.pi * (m_x : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ),
            Real.exp (-Real.pi * (c * ∑ i : Fin m_x, ((u i : ℝ) - 0) ^ 2)) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑' u : Fin m_x → ℤ, Real.exp (-Real.pi * (c * ∑ i : Fin m_x, ((u i : ℝ) - 0) ^ 2)) :=
          hsum.sum_le_tsum _ (fun _ _ => (Real.exp_pos _).le)
      _ ≤ (2 + 1 / √c) ^ m_x := hbd
  have hsqrtc : 1 / √c = (W : ℝ) := by
    unfold c
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq hWr.le, one_div_one_div]
  rw [hsqrtc] at hsum_le
  have hexp_le : Real.exp (Real.pi * (m_x : ℝ)) ≤ (32 : ℝ) ^ m_x := by
    have h1 := DampedFilter.exp_pi_le_two_pow_five (Pf := (m_x : ℝ)) (Nat.cast_nonneg _)
    have h2 : (2 : ℝ) ^ (5 * (m_x : ℝ)) = (32 : ℝ) ^ m_x := by
      rw [show (5 * (m_x : ℝ)) = ((5 * m_x : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul]
      norm_num
    linarith
  have hcard_r : ((terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ)).card : ℝ) ≤
      (32 * (2 + (W : ℝ))) ^ m_x := by
    have hpos : 0 < Real.exp (Real.pi * (m_x : ℝ)) := Real.exp_pos _
    have hinv : Real.exp (-Real.pi * (m_x : ℝ)) * Real.exp (Real.pi * (m_x : ℝ)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc ((terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ)).card : ℝ)
        = (((terminalPoints (Fin m_x) ((m_x * W ^ 2 : ℕ) : ℤ)).card : ℝ) *
            Real.exp (-Real.pi * (m_x : ℝ))) * Real.exp (Real.pi * (m_x : ℝ)) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ (2 + (W : ℝ)) ^ m_x * (32 : ℝ) ^ m_x :=
          mul_le_mul hsum_le hexp_le hpos.le (by positivity)
      _ = (32 * (2 + (W : ℝ))) ^ m_x := by rw [← mul_pow]; ring_nf
  exact_mod_cast hcard_r

/-- `prefixSqSum` is in `BinaryPT.P` whenever `Small X k`. -/
theorem P.prefixSqSum {I : Type} {X : I → Tree} {u : I → List ℕ} {k : I → ℕ}
    (hu : P X u) (hk : P X k) (hsk : Small X k) :
    P X (fun i => ShortBoxMath.prefixSqSum (u i) (k i)) := by
  unfold ShortBoxMath.prefixSqSum
  have hmap : P X (fun i => (List.range (k i)).map fun idx => ((u i).getD idx 0) ^ 2) := by
    refine (hk.range hsk).map ?_
    intro J Y σ hσ idx _ hidx
    have hv := (hu.pull hσ).listGetD hidx (P.const Y 0)
    exact (hv.nmul hv).congr fun _ => (sq _).symm
  exact (ECSolve.Scalar.list_nsum hmap).congr fun _ => rfl

/-- `termVecNext` is in `BinaryPT.P` whenever `Small X m_x`. -/
theorem P.termVecNext {I : Type} {X : I → Tree} {m_x D : I → ℕ} {u : I → List ℕ}
    (hm : P X m_x) (hsm : Small X m_x) (hD : P X D) (hu : P X u) :
    P X (fun i => ShortBoxMath.termVecNext (m_x i) (D i) (u i)) := by
  have hfind : P X (fun i => ShortBoxMath.findIncIdx (m_x i) (D i) (u i)) := by
    unfold ShortBoxMath.findIncIdx
    have hrange := hm.range hsm
    refine hrange.foldl_of_step (P.none X (fun _ => ℕ)) ?_ ?_
    · intro J Y σ hσ j hj _ hbest hk
      have hsk : Small Y (fun t => (List.range (m_x (σ t)))[j t]'(hj t)) :=
        (hsm.pull hσ).mono fun t => by
          have hlt : j t < m_x (σ t) := by simpa using hj t
          simpa [List.getElem_range] using hlt.le
      have hpre := P.prefixSqSum (hu.pull hσ) hk hsk
      have hv := ((hu.pull hσ).listGetD hk (P.const Y 0)).succ
      have hsq : P Y (fun t => ((u (σ t)).getD ((List.range (m_x (σ t)))[j t]'(hj t)) 0 + 1) ^ 2) :=
        (hv.nmul hv).congr fun _ => (sq _).symm
      exact ((hpre.nadd hsq).nle (hD.pull hσ)).ite hk.some hbest
    · have hsW : Small X (fun i => (encode (m_x i)).width + 4) :=
        hm.width.add (Small.const X 4)
      obtain ⟨kw, hkw⟩ := hsW
      refine ⟨kw, fun i t ht => ?_⟩
      have ht_le : t ≤ m_x i := by simpa using ht
      have htake : List.take t (List.range (m_x i)) = List.range t := by
        rw [List.take_range, min_eq_left ht_le]
      rw [htake]
      set acc := (List.range t).foldl (fun (best : Option ℕ) (k : ℕ) =>
        if ShortBoxMath.prefixSqSum (u i) k + ((u i).getD k 0 + 1) ^ 2 ≤ D i then some k else best) none
      have hacc_le : ∀ k, acc = some k → k ≤ m_x i := by
        intro k hk
        have hsp := (findIncIdx_spec t (D i) (u i)).2 k hk
        omega
      have hw : (encode acc).width ≤ (encode (m_x i)).width + 4 := by
        cases ha : acc with
        | none =>
          have h0 : (encode (none : Option ℕ)).width ≤ 4 := by decide
          omega
        | some k =>
          have hk_le : k ≤ m_x i := hacc_le k ha
          have hwk : (encode k).width ≤ (encode (m_x i)).width := by
            rw [width_encode_nat, width_encode_nat]
            exact Nat.succ_le_succ (Nat.size_le_size hk_le)
          have hopt : (encode (some k : Option ℕ)).width ≤ (encode k).width + 4 := by
            have htr : (Tree.num 0).width ≤ 3 := by decide
            have hsz0 : Nat.size 0 = 0 := rfl
            change (Tree.pair (encode k) (Tree.num 0)).width ≤ (encode k).width + 4
            simp only [Tree.width, hsz0]
            omega
          omega
      exact hw.trans (hkw i)
  have hrep : P X (fun i => (false, List.replicate (m_x i) 0)) :=
    (P.const X false).pair ((hm.ofFn (f := fun _ _ => (0 : ℕ)) hsm
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by simp [List.ofFn_const])
  refine (hfind.optionElim
    (f := fun i k => (true, List.ofFn fun idx : Fin (m_x i) =>
      if idx.val < k then (u i).getD idx.val 0
      else if idx.val = k then (u i).getD k 0 + 1
      else 0))
    hrep ?_).congr fun i => by
      unfold ShortBoxMath.termVecNext
      cases ShortBoxMath.findIncIdx (m_x i) (D i) (u i) <;> rfl
  intro J Y σ hσ k hk
  refine (P.const Y true).pair ((hm.pull hσ).ofFn (hsm.pull hσ) ?_)
  intro L Z τ hτ idx hidx
  have hlt := hidx.finVal.nlt (hk.pull hτ)
  have heq := hidx.finVal.eq (hk.pull hτ)
  have hu' := hu.pull (hσ.trans hτ)
  have hv_i := hu'.listGetD hidx.finVal (P.const Z 0)
  have hv_k := (hu'.listGetD (hk.pull hτ) (P.const Z 0)).succ
  exact hlt.ite hv_i (heq.ite hv_k (P.const Z 0))

/-! ## Section 2: `ShortBoxSpec` and the Exact Recursive Path Identity -/

/-- Specification of a short-box Gaussian sum problem (Section 9.1 / Lemma 9.2):
`∑_{x : ∀ q, lo q ≤ x q < hi q} ∑'_{z : Fin s → ℤ} exp(-π (G₀(z) + G₁(x))) * ee(Q(z, x))`. -/
structure ShortBoxSpec where
  s : ℕ
  m_x : ℕ
  B₀ : ℕ
  A₀ : Matrix (Fin s) (Fin s) ℚ
  β₀ : Fin s → ℚ
  γ₀ : ℚ
  g1Diag : Fin m_x → ℚ
  g1Lin : Fin m_x → ℚ
  g1Const : ℚ
  C_zx : Matrix (Fin (s + m_x)) (Fin (s + m_x)) ℚ
  b_zx : Fin (s + m_x) → ℚ
  c_zx : ℚ
  lo : Fin m_x → ℤ
  hi : Fin m_x → ℤ
  b₀ : ℕ
  M_sb : ℕ
  shellTables : List (ℕ × List ℤ)

/-- Diagonal nonnegative Gaussian penalty on `x : Fin m_x → ℝ`. -/
noncomputable def ShortBoxSpec.g1R (spec : ShortBoxSpec) (x : Fin spec.m_x → ℝ) : ℝ :=
  (∑ q : Fin spec.m_x, ((spec.g1Diag q : ℝ) * (x q) ^ 2 + (spec.g1Lin q : ℝ) * x q)) +
    (spec.g1Const : ℝ)

/-- Concatenate `(z : Fin s → α)` and `(x : Fin m_x → α)` into `Fin (s + m_x) → α`. -/
def concatZX {s m_x : ℕ} {α : Type*} (z : Fin s → α) (x : Fin m_x → α) : Fin (s + m_x) → α :=
  fun i => if h : i.val < s then z ⟨i.val, h⟩ else x ⟨i.val - s, by omega⟩

/-- Exact target sum for `ShortBoxSpec`. -/
noncomputable def shortBoxExactSum (spec : ShortBoxSpec) : ℂ :=
  ∑ x ∈ Fintype.piFinset (fun q : Fin spec.m_x => Finset.Ico (spec.lo q) (spec.hi q)),
    ∑' z : Fin spec.s → ℤ,
      ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)) +
          spec.g1R (fun q => (x q : ℝ)))) : ℝ) : ℂ) *
        ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX z x))

/-- Recursion schedule `[(A_0, W_0), ..., (A_{ℓ-1}, W_{ℓ-1})]` for `spec`. -/
def ShortBoxSpec.sched (spec : ShortBoxSpec) : List (ℕ × ℕ) :=
  shortBoxSchedule (2 * spec.B₀)

def ShortBoxSpec.depth (spec : ShortBoxSpec) : ℕ :=
  spec.sched.length

def ShortBoxSpec.finalW (spec : ShortBoxSpec) : ℕ :=
  shortBoxFinalW (2 * spec.B₀)

def ShortBoxSpec.totalDim (spec : ShortBoxSpec) : ℕ :=
  spec.s + spec.m_x * (2 * spec.depth + 1)

theorem ShortBoxSpec.s_add_mx_le_totalDim (spec : ShortBoxSpec) :
    spec.s + spec.m_x ≤ spec.totalDim := by
  unfold ShortBoxSpec.totalDim
  have : spec.m_x ≤ spec.m_x * (2 * spec.depth + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

def ShortBoxSpec.numConstraints (spec : ShortBoxSpec) : ℕ :=
  2 * spec.depth + 2

/-- Validity predicate for `ShortBoxSpec`. -/
structure ShortBoxSpec.Valid (spec : ShortBoxSpec) : Prop where
  mx_pos : 1 ≤ spec.m_x
  B₀_pos : 1 ≤ spec.B₀
  A₀_posDef : (spec.A₀.map (Rat.cast : ℚ → ℝ)).PosDef
  G₀_nonneg : ∀ z : Fin spec.s → ℝ, 0 ≤ affineQuadR spec.A₀ spec.β₀ spec.γ₀ z
  G₀_summable : Summable (fun z : Fin spec.s → ℤ =>
    Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))))
  G₀_mass : (∑' z : Fin spec.s → ℤ,
    Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)))) ≤
      (2 : ℝ) ^ spec.b₀
  g1_diag_nonneg : ∀ q : Fin spec.m_x, 0 ≤ spec.g1Diag q
  g1_nonneg : ∀ x : Fin spec.m_x → ℝ, 0 ≤ spec.g1R x
  lo_le_hi : ∀ q : Fin spec.m_x, spec.lo q ≤ spec.hi q
  lo_bound : ∀ q : Fin spec.m_x, |spec.lo q| ≤ (spec.B₀ : ℤ)
  hi_bound : ∀ q : Fin spec.m_x, |spec.hi q| ≤ (spec.B₀ : ℤ)
  shellTables_eq : spec.shellTables =
    spec.sched.map (fun p => computeShellWeights p.1 spec.m_x)

/-- Schedule consistency properties of `shortBoxSchedule W₀`:
every entry `(A_t, W_t)` satisfies `shortBoxThresh < W_t`, `A_t = fifthRootCeil W_t`,
`W_0 = W₀`, and `W_{t+1} = shortBoxNextW W_t`. -/
theorem shortBoxScheduleAux_spec (W₀ : ℕ) :
    ∀ k : ℕ,
      let (w_end, sch) := shortBoxScheduleAux W₀ k
      (∀ t (ht : t < sch.length),
        shortBoxThresh < (sch[t]'ht).2 ∧
        (sch[t]'ht).1 = fifthRootCeil (sch[t]'ht).2 ∧
        (if hnext : t + 1 < sch.length then (sch[t + 1]'hnext).2 else w_end) =
          shortBoxNextW (sch[t]'ht).2) ∧
      (sch = [] → w_end = W₀) ∧
      (∀ hne : 0 < sch.length, (sch[0]'hne).2 = W₀) := by
  intro k
  induction k with
  | zero =>
    simp [shortBoxScheduleAux]
  | succ k ih =>
    obtain ⟨hall, hnil, hhead⟩ := ih
    set p := shortBoxScheduleAux W₀ k
    set w_end := p.1
    set sch := p.2
    change (let res := if shortBoxThresh < w_end then (shortBoxNextW w_end, sch ++ [(fifthRootCeil w_end, w_end)])
      else (w_end, sch)
      (∀ t (ht : t < res.2.length),
        shortBoxThresh < (res.2[t]'ht).2 ∧
        (res.2[t]'ht).1 = fifthRootCeil (res.2[t]'ht).2 ∧
        (if hnext : t + 1 < res.2.length then (res.2[t + 1]'hnext).2 else res.1) =
          shortBoxNextW (res.2[t]'ht).2) ∧
      (res.2 = [] → res.1 = W₀) ∧
      (∀ hne : 0 < res.2.length, (res.2[0]'hne).2 = W₀))
    by_cases hgt : shortBoxThresh < w_end
    · rw [if_pos hgt]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rw [List.length_append, List.length_singleton] at ht
        by_cases hlt : t < sch.length
        · have ht_eq : (sch ++ [(fifthRootCeil w_end, w_end)])[t]'(by simp; omega) = sch[t]'hlt :=
            List.getElem_append_left hlt
          rw [ht_eq]
          obtain ⟨h1, h2, h3⟩ := hall t hlt
          refine ⟨h1, h2, ?_⟩
          have hnext_lt : t + 1 < (sch ++ [(fifthRootCeil w_end, w_end)]).length := by simp; omega
          rw [dif_pos hnext_lt]
          by_cases hlt1 : t + 1 < sch.length
          · rw [List.getElem_append_left hlt1]
            simpa [hlt1] using h3
          · have hteq : t + 1 = sch.length := by omega
            have hget : (sch ++ [(fifthRootCeil w_end, w_end)])[t + 1]'hnext_lt =
                (fifthRootCeil w_end, w_end) := by
              rw [List.getElem_append_right (by omega)]
              simp [hteq]
            rw [hget]
            simpa [hlt1] using h3
        · have hteq : t = sch.length := by omega
          have hget : (sch ++ [(fifthRootCeil w_end, w_end)])[t]'(by simp; omega) =
              (fifthRootCeil w_end, w_end) := by
            rw [List.getElem_append_right (by omega)]
            simp [hteq]
          rw [hget]
          have hnot : ¬ (t + 1 < (sch ++ [(fifthRootCeil w_end, w_end)]).length) := by simp; omega
          rw [dif_neg hnot]
          exact ⟨hgt, rfl, rfl⟩
      · intro h; simp at h
      · intro hne
        by_cases hnil' : sch = []
        · simp only [hnil', List.nil_append, List.getElem_cons_zero]
          exact hnil hnil'
        · have hpos : 0 < sch.length := List.length_pos_iff.mpr hnil'
          have h0 : (sch ++ [(fifthRootCeil w_end, w_end)])[0]'(by simp) = sch[0]'hpos :=
            List.getElem_append_left hpos
          rw [h0]
          exact hhead hpos
    · rw [if_neg hgt]
      dsimp only
      exact ⟨hall, hnil, hhead⟩

/-- Extract `(z, x, v_t, w_t)` blocks from `X : Fin spec.totalDim → α`. -/
def extractZ {α : Type*} (spec : ShortBoxSpec) (X : Fin spec.totalDim → α) : Fin spec.s → α :=
  fun i => X ⟨i.val, by unfold ShortBoxSpec.totalDim; omega⟩

def extractX {α : Type*} (spec : ShortBoxSpec) (X : Fin spec.totalDim → α) : Fin spec.m_x → α :=
  fun q => X ⟨spec.s + q.val, by
    unfold ShortBoxSpec.totalDim
    have : spec.m_x ≤ spec.m_x * (2 * spec.depth + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega⟩

def extractV {α : Type*} (spec : ShortBoxSpec) (X : Fin spec.totalDim → α)
    (t : ℕ) (ht : t < spec.depth) : Fin spec.m_x → α :=
  fun q => X ⟨spec.s + spec.m_x * (2 * t + 1) + q.val, by
    unfold ShortBoxSpec.totalDim
    have : spec.m_x * (2 * t + 1) + q.val < spec.m_x * (2 * spec.depth + 1) := by
      have h1 : 2 * t + 2 ≤ 2 * spec.depth + 1 := by omega
      have h2 : spec.m_x * (2 * t + 1) + spec.m_x = spec.m_x * (2 * t + 2) := by ring
      have h3 : spec.m_x * (2 * t + 2) ≤ spec.m_x * (2 * spec.depth + 1) :=
        Nat.mul_le_mul_left _ h1
      omega
    omega⟩

def extractW {α : Type*} (spec : ShortBoxSpec) (X : Fin spec.totalDim → α)
    (t : ℕ) (ht : t < spec.depth) : Fin spec.m_x → α :=
  fun q => X ⟨spec.s + spec.m_x * (2 * t + 2) + q.val, by
    unfold ShortBoxSpec.totalDim
    have : spec.m_x * (2 * t + 2) + q.val < spec.m_x * (2 * spec.depth + 1) := by
      have h1 : 2 * t + 3 ≤ 2 * spec.depth + 1 := by omega
      have h2 : spec.m_x * (2 * t + 2) + spec.m_x = spec.m_x * (2 * t + 3) := by ring
      have h3 : spec.m_x * (2 * t + 3) ≤ spec.m_x * (2 * spec.depth + 1) :=
        Nat.mul_le_mul_left _ h1
      omega
    omega⟩

/-- Coordinate variable index and integer shift `(varIdx, shift)` representing `y^{(t)}_q`
for a branch `(e0Mask, branchDigits)`. -/
def yVar (s m_x : ℕ) (lo hi : Fin m_x → ℤ) (e0Mask : ℕ) (branchDigits : List ℕ) :
    ℕ → Fin m_x → ℕ × ℤ
  | 0, q =>
    let bit := (e0Mask / 2 ^ q.val) % 2 = 1
    (s + q.val, -(if bit then hi q else lo q))
  | t + 1, q =>
    if branchDigits.getD (t * m_x + q.val) 0 = 1 then
      yVar s m_x lo hi e0Mask branchDigits t q
    else
      (s + m_x * (2 * t + 1) + q.val, 0)

/-- Strictly lower-triangular index bound: `yVar ... t q` ALWAYS refers to a variable
with index `< s + m_x * (2 * t + 1)`! -/
theorem yVar_idx_lt (s m_x : ℕ) (lo hi : Fin m_x → ℤ) (e0Mask : ℕ) (branchDigits : List ℕ)
    (t : ℕ) (q : Fin m_x) :
    (yVar s m_x lo hi e0Mask branchDigits t q).1 < s + m_x * (2 * t + 1) := by
  induction t with
  | zero =>
    simp only [yVar, mul_zero, zero_add, mul_one]
    omega
  | succ t ih =>
    simp only [yVar]
    split_ifs
    · have : m_x * (2 * t + 1) ≤ m_x * (2 * (t + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have h1 : m_x * (2 * t + 1) + m_x = m_x * (2 * t + 2) := by ring
      have h2 : m_x * (2 * t + 2) ≤ m_x * (2 * (t + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      omega

theorem yVar_idx_lt_totalDim (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits : List ℕ)
    {t : ℕ} (ht : t ≤ spec.depth) (q : Fin spec.m_x) :
    (yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q).1 < spec.totalDim := by
  have h1 := yVar_idx_lt spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q
  unfold ShortBoxSpec.totalDim
  have h2 : spec.m_x * (2 * t + 1) ≤ spec.m_x * (2 * spec.depth + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Evaluate `y^{(t)}_q` on `X : Fin spec.totalDim → ℤ`. -/
def evalY (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits : List ℕ)
    {t : ℕ} (ht : t ≤ spec.depth) (X : Fin spec.totalDim → ℤ) (q : Fin spec.m_x) : ℤ :=
  let yv := yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q
  X ⟨yv.1, yVar_idx_lt_totalDim spec e0Mask branchDigits ht q⟩ + yv.2

/-- Parity of the branch sign `(-1)^(|e0| + ∑_t |J_t|)`. -/
def sbSignParity (m_x ℓ : ℕ) (e0Mask : ℕ) (branchDigits : List ℕ) : ℕ :=
  ((List.range m_x).map fun q => (e0Mask / 2 ^ q) % 2).sum +
  ((List.range (ℓ * m_x)).map fun idx => if branchDigits.getD idx 0 = 2 then 1 else 0).sum

def sbSignZ (m_x ℓ : ℕ) (e0Mask : ℕ) (branchDigits : List ℕ) : ℤ :=
  if sbSignParity m_x ℓ e0Mask branchDigits % 2 = 0 then 1 else -1

/-- Cutoff list `[m_0, H_0, B_0*H_0, ..., H_{ℓ-1}, B_{ℓ-1}*H_{ℓ-1}, 0]` of length `2*ℓ + 2`. -/
def sbCutoffs (spec : ShortBoxSpec) : List ℕ :=
  let m₀ := spec.m_x * spec.B₀ ^ 2
  let mid := spec.sched.flatMap fun (A_t, _) =>
    let B_t := A_t ^ 2 + 1
    let H_t := shellCutoff A_t spec.m_x
    [H_t, B_t * H_t]
  m₀ :: (mid ++ [0])

theorem sbCutoffs_length (spec : ShortBoxSpec) :
    (sbCutoffs spec).length = spec.numConstraints := by
  unfold sbCutoffs ShortBoxSpec.numConstraints ShortBoxSpec.depth
  have hmid : (spec.sched.flatMap fun (A_t, _) =>
      [shellCutoff A_t spec.m_x, (A_t ^ 2 + 1) * shellCutoff A_t spec.m_x]).length =
      2 * spec.sched.length := by
    induction spec.sched with
    | nil => simp
    | cons p tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  rw [List.length_cons, List.length_append, List.length_singleton]
  change (spec.sched.flatMap fun (A_t, _) =>
      [shellCutoff A_t spec.m_x, (A_t ^ 2 + 1) * shellCutoff A_t spec.m_x]).length + 1 + 1 =
    2 * spec.sched.length + 2
  rw [hmid]

/-- Helper to index `sbCutoffs spec` explicitly. -/
def sbCutoffAt (spec : ShortBoxSpec) (j : Fin spec.numConstraints) : ℕ :=
  (sbCutoffs spec).getD j.val 0

/-- Table weights list corresponding to `sbCutoffs spec`:
- `j = 0` (`J_init`): all `1`s of length `m_0 + 1`
- `j = 2*t + 1` (`J_{shell,t}`): `(spec.shellTables[t]).2`
- `j = 2*t + 2` (`J_{win,t}`): all `1`s of length `B_t * H_t + 1`
- `j = 2*ℓ + 1` (`J_term`): `[1]` (length `1`). -/
def sbWeightTables (spec : ShortBoxSpec) : List (List ℤ) :=
  let m₀ := spec.m_x * spec.B₀ ^ 2
  let mid := (List.range spec.depth).flatMap fun t =>
    let A_t := (spec.sched.getD t (0, 0)).1
    let B_t := A_t ^ 2 + 1
    let H_t := shellCutoff A_t spec.m_x
    let c_t := (spec.shellTables.getD t (1, [])).2
    [c_t, List.replicate (B_t * H_t + 1) (1 : ℤ)]
  List.replicate (m₀ + 1) (1 : ℤ) :: (mid ++ [[(1 : ℤ)]])

theorem sbWeightTables_length (spec : ShortBoxSpec) :
    (sbWeightTables spec).length = spec.numConstraints := by
  unfold sbWeightTables ShortBoxSpec.numConstraints
  have hmid : ∀ n, ((List.range n).flatMap fun t =>
      let A_t := (spec.sched.getD t (0, 0)).1
      let B_t := A_t ^ 2 + 1
      let H_t := shellCutoff A_t spec.m_x
      let c_t := (spec.shellTables.getD t (1, [])).2
      [c_t, List.replicate (B_t * H_t + 1) (1 : ℤ)]).length = 2 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp; omega
  rw [List.length_cons, List.length_append, List.length_singleton, hmid spec.depth]

/-- Product of shell denominators `∏_t D_t`. -/
def sbDenProd (spec : ShortBoxSpec) : ℕ :=
  (spec.shellTables.map Prod.fst).prod

theorem sbDenProd_pos {spec : ShortBoxSpec} (hv : spec.Valid) :
    0 < sbDenProd spec := by
  unfold sbDenProd
  rw [hv.shellTables_eq, List.map_map]
  suffices ∀ l : List (ℕ × ℕ), 0 < (l.map (fun p => (computeShellWeights p.1 spec.m_x).1)).prod from
    this spec.sched
  intro l
  induction l with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (computeShellWeights_den_pos p.1 spec.m_x) ih

/-- Evaluate the `j`-th nonnegative integer quadratic constraint `J_j(X)` for branch
`(e0Mask, branchDigits, termVec)` at lattice vector `X : Fin spec.totalDim → ℤ`. -/
def sbEvalJ (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) (j : Fin spec.numConstraints) : ℕ :=
  if j.val = 0 then
    ∑ q : Fin spec.m_x, ((extractX spec X q) ^ 2).natAbs
  else if j.val = 2 * spec.depth + 1 then
    ∑ q : Fin spec.m_x, ((evalY spec e0Mask branchDigits le_rfl X q - (termVec.getD q.val 0 : ℤ)) ^ 2).natAbs
  else
    let t := (j.val - 1) / 2
    if ht : t < spec.depth then
      let A_t : ℕ := (spec.sched.getD t (0, 0)).1
      let B_t : ℕ := A_t ^ 2 + 1
      if (j.val - 1) % 2 = 0 then
        -- Shell constraint `J_{shell,t}`:
        ∑ q : Fin spec.m_x,
          (((evalY spec e0Mask branchDigits ht.le X q -
              (B_t : ℤ) * extractV spec X t ht q -
              (A_t : ℤ) * extractW spec X t ht q) ^ 2 +
            (extractW spec X t ht q) ^ 2)).natAbs
      else
        -- Window constraint `J_{win,t}` over `q ∈ I_t` (`digit ≠ 0`):
        ∑ q : Fin spec.m_x,
          if branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0 then
            ((evalY spec e0Mask branchDigits ht.le X q) ^ 2).natAbs
          else 0
    else 0

/-- Helper: integer cast of `sbEvalJ` is the exact sum of squares in `ℤ`. -/
theorem sbEvalJ_cast_zero (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) :
    (sbEvalJ spec e0Mask branchDigits termVec X ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℤ) =
      ∑ q : Fin spec.m_x, (extractX spec X q) ^ 2 := by
  simp only [sbEvalJ, ite_true, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => Int.natAbs_of_nonneg (sq_nonneg _)

theorem sbEvalJ_cast_shell (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) (t : ℕ) (ht : t < spec.depth) :
    let A_t : ℕ := (spec.sched.getD t (0, 0)).1
    let B_t : ℕ := A_t ^ 2 + 1
    (sbEvalJ spec e0Mask branchDigits termVec X
        ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℤ) =
      ∑ q : Fin spec.m_x,
        ((evalY spec e0Mask branchDigits ht.le X q -
            (B_t : ℤ) * extractV spec X t ht q -
            (A_t : ℤ) * extractW spec X t ht q) ^ 2 +
          (extractW spec X t ht q) ^ 2) := by
  intro A_t B_t
  have h1 : (2 * t + 1) ≠ 0 := by omega
  have h2 : (2 * t + 1) ≠ 2 * spec.depth + 1 := by omega
  have hdiv : (2 * t + 1 - 1) / 2 = t := by omega
  have hmod : (2 * t + 1 - 1) % 2 = 0 := by omega
  simp only [sbEvalJ, h1, h2, ite_false, hdiv, ht, dite_true, hmod, ite_true, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => Int.natAbs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem sbEvalJ_cast_win (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) (t : ℕ) (ht : t < spec.depth) :
    (sbEvalJ spec e0Mask branchDigits termVec X
        ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℤ) =
      ∑ q : Fin spec.m_x,
        if branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0 then
          (evalY spec e0Mask branchDigits ht.le X q) ^ 2
        else 0 := by
  have h1 : (2 * t + 2) ≠ 0 := by omega
  have h2 : (2 * t + 2) ≠ 2 * spec.depth + 1 := by omega
  have hdiv : (2 * t + 2 - 1) / 2 = t := by omega
  have hmod : (2 * t + 2 - 1) % 2 ≠ 0 := by omega
  simp only [sbEvalJ, h1, h2, ite_false, hdiv, ht, dite_true, hmod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => by
    split_ifs
    · exact Int.natAbs_of_nonneg (sq_nonneg _)
    · rfl

theorem sbEvalJ_cast_term (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) :
    (sbEvalJ spec e0Mask branchDigits termVec X
        ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℤ) =
      ∑ q : Fin spec.m_x,
        (evalY spec e0Mask branchDigits le_rfl X q - (termVec.getD q.val 0 : ℤ)) ^ 2 := by
  have h1 : (2 * spec.depth + 1) ≠ 0 := by omega
  simp only [sbEvalJ, h1, ite_false, ite_true, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => Int.natAbs_of_nonneg (sq_nonneg _)

/-- Exact lookup lemmas for `sbCutoffs` and `sbWeightTables`. -/
theorem sbCutoffAt_zero (spec : ShortBoxSpec) :
    sbCutoffAt spec ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ = spec.m_x * spec.B₀ ^ 2 := by
  simp [sbCutoffAt, sbCutoffs]

private lemma flatMap_pair_getD {α β : Type*} (l : List α) (f g : α → β) (d : β) (k : ℕ) :
    (l.flatMap fun x => [f x, g x]).getD k d =
      if hk : k / 2 < l.length then
        if k % 2 = 0 then f (l[k / 2]'hk) else g (l[k / 2]'hk)
      else d := by
  induction l generalizing k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    cases k with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero => simp
      | succ k'' =>
        simp only [List.getD_cons_succ, List.length_cons]
        rw [ih k'']
        have hd : (k'' + 2) / 2 = k'' / 2 + 1 := by omega
        have hm : (k'' + 2) % 2 = k'' % 2 := by omega
        rw [hd, hm]
        by_cases hlt : k'' / 2 < tl.length
        · rw [dif_pos hlt, dif_pos (by omega)]
          simp
        · rw [dif_neg hlt, dif_neg (by omega)]

theorem sbCutoffAt_shell (spec : ShortBoxSpec) (t : ℕ) (ht : t < spec.depth) :
    sbCutoffAt spec ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ =
      shellCutoff (spec.sched.getD t (0, 0)).1 spec.m_x := by
  unfold sbCutoffAt sbCutoffs
  simp only [List.getD_cons_succ]
  set mid := spec.sched.flatMap fun (A_t, _) =>
    [shellCutoff A_t spec.m_x, (A_t ^ 2 + 1) * shellCutoff A_t spec.m_x]
  have hmid_len : mid.length = 2 * spec.depth := by
    unfold mid ShortBoxSpec.depth
    induction spec.sched with
    | nil => simp
    | cons p tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  have hlt : 2 * t < mid.length := by omega
  have hlt_app : 2 * t < (mid ++ [0]).length := by rw [List.length_append]; omega
  change (mid ++ [0]).getD (2 * t) 0 = _
  rw [List.getD_eq_getElem _ _ hlt_app, List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt]
  have hf := flatMap_pair_getD spec.sched
    (fun p => shellCutoff p.1 spec.m_x) (fun p => (p.1 ^ 2 + 1) * shellCutoff p.1 spec.m_x) 0 (2 * t)
  change (spec.sched.flatMap fun p => [shellCutoff p.1 spec.m_x, (p.1 ^ 2 + 1) * shellCutoff p.1 spec.m_x]).getD (2 * t) 0 = _
  rw [hf]
  have hd : 2 * t / 2 = t := by omega
  have hm : 2 * t % 2 = 0 := by omega
  have hget_sched : spec.sched.getD t (0, 0) = spec.sched[t]'ht := List.getD_eq_getElem _ _ ht
  rw [hd, hm, dif_pos (show t < spec.sched.length from ht), if_pos rfl, hget_sched]
  rfl

theorem sbCutoffAt_win (spec : ShortBoxSpec) (t : ℕ) (ht : t < spec.depth) :
    let A_t := (spec.sched.getD t (0, 0)).1
    sbCutoffAt spec ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩ =
      (A_t ^ 2 + 1) * shellCutoff A_t spec.m_x := by
  intro A_t
  unfold sbCutoffAt sbCutoffs
  simp only [List.getD_cons_succ]
  set mid := spec.sched.flatMap fun (A_t, _) =>
    [shellCutoff A_t spec.m_x, (A_t ^ 2 + 1) * shellCutoff A_t spec.m_x]
  have hmid_len : mid.length = 2 * spec.depth := by
    unfold mid ShortBoxSpec.depth
    induction spec.sched with
    | nil => simp
    | cons p tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  have hlt : 2 * t + 1 < mid.length := by omega
  have hlt_app : 2 * t + 1 < (mid ++ [0]).length := by rw [List.length_append]; omega
  change (mid ++ [0]).getD (2 * t + 1) 0 = _
  rw [List.getD_eq_getElem _ _ hlt_app, List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt]
  have hf := flatMap_pair_getD spec.sched
    (fun p => shellCutoff p.1 spec.m_x) (fun p => (p.1 ^ 2 + 1) * shellCutoff p.1 spec.m_x) 0 (2 * t + 1)
  change (spec.sched.flatMap fun p => [shellCutoff p.1 spec.m_x, (p.1 ^ 2 + 1) * shellCutoff p.1 spec.m_x]).getD (2 * t + 1) 0 = _
  rw [hf]
  have hd : (2 * t + 1) / 2 = t := by omega
  have hm : (2 * t + 1) % 2 ≠ 0 := by omega
  have hget_sched : spec.sched.getD t (0, 0) = spec.sched[t]'ht := List.getD_eq_getElem _ _ ht
  rw [hd, dif_pos (show t < spec.sched.length from ht), if_neg hm]
  dsimp only [A_t]; rw [hget_sched]; rfl

theorem sbCutoffAt_term (spec : ShortBoxSpec) :
    sbCutoffAt spec ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ = 0 := by
  unfold sbCutoffAt sbCutoffs
  simp only [List.getD_cons_succ]
  set mid := spec.sched.flatMap fun (A_t, _) =>
    [shellCutoff A_t spec.m_x, (A_t ^ 2 + 1) * shellCutoff A_t spec.m_x]
  have hmid_len : mid.length = 2 * spec.depth := by
    unfold mid ShortBoxSpec.depth
    induction spec.sched with
    | nil => simp
    | cons p tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hmid_len]; simp)]
  rw [List.getElem_append_right (by omega)]
  simp [hmid_len]

theorem sbWeightTables_getD_zero (spec : ShortBoxSpec) :
    (sbWeightTables spec).getD 0 [] = List.replicate (spec.m_x * spec.B₀ ^ 2 + 1) (1 : ℤ) := by
  simp [sbWeightTables]

theorem sbWeightTables_getD_shell (spec : ShortBoxSpec) (t : ℕ) (ht : t < spec.depth) :
    (sbWeightTables spec).getD (2 * t + 1) [] = (spec.shellTables.getD t (1, [])).2 := by
  unfold sbWeightTables
  simp only [List.getD_cons_succ]
  set f1 : ℕ → List ℤ := fun t => (spec.shellTables.getD t (1, [])).2
  set f2 : ℕ → List ℤ := fun t =>
    let A_t := (spec.sched.getD t (0, 0)).1
    List.replicate ((A_t ^ 2 + 1) * shellCutoff A_t spec.m_x + 1) (1 : ℤ)
  set mid := (List.range spec.depth).flatMap fun t => [f1 t, f2 t]
  have hmid_len : mid.length = 2 * spec.depth := by
    unfold mid
    have : ∀ n, ((List.range n).flatMap fun t => [f1 t, f2 t]).length = 2 * n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
    exact this spec.depth
  have hlt : 2 * t < mid.length := by omega
  change (mid ++ [[(1 : ℤ)]]).getD (2 * t) [] = f1 t
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hlt, ← List.getD_eq_getElem _ [] hlt]
  have hf := flatMap_pair_getD (List.range spec.depth) f1 f2 [] (2 * t)
  rw [hf]
  have hd : 2 * t / 2 = t := by omega
  have hm : 2 * t % 2 = 0 := by omega
  have hrl : (List.range spec.depth).length = spec.depth := List.length_range
  rw [hd, hm, dif_pos (by omega), if_pos rfl, List.getElem_range]

theorem sbWeightTables_getD_win (spec : ShortBoxSpec) (t : ℕ) (ht : t < spec.depth) :
    let A_t := (spec.sched.getD t (0, 0)).1
    (sbWeightTables spec).getD (2 * t + 2) [] =
      List.replicate ((A_t ^ 2 + 1) * shellCutoff A_t spec.m_x + 1) (1 : ℤ) := by
  intro A_t
  unfold sbWeightTables
  simp only [List.getD_cons_succ]
  set f1 : ℕ → List ℤ := fun t => (spec.shellTables.getD t (1, [])).2
  set f2 : ℕ → List ℤ := fun t =>
    let A_t := (spec.sched.getD t (0, 0)).1
    List.replicate ((A_t ^ 2 + 1) * shellCutoff A_t spec.m_x + 1) (1 : ℤ)
  set mid := (List.range spec.depth).flatMap fun t => [f1 t, f2 t]
  have hmid_len : mid.length = 2 * spec.depth := by
    unfold mid
    have : ∀ n, ((List.range n).flatMap fun t => [f1 t, f2 t]).length = 2 * n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
    exact this spec.depth
  have hlt : 2 * t + 1 < mid.length := by omega
  change (mid ++ [[(1 : ℤ)]]).getD (2 * t + 1) [] = f2 t
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hlt, ← List.getD_eq_getElem _ [] hlt]
  have hf := flatMap_pair_getD (List.range spec.depth) f1 f2 [] (2 * t + 1)
  rw [hf]
  have hd : (2 * t + 1) / 2 = t := by omega
  have hm : (2 * t + 1) % 2 ≠ 0 := by omega
  have hrl : (List.range spec.depth).length = spec.depth := List.length_range
  rw [hd, dif_pos (by omega), if_neg hm, List.getElem_range]

theorem sbWeightTables_getD_term (spec : ShortBoxSpec) :
    (sbWeightTables spec).getD (2 * spec.depth + 1) [] = [(1 : ℤ)] := by
  unfold sbWeightTables
  simp only [List.getD_cons_succ]
  set f1 : ℕ → List ℤ := fun t => (spec.shellTables.getD t (1, [])).2
  set f2 : ℕ → List ℤ := fun t =>
    let A_t := (spec.sched.getD t (0, 0)).1
    List.replicate ((A_t ^ 2 + 1) * shellCutoff A_t spec.m_x + 1) (1 : ℤ)
  set mid := (List.range spec.depth).flatMap fun t => [f1 t, f2 t]
  have hmid_len : mid.length = 2 * spec.depth := by
    unfold mid
    have : ∀ n, ((List.range n).flatMap fun t => [f1 t, f2 t]).length = 2 * n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
    exact this spec.depth
  change (mid ++ [[(1 : ℤ)]]).getD (2 * spec.depth) [] = [(1 : ℤ)]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hmid_len]; simp)]
  rw [List.getElem_append_right (by omega)]
  simp [hmid_len]

/-- Single-layer shell-lifting identity: for any `y : Fin m_x → ℤ` and `A : ℕ` with `B = A^2 + 1`,
`H = shellCutoff A m_x`, `(D_w, c_int) = computeShellWeights A m_x`, summing over all
`(v, w) : (Fin m_x → ℤ) × (Fin m_x → ℤ)` with `J_shell(y, v, w) ≤ H` of `c_int[J_shell]`
equals `D_w` (and has finite support in `(v, w)`). -/
noncomputable def shellSupportBox (m_x A H : ℕ) (y : Fin m_x → ℤ) :
    Finset ((Fin m_x → ℤ) × (Fin m_x → ℤ)) :=
  let ymax := (Finset.univ.sup fun q : Fin m_x => (y q).natAbs) + (A + 1) * (H + 1) + 1
  Fintype.piFinset (fun _ : Fin m_x => Finset.Icc (-(ymax : ℤ)) (ymax : ℤ)) ×ˢ
  Fintype.piFinset (fun _ : Fin m_x => Finset.Icc (-(H : ℤ)) (H : ℤ))

theorem mem_shellSupportBox_of_le (m_x A H : ℕ) (y v w : Fin m_x → ℤ)
    (hle : ∑ q : Fin m_x, ((y q - ((A ^ 2 + 1 : ℕ) : ℤ) * v q - (A : ℤ) * w q) ^ 2 + (w q) ^ 2) ≤ (H : ℤ)) :
    (v, w) ∈ shellSupportBox m_x A H y := by
  unfold shellSupportBox
  rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  have hsingle : ∀ q : Fin m_x,
      (y q - ((A ^ 2 + 1 : ℕ) : ℤ) * v q - (A : ℤ) * w q) ^ 2 + (w q) ^ 2 ≤ (H : ℤ) := fun q =>
    (Finset.single_le_sum (f := fun i => (y i - ((A ^ 2 + 1 : ℕ) : ℤ) * v i - (A : ℤ) * w i) ^ 2 + (w i) ^ 2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ q)).trans hle
  have hw_abs : ∀ q : Fin m_x, |w q| ≤ (H : ℤ) := fun q => by
    have hsq : (w q) ^ 2 ≤ (H : ℤ) := by linarith [hsingle q, sq_nonneg (y q - ((A ^ 2 + 1 : ℕ) : ℤ) * v q - (A : ℤ) * w q)]
    have hab : |w q| ≤ |w q| ^ 2 := by
      by_cases h0 : w q = 0
      · simp [h0]
      · have h1 : (1 : ℤ) ≤ |w q| := Int.one_le_abs h0
        nlinarith
    rw [sq_abs] at hab
    omega
  constructor
  · intro q
    rw [Finset.mem_Icc, ← abs_le]
    have hr_sq : (y q - ((A ^ 2 + 1 : ℕ) : ℤ) * v q - (A : ℤ) * w q) ^ 2 ≤ (H : ℤ) := by
      linarith [hsingle q, sq_nonneg (w q)]
    set r := y q - ((A ^ 2 + 1 : ℕ) : ℤ) * v q - (A : ℤ) * w q
    have hr_abs : |r| ≤ (H : ℤ) := by
      have hab : |r| ≤ |r| ^ 2 := by
        by_cases h0 : r = 0
        · simp [h0]
        · have h1 : (1 : ℤ) ≤ |r| := Int.one_le_abs h0
          nlinarith
      rw [sq_abs] at hab; omega
    have hBv : |((A ^ 2 + 1 : ℕ) : ℤ) * v q| = |y q - (A : ℤ) * w q - r| := by
      congr 1; dsimp only [r]; ring
    have hB1 : (1 : ℤ) ≤ ((A ^ 2 + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ A ^ 2 + 1)
    have hv_le : |v q| ≤ |((A ^ 2 + 1 : ℕ) : ℤ) * v q| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((A ^ 2 + 1 : ℕ) : ℤ))]
      nlinarith [abs_nonneg (v q)]
    have hy_le : |y q| ≤ ((Finset.univ.sup fun i : Fin m_x => (y i).natAbs : ℕ) : ℤ) := by
      have hsup : (y q).natAbs ≤ Finset.univ.sup fun i : Fin m_x => (y i).natAbs :=
        Finset.le_sup (f := fun i : Fin m_x => (y i).natAbs) (Finset.mem_univ q)
      rw [← Int.natCast_natAbs]; exact_mod_cast hsup
    have htri1 : |y q - (A : ℤ) * w q - r| ≤ |y q| + |(A : ℤ) * w q| + |r| := by
      have h1 := abs_sub (y q - (A : ℤ) * w q) r
      have h2 := abs_sub (y q) ((A : ℤ) * w q)
      linarith
    have hAw : |(A : ℤ) * w q| ≤ (A : ℤ) * (H : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg A)]
      exact mul_le_mul_of_nonneg_left (hw_abs q) (Int.natCast_nonneg A)
    have htot : |v q| ≤ ((Finset.univ.sup fun i : Fin m_x => (y i).natAbs : ℕ) : ℤ) +
        (A : ℤ) * (H : ℤ) + (H : ℤ) := by linarith
    push_cast
    nlinarith [Int.natCast_nonneg A, Int.natCast_nonneg H]
  · intro q
    rw [Finset.mem_Icc, ← abs_le]
    exact hw_abs q

/-- Exact single-layer shell weight identity in `ℤ` over `shellSupportBox`. -/
theorem shell_lift_identity_int (m_x A : ℕ) (y : Fin m_x → ℤ) :
    let H := shellCutoff A m_x
    let res := computeShellWeights A m_x
    let B : ℤ := ((A ^ 2 + 1 : ℕ) : ℤ)
    ∑ vw ∈ shellSupportBox m_x A H y,
      (let J := ∑ q : Fin m_x, ((y q - B * vw.1 q - (A : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)
       if J ≤ (H : ℤ) then res.2.getD J.natAbs 0 else 0) = (res.1 : ℤ) := by
  intro H res B
  set z_y : Fin m_x → ZMod (A ^ 2 + 1) := fun q => (y q : ZMod (A ^ 2 + 1))
  have hcorr := computeShellWeights_correct A m_x z_y
  dsimp only at hcorr
  -- Partition `shellSupportBox` by the value `j : Fin (H + 1)` of `J`:
  let Jfn : (Fin m_x → ℤ) × (Fin m_x → ℤ) → ℤ := fun vw =>
    ∑ q : Fin m_x, ((y q - B * vw.1 q - (A : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)
  have hJnn : ∀ vw, 0 ≤ Jfn vw := fun vw =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Rewrite LHS by grouping over `j : Fin (H + 1)`:
  have hlhs :
      ∑ vw ∈ shellSupportBox m_x A H y, (if Jfn vw ≤ (H : ℤ) then res.2.getD (Jfn vw).natAbs 0 else 0) =
      ∑ j : Fin (H + 1),
        (res.2.getD j.val 0) * ((shellSupportBox m_x A H y).filter (fun vw => Jfn vw = (j.val : ℤ))).card := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun vw =>
        if hle : Jfn vw ≤ (H : ℤ) then (⟨(Jfn vw).natAbs, by have := hJnn vw; omega⟩ : Fin (H + 1))
        else ⟨0, Nat.succ_pos H⟩)
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt : ((shellSupportBox m_x A H y).filter (fun vw => Jfn vw ≤ (H : ℤ))).filter
        (fun vw => (if hle : Jfn vw ≤ (H : ℤ) then
          (⟨(Jfn vw).natAbs, by have := hJnn vw; omega⟩ : Fin (H + 1)) else ⟨0, Nat.succ_pos H⟩) = j) =
        (shellSupportBox m_x A H y).filter (fun vw => Jfn vw = (j.val : ℤ)) := by
      ext vw
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmem, hle⟩, hEq⟩
        rw [dif_pos hle] at hEq
        have hval : (Jfn vw).natAbs = j.val := congrArg Fin.val hEq
        have h0 := hJnn vw
        exact ⟨hmem, by omega⟩
      · rintro ⟨hmem, hEq⟩
        have hle : Jfn vw ≤ (H : ℤ) := by
          have hj : j.val ≤ H := Nat.lt_succ_iff.mp j.isLt
          omega
        refine ⟨⟨hmem, hle⟩, ?_⟩
        rw [dif_pos hle]
        exact Fin.ext (by dsimp only; rw [hEq, Int.natAbs_natCast])
    rw [hfilt]
    have hconst : ∀ vw ∈ (shellSupportBox m_x A H y).filter (fun vw => Jfn vw = (j.val : ℤ)),
        res.2.getD (Jfn vw).natAbs 0 = res.2.getD j.val 0 := fun vw hvw => by
      have heq := (Finset.mem_filter.mp hvw).2
      rw [heq, Int.natAbs_natCast]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bijection between `{vw ∈ shellSupportBox | Jfn vw = j}` and `Sqrt12.Theta.shellSet A m_x z_y j.val`:
  have hcard : ∀ j : Fin (H + 1),
      ((shellSupportBox m_x A H y).filter (fun vw => Jfn vw = (j.val : ℤ))).card =
        (Sqrt12.Theta.shellSet A m_x z_y j.val).card := by
    intro j
    refine Finset.card_bij (fun vw _ => (fun q => y q - B * vw.1 q - (A : ℤ) * vw.2 q, vw.2)) ?_ ?_ ?_
    · intro vw hvw
      obtain ⟨_, hJeq⟩ := Finset.mem_filter.mp hvw
      rw [ModularShell.mem_shellSet_iff]
      refine ⟨fun q => ?_, hJeq⟩
      have hcon : ((y q - B * vw.1 q - (A : ℤ) * vw.2 q) + (A : ℤ) * vw.2 q : ℤ) =
          y q - ((A ^ 2 + 1 : ℕ) : ℤ) * vw.1 q := by dsimp only [B]; ring
      rw [hcon]
      have h0 : (((A ^ 2 + 1 : ℕ) : ℤ) : ZMod (A ^ 2 + 1)) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_self]
      push_cast [z_y]
      rw [show ((A : ZMod (A ^ 2 + 1)) ^ 2 + 1) = (((A ^ 2 + 1 : ℕ) : ℤ) : ZMod (A ^ 2 + 1)) by push_cast; ring, h0, zero_mul, sub_zero]
    · intro vw₁ _ vw₂ _ hEq
      have hw_eq : vw₁.2 = vw₂.2 := (Prod.mk.inj hEq).2
      have hr_eq : (fun q => y q - B * vw₁.1 q - (A : ℤ) * vw₁.2 q) =
          (fun q => y q - B * vw₂.1 q - (A : ℤ) * vw₂.2 q) := (Prod.mk.inj hEq).1
      have hBne : B ≠ 0 := by dsimp only [B]; positivity
      have hv_eq : vw₁.1 = vw₂.1 := by
        funext q
        have hq := congrFun hr_eq q
        rw [hw_eq] at hq
        apply mul_left_cancel₀ hBne
        linarith
      exact Prod.ext hv_eq hw_eq
    · intro rs hrs
      rw [ModularShell.mem_shellSet_iff] at hrs
      obtain ⟨hmod, hsq⟩ := hrs
      have hmod' : ∀ q, rs.1 q + (A : ℤ) * rs.2 q ≡ y q [ZMOD B] := fun q => by
        rw [Int.modEq_iff_dvd]
        have h0 : (((y q - (rs.1 q + (A : ℤ) * rs.2 q) : ℤ)) : ZMod (A ^ 2 + 1)) = 0 := by
          push_cast
          have hq := hmod q
          dsimp only [z_y] at hq
          push_cast at hq
          rw [hq, sub_self]
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        simpa [B, Int.dvd_neg] using h0
      have hBne : B ≠ 0 := by dsimp only [B]; positivity
      obtain ⟨v, hv, _⟩ := (congruence_lift hBne y rs.1 rs.2).mp hmod'
      have hJeq : Jfn (v, rs.2) = (j.val : ℤ) := by
        dsimp only [Jfn]
        have : ∀ q, y q - B * v q - (A : ℤ) * rs.2 q = rs.1 q := fun q => (hv q).symm
        simp_rw [this]
        exact hsq
      have hmem : (v, rs.2) ∈ shellSupportBox m_x A H y :=
        mem_shellSupportBox_of_le m_x A H y v rs.2 (by
          change Jfn (v, rs.2) ≤ (H : ℤ)
          rw [hJeq]; exact_mod_cast (by omega : j.val ≤ H))
      refine ⟨(v, rs.2), Finset.mem_filter.mpr ⟨hmem, hJeq⟩, ?_⟩
      exact Prod.ext (funext fun q => (hv q).symm) rfl
  -- Now cast `hcorr` from `ℚ` to `ℤ`:
  have hcast_q : ((∑ j : Fin (H + 1),
      (res.2.getD j.val 0) * ((shellSupportBox m_x A H y).filter (fun vw => Jfn vw = (j.val : ℤ))).card : ℤ) : ℚ) =
      (res.1 : ℚ) := by
    rw [← hcorr]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcard j, ModularShell.shellCount_eq_card]
    congr 1
    have hlt : j.val < res.2.length := by
      have := computeShellWeights_length A m_x
      dsimp only [res, H] at this ⊢; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getD_eq_getElem _ _ hlt]
  rw [hlhs]
  exact_mod_cast hcast_q

/-- Exact `ℤ`-valued product of `exactAxis` across all constraints `j : Fin spec.numConstraints`. -/
def sbExactProdZ (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) : ℤ :=
  ∏ j : Fin spec.numConstraints,
    let J := sbEvalJ spec e0Mask branchDigits termVec X j
    let m := sbCutoffAt spec j
    if J ≤ m then ((sbWeightTables spec).getD j.val []).getD J 0 else 0

theorem sbExactProdZ_cast (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℤ) :
    (sbExactProdZ spec e0Mask branchDigits termVec X : ℝ) =
      DampedFilter.exactProd (sbCutoffAt spec)
        (fun j n => (((sbWeightTables spec).getD j.val []).getD n 0 : ℝ))
        (sbEvalJ spec e0Mask branchDigits termVec X) := by
  unfold sbExactProdZ DampedFilter.exactProd DampedFilter.exactAxis
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Helper: branch digits as a `Finset (List ℕ)` of all base-3 lists of length `ℓ * m_x`. -/
def allBranchDigits (ℓ m_x : ℕ) : Finset (List ℕ) :=
  (Finset.range (3 ^ (ℓ * m_x))).image (odometerDecode (List.replicate (ℓ * m_x) 3))

/-- Helper: recursive layer evaluation for `shortBox_pointwise_identity`. -/
private noncomputable def sbLayerSum (spec : ShortBoxSpec) :
    ∀ (k : ℕ) (_hk : k ≤ spec.depth) (_y : Fin spec.m_x → ℤ), ℂ
  | 0, _, y =>
    ∑ u ∈ terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ),
      if (∑ q : Fin spec.m_x, (y q - u q) ^ 2) ≤ 0 then (1 : ℂ) else 0
  | k + 1, hk, y =>
    let t := spec.depth - (k + 1)
    let A_t := (spec.sched.getD t (0, 0)).1
    let B_t : ℤ := ((A_t ^ 2 + 1 : ℕ) : ℤ)
    let H_t := shellCutoff A_t spec.m_x
    let c_t := (spec.shellTables.getD t (1, [])).2
    ∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
      ∑ J ∈ I.powerset,
        ((-1 : ℂ) ^ J.card) *
          ∑ vw ∈ shellSupportBox spec.m_x A_t H_t y,
            let J_sh := ∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)
            let J_win := ∑ q ∈ I, (y q) ^ 2
            (if J_sh ≤ (H_t : ℤ) then ((c_t.getD J_sh.natAbs 0 : ℤ) : ℂ) else 0) *
            (if J_win ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0) *
            sbLayerSum spec k (by omega) (select I J y vw.1)

/-- Helper: bit extraction from a binary subset sum `∑ r ∈ J, 2 ^ r.val`. -/
private lemma bit_sum_pow_two {m : ℕ} (J : Finset (Fin m)) (q : Fin m) :
    ((∑ r ∈ J, 2 ^ r.val) / 2 ^ q.val) % 2 = if q ∈ J then 1 else 0 := by
  have hlo : ∑ r ∈ J.filter (fun r => r.val < q.val), 2 ^ r.val < 2 ^ q.val := by
    calc ∑ r ∈ J.filter (fun r => r.val < q.val), 2 ^ r.val
        ≤ ∑ r ∈ Finset.range q.val, 2 ^ r := by
          have hsub : (J.filter (fun r => r.val < q.val)).image Fin.val ⊆ Finset.range q.val := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          rw [← Finset.sum_image (f := fun n => 2 ^ n) (g := Fin.val) (fun a _ b _ h => Fin.ext h)]
          exact Finset.sum_le_sum_of_subset hsub
      _ < 2 ^ q.val := by
          have hgp : (∑ r ∈ Finset.range q.val, 2 ^ r) + 1 = 2 ^ q.val := by
            induction q.val with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
          omega
  have hhi_dvd : 2 ^ (q.val + 1) ∣ ∑ r ∈ J.filter (fun r => q.val < r.val), 2 ^ r.val :=
    Finset.dvd_sum fun r hr => Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hr).2
  obtain ⟨M, hM⟩ := hhi_dvd
  have hdecomp : ∑ r ∈ J, 2 ^ r.val =
      (∑ r ∈ J.filter (fun r => r.val < q.val), 2 ^ r.val) +
      (if q ∈ J then 2 ^ q.val else 0) + 2 ^ (q.val + 1) * M := by
    rw [← hM]
    have hpart : J = (J.filter (fun r => r.val < q.val)) ∪
        (J.filter (fun r => r.val = q.val)) ∪ (J.filter (fun r => q.val < r.val)) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hr
        rcases lt_trichotomy r.val q.val with h | h | h
        · exact Or.inl (Or.inl ⟨hr, h⟩)
        · exact Or.inl (Or.inr ⟨hr, h⟩)
        · exact Or.inr ⟨hr, h⟩
      · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
    conv_lhs => rw [hpart]
    rw [Finset.sum_union, Finset.sum_union]
    · congr 1; congr 1
      by_cases hqJ : q ∈ J
      · rw [if_pos hqJ]
        have hsing : J.filter (fun r => r.val = q.val) = {q} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, h⟩ => Fin.ext h, fun h => by subst h; exact ⟨hqJ, rfl⟩⟩
        rw [hsing, Finset.sum_singleton]
      · rw [if_neg hqJ]
        have hemp : J.filter (fun r => r.val = q.val) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hr heq; exact hqJ (Fin.ext heq ▸ hr)
        rw [hemp, Finset.sum_empty]
    · rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    · rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h1
      have := (Finset.mem_filter.mp h2).2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  rw [hdecomp, pow_succ, mul_assoc (2 ^ q.val) 2 M]
  set lo_s := ∑ r ∈ J.filter (fun r => r.val < q.val), 2 ^ r.val
  by_cases hqJ : q ∈ J
  · rw [if_pos hqJ, if_pos hqJ]
    have h1 : lo_s + 2 ^ q.val + 2 ^ q.val * (2 * M) = lo_s + 2 ^ q.val * (1 + 2 * M) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, zero_add]; omega
  · rw [if_neg hqJ, if_neg hqJ, add_zero, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, zero_add]; omega

set_option maxHeartbeats 3200000 in
/-- Exact recursive identity for a fixed `(x : Fin m_x → ℤ)` (summing over all
`(e0Mask, branchDigits, termVec)` and all auxiliary vectors `(v_0, w_0, ..., v_{ℓ-1}, w_{ℓ-1})`).
Proves that for EVERY `x : Fin m_x → ℤ` (unrestricted!) and fixed `z : Fin s → ℤ`,
the exact-indicator sum over all branches and all `(v_t, w_t)` equals
`(sbDenProd spec) * (if ∀ q, lo q ≤ x q ∧ x q < hi q then 1 else 0)`! -/
theorem shortBox_pointwise_identity {spec : ShortBoxSpec} (hv : spec.Valid)
    (z : Fin spec.s → ℤ) (x : Fin spec.m_x → ℤ) :
    (∑ e0 ∈ Finset.range (2 ^ spec.m_x),
      ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              let X : Fin spec.totalDim → ℤ := fun idx =>
                if h1 : idx.val < spec.s then z ⟨idx.val, h1⟩
                else if h2 : idx.val < spec.s + spec.m_x then x ⟨idx.val - spec.s, by omega⟩
                else
                  let rem := idx.val - (spec.s + spec.m_x)
                  let t := rem / (2 * spec.m_x)
                  let off := rem % (2 * spec.m_x)
                  if ht : t < spec.depth then
                    if hq : off < spec.m_x then (vw ⟨t, ht⟩).1 ⟨off, hq⟩
                    else (vw ⟨t, ht⟩).2 ⟨off - spec.m_x, by
                      have hmx := hv.mx_pos
                      have hoff : off < 2 * spec.m_x := Nat.mod_lt rem (by omega)
                      omega⟩
                  else 0
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ)) =
    ((sbDenProd spec : ℤ) : ℂ) *
      (if ∀ q : Fin spec.m_x, spec.lo q ≤ x q ∧ x q < spec.hi q then (1 : ℂ) else 0) := by
  -- Helper to assemble `X` from `(z, x, vw)`:
  let mkX : (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) → Fin spec.totalDim → ℤ :=
    fun vw idx =>
      if h1 : idx.val < spec.s then z ⟨idx.val, h1⟩
      else if h2 : idx.val < spec.s + spec.m_x then x ⟨idx.val - spec.s, by omega⟩
      else
        let rem := idx.val - (spec.s + spec.m_x)
        let t := rem / (2 * spec.m_x)
        let off := rem % (2 * spec.m_x)
        if ht : t < spec.depth then
          if hq : off < spec.m_x then (vw ⟨t, ht⟩).1 ⟨off, hq⟩
          else (vw ⟨t, ht⟩).2 ⟨off - spec.m_x, by
            have hmx := hv.mx_pos
            have hoff : off < 2 * spec.m_x := Nat.mod_lt rem (by omega)
            omega⟩
        else 0
  have hmkX_x : ∀ vw q, extractX spec (mkX vw) q = x q := fun vw q => by
    simp only [extractX, mkX]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; exact Fin.ext (by simp)
  have hmkX_v : ∀ vw t (ht : t < spec.depth) q, extractV spec (mkX vw) t ht q = (vw ⟨t, ht⟩).1 q := by
    intro vw t ht q
    simp only [extractV, mkX]
    have hmx_pos : 0 < spec.m_x := hv.mx_pos
    have h1 : ¬ (spec.s + spec.m_x * (2 * t + 1) + q.val < spec.s) := by omega
    have h2 : ¬ (spec.s + spec.m_x * (2 * t + 1) + q.val < spec.s + spec.m_x) := by
      have : spec.m_x ≤ spec.m_x * (2 * t + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [dif_neg h1, dif_neg h2]
    have hrem : spec.s + spec.m_x * (2 * t + 1) + q.val - (spec.s + spec.m_x) =
        2 * spec.m_x * t + q.val := by
      have : spec.m_x * (2 * t + 1) = spec.m_x + 2 * spec.m_x * t := by ring
      omega
    have hdiv : (2 * spec.m_x * t + q.val) / (2 * spec.m_x) = t := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (2 * spec.m_x * t + q.val) % (2 * spec.m_x) = q.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hrem, hdiv, hmod, ht, dite_true, q.isLt]
  have hmkX_w : ∀ vw t (ht : t < spec.depth) q, extractW spec (mkX vw) t ht q = (vw ⟨t, ht⟩).2 q := by
    intro vw t ht q
    simp only [extractW, mkX]
    have hmx_pos : 0 < spec.m_x := hv.mx_pos
    have h1 : ¬ (spec.s + spec.m_x * (2 * t + 2) + q.val < spec.s) := by omega
    have h2 : ¬ (spec.s + spec.m_x * (2 * t + 2) + q.val < spec.s + spec.m_x) := by
      have : spec.m_x ≤ spec.m_x * (2 * t + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [dif_neg h1, dif_neg h2]
    have hrem : spec.s + spec.m_x * (2 * t + 2) + q.val - (spec.s + spec.m_x) =
        2 * spec.m_x * t + (spec.m_x + q.val) := by
      have : spec.m_x * (2 * t + 2) = spec.m_x + 2 * spec.m_x * t + spec.m_x := by ring
      omega
    have hdiv : (2 * spec.m_x * t + (spec.m_x + q.val)) / (2 * spec.m_x) = t := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (2 * spec.m_x * t + (spec.m_x + q.val)) % (2 * spec.m_x) = spec.m_x + q.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (spec.m_x + q.val < spec.m_x) := by omega
    simp only [hrem, hdiv, hmod, ht, dite_true, hnot, dite_false, Nat.add_sub_cancel_left]
  -- Case 1: `∑ q, (x q)^2 > m_x * B₀^2` — BOTH sides vanish!
  by_cases hx_ball : (∑ q : Fin spec.m_x, (x q) ^ 2) ≤ ((spec.m_x * spec.B₀ ^ 2 : ℕ) : ℤ)
  · have hJ0_ok : ∀ e0 br u vw,
        sbEvalJ spec e0 br (finZToList spec.m_x u) (mkX vw)
          ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤ spec.m_x * spec.B₀ ^ 2 := by
      intro e0 br u vw
      have hcast := sbEvalJ_cast_zero spec e0 br (finZToList spec.m_x u) (mkX vw)
      simp_rw [hmkX_x] at hcast
      exact_mod_cast (hcast.symm ▸ hx_ball)
    let W_at (t : ℕ) : ℕ :=
      if t < spec.depth then (spec.sched.getD t (0, 0)).2 else spec.finalW
    set aux := shortBoxScheduleAux (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀)) with haux_def
    have hsch_eq : spec.sched = aux.2 := rfl
    have hfin_eq : spec.finalW = aux.1 := rfl
    have hdep_eq : spec.depth = aux.2.length := rfl
    have hsch_spec := shortBoxScheduleAux_spec (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀))
    rw [← haux_def] at hsch_spec
    have hW_step : ∀ t (ht : t < spec.depth),
        shortBoxThresh < W_at t ∧
        (spec.sched.getD t (0, 0)).1 = fifthRootCeil (W_at t) ∧
        W_at (t + 1) = shortBoxNextW (W_at t) := by
      intro t ht
      have hts : t < aux.2.length := by rwa [← hdep_eq]
      obtain ⟨h1, h2, h3⟩ := hsch_spec.1 t hts
      have hget : spec.sched.getD t (0, 0) = aux.2[t]'hts := by
        rw [hsch_eq, List.getD_eq_getElem _ _ hts]
      have hWt : W_at t = (aux.2[t]'hts).2 := by
        dsimp only [W_at]; rw [if_pos ht, hget]
      refine ⟨hWt ▸ h1, by rw [hget, hWt]; exact h2, ?_⟩
      rw [hWt]
      dsimp only [W_at]
      by_cases h1lt : t + 1 < spec.depth
      · have h1s : t + 1 < aux.2.length := by rwa [← hdep_eq]
        rw [if_pos h1lt, hsch_eq, List.getD_eq_getElem _ _ h1s]
        rw [dif_pos h1s] at h3
        exact h3
      · rw [if_neg h1lt, hfin_eq]
        have h1s : ¬ (t + 1 < aux.2.length) := by rwa [← hdep_eq]
        rw [dif_neg h1s] at h3
        exact h3
    have hW0 : W_at 0 = 2 * spec.B₀ := by
      dsimp only [W_at]
      by_cases h0 : 0 < spec.depth
      · have h0s : 0 < aux.2.length := by rwa [← hdep_eq]
        rw [if_pos h0, hsch_eq, List.getD_eq_getElem _ _ h0s]
        exact hsch_spec.2.2 h0s
      · rw [if_neg h0, hfin_eq]
        have hnil : aux.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact hsch_spec.2.1 hnil
    have hlayer_val : ∀ (k : ℕ) (hk : k ≤ spec.depth) (y : Fin spec.m_x → ℤ),
        (∑ q : Fin spec.m_x, (y q) ^ 2) ≤ (spec.m_x : ℤ) * (W_at (spec.depth - k) : ℤ) ^ 2 →
        sbLayerSum spec k hk y =
          (∏ r ∈ Finset.Ico (spec.depth - k) spec.depth,
            (((spec.shellTables.getD r (1, [])).1 : ℤ) : ℂ)) *
          (∏ q : Fin spec.m_x, H ℂ (y q)) := by
      intro k
      induction k with
      | zero =>
        intro hk y hy
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, one_mul, sbLayerSum]
        have hWfin : W_at spec.depth = spec.finalW := by dsimp only [W_at]; rw [if_neg (lt_irrefl _)]
        rw [Nat.sub_zero, hWfin] at hy
        exact (terminal_value ℂ (by exact_mod_cast hy)).symm
      | succ k ih =>
        intro hk y hy
        set t := spec.depth - (k + 1)
        have ht : t < spec.depth := by omega
        have ht1 : spec.depth - k = t + 1 := by omega
        set A_t := (spec.sched.getD t (0, 0)).1
        set B_t : ℤ := ((A_t ^ 2 + 1 : ℕ) : ℤ)
        set H_t := shellCutoff A_t spec.m_x
        set c_t := (spec.shellTables.getD t (1, [])).2
        obtain ⟨hWgt, hAeq, hWnext⟩ := hW_step t ht
        have htab_t : spec.shellTables.getD t (1, []) = computeShellWeights A_t spec.m_x := by
          let f_tab : ℕ × ℕ → ℕ × List ℤ := fun p => computeShellWeights p.1 spec.m_x
          have hsch_map : spec.shellTables = spec.sched.map f_tab := hv.shellTables_eq
          change spec.shellTables.getD t (1, []) = f_tab (spec.sched.getD t (0, 0))
          rw [hsch_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht),
            List.getElem_map]
          exact congrArg f_tab (List.getD_eq_getElem _ _ ht).symm
        -- Swap `∑ I, ∑ J` inside `∑ vw` so we can apply `recursive_window` for each `(v, w)`!
        have hswap : sbLayerSum spec (k + 1) hk y =
            ∑ vw ∈ shellSupportBox spec.m_x A_t H_t y,
              let J_sh := ∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)
              (if J_sh ≤ (H_t : ℤ) then ((c_t.getD J_sh.natAbs 0 : ℤ) : ℂ) else 0) *
              (∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
                (if (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0) *
                ∑ J ∈ I.powerset, ((-1 : ℂ) ^ J.card) *
                  sbLayerSum spec k (by omega) (select I J y vw.1)) := by
          simp only [sbLayerSum]
          -- Pull `∑ vw` to the outside:
          trans (∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
              ∑ vw ∈ shellSupportBox spec.m_x A_t H_t y,
                ∑ J ∈ I.powerset,
                  ((-1 : ℂ) ^ J.card) *
                    ((if (∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)) ≤ (H_t : ℤ) then
                        ((c_t.getD (∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)).natAbs 0 : ℤ) : ℂ)
                      else 0) *
                     (if (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0) *
                     sbLayerSum spec k (by omega) (select I J y vw.1)))
          · refine Finset.sum_congr rfl fun I _ => ?_
            rw [← Finset.sum_comm]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun vw _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => by ring
        rw [hswap]
        -- For each `vw` with `J_sh ≤ H_t`, apply `branch_radius` + `ih` + `recursive_window`!
        set D_rest : ℂ := ∏ r ∈ Finset.Ico (t + 1) spec.depth,
          (((spec.shellTables.getD r (1, [])).1 : ℤ) : ℂ)
        have hinner : ∀ vw ∈ shellSupportBox spec.m_x A_t H_t y,
            let J_sh := ∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)
            (if J_sh ≤ (H_t : ℤ) then ((c_t.getD J_sh.natAbs 0 : ℤ) : ℂ) else 0) *
              (∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
                (if (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0) *
                ∑ J ∈ I.powerset, ((-1 : ℂ) ^ J.card) *
                  sbLayerSum spec k (by omega) (select I J y vw.1)) =
            (if J_sh ≤ (H_t : ℤ) then ((c_t.getD J_sh.natAbs 0 : ℤ) : ℂ) else 0) *
              (D_rest * (∏ q : Fin spec.m_x, H ℂ (y q))) := by
          intro vw _
          dsimp only
          set J_sh := ∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)
          by_cases hJsh : J_sh ≤ (H_t : ℤ)
          · rw [if_pos hJsh]
            congr 1
            let r_v : Fin spec.m_x → ℤ := fun q => y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q
            let Δ_v : Fin spec.m_x → ℤ := fun q => r_v q + (A_t : ℤ) * vw.2 q
            have hx_eq : ∀ q ∈ (Finset.univ : Finset (Fin spec.m_x)), y q = B_t * vw.1 q + Δ_v q := by
              intro q _; dsimp only [Δ_v, r_v]; ring
            have hB_eq : B_t = (A_t : ℤ) ^ 2 + 1 := by dsimp only [B_t]; push_cast; ring
            have hrec := (recursive_window ℂ hB_eq (S := Finset.univ) (X := y) (V := vw.1) (Δ := Δ_v)
              (r := r_v) (s := vw.2) (M := (H_t : ℤ)) (W := (spec.m_x : ℤ) * (W_at t : ℤ) ^ 2)
              (fun _ _ => rfl) hJsh hx_eq hy).1
            -- Show `sbLayerSum spec k (select I J y vw.1) = D_rest * ∏ q, H ℂ (select I J y vw.1 q)` when `J_win ≤ B_t * H_t`:
            have hA_ge1 : 1 ≤ A_t := by change 1 ≤ (spec.sched.getD t (0, 0)).1; rw [hAeq]; exact fifthRootCeil_ge_one _
            have hW_le_A5 : W_at t ≤ A_t ^ 5 := by change W_at t ≤ (spec.sched.getD t (0, 0)).1 ^ 5; rw [hAeq]; exact (fifthRootCeil_spec _).1
            have hsum_eq :
                (∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
                  (if (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0) *
                  ∑ J ∈ I.powerset, ((-1 : ℂ) ^ J.card) *
                    sbLayerSum spec k (by omega) (select I J y vw.1)) =
                D_rest * (∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset with
                    (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ),
                  ∑ J ∈ I.powerset, ((-1 : ℂ) ^ J.card) *
                    (if ∀ q ∈ (Finset.univ : Finset (Fin spec.m_x)), 0 ≤ select I J y vw.1 q then (1 : ℂ) else 0)) := by
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun I hI => ?_
              by_cases hwin : (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ)
              · rw [if_pos hwin, if_pos hwin, one_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun J hJ => ?_
                have hbr_rad : (∑ q : Fin spec.m_x, (select I J y vw.1 q) ^ 2) ≤
                    (spec.m_x : ℤ) * (W_at (spec.depth - k) : ℤ) ^ 2 := by
                  rw [ht1, hWnext]
                  have hcard_u : ((Finset.univ : Finset (Fin spec.m_x)).card : ℤ) = (spec.m_x : ℤ) := by simp
                  rw [← hcard_u]
                  refine branch_radius (S := Finset.univ) (I := I) J (A := (A_t : ℤ))
                    (B := B_t) (M := (H_t : ℤ)) (U := (A_t : ℤ) ^ 2) (W := (W_at t : ℤ))
                    (W' := (shortBoxNextW (W_at t) : ℤ))
                    hB_eq (Finset.mem_powerset.mp hI) (fun _ _ => rfl) hJsh hx_eq
                    (by rw [hcard_u]; exact hy) hwin ?_ ?_ ?_ ?_ ?_ ?_
                  · have : (1 : ℤ) ≤ (A_t : ℤ) := by exact_mod_cast hA_ge1
                    nlinarith
                  · have h5 : (W_at t : ℤ) ≤ (A_t : ℤ) ^ 5 := by exact_mod_cast hW_le_A5
                    have h5sq : (W_at t : ℤ) ^ 2 ≤ ((A_t : ℤ) ^ 5) ^ 2 :=
                      pow_le_pow_left₀ (Int.natCast_nonneg _) h5 2
                    have hpow : ((A_t : ℤ) ^ 5) ^ 2 = ((A_t : ℤ) ^ 2) ^ 5 := by ring
                    linarith
                  · rw [hB_eq]; linarith
                  · rw [hB_eq]
                    have : (1 : ℤ) ≤ (A_t : ℤ) := by exact_mod_cast hA_ge1
                    nlinarith
                  · rw [hcard_u]
                    have h3H : 3 * H_t ≤ 4 * spec.m_x * (A_t ^ 2 + 1) ^ 2 := by
                      unfold H_t shellCutoff
                      have h16 : spec.m_x * (4 * (A_t ^ 2 + 1)) ^ 2 =
                          16 * (spec.m_x * (A_t ^ 2 + 1) ^ 2) := by ring
                      rw [h16]
                      set K := spec.m_x * (A_t ^ 2 + 1) ^ 2
                      have hmul : 3 * (16 * K / 12) ≤ 4 * K := by omega
                      calc 3 * (16 * K / 12) ≤ 4 * K := hmul
                        _ = 4 * spec.m_x * (A_t ^ 2 + 1) ^ 2 := by dsimp only [K]; ring
                    dsimp only [B_t]
                    exact_mod_cast h3H
                  · unfold shortBoxNextW
                    rw [← hAeq]
                    push_cast; ring_nf; exact le_rfl
                rw [ih (by omega) (select I J y vw.1) hbr_rad, ht1, half_line_value ℂ Finset.univ]
                change ((-1 : ℂ) ^ J.card) * (D_rest * _) = D_rest * (((-1 : ℂ) ^ J.card) * _)
                ring
              · rw [if_neg hwin, if_neg hwin, zero_mul, mul_zero]
            rw [hsum_eq]
            refine congrArg (D_rest * ·) ((Finset.sum_congr rfl fun I _ =>
              Finset.sum_congr rfl fun J _ => congrArg (((-1 : ℂ) ^ J.card) * ·)
                (by split_ifs <;> rfl)).trans hrec.symm)
          · rw [if_neg hJsh, zero_mul, zero_mul]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
        -- Apply `shell_lift_identity_int`!
        have hshell := shell_lift_identity_int spec.m_x A_t y
        dsimp only at hshell
        have hshell_c : (∑ vw ∈ shellSupportBox spec.m_x A_t H_t y,
            if (∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)) ≤ (H_t : ℤ)
            then ((c_t.getD (∑ q : Fin spec.m_x, ((y q - B_t * vw.1 q - (A_t : ℤ) * vw.2 q) ^ 2 + (vw.2 q) ^ 2)).natAbs 0 : ℤ) : ℂ)
            else 0) = (((spec.shellTables.getD t (1, [])).1 : ℤ) : ℂ) := by
          have hcast := congrArg (Int.cast : ℤ → ℂ) hshell
          push_cast at hcast
          have hct : c_t = (computeShellWeights A_t spec.m_x).2 := congrArg Prod.snd htab_t
          rw [htab_t, hct]
          dsimp only [H_t, B_t]
          push_cast
          exact hcast
        rw [hshell_c]
        have hprod_split :
            (∏ r ∈ Finset.Ico t spec.depth, (((spec.shellTables.getD r (1, [])).1 : ℤ) : ℂ)) =
            (((spec.shellTables.getD t (1, [])).1 : ℤ) : ℂ) * D_rest := by
          have hico : Finset.Ico t spec.depth = insert t (Finset.Ico (t + 1) spec.depth) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.prod_insert (by simp)]
        rw [hprod_split]; ring
    -- Now connect `layerSum` at `k = spec.depth` to the LHS!
    -- First connect `∑ e0, (-1)^|e0| * layerSum spec.depth (y^{(0)})` to the RHS:
    have hrhs_eq :
        ((sbDenProd spec : ℤ) : ℂ) *
          (if ∀ q : Fin spec.m_x, spec.lo q ≤ x q ∧ x q < spec.hi q then (1 : ℂ) else 0) =
        ∑ e0 ∈ Finset.range (2 ^ spec.m_x),
          (if ((List.range spec.m_x).map fun q => (e0 / 2 ^ q) % 2).sum % 2 = 0 then (1 : ℂ) else -1) *
            sbLayerSum spec spec.depth le_rfl (fun q => x q - (if (e0 / 2 ^ q.val) % 2 = 1 then spec.hi q else spec.lo q)) := by
      -- Express `sbDenProd spec` as `∏ r ∈ Ico 0 depth, (shellTables.getD r).1`:
      have hden_eq : ((sbDenProd spec : ℤ) : ℂ) =
          ∏ r ∈ Finset.Ico 0 spec.depth, (((spec.shellTables.getD r (1, [])).1 : ℤ) : ℂ) := by
        unfold sbDenProd
        have hlen : spec.shellTables.length = spec.depth := by
          rw [hv.shellTables_eq, List.length_map]; rfl
        have hlist_prod : ∀ l : List (ℕ × List ℤ),
            (l.map Prod.fst).prod = ∏ r ∈ Finset.Ico 0 l.length, (l.getD r (1, [])).1 := by
          intro l
          induction l with
          | nil => simp
          | cons a tl ih =>
            rw [List.map_cons, List.prod_cons, List.length_cons, Nat.Ico_zero_eq_range,
              Finset.prod_range_succ', List.getD_cons_zero, ih, Nat.Ico_zero_eq_range, mul_comm]
            rfl
        have hnat : (spec.shellTables.map Prod.fst).prod =
            ∏ r ∈ Finset.Ico 0 spec.depth, (spec.shellTables.getD r (1, [])).1 := by
          rw [← hlen]; exact hlist_prod spec.shellTables
        rw [hnat, Nat.cast_prod, Int.cast_prod]
      -- Use `interval_product` on `S = Finset.univ : Finset (Fin m_x)`:
      have hint := interval_product ℂ Finset.univ spec.lo spec.hi x (fun q _ => hv.lo_le_hi q)
      have hprod_ind : (∏ q : Fin spec.m_x, if spec.lo q ≤ x q ∧ x q < spec.hi q then (1 : ℂ) else 0) =
          if ∀ q : Fin spec.m_x, spec.lo q ≤ x q ∧ x q < spec.hi q then (1 : ℂ) else 0 := by
        split_ifs with hall
        · exact Finset.prod_eq_one fun q _ => if_pos (hall q)
        · push Not at hall
          obtain ⟨q₀, hq₀⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ q₀)
            (if_neg (fun ⟨h1, h2⟩ => (not_le.mpr h2) (hq₀ h1)))
      rw [← hprod_ind, hint, hden_eq, Finset.mul_sum]
      -- Biject `J ∈ univ.powerset` with `e0 ∈ range (2 ^ m_x)` via `e0 = ∑ q ∈ J, 2 ^ q.val`:
      refine Finset.sum_bij (fun J _ => ∑ q ∈ J, 2 ^ q.val) ?_ ?_ ?_ ?_
      · intro J _
        rw [Finset.mem_range]
        calc ∑ q ∈ J, 2 ^ q.val
            ≤ ∑ q : Fin spec.m_x, 2 ^ q.val :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ J)
          _ = ∑ q ∈ Finset.range spec.m_x, 2 ^ q := Fin.sum_univ_eq_sum_range _ _
          _ = 2 ^ spec.m_x - 1 := by
              have hgp : (∑ q ∈ Finset.range spec.m_x, 2 ^ q) + 1 = 2 ^ spec.m_x := by
                induction spec.m_x with
                | zero => simp
                | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
              omega
          _ < 2 ^ spec.m_x := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
      · intro J₁ _ J₂ _ hEq
        ext q
        have h1 := bit_sum_pow_two J₁ q
        have h2 := bit_sum_pow_two J₂ q
        rw [hEq] at h1
        by_cases hq1 : q ∈ J₁ <;> by_cases hq2 : q ∈ J₂ <;> simp only [hq1, hq2, ite_true, ite_false] at h1 h2 ⊢ <;> omega
      · intro e0 he0
        have he0_lt : e0 < 2 ^ spec.m_x := Finset.mem_range.mp he0
        let J : Finset (Fin spec.m_x) := Finset.univ.filter fun q => (e0 / 2 ^ q.val) % 2 = 1
        refine ⟨J, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        -- Prove `∑ q ∈ J, 2 ^ q.val = e0` by induction on `spec.m_x`:
        have hsum_bits : ∀ (n k : ℕ), k < 2 ^ n →
            ∑ q ∈ (Finset.range n).filter (fun q => (k / 2 ^ q) % 2 = 1), 2 ^ q = k := by
          intro n
          induction n with
          | zero => intro k hk; simp at hk ⊢; omega
          | succ n ih =>
            intro k hk
            have hk2 : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
            have hih := ih (k / 2) hk2
            have hfilt : (Finset.range (n + 1)).filter (fun q => (k / 2 ^ q) % 2 = 1) =
                (if k % 2 = 1 then {0} else ∅) ∪
                ((Finset.range n).filter (fun q => ((k / 2) / 2 ^ q) % 2 = 1)).image (· + 1) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
              cases q with
              | zero =>
                simp only [pow_zero, Nat.div_one, Nat.zero_lt_succ, true_and,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_false, or_false]
                split_ifs with h <;> simp [h]
              | succ q' =>
                simp only [Nat.succ_lt_succ_iff, pow_succ', ← Nat.div_div_eq_div_mul,
                  Nat.succ_inj, exists_eq_right]
                split_ifs with h <;> simp
            rw [hfilt, Finset.sum_union]
            · rw [Finset.sum_image (fun a _ b _ h => by omega)]
              have hmul : ∑ x ∈ (Finset.range n).filter (fun q => ((k / 2) / 2 ^ q) % 2 = 1), 2 ^ (x + 1) =
                  2 * (k / 2) := by
                simp_rw [pow_succ', ← Finset.mul_sum, hih]
              rw [hmul]
              split_ifs with h <;> simp <;> omega
            · rw [Finset.disjoint_left]; intro a ha hb
              obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
              split_ifs at ha with h <;> simp at ha
        have hJ_eq : ∑ q ∈ J, 2 ^ q.val =
            ∑ q ∈ (Finset.range spec.m_x).filter (fun q => (e0 / 2 ^ q) % 2 = 1), 2 ^ q := by
          rw [← Finset.sum_image (f := fun n => 2 ^ n) (g := Fin.val) (fun a _ b _ h => Fin.ext h)]
          congr 1; ext a
          simp only [Finset.mem_image, J, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨q, hq, hqa⟩ => ⟨hqa ▸ q.isLt, hqa ▸ hq⟩, fun ⟨ha, hbit⟩ => ⟨⟨a, ha⟩, hbit, rfl⟩⟩
        rw [hJ_eq]
        exact hsum_bits spec.m_x e0 he0_lt
      · intro J _
        set e0 := ∑ q ∈ J, 2 ^ q.val
        have hbit : ∀ q : Fin spec.m_x, (e0 / 2 ^ q.val) % 2 = if q ∈ J then 1 else 0 :=
          bit_sum_pow_two J
        -- Check sign match:
        have hcard_eq : ((List.range spec.m_x).map fun q => (e0 / 2 ^ q) % 2).sum = J.card := by
          have h1 : ((List.range spec.m_x).map fun q => (e0 / 2 ^ q) % 2).sum =
              ∑ q ∈ Finset.range spec.m_x, (e0 / 2 ^ q) % 2 := by
            induction spec.m_x with
            | zero => simp
            | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
          rw [h1, ← Fin.sum_univ_eq_sum_range]
          simp_rw [hbit]
          simp
        have hsgn : ((-1 : ℂ) ^ J.card) =
            if ((List.range spec.m_x).map fun q => (e0 / 2 ^ q) % 2).sum % 2 = 0 then (1 : ℂ) else -1 := by
          rw [hcard_eq]
          rcases Nat.even_or_odd J.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk, if_pos (by omega), show k + k = 2 * k by omega, pow_mul]; norm_num
          · rw [hk, if_neg (by omega), pow_succ, pow_mul]; norm_num
        -- Check `select univ J (x - lo) (x - hi) = x - (if bit then hi else lo)`:
        have hsel_eq : select Finset.univ J (fun q => x q - spec.lo q) (fun q => x q - spec.hi q) =
            fun q => x q - (if (e0 / 2 ^ q.val) % 2 = 1 then spec.hi q else spec.lo q) := by
          funext q
          simp only [select, Finset.mem_sdiff, Finset.mem_univ, true_and, hbit q]
          by_cases hqJ : q ∈ J <;> simp [hqJ]
        -- Check initial radius bound for `hlayer_val spec.depth`:
        have hy0_rad : (∑ q : Fin spec.m_x,
            (x q - (if (e0 / 2 ^ q.val) % 2 = 1 then spec.hi q else spec.lo q)) ^ 2) ≤
            (spec.m_x : ℤ) * (W_at (spec.depth - spec.depth) : ℤ) ^ 2 := by
          rw [Nat.sub_self, hW0]
          have hcard_u : ((Finset.univ : Finset (Fin spec.m_x)).card : ℤ) = (spec.m_x : ℤ) := by simp
          rw [← hcard_u]
          have hrad := initial_radius (S := Finset.univ) (X := x)
            (e := fun q => if (e0 / 2 ^ q.val) % 2 = 1 then spec.hi q else spec.lo q)
            (B := (spec.B₀ : ℤ)) (by rw [hcard_u]; exact_mod_cast hx_ball)
            (fun q _ => by split_ifs; exact hv.hi_bound q; exact hv.lo_bound q)
          simpa using hrad
        rw [hlayer_val spec.depth le_rfl _ hy0_rad, Nat.sub_self, hsgn, hsel_eq]
        ring
    rw [hrhs_eq]
    -- Finally show that for each fixed `e0`, the inner sum over `(br, u, vw)` equals `layerSum spec.depth y^{(0)}`!
    refine Finset.sum_congr rfl fun e0 he0 => ?_
    -- Prove by induction on `k = spec.depth - t` that `layerSum k hk (evalY t)` equals the exact
    -- sum over the suffix branch digits (`t .. depth - 1`), `u ∈ terminalPoints`, and `vw` (`t .. depth - 1`)!
    -- Specifically, define for `br : List ℕ` (length `depth * m_x`, digits `< 3`),
    -- `t < depth`: `I_of br t = {q | br[t*m_x+q] ≠ 0}` and `J_of br t = {q | br[t*m_x+q] = 2}`!
    -- Notice: for ANY `I ⊆ univ, J ⊆ I`, the digit `d(q) = if q ∉ I then 0 else if q ∈ J then 2 else 1`
    -- is a BIJECTION between `{(I, J) | J ⊆ I}` and `{d : Fin m_x → Fin 3}`!
    -- Let's prove the exact unrolling lemma for `layerSum` cleanly:
    have hunroll : ∀ (k : ℕ) (hk : k ≤ spec.depth) (br_pre : List ℕ)
        (hpre_len : br_pre.length = (spec.depth - k) * spec.m_x)
        (vw_pre : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)),
        sbLayerSum spec k hk (evalY spec e0 br_pre (by omega : spec.depth - k ≤ spec.depth) (mkX vw_pre)) =
        ∑ br_suf ∈ allBranchDigits k spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ),
            (if ((List.range (k * spec.m_x)).map fun idx =>
                if br_suf.getD idx 0 = 2 then 1 else 0).sum % 2 = 0 then (1 : ℂ) else -1) *
            ∑' vw_suf : Fin k → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              let br := br_pre ++ br_suf
              let vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
                if hr : r.val < spec.depth - k then vw_pre r
                else vw_suf ⟨r.val - (spec.depth - k), by omega⟩
              let X := mkX vw
              (∏ r ∈ Finset.Ico (spec.depth - k) spec.depth,
                if hr : r < spec.depth then
                  (let J_sh := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                    ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let m_sh := sbCutoffAt spec ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let w_sh := if J_sh ≤ m_sh then
                     (((sbWeightTables spec).getD (2 * r + 1) []).getD J_sh 0 : ℤ) else 0
                   let J_w := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                    ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let m_w := sbCutoffAt spec ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let w_w := if J_w ≤ m_w then
                     (((sbWeightTables spec).getD (2 * r + 2) []).getD J_w 0 : ℤ) else 0
                   ((w_sh * w_w : ℤ) : ℂ))
                else 1) *
              (let J_t := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                  ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
               if J_t ≤ 0 then (1 : ℂ) else 0) := by
      -- Helper: `evalY` at level `t` only depends on `br[0 .. t*m_x - 1]` and `vw[0 .. t - 1]`!
      have hevalY_indep : ∀ (t : ℕ) (ht : t ≤ spec.depth) (b₁ b₂ : List ℕ)
          (v₁ v₂ : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ))
          (hb : ∀ idx < t * spec.m_x, b₁.getD idx 0 = b₂.getD idx 0)
          (hv_eq : ∀ r : Fin spec.depth, r.val < t → v₁ r = v₂ r),
          evalY spec e0 b₁ ht (mkX v₁) = evalY spec e0 b₂ ht (mkX v₂) := by
        intro t ht
        induction t with
        | zero =>
          intro b₁ b₂ v₁ v₂ _ _
          funext q
          simp only [evalY, yVar]
          change extractX spec (mkX v₁) q + _ = extractX spec (mkX v₂) q + _
          rw [hmkX_x, hmkX_x]
        | succ t iht =>
          intro b₁ b₂ v₁ v₂ hb hv_eq
          funext q
          simp only [evalY, yVar]
          have hidx_lt : t * spec.m_x + q.val < (t + 1) * spec.m_x := by
            have : (t + 1) * spec.m_x = t * spec.m_x + spec.m_x := by ring
            omega
          have hbeq : b₁.getD (t * spec.m_x + q.val) 0 = b₂.getD (t * spec.m_x + q.val) 0 := hb _ hidx_lt
          by_cases h1 : b₁.getD (t * spec.m_x + q.val) 0 = 1
          · have h2 : b₂.getD (t * spec.m_x + q.val) 0 = 1 := hbeq ▸ h1
            simp only [h1, h2, ↓reduceIte]
            exact congrFun (iht (by omega) b₁ b₂ v₁ v₂
              (fun idx hidx => hb idx (by nlinarith))
              (fun r hr => hv_eq r (by omega))) q
          · have h2 : b₂.getD (t * spec.m_x + q.val) 0 ≠ 1 := hbeq ▸ h1
            simp only [h1, h2, ↓reduceIte]
            change extractV spec (mkX v₁) t (by omega) q + 0 = extractV spec (mkX v₂) t (by omega) q + 0
            rw [hmkX_v, hmkX_v, hv_eq ⟨t, by omega⟩ (by dsimp only; omega)]
      intro k
      induction k with
      | zero =>
        intro hk br_pre hpre_len vw_pre
        have hall0 : allBranchDigits 0 spec.m_x = {[]} := by
          simp [allBranchDigits, odometerDecode]
        rw [hall0, Finset.sum_singleton]
        simp only [Nat.sub_zero, zero_mul, List.range_zero, List.map_nil, List.sum_nil,
          Nat.zero_mod, ite_true, one_mul, List.append_nil, Finset.Ico_self, Finset.prod_empty,
          one_mul]
        -- `Fin 0 → ...` is unique!
        have htsum0 : ∀ f : (Fin 0 → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) → ℂ,
            (∑' x, f x) = f Fin.elim0 := fun f => by
          rw [tsum_fintype, Finset.sum_eq_single Fin.elim0]
          · intro g _ hne; exact (hne (funext fun i => i.elim0)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [sbLayerSum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [htsum0]
        have hv_eq : (fun r : Fin spec.depth =>
            if hr : r.val < spec.depth then vw_pre r else Fin.elim0 ⟨r.val - spec.depth, by omega⟩) =
            vw_pre := funext fun r => dif_pos r.isLt
        rw [hv_eq]
        have hJt := sbEvalJ_cast_term spec e0 br_pre (finZToList spec.m_x u) (mkX vw_pre)
        have hu_nn : ∀ q : Fin spec.m_x, 0 ≤ u q := (mem_terminal.mp hu).1
        have hu_get : ∀ q : Fin spec.m_x, ((finZToList spec.m_x u).getD q.val 0 : ℤ) = u q := fun q => by
          unfold finZToList
          rw [List.getD_eq_getElem _ _ (by simp [q.isLt]), List.getElem_ofFn, Int.toNat_of_nonneg (hu_nn q)]
        simp_rw [hu_get] at hJt
        have hiff : sbEvalJ spec e0 br_pre (finZToList spec.m_x u) (mkX vw_pre)
            ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤ 0 ↔
            (∑ q : Fin spec.m_x, (evalY spec e0 br_pre le_rfl (mkX vw_pre) q - u q) ^ 2) ≤ 0 := by
          omega
        have hcast0 : evalY spec e0 br_pre (by omega : spec.depth - 0 ≤ spec.depth) (mkX vw_pre) =
            evalY spec e0 br_pre le_rfl (mkX vw_pre) := by
          funext q; simp only [evalY, Nat.sub_zero]
        rw [hcast0]
        by_cases h0 : (∑ q : Fin spec.m_x, (evalY spec e0 br_pre le_rfl (mkX vw_pre) q - u q) ^ 2) ≤ 0
        · rw [if_pos h0, if_pos (hiff.mpr h0)]
        · rw [if_neg h0, if_neg (mt hiff.mp h0)]
      | succ k ih =>
        intro hk br_pre hpre_len vw_pre
        set t := spec.depth - (k + 1)
        have ht : t < spec.depth := by omega
        have ht1 : spec.depth - k = t + 1 := by omega
        set A_t := (spec.sched.getD t (0, 0)).1
        set B_t : ℤ := ((A_t ^ 2 + 1 : ℕ) : ℤ)
        set H_t := shellCutoff A_t spec.m_x
        set c_t := (spec.shellTables.getD t (1, [])).2
        set y := evalY spec e0 br_pre (by omega : t ≤ spec.depth) (mkX vw_pre)
        -- Step 1: Decompose `allBranchDigits (k + 1) spec.m_x` into `(I, J)` at layer `t` and `br_suf ∈ allBranchDigits k spec.m_x`!
        let encIJ (I J : Finset (Fin spec.m_x)) : List ℕ :=
          List.ofFn fun q : Fin spec.m_x =>
            if q ∉ I then 0 else if q ∈ J then 2 else 1
        have hencIJ_len : ∀ I J, (encIJ I J).length = spec.m_x := fun _ _ => by simp [encIJ]
        have hencIJ_get : ∀ I J (q : Fin spec.m_x), (encIJ I J).getD q.val 0 =
            if q ∉ I then 0 else if q ∈ J then 2 else 1 := fun I J q => by
          rw [List.getD_eq_getElem _ _ (by simp [encIJ, q.isLt])]; simp [encIJ]
        have hall_split : ∀ (f : List ℕ → ℂ),
            ∑ br_s ∈ allBranchDigits (k + 1) spec.m_x, f br_s =
            ∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
              ∑ J ∈ I.powerset,
                ∑ br_tl ∈ allBranchDigits k spec.m_x, f (encIJ I J ++ br_tl) := by
          intro f
          -- Biject `allBranchDigits n m_x` with `{l : List ℕ | l.length = n * m_x ∧ ∀ d ∈ l, d < 3}`:
          have hmem_all : ∀ n (l : List ℕ),
              l ∈ allBranchDigits n spec.m_x ↔ l.length = n * spec.m_x ∧ ∀ d ∈ l, d < 3 := by
            intro n l
            unfold allBranchDigits
            have hpos3 : ∀ r ∈ List.replicate (n * spec.m_x) 3, 0 < r := fun r hr => by
              rw [List.mem_replicate.mp hr |>.2]; decide
            have hprod3 : (List.replicate (n * spec.m_x) 3).prod = 3 ^ (n * spec.m_x) := by
              simp [List.prod_replicate]
            constructor
            · intro hl
              obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hl
              refine ⟨by rw [odometerDecode_length, List.length_replicate], fun d hd => ?_⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
              have hi' : i < (List.replicate (n * spec.m_x) 3).length := by
                rw [odometerDecode_length] at hi; exact hi
              have hlt := odometerDecode_lt hpos3 idx ⟨i, hi'⟩
              rw [List.getD_eq_getElem _ _ hi] at hlt
              simpa using hlt
            · rintro ⟨hlen, hlt⟩
              have hlt_all : ∀ i : Fin (List.replicate (n * spec.m_x) 3).length,
                  l.getD i.val 0 < (List.replicate (n * spec.m_x) 3)[i.val] := fun i => by
                have hi : i.val < l.length := by rw [hlen]; simpa using i.isLt
                rw [List.getD_eq_getElem _ _ hi]
                simpa using hlt _ (List.getElem_mem hi)
              have hde := odometerDecode_encode (by rw [hlen, List.length_replicate]) hlt_all
              refine Finset.mem_image.mpr ⟨odometerEncode (List.replicate (n * spec.m_x) 3) l,
                Finset.mem_range.mpr (by rw [← hprod3]; exact hde.2), hde.1⟩
          -- Use `Finset.sum_sigma'` + `Finset.sum_bij` on `⟨⟨I, J⟩, br_tl⟩ ↦ encIJ I J ++ br_tl`!
          symm
          have hsig :
              (∑ I ∈ (Finset.univ : Finset (Fin spec.m_x)).powerset,
                ∑ J ∈ I.powerset,
                  ∑ br_tl ∈ allBranchDigits k spec.m_x, f (encIJ I J ++ br_tl)) =
              ∑ p ∈ ((Finset.univ : Finset (Fin spec.m_x)).powerset.sigma Finset.powerset).sigma
                  (fun _ => allBranchDigits k spec.m_x), f (encIJ p.1.1 p.1.2 ++ p.2) := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
          rw [hsig]
          refine Finset.sum_bij (fun p _ => encIJ p.1.1 p.1.2 ++ p.2) ?_ ?_ ?_ ?_
          · intro p hp
            rw [hmem_all]
            have h1 := Finset.mem_sigma.mp hp
            have h2 := Finset.mem_sigma.mp h1.1
            have htl := (hmem_all k p.2).mp h1.2
            refine ⟨by simp [hencIJ_len, htl.1]; ring, fun d hd => ?_⟩
            rcases List.mem_append.mp hd with hhd | htl'
            · simp only [encIJ, List.mem_ofFn] at hhd
              obtain ⟨q, rfl⟩ := hhd
              split_ifs <;> omega
            · exact htl.2 d htl'
          · intro p₁ hp₁ p₂ hp₂ hEq
            have h1 := Finset.mem_sigma.mp hp₁
            have h1' := Finset.mem_sigma.mp h1.1
            have h2 := Finset.mem_sigma.mp hp₂
            have h2' := Finset.mem_sigma.mp h2.1
            have hJ1 : p₁.1.2 ⊆ p₁.1.1 := Finset.mem_powerset.mp h1'.2
            have hJ2 : p₂.1.2 ⊆ p₂.1.1 := Finset.mem_powerset.mp h2'.2
            have hlen_eq : (encIJ p₁.1.1 p₁.1.2).length = (encIJ p₂.1.1 p₂.1.2).length := by
              rw [hencIJ_len, hencIJ_len]
            have ⟨hhead, htail⟩ := List.append_inj hEq hlen_eq
            have hIeq : p₁.1.1 = p₂.1.1 := by
              ext q
              have hq := congrArg (fun l => l.getD q.val 0) hhead
              rw [hencIJ_get, hencIJ_get] at hq
              by_cases hq1 : q ∈ p₁.1.1 <;> by_cases hq2 : q ∈ p₂.1.1
              · exact ⟨fun _ => hq2, fun _ => hq1⟩
              · exfalso
                simp only [hq1, hq2, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hq
                by_cases hj : q ∈ p₁.1.2
                · rw [if_pos hj] at hq; omega
                · rw [if_neg hj] at hq; omega
              · exfalso
                simp only [hq1, hq2, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hq
                by_cases hj : q ∈ p₂.1.2
                · rw [if_pos hj] at hq; omega
                · rw [if_neg hj] at hq; omega
              · exact ⟨fun h => absurd h hq1, fun h => absurd h hq2⟩
            have hJeq : p₁.1.2 = p₂.1.2 := by
              ext q
              have hq := congrArg (fun l => l.getD q.val 0) hhead
              rw [hencIJ_get, hencIJ_get] at hq
              by_cases hj1 : q ∈ p₁.1.2 <;> by_cases hj2 : q ∈ p₂.1.2
              · exact ⟨fun _ => hj2, fun _ => hj1⟩
              · exfalso
                have hq1 : q ∈ p₁.1.1 := hJ1 hj1
                have hq2 : q ∈ p₂.1.1 := hIeq ▸ hq1
                simp only [hq1, hq2, hj1, hj2, not_true_eq_false, ↓reduceIte] at hq; omega
              · exfalso
                have hq2 : q ∈ p₂.1.1 := hJ2 hj2
                have hq1 : q ∈ p₁.1.1 := hIeq.symm ▸ hq2
                simp only [hq1, hq2, hj1, hj2, not_true_eq_false, ↓reduceIte] at hq; omega
              · exact ⟨fun h => absurd h hj1, fun h => absurd h hj2⟩
            cases p₁ with | mk a₁ b₁ =>
            cases p₂ with | mk a₂ b₂ =>
            cases a₁; cases a₂
            simp only at hIeq hJeq htail
            subst hIeq; subst hJeq; subst htail; rfl
          · intro l hl
            obtain ⟨hlen, hlt⟩ := (hmem_all (k + 1) l).mp hl
            let hd_l := l.take spec.m_x
            let tl_l := l.drop spec.m_x
            let I : Finset (Fin spec.m_x) := Finset.univ.filter fun q => hd_l.getD q.val 0 ≠ 0
            let J : Finset (Fin spec.m_x) := Finset.univ.filter fun q => hd_l.getD q.val 0 = 2
            have hJI : J ⊆ I := by
              intro q hq
              simp only [J, I, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              omega
            have htl_mem : tl_l ∈ allBranchDigits k spec.m_x := by
              rw [hmem_all]
              refine ⟨by simp only [tl_l, List.length_drop, hlen, add_mul, one_mul, Nat.add_sub_cancel],
                fun d hd => hlt d (List.mem_of_mem_drop hd)⟩
            refine ⟨⟨⟨I, J⟩, tl_l⟩,
              Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                Finset.mem_powerset.mpr hJI⟩, htl_mem⟩, ?_⟩
            have hhd_eq : encIJ I J = hd_l := by
              have hhd_len : hd_l.length = spec.m_x := by
                simp only [hd_l, List.length_take, hlen]
                have : spec.m_x ≤ (k + 1) * spec.m_x := Nat.le_mul_of_pos_left _ (by omega)
                omega
              refine List.ext_getElem (by rw [hencIJ_len, hhd_len]) fun i h1 h2 => ?_
              have hi : i < spec.m_x := by rw [hencIJ_len] at h1; exact h1
              have hmem_d : hd_l[i]'h2 < 3 := hlt _ (List.mem_of_mem_take (List.getElem_mem h2))
              have hget : hd_l.getD i 0 = hd_l[i]'h2 := List.getD_eq_getElem _ _ h2
              rw [← List.getD_eq_getElem _ 0 h1, hencIJ_get I J ⟨i, hi⟩]
              simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and, hget]
              split_ifs <;> omega
            dsimp only
            rw [hhd_eq, List.take_append_drop]
          · intro _ _; rfl
        rw [hall_split]
        simp only [sbLayerSum]
        refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun J hJ => ?_
        have hJI : J ⊆ I := Finset.mem_powerset.mp hJ
        -- Step 2: Check parity factor of `encIJ I J ++ br_tl`:
        have hpar : ∀ br_tl,
            (if ((List.range ((k + 1) * spec.m_x)).map fun idx =>
                if (encIJ I J ++ br_tl).getD idx 0 = 2 then 1 else 0).sum % 2 = 0 then (1 : ℂ) else -1) =
            ((-1 : ℂ) ^ J.card) *
              (if ((List.range (k * spec.m_x)).map fun idx =>
                if br_tl.getD idx 0 = 2 then 1 else 0).sum % 2 = 0 then (1 : ℂ) else -1) := by
          intro br_tl
          have hsum_split :
              ((List.range ((k + 1) * spec.m_x)).map fun idx =>
                if (encIJ I J ++ br_tl).getD idx 0 = 2 then 1 else 0).sum =
              J.card + ((List.range (k * spec.m_x)).map fun idx =>
                if br_tl.getD idx 0 = 2 then 1 else 0).sum := by
            have hlm : ∀ n (g : ℕ → ℕ), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
              intro n g; induction n with
              | zero => simp
              | succ n ihn => simp [List.range_succ, Finset.sum_range_succ, ihn]
            rw [hlm, hlm, show (k + 1) * spec.m_x = spec.m_x + k * spec.m_x by ring,
              Finset.sum_range_add]
            congr 1
            · rw [← Fin.sum_univ_eq_sum_range]
              have hhd : ∀ q : Fin spec.m_x,
                  (encIJ I J ++ br_tl).getD q.val 0 = (encIJ I J).getD q.val 0 := fun q => by
                have hlt : q.val < (encIJ I J).length := by rw [hencIJ_len]; exact q.isLt
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                  List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt]
              have hite : ∀ q : Fin spec.m_x,
                  (if (encIJ I J ++ br_tl).getD q.val 0 = 2 then 1 else 0) =
                    if q ∈ J then 1 else 0 := fun q => by
                rw [hhd q, hencIJ_get]
                by_cases hqJ : q ∈ J
                · rw [if_neg (not_not.mpr (hJI hqJ)), if_pos hqJ, if_pos rfl, if_pos hqJ]
                · by_cases hqI : q ∈ I
                  · rw [if_neg (not_not.mpr hqI), if_neg hqJ, if_neg (by decide), if_neg hqJ]
                  · rw [if_pos hqI, if_neg (by decide), if_neg hqJ]
              simp_rw [hite]; simp
            · refine Finset.sum_congr rfl fun idx _ => ?_
              have hget : (encIJ I J ++ br_tl).getD (spec.m_x + idx) 0 = br_tl.getD idx 0 := by
                by_cases hlt : idx < br_tl.length
                · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hencIJ_len]; omega),
                    List.getElem_append_right (by rw [hencIJ_len]; omega),
                    List.getD_eq_getElem _ _ hlt]
                  simp [hencIJ_len]
                · rw [List.getD_eq_default _ _ (by rw [List.length_append, hencIJ_len]; omega),
                    List.getD_eq_default _ _ (by omega)]
              rw [hget]
          rw [hsum_split]
          set s_tl := ((List.range (k * spec.m_x)).map fun idx => if br_tl.getD idx 0 = 2 then 1 else 0).sum
          rcases Nat.even_or_odd J.card with ⟨a, ha⟩ | ⟨a, ha⟩
          · rw [ha, show a + a = 2 * a by omega, pow_mul, show ((-1 : ℂ) ^ 2) = 1 by norm_num, one_pow, one_mul]
            by_cases hs : s_tl % 2 = 0
            · rw [if_pos (by omega), if_pos hs]
            · rw [if_neg (by omega), if_neg hs]
          · rw [ha, pow_succ, pow_mul, show ((-1 : ℂ) ^ 2) = 1 by norm_num, one_pow, one_mul]
            by_cases hs : s_tl % 2 = 0
            · rw [if_neg (by omega), if_pos hs]; ring
            · rw [if_pos (by omega), if_neg hs]; ring
        -- Step 3: For each `vw_t ∈ shellSupportBox`, apply `ih` with `br_pre ++ encIJ I J` and `vw_pre` updated at `t`:
        have hstep_vw : ∀ vw_t : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
            let vw_pre' : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) :=
              fun r => if r.val = t then vw_t else vw_pre r
            evalY spec e0 (br_pre ++ encIJ I J) (by omega : spec.depth - k ≤ spec.depth) (mkX vw_pre') =
              select I J y vw_t.1 := by
          intro vw_t
          set vw_pre' : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) :=
            fun r => if r.val = t then vw_t else vw_pre r
          funext q
          simp only [evalY, ht1, yVar, select, Finset.mem_sdiff]
          have hget : (br_pre ++ encIJ I J).getD (t * spec.m_x + q.val) 0 = (encIJ I J).getD q.val 0 := by
            have hlt : q.val < (encIJ I J).length := by rw [hencIJ_len]; exact q.isLt
            have hsub : t * spec.m_x + q.val - br_pre.length = q.val := by rw [hpre_len]; omega
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hpre_len]; omega),
              List.getElem_append_right (by rw [hpre_len]; omega)]
            simp only [hsub, ← List.getD_eq_getElem _ 0 hlt]
          have hget' : (br_pre ++ encIJ I J).getD (t * spec.m_x + q.val) 0 =
              if q ∉ I then 0 else if q ∈ J then 2 else 1 := hget.trans (hencIJ_get I J q)
          by_cases hqI : q ∈ I
          · by_cases hqJ : q ∈ J
            · have hne1 : (br_pre ++ encIJ I J).getD (t * spec.m_x + q.val) 0 ≠ 1 := by
                rw [hget', if_neg (not_not.mpr hqI), if_pos hqJ]; decide
              simp only [hne1, hqJ, not_true_eq_false, and_false, ↓reduceIte]
              change extractV spec (mkX vw_pre') t ht q + 0 = vw_t.1 q
              rw [hmkX_v]; simp [vw_pre']
            · have heq1 : (br_pre ++ encIJ I J).getD (t * spec.m_x + q.val) 0 = 1 := by
                rw [hget', if_neg (not_not.mpr hqI), if_neg hqJ]
              simp only [heq1, hqI, hqJ, not_false_eq_true, and_self, ↓reduceIte]
              exact congrFun (hevalY_indep t ht.le (br_pre ++ encIJ I J) br_pre vw_pre' vw_pre
                (fun idx hidx => by
                  have hlt : idx < br_pre.length := by rw [hpre_len]; exact hidx
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                    List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt])
                (fun r hr => if_neg (by omega))) q
          · have hne1 : (br_pre ++ encIJ I J).getD (t * spec.m_x + q.val) 0 ≠ 1 := by
              rw [hget', if_pos hqI]; decide
            simp only [hne1, hqI, false_and, ↓reduceIte]
            change extractV spec (mkX vw_pre') t ht q + 0 = vw_t.1 q
            rw [hmkX_v]; simp [vw_pre']
        -- Step 4: Expand `∑ vw_t ∈ shellSupportBox` using `ih` and merge `vw_t` with `vw_suf : Fin k → ...`
        -- into `vw_all : Fin (k + 1) → ...` (note outside `shellSupportBox`, `J_sh > H_t` so the term is `0`!):
        have hlhs_expand :
            ((-1 : ℂ) ^ J.card) *
              ∑ vw_t ∈ shellSupportBox spec.m_x A_t H_t y,
                (if (∑ q : Fin spec.m_x, ((y q - B_t * vw_t.1 q - (A_t : ℤ) * vw_t.2 q) ^ 2 + (vw_t.2 q) ^ 2)) ≤ (H_t : ℤ) then
                  ((c_t.getD (∑ q : Fin spec.m_x, ((y q - B_t * vw_t.1 q - (A_t : ℤ) * vw_t.2 q) ^ 2 + (vw_t.2 q) ^ 2)).natAbs 0 : ℤ) : ℂ) else 0) *
                (if (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0) *
                sbLayerSum spec k (by omega) (select I J y vw_t.1) =
            ∑ br_tl ∈ allBranchDigits k spec.m_x,
              ∑ u ∈ terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ),
                (if ((List.range ((k + 1) * spec.m_x)).map fun idx =>
                    if (encIJ I J ++ br_tl).getD idx 0 = 2 then 1 else 0).sum % 2 = 0 then (1 : ℂ) else -1) *
                ∑ vw_t ∈ shellSupportBox spec.m_x A_t H_t y,
                  ∑' vw_suf : Fin k → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                    let br := br_pre ++ (encIJ I J ++ br_tl)
                    let vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
                      if hr : r.val < t then vw_pre r
                      else if h2 : r.val = t then vw_t
                      else vw_suf ⟨r.val - (t + 1), by omega⟩
                    let X := mkX vw
                    (∏ r ∈ Finset.Ico t spec.depth,
                      if hr : r < spec.depth then
                        (let J_sh := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                          ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                         let m_sh := sbCutoffAt spec ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                         let w_sh := if J_sh ≤ m_sh then
                           (((sbWeightTables spec).getD (2 * r + 1) []).getD J_sh 0 : ℤ) else 0
                         let J_w := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                          ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                         let m_w := sbCutoffAt spec ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                         let w_w := if J_w ≤ m_w then
                           (((sbWeightTables spec).getD (2 * r + 2) []).getD J_w 0 : ℤ) else 0
                         ((w_sh * w_w : ℤ) : ℂ))
                      else 1) *
                    (let J_t := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                        ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                     if J_t ≤ 0 then (1 : ℂ) else 0) := by
          -- Rewrite `layerSum k (select I J y vw_t.1)` via `hstep_vw` + `ih`:
          have hsub := fun vw_t =>
            (congrArg (sbLayerSum spec k (by omega)) (hstep_vw vw_t).symm).trans
              (ih (by omega) (br_pre ++ encIJ I J)
                (by rw [List.length_append, hpre_len, hencIJ_len, ht1]; ring)
                (fun r => if r.val = t then vw_t else vw_pre r))
          rw [Finset.sum_congr rfl fun vw_t _ => by rw [hsub vw_t]]
          -- Commute `∑ vw_t` inside `∑ br_tl, ∑ u` and pull the `(w_sh_t * w_w_t)` scalar into the `tsum`:
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun br_tl _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hpar br_tl]
          refine Finset.sum_congr rfl fun vw_t _ => ?_
          set factor_t : ℂ :=
            (if (∑ q : Fin spec.m_x, ((y q - B_t * vw_t.1 q - (A_t : ℤ) * vw_t.2 q) ^ 2 + (vw_t.2 q) ^ 2)) ≤ (H_t : ℤ) then
              ((c_t.getD (∑ q : Fin spec.m_x, ((y q - B_t * vw_t.1 q - (A_t : ℤ) * vw_t.2 q) ^ 2 + (vw_t.2 q) ^ 2)).natAbs 0 : ℤ) : ℂ) else 0) *
            (if (∑ q ∈ I, (y q) ^ 2) ≤ B_t * (H_t : ℤ) then (1 : ℂ) else 0)
          set sgn_tl : ℂ :=
            if ((List.range (k * spec.m_x)).map fun idx => if br_tl.getD idx 0 = 2 then 1 else 0).sum % 2 = 0
            then (1 : ℂ) else -1
          have hring : ∀ z : ℂ, ((-1 : ℂ) ^ J.card) * (factor_t * (sgn_tl * z)) =
              (((-1 : ℂ) ^ J.card) * sgn_tl) * (factor_t * z) := fun _ => by ring
          rw [hring]
          congr 1
          rw [← tsum_mul_left]
          refine tsum_congr fun vw_suf => ?_
          -- Match `(br_pre ++ encIJ I J) ++ br_tl = br_pre ++ (encIJ I J ++ br_tl)`, `vw`, and layer `t` factor!
          have hbr_eq : (br_pre ++ encIJ I J) ++ br_tl = br_pre ++ (encIJ I J ++ br_tl) := List.append_assoc _ _ _
          have hvw_eq : (fun r : Fin spec.depth =>
              if hr : r.val < spec.depth - k then (if r.val = t then vw_t else vw_pre r)
              else vw_suf ⟨r.val - (spec.depth - k), by omega⟩) =
              (fun r : Fin spec.depth =>
              if hr : r.val < t then vw_pre r
              else if h2 : r.val = t then vw_t
              else vw_suf ⟨r.val - (t + 1), by omega⟩) := by
            funext r
            by_cases h1 : r.val < t
            · rw [dif_pos (by omega), if_neg (by omega), dif_pos h1]
            · by_cases h2 : r.val = t
              · rw [dif_pos (by omega), if_pos h2, dif_neg h1, dif_pos h2]
              · rw [dif_neg (by omega), dif_neg h1, dif_neg h2]
                congr 1; exact Fin.ext (by dsimp only; omega)
          have hico_u : Finset.Ico t spec.depth = insert t (Finset.Ico (t + 1) spec.depth) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hbr_eq, hvw_eq, hico_u, Finset.prod_insert (by simp), dif_pos ht]
          conv_lhs => rw [ht1]
          set br := br_pre ++ (encIJ I J ++ br_tl)
          set vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
            if hr : r.val < t then vw_pre r
            else if h2 : r.val = t then vw_t
            else vw_suf ⟨r.val - (t + 1), by omega⟩
          set X := mkX vw
          have hy_eq : evalY spec e0 br ht.le X = y :=
            hevalY_indep t ht.le br br_pre vw vw_pre
              (fun idx hidx => by
                have hlt : idx < br_pre.length := by rw [hpre_len]; exact hidx
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                  List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt])
              (fun r hr => dif_pos hr)
          have hXt_v : extractV spec X t ht = vw_t.1 := by
            funext q; rw [hmkX_v]; simp [vw]
          have hXt_w : extractW spec X t ht = vw_t.2 := by
            funext q; rw [hmkX_w]; simp [vw]
          -- Show layer `t` factor equals `factor_t`!
          have hfac_t :
              (let J_sh := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
               let m_sh := sbCutoffAt spec ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
               let w_sh := if J_sh ≤ m_sh then
                 (((sbWeightTables spec).getD (2 * t + 1) []).getD J_sh 0 : ℤ) else 0
               let J_w := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
               let m_w := sbCutoffAt spec ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
               let w_w := if J_w ≤ m_w then
                 (((sbWeightTables spec).getD (2 * t + 2) []).getD J_w 0 : ℤ) else 0
               ((w_sh * w_w : ℤ) : ℂ)) = factor_t := by
            dsimp only [factor_t]
            rw [Int.cast_mul]
            congr 1
            · rw [sbCutoffAt_shell spec t ht, sbWeightTables_getD_shell spec t ht]
              have hAget : (spec.sched.getD t (0, 0)).1 = A_t := rfl
              have hJsh_cast := sbEvalJ_cast_shell spec e0 br (finZToList spec.m_x u) X t ht
              dsimp only at hJsh_cast
              rw [hAget, hy_eq, hXt_v, hXt_w] at hJsh_cast
              rw [hAget]
              set J_sh_nat := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
              set J_sh_int := ∑ q : Fin spec.m_x, ((y q - B_t * vw_t.1 q - (A_t : ℤ) * vw_t.2 q) ^ 2 + (vw_t.2 q) ^ 2)
              have hJeq : (J_sh_nat : ℤ) = J_sh_int := by simpa [B_t] using hJsh_cast
              have hnat_eq : J_sh_nat = J_sh_int.natAbs := by omega
              by_cases hle : J_sh_nat ≤ H_t
              · rw [if_pos hle, if_pos (by omega), hnat_eq]
              · rw [if_neg hle, if_neg (by omega), Int.cast_zero]
            · rw [sbCutoffAt_win spec t ht, sbWeightTables_getD_win spec t ht]
              have hAget : (spec.sched.getD t (0, 0)).1 = A_t := rfl
              have hJw_cast := sbEvalJ_cast_win spec e0 br (finZToList spec.m_x u) X t ht
              rw [hy_eq] at hJw_cast
              have hJw_I : (∑ q : Fin spec.m_x, if br.getD (t * spec.m_x + q.val) 0 ≠ 0 then (y q) ^ 2 else 0) =
                  ∑ q ∈ I, (y q) ^ 2 := by
                rw [← Finset.sum_filter]
                congr 1; ext q
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hget : br.getD (t * spec.m_x + q.val) 0 = (encIJ I J).getD q.val 0 := by
                  have hlt : q.val < (encIJ I J).length := by rw [hencIJ_len]; exact q.isLt
                  rw [List.getD_eq_getElem _ _ (by simp [br, hpre_len, hencIJ_len]; omega),
                    List.getElem_append_right (by rw [hpre_len]; omega)]
                  have hsub_eq : t * spec.m_x + q.val - br_pre.length = q.val := by rw [hpre_len]; omega
                  simp only [hsub_eq, List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt]
                rw [hget, hencIJ_get]
                by_cases hqI : q ∈ I
                · by_cases hqJ : q ∈ J <;> simp [hqI, hqJ]
                · simp [hqI]
              rw [hJw_I] at hJw_cast
              rw [hAget]
              set J_w_nat := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
              by_cases hle : J_w_nat ≤ (A_t ^ 2 + 1) * H_t
              · rw [if_pos hle, if_pos (by
                  have h1 : (J_w_nat : ℤ) ≤ B_t * (H_t : ℤ) := by dsimp only [B_t]; exact_mod_cast hle
                  linarith)]
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate, Int.cast_one]
              · rw [if_neg hle, if_neg (by
                  intro h; apply hle
                  have : (J_w_nat : ℤ) ≤ ((A_t ^ 2 + 1) * H_t : ℕ) := by
                    rw [hJw_cast]; push_cast; simpa [B_t] using h
                  exact_mod_cast this), Int.cast_zero]
          rw [hfac_t]; ring
        rw [hlhs_expand]
        -- Step 5: Replace `∑ vw_t ∈ shellSupportBox, ∑' vw_suf` with `∑' vw_all : Fin (k + 1) → ...`!
        -- First note for EVERY `(br_tl, u)` and EVERY `vw_t ∉ shellSupportBox`, the summand vanishes!
        refine Finset.sum_congr rfl fun br_tl _ => Finset.sum_congr rfl fun u _ => ?_
        congr 1
        set br := br_pre ++ (encIJ I J ++ br_tl)
        let F_all : (Fin (k + 1) → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) → ℂ := fun vw_all =>
          let vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
            if hr : r.val < t then vw_pre r else vw_all ⟨r.val - t, by omega⟩
          let X := mkX vw
          (∏ r ∈ Finset.Ico t spec.depth,
            if hr : r < spec.depth then
              (let J_sh := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
               let m_sh := sbCutoffAt spec ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
               let w_sh := if J_sh ≤ m_sh then
                 (((sbWeightTables spec).getD (2 * r + 1) []).getD J_sh 0 : ℤ) else 0
               let J_w := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
               let m_w := sbCutoffAt spec ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
               let w_w := if J_w ≤ m_w then
                 (((sbWeightTables spec).getD (2 * r + 2) []).getD J_w 0 : ℤ) else 0
               ((w_sh * w_w : ℤ) : ℂ))
            else 1) *
          (let J_t := sbEvalJ spec e0 br (finZToList spec.m_x u) X
              ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
           if J_t ≤ 0 then (1 : ℂ) else 0)
        -- Show `F_all` has finite support! (Because for each layer `r ∈ Ico t depth`, `w_sh ≠ 0` bounds `(v_r, w_r)` inductively!)
        have hF_fin : Function.support F_all |>.Finite := by
          -- Induction on remaining layers: each `(v_r, w_r)` lies in a finite box determined by earlier `(v, w)`!
          -- Specifically, prove `∀ n ≤ k + 1, ∃ S : Finset (Fin n → (Fin m_x → ℤ) × (Fin m_x → ℤ)), ...`:
          suffices ∀ (n : ℕ) (hn : n ≤ k + 1),
              ∃ S : Finset (Fin n → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)),
                ∀ vw_all : Fin (k + 1) → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                  F_all vw_all ≠ 0 → (fun i : Fin n => vw_all ⟨i.val, by omega⟩) ∈ S by
            obtain ⟨S, hS⟩ := this (k + 1) le_rfl
            refine S.finite_toSet.subset fun vw_all hne => ?_
            exact hS vw_all hne
          intro n
          induction n with
          | zero =>
            intro _
            exact ⟨{Fin.elim0}, fun _ _ => by simp; funext i; exact i.elim0⟩
          | succ n ihn =>
            intro hn
            obtain ⟨S_prev, hS_prev⟩ := ihn (by omega)
            let r_cur := t + n
            have hr_cur : r_cur < spec.depth := by omega
            let A_r := (spec.sched.getD r_cur (0, 0)).1
            let H_r := shellCutoff A_r spec.m_x
            -- For each `prev ∈ S_prev`, compute `y_cur` and collect `shellSupportBox`!
            let yOf (prev : Fin n → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) : Fin spec.m_x → ℤ :=
              let vw0 : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
                if h1 : r.val < t then vw_pre r
                else if h2 : r.val - t < n then prev ⟨r.val - t, h2⟩
                else (0, 0)
              evalY spec e0 br hr_cur.le (mkX vw0)
            let S_next : Finset (Fin (n + 1) → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) :=
              S_prev.biUnion fun prev =>
                (shellSupportBox spec.m_x A_r H_r (yOf prev)).image fun cur i =>
                  if hi : i.val < n then prev ⟨i.val, hi⟩ else cur
            refine ⟨S_next, fun vw_all hne => ?_⟩
            have hprev_mem : (fun i : Fin n => vw_all ⟨i.val, by omega⟩) ∈ S_prev := hS_prev vw_all hne
            refine Finset.mem_biUnion.mpr ⟨_, hprev_mem, Finset.mem_image.mpr ⟨vw_all ⟨n, by omega⟩, ?_, ?_⟩⟩
            · -- Show `vw_all ⟨n, _⟩ ∈ shellSupportBox` because `F_all vw_all ≠ 0` forces `J_{sh, r_cur} ≤ H_r`!
              set vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
                if hr : r.val < t then vw_pre r else vw_all ⟨r.val - t, by omega⟩
              set X := mkX vw
              have hJsh_le : sbEvalJ spec e0 br (finZToList spec.m_x u) X
                  ⟨2 * r_cur + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤
                  sbCutoffAt spec ⟨2 * r_cur + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := by
                by_contra hgt
                apply hne
                dsimp only [F_all]
                have hzero : (∏ r ∈ Finset.Ico t spec.depth,
                  if hr : r < spec.depth then
                    (let J_sh := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                      ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                     let m_sh := sbCutoffAt spec ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                     let w_sh := if J_sh ≤ m_sh then
                       (((sbWeightTables spec).getD (2 * r + 1) []).getD J_sh 0 : ℤ) else 0
                     let J_w := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                      ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                     let m_w := sbCutoffAt spec ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                     let w_w := if J_w ≤ m_w then
                       (((sbWeightTables spec).getD (2 * r + 2) []).getD J_w 0 : ℤ) else 0
                     ((w_sh * w_w : ℤ) : ℂ))
                  else 1) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨by omega, hr_cur⟩) (by rw [dif_pos hr_cur]; simp [hgt])
                rw [hzero, zero_mul]
              rw [sbCutoffAt_shell spec r_cur hr_cur] at hJsh_le
              have hAget : (spec.sched.getD r_cur (0, 0)).1 = A_r := rfl
              rw [hAget] at hJsh_le
              have hcast := sbEvalJ_cast_shell spec e0 br (finZToList spec.m_x u) X r_cur hr_cur
              dsimp only at hcast
              rw [hAget] at hcast
              have hy_same : evalY spec e0 br hr_cur.le X = yOf (fun i : Fin n => vw_all ⟨i.val, by omega⟩) :=
                hevalY_indep r_cur hr_cur.le br br vw
                  (fun r => if h1 : r.val < t then vw_pre r
                    else if h2 : r.val - t < n then vw_all ⟨r.val - t, by omega⟩
                    else (0, 0))
                  (fun _ _ => rfl) (fun r hr => by
                  dsimp only [vw]
                  by_cases h1 : r.val < t
                  · rw [dif_pos h1, dif_pos h1]
                  · rw [dif_neg h1, dif_neg h1, dif_pos (by omega)])
              have hv_same : extractV spec X r_cur hr_cur = (vw_all ⟨n, by omega⟩).1 := by
                funext q; rw [hmkX_v]; dsimp only [vw]; rw [dif_neg (by dsimp only [r_cur]; omega)]
                exact congrArg (fun idx => (vw_all idx).1 q) (Fin.ext (show r_cur - t = n by dsimp only [r_cur]; omega))
              have hw_same : extractW spec X r_cur hr_cur = (vw_all ⟨n, by omega⟩).2 := by
                funext q; rw [hmkX_w]; dsimp only [vw]; rw [dif_neg (by dsimp only [r_cur]; omega)]
                exact congrArg (fun idx => (vw_all idx).2 q) (Fin.ext (show r_cur - t = n by dsimp only [r_cur]; omega))
              rw [hy_same, hv_same, hw_same] at hcast
              exact mem_shellSupportBox_of_le spec.m_x A_r H_r _ _ _ (by omega)
            · funext i
              by_cases hi : i.val < n
              · rw [dif_pos hi]
              · rw [dif_neg hi]; exact congrArg vw_all (Fin.ext (show n = i.val by omega))
        -- Use `Equiv.piFinSuccAbove` (head `vw_all 0` + tail `vw_suf`) and `Summable.tsum_prod`!
        let ePi : ((Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) ×
            (Fin k → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) ≃
            (Fin (k + 1) → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) :=
          Fin.consEquiv (fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ))
        have hF_sum : Summable (fun p => F_all (ePi p)) :=
          (summable_of_hasFiniteSupport hF_fin).comp_injective ePi.injective
        rw [← ePi.tsum_eq F_all, hF_sum.tsum_prod]
        rw [tsum_eq_sum (s := shellSupportBox spec.m_x A_t H_t y)]
        · refine Finset.sum_congr rfl fun vw_t _ => tsum_congr fun vw_suf => ?_
          dsimp only [F_all]
          have hcons_eq : (fun r : Fin spec.depth =>
              if hr : r.val < t then vw_pre r else ePi (vw_t, vw_suf) ⟨r.val - t, by omega⟩) =
              (fun r : Fin spec.depth =>
              if hr : r.val < t then vw_pre r
              else if h2 : r.val = t then vw_t
              else vw_suf ⟨r.val - (t + 1), by omega⟩) := by
            funext r
            by_cases h1 : r.val < t
            · rw [dif_pos h1, dif_pos h1]
            · rw [dif_neg h1, dif_neg h1]
              by_cases h2 : r.val = t
              · rw [dif_pos h2]
                have hz : (⟨r.val - t, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (show r.val - t = 0 by omega)
                rw [hz]
                dsimp only [ePi, Fin.consEquiv]
                exact Fin.cons_zero (α := fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) vw_t vw_suf
              · rw [dif_neg h2]
                have hs : (⟨r.val - t, by omega⟩ : Fin (k + 1)) =
                    Fin.succ ⟨r.val - (t + 1), by omega⟩ := Fin.ext (by simp; omega)
                rw [hs]
                dsimp only [ePi, Fin.consEquiv, Equiv.coe_fn_mk]
                exact Fin.cons_succ (α := fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) vw_t vw_suf _
          rw [hcons_eq]
        · intro vw_t hnot
          have hall0 : (fun vw_suf => F_all (ePi (vw_t, vw_suf))) = fun _ => 0 := by
            funext vw_suf
            by_contra hne
            set vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
              if hr : r.val < t then vw_pre r else ePi (vw_t, vw_suf) ⟨r.val - t, by omega⟩
            set X := mkX vw
            have hJsh_le : sbEvalJ spec e0 br (finZToList spec.m_x u) X
                ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤
                sbCutoffAt spec ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := by
              by_contra hgt
              apply hne
              dsimp only [F_all]
              have hzero : (∏ r ∈ Finset.Ico t spec.depth,
                if hr : r < spec.depth then
                  (let J_sh := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                    ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let m_sh := sbCutoffAt spec ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let w_sh := if J_sh ≤ m_sh then
                     (((sbWeightTables spec).getD (2 * r + 1) []).getD J_sh 0 : ℤ) else 0
                   let J_w := sbEvalJ spec e0 br (finZToList spec.m_x u) X
                    ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let m_w := sbCutoffAt spec ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
                   let w_w := if J_w ≤ m_w then
                     (((sbWeightTables spec).getD (2 * r + 2) []).getD J_w 0 : ℤ) else 0
                   ((w_sh * w_w : ℤ) : ℂ))
                else 1) = 0 :=
                Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, ht⟩) (by rw [dif_pos ht]; simp [hgt])
              rw [hzero, zero_mul]
            rw [sbCutoffAt_shell spec t ht] at hJsh_le
            have hAget : (spec.sched.getD t (0, 0)).1 = A_t := rfl
            rw [hAget] at hJsh_le
            have hcast := sbEvalJ_cast_shell spec e0 br (finZToList spec.m_x u) X t ht
            dsimp only at hcast
            rw [hAget] at hcast
            have hy_same : evalY spec e0 br ht.le X = y :=
              hevalY_indep t ht.le br br_pre vw vw_pre
                (fun idx hidx => by
                  have hlt : idx < br_pre.length := by rw [hpre_len]; exact hidx
                  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                    List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt])
                (fun r hr => dif_pos hr)
            have hv_same : extractV spec X t ht = vw_t.1 := by
              funext q; rw [hmkX_v]; dsimp only [vw]; rw [dif_neg (lt_irrefl t)]
              have hz : (⟨t - t, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (show t - t = 0 by omega)
              rw [hz]; dsimp only [ePi, Fin.consEquiv, Equiv.coe_fn_mk]
              exact congrFun (congrArg Prod.fst (Fin.cons_zero (α := fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) vw_t vw_suf)) q
            have hw_same : extractW spec X t ht = vw_t.2 := by
              funext q; rw [hmkX_w]; dsimp only [vw]; rw [dif_neg (lt_irrefl t)]
              have hz : (⟨t - t, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (show t - t = 0 by omega)
              rw [hz]; dsimp only [ePi, Fin.consEquiv, Equiv.coe_fn_mk]
              exact congrFun (congrArg Prod.snd (Fin.cons_zero (α := fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) vw_t vw_suf)) q
            rw [hy_same, hv_same, hw_same] at hcast
            exact hnot (mem_shellSupportBox_of_le spec.m_x A_t H_t y vw_t.1 vw_t.2 (by omega))
          rw [hall0, tsum_zero]
    -- Apply `hunroll` at `k = spec.depth`, `br_pre = []`!
    have htop := hunroll spec.depth le_rfl [] (by simp) (fun _ => (0, 0))
    have hy0_eq : evalY spec e0 [] (by omega : spec.depth - spec.depth ≤ spec.depth) (mkX (fun _ => (0, 0))) =
        fun q => x q - (if (e0 / 2 ^ q.val) % 2 = 1 then spec.hi q else spec.lo q) := by
      funext q
      simp only [evalY, Nat.sub_self, yVar]
      have hx0 := hmkX_x (fun _ => (0, 0)) q
      change extractX spec (mkX (fun _ => (0, 0))) q + _ = _
      rw [hx0]; ring
    rw [← hy0_eq]
    rw [htop]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun br _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    -- Combine `e0` sign with `br` sign to get `sbSignZ`, and match `sbExactProdZ`!
    have hsgn_mul :
        (if ((List.range spec.m_x).map fun q => (e0 / 2 ^ q) % 2).sum % 2 = 0 then (1 : ℂ) else -1) *
        (if ((List.range (spec.depth * spec.m_x)).map fun idx => if br.getD idx 0 = 2 then 1 else 0).sum % 2 = 0
          then (1 : ℂ) else -1) = (sbSignZ spec.m_x spec.depth e0 br : ℂ) := by
      unfold sbSignZ sbSignParity
      set s1 := ((List.range spec.m_x).map fun q => (e0 / 2 ^ q) % 2).sum
      set s2 := ((List.range (spec.depth * spec.m_x)).map fun idx => if br.getD idx 0 = 2 then 1 else 0).sum
      by_cases h1 : s1 % 2 = 0 <;> by_cases h2 : s2 % 2 = 0
      · rw [if_pos h1, if_pos h2, if_pos (by omega)]; norm_num
      · rw [if_pos h1, if_neg h2, if_neg (by omega)]; norm_num
      · rw [if_neg h1, if_pos h2, if_neg (by omega)]; norm_num
      · rw [if_neg h1, if_neg h2, if_pos (by omega)]; norm_num
    rw [← mul_assoc, hsgn_mul]
    refine congrArg (HMul.hMul _) ?_
    refine tsum_congr fun vw => ?_
    simp only [Nat.sub_self, List.nil_append, Nat.not_lt_zero, dite_false, Nat.sub_zero, Fin.eta]
    -- Show `sbExactProdZ` splits into `j = 0` (`= 1`), `2*r + 1` & `2*r + 2` for `r < depth`, and `2*depth + 1`!
    unfold sbExactProdZ
    set X := mkX vw
    set u_l := finZToList spec.m_x u
    -- Split `∏ j : Fin (2 * depth + 2)` into `0`, `1 .. 2*depth`, `2*depth + 1`:
    let term (j : Fin spec.numConstraints) : ℂ :=
      let J := sbEvalJ spec e0 br u_l X j
      let m := sbCutoffAt spec j
      if J ≤ m then (((sbWeightTables spec).getD j.val []).getD J 0 : ℤ) else 0
    have hprod_cast : ((∏ j : Fin spec.numConstraints,
        let J := sbEvalJ spec e0 br u_l X j
        let m := sbCutoffAt spec j
        if J ≤ m then ((sbWeightTables spec).getD j.val []).getD J 0 else 0 : ℤ) : ℂ) =
        ∏ j : Fin spec.numConstraints, term j := by
      push_cast; rfl
    rw [hprod_cast]
    have hfin_split : ∀ (d : ℕ) (f : Fin (2 * d + 2) → ℂ),
        (∏ j : Fin (2 * d + 2), f j) =
        f ⟨0, by omega⟩ *
        (∏ r ∈ Finset.Ico 0 d, if hr : r < d then (f ⟨2 * r + 1, by omega⟩ * f ⟨2 * r + 2, by omega⟩) else 1) *
        f ⟨2 * d + 1, by omega⟩ := by
      intro d f
      rw [Nat.Ico_zero_eq_range]
      have hstep : ∀ n (g : ℕ → ℂ),
          (∏ i ∈ Finset.range (2 * n + 2), g i) =
          g 0 * (∏ r ∈ Finset.range n, (g (2 * r + 1) * g (2 * r + 2))) * g (2 * n + 1) := by
        intro n g
        induction n with
        | zero => simp [Finset.prod_range_succ]
        | succ n ihn =>
          rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, ihn, Finset.prod_range_succ,
            show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega]
          ring
      have h1 := hstep d (fun i => if hi : i < 2 * d + 2 then f ⟨i, hi⟩ else 1)
      rw [← Fin.prod_univ_eq_prod_range] at h1
      have hl : (∏ j : Fin (2 * d + 2),
          if hi : j.val < 2 * d + 2 then f ⟨j.val, hi⟩ else 1) =
          ∏ j : Fin (2 * d + 2), f j :=
        Finset.prod_congr rfl fun j _ => by simp
      rw [hl] at h1
      rw [h1]
      simp only [Nat.zero_lt_succ, dite_true, show 2 * d + 1 < 2 * d + 2 by omega]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrl : r < d := Finset.mem_range.mp hr
      rw [dif_pos hrl, dif_pos (by omega), dif_pos (by omega)]
    have hfin_split_nc : (∏ j : Fin spec.numConstraints, term j) =
        term ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ *
        (∏ r ∈ Finset.Ico 0 spec.depth, if hr : r < spec.depth then
          term ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ *
          term ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩ else 1) *
        term ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ :=
      hfin_split spec.depth term
    rw [hfin_split_nc]
    -- Show `term 0 = 1`, middle matches, and `term (2*depth + 1)` matches!
    have ht0 : term ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ = 1 := by
      dsimp only [term]
      have hok : sbEvalJ spec e0 br u_l X ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤
          spec.m_x * spec.B₀ ^ 2 := hJ0_ok e0 br u vw
      rw [sbCutoffAt_zero, sbWeightTables_getD_zero, if_pos hok]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate, Int.cast_one]
    have htlast : term ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ =
        if sbEvalJ spec e0 br u_l X ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤ 0
        then (1 : ℂ) else 0 := by
      dsimp only [term]
      rw [sbCutoffAt_term, sbWeightTables_getD_term]
      by_cases h0 : sbEvalJ spec e0 br u_l X ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤ 0
      · rw [if_pos h0, if_pos h0]
        have heq0 : sbEvalJ spec e0 br u_l X ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ = 0 := by omega
        simp [heq0]
      · rw [if_neg h0, if_neg h0]
    rw [ht0, one_mul, htlast]
    refine congrArg (· * _) (Finset.prod_congr rfl fun r _ => ?_)
    by_cases hr : r < spec.depth
    · rw [dif_pos hr, dif_pos hr]
      dsimp only [term]
      rw [Int.cast_mul]
      refine congrArg₂ (· * ·) (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [dif_neg hr, dif_neg hr]
  · -- Outside initial ball (`∑ q, (x q)^2 > m_x * B₀^2`): BOTH sides are `0`!
    have hnot_box : ¬ (∀ q : Fin spec.m_x, spec.lo q ≤ x q ∧ x q < spec.hi q) := by
      intro hall
      apply hx_ball
      have hsq : ∀ q : Fin spec.m_x, (x q) ^ 2 ≤ (spec.B₀ : ℤ) ^ 2 := fun q => by
        have hq := hall q
        have hlo := abs_le.mp (hv.lo_bound q)
        have hhi := abs_le.mp (hv.hi_bound q)
        have hxabs : |x q| ≤ (spec.B₀ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        nlinarith [sq_abs (x q), abs_nonneg (x q), Int.natCast_nonneg spec.B₀]
      calc ∑ q : Fin spec.m_x, (x q) ^ 2
          ≤ ∑ _q : Fin spec.m_x, (spec.B₀ : ℤ) ^ 2 := Finset.sum_le_sum fun q _ => hsq q
        _ = ((spec.m_x * spec.B₀ ^ 2 : ℕ) : ℤ) := by simp
    rw [if_neg hnot_box, mul_zero]
    refine Finset.sum_eq_zero fun e0 _ => Finset.sum_eq_zero fun br _ =>
      Finset.sum_eq_zero fun u _ => ?_
    have hts0 : (∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
        (sbExactProdZ spec e0 br (finZToList spec.m_x u) (mkX vw) : ℂ)) = 0 := by
      have hall0 : (fun vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) =>
          (sbExactProdZ spec e0 br (finZToList spec.m_x u) (mkX vw) : ℂ)) = fun _ => 0 := by
        funext vw
        have hJ0_gt : ¬ (sbEvalJ spec e0 br (finZToList spec.m_x u) (mkX vw)
            ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤
            sbCutoffAt spec ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩) := by
          rw [sbCutoffAt_zero]
          have hcast := sbEvalJ_cast_zero spec e0 br (finZToList spec.m_x u) (mkX vw)
          simp_rw [hmkX_x] at hcast
          omega
        have hp0 : sbExactProdZ spec e0 br (finZToList spec.m_x u) (mkX vw) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩)
            (by simp [hJ0_gt])
        simp [hp0]
      rw [hall0, tsum_zero]
    rw [hts0, mul_zero]

/-! ## Section 3: Sparse 3-Term Quadratic Builder, Positive Definiteness, & Fubini Mass Bound -/

/-- A sparse 3-variable rational affine form `∑ a : Fin 3, coeff a * X[idx a] + shift` on `Fin N`. -/
structure Aff3 (N : ℕ) where
  idx : Fin 3 → Fin N
  coeff : Fin 3 → ℚ
  shift : ℚ

def Aff3.evalR {N : ℕ} (f : Aff3 N) (X : Fin N → ℝ) : ℝ :=
  (∑ a : Fin 3, (f.coeff a : ℝ) * X (f.idx a)) + (f.shift : ℝ)

def Aff3.sqMat {N : ℕ} (f : Aff3 N) (w : ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun r c =>
    w * ∑ a : Fin 3, ∑ b : Fin 3, if f.idx a = r ∧ f.idx b = c then f.coeff a * f.coeff b else 0

def Aff3.sqLin {N : ℕ} (f : Aff3 N) (w : ℚ) : Fin N → ℚ :=
  fun r => w * ∑ a : Fin 3, if f.idx a = r then 2 * f.shift * f.coeff a else 0

def Aff3.sqConst {N : ℕ} (f : Aff3 N) (w : ℚ) : ℚ :=
  w * f.shift ^ 2

theorem Aff3.sqMat_symm {N : ℕ} (f : Aff3 N) (w : ℚ) :
    (f.sqMat w).transpose = f.sqMat w := by
  ext r c
  simp only [Matrix.transpose_apply, sqMat, Matrix.of_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : f.idx a = r ∧ f.idx b = c
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, mul_comm]
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]

theorem Aff3.sqMat_quad {N : ℕ} (f : Aff3 N) (w : ℚ) (X : Fin N → ℝ) :
    matQuad ((f.sqMat w).map (Rat.cast : ℚ → ℝ)) X =
      (w : ℝ) * (∑ a : Fin 3, (f.coeff a : ℝ) * X (f.idx a)) ^ 2 := by
  unfold matQuad sqMat
  simp only [Matrix.map_apply, Matrix.of_apply, Rat.cast_mul, Rat.cast_sum]
  have h1 : ∀ r c : Fin N,
      X r * ((w : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3,
        ((if f.idx a = r ∧ f.idx b = c then f.coeff a * f.coeff b else 0 : ℚ) : ℝ))) * X c =
      (w : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        if f.idx a = r ∧ f.idx b = c then ((f.coeff a : ℝ) * X (f.idx a)) * ((f.coeff b : ℝ) * X (f.idx b)) else 0 := by
    intro r c
    rw [show X r * ((w : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3,
        ((if f.idx a = r ∧ f.idx b = c then f.coeff a * f.coeff b else 0 : ℚ) : ℝ))) * X c =
      (w : ℝ) * ((∑ a : Fin 3, ∑ b : Fin 3,
        ((if f.idx a = r ∧ f.idx b = c then f.coeff a * f.coeff b else 0 : ℚ) : ℝ)) * X r * X c) by ring]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · obtain ⟨hr, hc⟩ := h
      rw [hr, hc]; push_cast; ring
    · simp only [Rat.cast_zero, zero_mul]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [sq, Finset.sum_mul_sum]
  trans ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin N, ∑ c : Fin N,
      if f.idx a = r ∧ f.idx b = c then ((f.coeff a : ℝ) * X (f.idx a)) * ((f.coeff b : ℝ) * X (f.idx b)) else 0
  · trans ∑ r : Fin N, ∑ a : Fin 3, ∑ c : Fin N, ∑ b : Fin 3,
        if f.idx a = r ∧ f.idx b = c then ((f.coeff a : ℝ) * X (f.idx a)) * ((f.coeff b : ℝ) * X (f.idx b)) else 0
    · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans ∑ r : Fin N, ∑ b : Fin 3, ∑ c : Fin N,
          if f.idx a = r ∧ f.idx b = c then ((f.coeff a : ℝ) * X (f.idx a)) * ((f.coeff b : ℝ) * X (f.idx b)) else 0
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (f.idx a)]
    · rw [Finset.sum_eq_single (f.idx b)]
      · simp
      · intro c _ hne; rw [if_neg (fun h => hne h.2.symm)]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r _ hne
      exact Finset.sum_eq_zero fun c _ => if_neg (fun h => hne h.1.symm)
    · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem Aff3.sq_affineQuadR {N : ℕ} (f : Aff3 N) (w : ℚ) (X : Fin N → ℝ) :
    affineQuadR (f.sqMat w) (f.sqLin w) (f.sqConst w) X = (w : ℝ) * (f.evalR X) ^ 2 := by
  unfold affineQuadR
  rw [f.sqMat_quad]
  have hlin : ∑ r : Fin N, ((f.sqLin w r : ℚ) : ℝ) * X r =
      (w : ℝ) * (2 * (f.shift : ℝ) * ∑ a : Fin 3, (f.coeff a : ℝ) * X (f.idx a)) := by
    unfold sqLin
    simp only [Rat.cast_mul, Rat.cast_sum]
    have h1 : ∀ r : Fin N,
        (w : ℝ) * (∑ a : Fin 3, ((if f.idx a = r then 2 * f.shift * f.coeff a else 0 : ℚ) : ℝ)) * X r =
        (w : ℝ) * ∑ a : Fin 3, if f.idx a = r then 2 * (f.shift : ℝ) * ((f.coeff a : ℝ) * X (f.idx a)) else 0 := by
      intro r
      rw [mul_assoc]
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · rw [h]; push_cast; ring
      · simp
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f.idx a)]
    · simp
    · intro r _ hne; rw [if_neg hne.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hlin]
  unfold sqConst evalR
  push_cast; ring

theorem Aff3.sq_quadPhase {N : ℕ} (f : Aff3 N) (w : ℚ) (X : Fin N → ℤ) :
    quadPhase (f.sqMat w) (f.sqLin w) (f.sqConst w) X =
      (w : ℝ) * (f.evalR (fun i => (X i : ℝ))) ^ 2 := by
  have h := f.sq_affineQuadR w (fun i => (X i : ℝ))
  unfold affineQuadR matQuad at h
  unfold quadPhase quadPhaseQ
  push_cast
  rw [← h]
  simp only [Matrix.map_apply]

/-- List of `Aff3` terms forming constraint `j : Fin spec.numConstraints`. -/
def sbConstraintAff3 (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (j : Fin spec.numConstraints) : List (Aff3 spec.totalDim) :=
  if htot : 0 < spec.totalDim then
    let z0 : Fin spec.totalDim := ⟨0, htot⟩
    if j.val = 0 then
      List.ofFn fun q : Fin spec.m_x =>
        let ix : Fin spec.totalDim := ⟨spec.s + q.val, by
          unfold ShortBoxSpec.totalDim
          have : spec.m_x ≤ spec.m_x * (2 * spec.depth + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega⟩
        ⟨![ix, z0, z0], ![1, 0, 0], 0⟩
    else if j.val = 2 * spec.depth + 1 then
      List.ofFn fun q : Fin spec.m_x =>
        let yv := yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits spec.depth q
        let iy : Fin spec.totalDim := ⟨yv.1, yVar_idx_lt_totalDim spec e0Mask branchDigits le_rfl q⟩
        ⟨![iy, z0, z0], ![1, 0, 0], (yv.2 - (termVec.getD q.val 0 : ℤ) : ℚ)⟩
    else
      let t := (j.val - 1) / 2
      if ht : t < spec.depth then
        let A_t : ℕ := (spec.sched.getD t (0, 0)).1
        let B_t : ℕ := A_t ^ 2 + 1
        if (j.val - 1) % 2 = 0 then
          (List.ofFn fun q : Fin spec.m_x =>
            let yv := yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q
            let iy : Fin spec.totalDim := ⟨yv.1, yVar_idx_lt_totalDim spec e0Mask branchDigits ht.le q⟩
            let iv : Fin spec.totalDim := ⟨spec.s + spec.m_x * (2 * t + 1) + q.val, by
              unfold ShortBoxSpec.totalDim
              have h1 : 2 * t + 2 ≤ 2 * spec.depth + 1 := by omega
              have h2 : spec.m_x * (2 * t + 1) + spec.m_x = spec.m_x * (2 * t + 2) := by ring
              have h3 : spec.m_x * (2 * t + 2) ≤ spec.m_x * (2 * spec.depth + 1) :=
                Nat.mul_le_mul_left _ h1
              omega⟩
            let iw : Fin spec.totalDim := ⟨spec.s + spec.m_x * (2 * t + 2) + q.val, by
              unfold ShortBoxSpec.totalDim
              have h1 : 2 * t + 3 ≤ 2 * spec.depth + 1 := by omega
              have h2 : spec.m_x * (2 * t + 2) + spec.m_x = spec.m_x * (2 * t + 3) := by ring
              have h3 : spec.m_x * (2 * t + 3) ≤ spec.m_x * (2 * spec.depth + 1) :=
                Nat.mul_le_mul_left _ h1
              omega⟩
            ⟨![iy, iv, iw], ![1, -((B_t : ℤ) : ℚ), -((A_t : ℤ) : ℚ)], (yv.2 : ℚ)⟩) ++
          (List.ofFn fun q : Fin spec.m_x =>
            let iw : Fin spec.totalDim := ⟨spec.s + spec.m_x * (2 * t + 2) + q.val, by
              unfold ShortBoxSpec.totalDim
              have h1 : 2 * t + 3 ≤ 2 * spec.depth + 1 := by omega
              have h2 : spec.m_x * (2 * t + 2) + spec.m_x = spec.m_x * (2 * t + 3) := by ring
              have h3 : spec.m_x * (2 * t + 3) ≤ spec.m_x * (2 * spec.depth + 1) :=
                Nat.mul_le_mul_left _ h1
              omega⟩
            ⟨![iw, z0, z0], ![1, 0, 0], 0⟩)
        else
          List.ofFn fun q : Fin spec.m_x =>
            let yv := yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q
            let iy : Fin spec.totalDim := ⟨yv.1, yVar_idx_lt_totalDim spec e0Mask branchDigits ht.le q⟩
            if branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0 then
              ⟨![iy, z0, z0], ![1, 0, 0], (yv.2 : ℚ)⟩
            else
              ⟨![z0, z0, z0], ![0, 0, 0], 0⟩
      else []
  else []

/-- Exact real evaluation of constraint `j` from `sbConstraintAff3`. -/
noncomputable def sbConstraintEvalR (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (j : Fin spec.numConstraints) (X : Fin spec.totalDim → ℝ) : ℝ :=
  ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => (f.evalR X) ^ 2).sum

theorem sbConstraintEvalR_nonneg (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (j : Fin spec.numConstraints) (X : Fin spec.totalDim → ℝ) :
    0 ≤ sbConstraintEvalR spec e0Mask branchDigits termVec j X := by
  unfold sbConstraintEvalR
  exact List.sum_nonneg fun x hx => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _

/-- Exact agreement between `sbConstraintEvalR` on integer vectors `X` and `sbEvalJ`! -/
theorem sbConstraintEvalR_int (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (j : Fin spec.numConstraints) (X : Fin spec.totalDim → ℤ) :
    sbConstraintEvalR spec e0Mask branchDigits termVec j (fun i => (X i : ℝ)) =
      (sbEvalJ spec e0Mask branchDigits termVec X j : ℝ) := by
  unfold sbConstraintEvalR sbConstraintAff3
  by_cases htot : 0 < spec.totalDim
  · rw [dif_pos htot]
    have hmap_ofFn : ∀ {m : ℕ} (g : Fin m → Aff3 spec.totalDim),
        ((List.ofFn g).map fun f => (f.evalR (fun i => (X i : ℝ))) ^ 2).sum =
        ∑ q : Fin m, ((g q).evalR (fun i => (X i : ℝ))) ^ 2 := fun g => by
      rw [List.map_ofFn, List.sum_ofFn]; rfl
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, hmap_ofFn]
      have hjeq : j = ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext hj0
      rw [hjeq]
      have hc := sbEvalJ_cast_zero spec e0Mask branchDigits termVec X
      have hcr : (sbEvalJ spec e0Mask branchDigits termVec X ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) =
          ∑ q : Fin spec.m_x, ((extractX spec X q : ℤ) : ℝ) ^ 2 := by exact_mod_cast hc
      rw [hcr]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [Aff3.evalR, Fin.sum_univ_three, extractX]
    · rw [if_neg hj0]
      by_cases hjlast : j.val = 2 * spec.depth + 1
      · rw [if_pos hjlast, hmap_ofFn]
        have hjeq : j = ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := Fin.ext hjlast
        rw [hjeq]
        have hc := sbEvalJ_cast_term spec e0Mask branchDigits termVec X
        have hcr : (sbEvalJ spec e0Mask branchDigits termVec X
            ⟨2 * spec.depth + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) =
            ∑ q : Fin spec.m_x, ((evalY spec e0Mask branchDigits le_rfl X q - (termVec.getD q.val 0 : ℤ) : ℤ) : ℝ) ^ 2 := by
          exact_mod_cast hc
        rw [hcr]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [Aff3.evalR, Fin.sum_univ_three, evalY]
        ring
      · rw [if_neg hjlast]
        set t := (j.val - 1) / 2
        have ht : t < spec.depth := by
          have := j.isLt; unfold ShortBoxSpec.numConstraints at this; omega
        rw [dif_pos ht]
        by_cases hmod : (j.val - 1) % 2 = 0
        · rw [if_pos hmod, List.map_append, List.sum_append, hmap_ofFn, hmap_ofFn, ← Finset.sum_add_distrib]
          have hjeq : j = ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := by
            apply Fin.ext; dsimp only; omega
          have hhc := sbEvalJ_cast_shell spec e0Mask branchDigits termVec X t ht
          dsimp only at hhc
          have hcr : (sbEvalJ spec e0Mask branchDigits termVec X j : ℝ) =
              ∑ q : Fin spec.m_x,
                (((evalY spec e0Mask branchDigits ht.le X q -
                  (((spec.sched.getD t (0, 0)).1 ^ 2 + 1 : ℕ) : ℤ) * extractV spec X t ht q -
                  ((spec.sched.getD t (0, 0)).1 : ℤ) * extractW spec X t ht q) ^ 2 +
                  (extractW spec X t ht q) ^ 2 : ℤ) : ℝ) := by
            rw [hjeq]; exact_mod_cast hhc
          rw [hcr]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp [Aff3.evalR, Fin.sum_univ_three, evalY, extractV, extractW]
          ring
        · rw [if_neg hmod, hmap_ofFn]
          have hjeq : j = ⟨2 * t + 2, by unfold ShortBoxSpec.numConstraints; omega⟩ := by
            apply Fin.ext; dsimp only; omega
          have hhc := sbEvalJ_cast_win spec e0Mask branchDigits termVec X t ht
          have hcr : (sbEvalJ spec e0Mask branchDigits termVec X j : ℝ) =
              ∑ q : Fin spec.m_x,
                if branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0 then
                  ((evalY spec e0Mask branchDigits ht.le X q : ℝ)) ^ 2
                else 0 := by
            rw [hjeq]
            have : ((∑ q : Fin spec.m_x,
                if branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0 then
                  (evalY spec e0Mask branchDigits ht.le X q) ^ 2 else 0 : ℤ) : ℝ) =
                ∑ q : Fin spec.m_x,
                  if branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0 then
                    ((evalY spec e0Mask branchDigits ht.le X q : ℝ)) ^ 2 else 0 := by
              push_cast; refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
            rw [← this]; exact_mod_cast hhc
          rw [hcr]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only
          by_cases hbr : branchDigits.getD (t * spec.m_x + q.val) 0 ≠ 0
          · have hbr' : branchDigits.getD ((j.val - 1) / 2 * spec.m_x + q.val) 0 ≠ 0 := hbr
            rw [if_pos hbr', if_pos hbr]
            simp [Aff3.evalR, Fin.sum_univ_three, evalY]
            rfl
          · have hbr' : ¬ branchDigits.getD ((j.val - 1) / 2 * spec.m_x + q.val) 0 ≠ 0 := hbr
            rw [if_neg hbr', if_neg hbr]
            simp [Aff3.evalR, Fin.sum_univ_three]
  · rw [dif_neg htot]
    have hmx0 : spec.m_x = 0 := by
      have := spec.s_add_mx_le_totalDim; omega
    simp only [List.map_nil, List.sum_nil]
    have hJ0 : sbEvalJ spec e0Mask branchDigits termVec X j = 0 := by
      unfold sbEvalJ
      haveI : IsEmpty (Fin spec.m_x) := by rw [hmx0]; infer_instance
      split_ifs <;> simp
    rw [hJ0, Nat.cast_zero]

/-- Rational matrix/linear/constant for the total ShortBox Gaussian form:
`G_tot(X) = G₀(z) + G₁(x) + Pf * ∑_{j : Fin numConstraints} J_j(X) / (m_j + 1)`. -/
def sbQuadMat (spec : ShortBoxSpec) (Pf : ℕ) (e0Mask : ℕ) (branchDigits termVec : List ℕ) :
    Matrix (Fin spec.totalDim) (Fin spec.totalDim) ℚ :=
  Matrix.of fun r c =>
    (if hr : r.val < spec.s then
      if hc : c.val < spec.s then spec.A₀ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
     else 0) +
    (if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
      if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0
     else 0) +
    ∑ j : Fin spec.numConstraints,
      let w : ℚ := (Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)
      ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqMat w r c).sum

def sbQuadLin (spec : ShortBoxSpec) (Pf : ℕ) (e0Mask : ℕ) (branchDigits termVec : List ℕ) :
    Fin spec.totalDim → ℚ :=
  fun r =>
    (if hr : r.val < spec.s then spec.β₀ ⟨r.val, hr⟩ else 0) +
    (if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
      spec.g1Lin ⟨r.val - spec.s, by omega⟩ else 0) +
    ∑ j : Fin spec.numConstraints,
      let w : ℚ := (Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)
      ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqLin w r).sum

def sbQuadConst (spec : ShortBoxSpec) (Pf : ℕ) (e0Mask : ℕ) (branchDigits termVec : List ℕ) : ℚ :=
  spec.γ₀ + spec.g1Const +
  ∑ j : Fin spec.numConstraints,
    let w : ℚ := (Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)
    ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqConst w).sum

/-- Rational matrix/linear/constant for the total ShortBox quadratic phase:
`Q_tot(X) = Q(z, x) + ∑_{j : Fin numConstraints} (b_j / L_j') * J_j(X)`. -/
def sbPhaseMat (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec freqDigits : List ℕ) :
    Matrix (Fin spec.totalDim) (Fin spec.totalDim) ℚ :=
  Matrix.of fun r c =>
    (if hr : r.val < spec.s + spec.m_x then
      if hc : c.val < spec.s + spec.m_x then spec.C_zx ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
     else 0) +
    ∑ j : Fin spec.numConstraints,
      let Lj := DampedFilter.period spec.numConstraints (sbCutoffAt spec) j
      let w : ℚ := (freqDigits.getD j.val 0 : ℚ) / (Lj : ℚ)
      ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqMat w r c).sum

def sbPhaseLin (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec freqDigits : List ℕ) :
    Fin spec.totalDim → ℚ :=
  fun r =>
    (if hr : r.val < spec.s + spec.m_x then spec.b_zx ⟨r.val, hr⟩ else 0) +
    ∑ j : Fin spec.numConstraints,
      let Lj := DampedFilter.period spec.numConstraints (sbCutoffAt spec) j
      let w : ℚ := (freqDigits.getD j.val 0 : ℚ) / (Lj : ℚ)
      ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqLin w r).sum

def sbPhaseConst (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec freqDigits : List ℕ) : ℚ :=
  spec.c_zx +
  ∑ j : Fin spec.numConstraints,
    let Lj := DampedFilter.period spec.numConstraints (sbCutoffAt spec) j
    let w : ℚ := (freqDigits.getD j.val 0 : ℚ) / (Lj : ℚ)
    ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqConst w).sum

/-- Exact evaluation bridge for `sbQuad`: `affineQuadR` equals `G₀(z) + G₁(x) + Pf * ∑ J_j / (m_j + 1)`! -/
theorem sbQuad_evalR_eq (spec : ShortBoxSpec) (Pf : ℕ) (e0Mask : ℕ) (branchDigits termVec : List ℕ)
    (X : Fin spec.totalDim → ℝ) :
    affineQuadR (sbQuadMat spec Pf e0Mask branchDigits termVec)
      (sbQuadLin spec Pf e0Mask branchDigits termVec)
      (sbQuadConst spec Pf e0Mask branchDigits termVec) X =
    affineQuadR spec.A₀ spec.β₀ spec.γ₀ (extractZ spec X) +
    spec.g1R (extractX spec X) +
    (Pf : ℝ) * ∑ j : Fin spec.numConstraints,
      sbConstraintEvalR spec e0Mask branchDigits termVec j X / ((sbCutoffAt spec j + 1 : ℕ) : ℝ) := by
  -- Helper for sum over a list of `Aff3`:
  have hlist_quad : ∀ (fs : List (Aff3 spec.totalDim)) (w : ℚ),
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        (((fs.map fun f => f.sqMat w r c).sum : ℚ) : ℝ) * X r * X c) +
      (∑ r : Fin spec.totalDim, (((fs.map fun f => f.sqLin w r).sum : ℚ) : ℝ) * X r) +
      (((fs.map fun f => f.sqConst w).sum : ℚ) : ℝ) =
      (w : ℝ) * (fs.map fun f => (f.evalR X) ^ 2).sum := by
    intro fs w
    induction fs with
    | nil => simp
    | cons f tl ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
      have hf := f.sq_affineQuadR w X
      unfold affineQuadR matQuad at hf
      simp only [Matrix.map_apply] at hf
      have hf' : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, (f.sqMat w r c : ℝ) * X r * X c) =
          ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, X r * (f.sqMat w r c : ℝ) * X c :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      linarith
  -- Split `matQuad` and linear part into `G₀`, `G₁`, and `∑ j` constraints:
  have hA0_quad :
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        ((if hr : r.val < spec.s then
            if hc : c.val < spec.s then spec.A₀ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
          else 0 : ℚ) : ℝ) * X r * X c) =
      matQuad (spec.A₀.map (Rat.cast : ℚ → ℝ)) (extractZ spec X) := by
    unfold matQuad
    have hemb : ∀ (g : Fin spec.totalDim → ℝ),
        (∀ r : Fin spec.totalDim, ¬ r.val < spec.s → g r = 0) →
        ∑ r : Fin spec.totalDim, g r =
          ∑ i : Fin spec.s, g ⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ := by
      intro g hg
      rw [← Finset.sum_subset (s₁ := Finset.univ.image fun i : Fin spec.s =>
          (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
      · exact Finset.sum_image (g := fun i : Fin spec.s => (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim))
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      · intro r _ hr
        apply hg r
        intro hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hemb _ (fun r hr => Finset.sum_eq_zero fun c _ => by simp [hr])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hemb _ (fun c hc => by simp [hc])]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [i.isLt, j.isLt, dite_true, Fin.eta, Matrix.map_apply, extractZ]
    ring
  have hg1_quad :
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        ((if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
            if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0
          else 0 : ℚ) : ℝ) * X r * X c) =
      ∑ q : Fin spec.m_x, (spec.g1Diag q : ℝ) * (extractX spec X q) ^ 2 := by
    have hdiag : ∀ r : Fin spec.totalDim,
        (∑ c : Fin spec.totalDim,
          ((if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
              if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0
            else 0 : ℚ) : ℝ) * X r * X c) =
        if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
          (spec.g1Diag ⟨r.val - spec.s, by omega⟩ : ℝ) * (X r) ^ 2
        else 0 := by
      intro r
      by_cases hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x
      · rw [dif_pos hr, Finset.sum_eq_single r]
        · simp [hr]; ring
        · intro c _ hne
          have hv : r.val ≠ c.val := fun h => hne (Fin.ext h.symm)
          simp [hr, hv]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [dif_neg hr]
        exact Finset.sum_eq_zero fun c _ => by simp [hr]
    simp_rw [hdiag]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun q : Fin spec.m_x =>
        (⟨spec.s + q.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hcond : spec.s ≤ spec.s + q.val ∧ spec.s + q.val < spec.s + spec.m_x := by omega
      rw [dif_pos hcond]
      simp [extractX]
    · intro r _ hr
      rw [dif_neg]
      rintro ⟨h1, h2⟩
      exact hr (Finset.mem_image.mpr ⟨⟨r.val - spec.s, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
  have hβ0_lin :
      (∑ r : Fin spec.totalDim, ((if hr : r.val < spec.s then spec.β₀ ⟨r.val, hr⟩ else 0 : ℚ) : ℝ) * X r) =
      ∑ i : Fin spec.s, (spec.β₀ i : ℝ) * extractZ spec X i := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun i : Fin spec.s =>
        (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (g := fun i : Fin spec.s => (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim))
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun i _ => by simp [extractZ]
    · intro r _ hr
      have hnot : ¬ r.val < spec.s := fun hlt =>
        hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  have hg1_lin :
      (∑ r : Fin spec.totalDim,
        ((if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
            spec.g1Lin ⟨r.val - spec.s, by omega⟩ else 0 : ℚ) : ℝ) * X r) =
      ∑ q : Fin spec.m_x, (spec.g1Lin q : ℝ) * extractX spec X q := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun q : Fin spec.m_x =>
        (⟨spec.s + q.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      refine Finset.sum_congr rfl fun q _ => by
        have hcond : spec.s ≤ spec.s + q.val ∧ spec.s + q.val < spec.s + spec.m_x := by omega
        rw [dif_pos hcond]; simp [extractX]
    · intro r _ hr
      have hnot : ¬ (spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x) := fun ⟨h1, h2⟩ =>
        hr (Finset.mem_image.mpr ⟨⟨r.val - spec.s, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
      simp [hnot]
  -- Assemble all pieces!
  unfold affineQuadR matQuad ShortBoxSpec.g1R sbQuadMat sbQuadLin sbQuadConst sbConstraintEvalR
  have hmq_comm : ∀ (M : Matrix (Fin spec.totalDim) (Fin spec.totalDim) ℚ),
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, X r * (M.map (Rat.cast : ℚ → ℝ) r c) * X c) =
      ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, (M r c : ℝ) * X r * X c := fun M =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by simp only [Matrix.map_apply]; ring
  rw [hmq_comm]
  simp only [Matrix.of_apply, Rat.cast_add, Rat.cast_sum, add_mul, Finset.sum_add_distrib]
  rw [hA0_quad, hg1_quad, hβ0_lin, hg1_lin]
  unfold matQuad
  -- Rearrange the `∑ j` double sums to match `hlist_quad`:
  have hJ_part :
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        (∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) : ℝ) * X r * X c) +
      (∑ r : Fin spec.totalDim,
        (∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqLin ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r).sum : ℚ) : ℝ) * X r) +
      (∑ j : Fin spec.numConstraints,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
            f.sqConst ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ))).sum : ℚ) : ℝ) =
      (Pf : ℝ) * ∑ j : Fin spec.numConstraints,
        ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => (f.evalR X) ^ 2).sum /
          ((sbCutoffAt spec j + 1 : ℕ) : ℝ) := by
    have h1 : ∀ r c : Fin spec.totalDim,
        (∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) : ℝ) * X r * X c =
        ∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c := fun r c => by
      rw [Finset.sum_mul, Finset.sum_mul]
    have h2 : ∀ r : Fin spec.totalDim,
        (∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqLin ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r).sum : ℚ) : ℝ) * X r =
        ∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqLin ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r).sum : ℚ) * X r := fun r => by
      rw [Finset.sum_mul]
    simp_rw [h1, h2]
    have hswap1 : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, ∑ j : Fin spec.numConstraints,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
            f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c) =
        ∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c := by
      trans ∑ r : Fin spec.totalDim, ∑ j : Fin spec.numConstraints, ∑ c : Fin spec.totalDim,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c
      · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · exact Finset.sum_comm
    have hswap2 : (∑ r : Fin spec.totalDim, ∑ j : Fin spec.numConstraints,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
            f.sqLin ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r).sum : ℚ) * X r) =
        ∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqLin ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r).sum : ℚ) * X r :=
      Finset.sum_comm
    rw [hswap1, hswap2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlist_quad]
    push_cast; ring
  linarith

set_option maxHeartbeats 600000 in
/-- Exact evaluation bridge for `sbPhase` on integer vectors `X : Fin spec.totalDim → ℤ`! -/
theorem sbPhase_eval_eq (spec : ShortBoxSpec) (e0Mask : ℕ) (branchDigits termVec freqDigits : List ℕ)
    (X : Fin spec.totalDim → ℤ) :
    quadPhase (sbPhaseMat spec e0Mask branchDigits termVec freqDigits)
      (sbPhaseLin spec e0Mask branchDigits termVec freqDigits)
      (sbPhaseConst spec e0Mask branchDigits termVec freqDigits) X =
    quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X)) +
    ∑ j : Fin spec.numConstraints,
      ((freqDigits.getD j.val 0 : ℝ) * (sbEvalJ spec e0Mask branchDigits termVec X j : ℝ)) /
        ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ) := by
  let Xr : Fin spec.totalDim → ℝ := fun i => (X i : ℝ)
  have hlist_quad : ∀ (fs : List (Aff3 spec.totalDim)) (w : ℚ),
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        (((fs.map fun f => f.sqMat w r c).sum : ℚ) : ℝ) * Xr r * Xr c) +
      (∑ r : Fin spec.totalDim, (((fs.map fun f => f.sqLin w r).sum : ℚ) : ℝ) * Xr r) +
      (((fs.map fun f => f.sqConst w).sum : ℚ) : ℝ) =
      (w : ℝ) * (fs.map fun f => (f.evalR Xr) ^ 2).sum := by
    intro fs w
    induction fs with
    | nil => simp
    | cons f tl ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
      have hf := f.sq_affineQuadR w Xr
      unfold affineQuadR matQuad at hf
      simp only [Matrix.map_apply] at hf
      have hf' : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, (f.sqMat w r c : ℝ) * Xr r * Xr c) =
          ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, Xr r * (f.sqMat w r c : ℝ) * Xr c :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      linarith
  have hC_part :
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        ((if hr : r.val < spec.s + spec.m_x then
            if hc : c.val < spec.s + spec.m_x then spec.C_zx ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
          else 0 : ℚ) : ℝ) * Xr r * Xr c) =
      ∑ r : Fin (spec.s + spec.m_x), ∑ c : Fin (spec.s + spec.m_x),
        (spec.C_zx r c : ℝ) * ((concatZX (extractZ spec X) (extractX spec X) r : ℤ) : ℝ) *
          ((concatZX (extractZ spec X) (extractX spec X) c : ℤ) : ℝ) := by
    have hcon : ∀ i : Fin (spec.s + spec.m_x),
        concatZX (extractZ spec X) (extractX spec X) i =
          X ⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ := fun i => by
      unfold concatZX extractZ extractX
      split_ifs with h
      · rfl
      · congr 1; exact Fin.ext (by dsimp only; omega)
    have hemb : ∀ (g : Fin spec.totalDim → ℝ),
        (∀ r : Fin spec.totalDim, ¬ r.val < spec.s + spec.m_x → g r = 0) →
        ∑ r : Fin spec.totalDim, g r =
          ∑ i : Fin (spec.s + spec.m_x), g ⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ := by
      intro g hg
      rw [← Finset.sum_subset (s₁ := Finset.univ.image fun i : Fin (spec.s + spec.m_x) =>
          (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
      · exact Finset.sum_image (g := fun i : Fin (spec.s + spec.m_x) =>
          (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim))
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      · intro r _ hr
        apply hg r; intro hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hemb _ (fun r hr => Finset.sum_eq_zero fun c _ => by simp [hr])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hemb _ (fun c hc => by simp [hc])]
    refine Finset.sum_congr rfl fun j _ => by simp [Xr, hcon]
  have hb_part :
      (∑ r : Fin spec.totalDim,
        ((if hr : r.val < spec.s + spec.m_x then spec.b_zx ⟨r.val, hr⟩ else 0 : ℚ) : ℝ) * Xr r) =
      ∑ i : Fin (spec.s + spec.m_x), (spec.b_zx i : ℝ) * ((concatZX (extractZ spec X) (extractX spec X) i : ℤ) : ℝ) := by
    have hcon : ∀ i : Fin (spec.s + spec.m_x),
        concatZX (extractZ spec X) (extractX spec X) i =
          X ⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ := fun i => by
      unfold concatZX extractZ extractX
      split_ifs with h
      · rfl
      · congr 1; exact Fin.ext (by dsimp only; omega)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun i : Fin (spec.s + spec.m_x) =>
        (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (g := fun i : Fin (spec.s + spec.m_x) =>
        (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim))
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun i _ => by simp [Xr, hcon]
    · intro r _ hr
      have hnot : ¬ r.val < spec.s + spec.m_x := fun hlt =>
        hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  let wj (j : Fin spec.numConstraints) : ℚ :=
    (freqDigits.getD j.val 0 : ℚ) / (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℚ)
  have hsum_j :
      (∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqMat (wj j) r c).sum : ℚ) * Xr r * Xr c) +
      (∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqLin (wj j) r).sum : ℚ) * Xr r) +
      (∑ j : Fin spec.numConstraints,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqConst (wj j)).sum : ℚ) : ℝ) =
      ∑ j : Fin spec.numConstraints,
        ((freqDigits.getD j.val 0 : ℝ) * (sbEvalJ spec e0Mask branchDigits termVec X j : ℝ)) /
          ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlist_quad]
    have hcr := sbConstraintEvalR_int spec e0Mask branchDigits termVec j X
    unfold sbConstraintEvalR at hcr
    change (wj j : ℝ) * ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => (f.evalR Xr) ^ 2).sum = _
    rw [hcr]
    dsimp only [wj]; push_cast; ring
  have hquad_split :
      (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        ((sbPhaseMat spec e0Mask branchDigits termVec freqDigits r c : ℚ) : ℝ) * ((X r : ℝ) * (X c : ℝ))) =
      (∑ r : Fin (spec.s + spec.m_x), ∑ c : Fin (spec.s + spec.m_x),
        (spec.C_zx r c : ℝ) * ((concatZX (extractZ spec X) (extractX spec X) r : ℤ) : ℝ) *
          ((concatZX (extractZ spec X) (extractX spec X) c : ℤ) : ℝ)) +
      (∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqMat (wj j) r c).sum : ℚ) * Xr r * Xr c) := by
    have hpt : ∀ r c : Fin spec.totalDim,
        ((sbPhaseMat spec e0Mask branchDigits termVec freqDigits r c : ℚ) : ℝ) * ((X r : ℝ) * (X c : ℝ)) =
        ((if hr : r.val < spec.s + spec.m_x then
            if hc : c.val < spec.s + spec.m_x then spec.C_zx ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0 : ℚ) : ℝ) * Xr r * Xr c +
        ∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
            f.sqMat (wj j) r c).sum : ℚ) * Xr r * Xr c := fun r c => by
      have hm : sbPhaseMat spec e0Mask branchDigits termVec freqDigits r c =
          (if hr : r.val < spec.s + spec.m_x then
            if hc : c.val < spec.s + spec.m_x then spec.C_zx ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0) +
          ∑ j : Fin spec.numConstraints,
            ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqMat (wj j) r c).sum := rfl
      rw [hm, Rat.cast_add, Rat.cast_sum, add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [Xr]; rw [mul_assoc]
      · refine Finset.sum_congr rfl fun j _ => by dsimp only [Xr]; rw [mul_assoc]
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => hpt r c]
    simp_rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) hC_part ?_
    trans ∑ r : Fin spec.totalDim, ∑ j : Fin spec.numConstraints, ∑ c : Fin spec.totalDim,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqMat (wj j) r c).sum : ℚ) * Xr r * Xr c
    · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    · exact Finset.sum_comm
  have hlin_split :
      (∑ r : Fin spec.totalDim,
        ((sbPhaseLin spec e0Mask branchDigits termVec freqDigits r : ℚ) : ℝ) * (X r : ℝ)) =
      (∑ i : Fin (spec.s + spec.m_x),
        (spec.b_zx i : ℝ) * ((concatZX (extractZ spec X) (extractX spec X) i : ℤ) : ℝ)) +
      (∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqLin (wj j) r).sum : ℚ) * Xr r) := by
    have hpt : ∀ r : Fin spec.totalDim,
        ((sbPhaseLin spec e0Mask branchDigits termVec freqDigits r : ℚ) : ℝ) * (X r : ℝ) =
        ((if hr : r.val < spec.s + spec.m_x then spec.b_zx ⟨r.val, hr⟩ else 0 : ℚ) : ℝ) * Xr r +
        ∑ j : Fin spec.numConstraints,
          (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
            f.sqLin (wj j) r).sum : ℚ) * Xr r := fun r => by
      have hl : sbPhaseLin spec e0Mask branchDigits termVec freqDigits r =
          (if hr : r.val < spec.s + spec.m_x then spec.b_zx ⟨r.val, hr⟩ else 0) +
          ∑ j : Fin spec.numConstraints,
            ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqLin (wj j) r).sum := rfl
      rw [hl, Rat.cast_add, Rat.cast_sum, add_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun r _ => hpt r, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hb_part Finset.sum_comm
  have hconst_split : ((sbPhaseConst spec e0Mask branchDigits termVec freqDigits : ℚ) : ℝ) =
      (spec.c_zx : ℝ) + ∑ j : Fin spec.numConstraints,
        (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
          f.sqConst (wj j)).sum : ℚ) := by
    have hc : sbPhaseConst spec e0Mask branchDigits termVec freqDigits =
        spec.c_zx + ∑ j : Fin spec.numConstraints,
          ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f => f.sqConst (wj j)).sum := rfl
    rw [hc, Rat.cast_add, Rat.cast_sum]
  have hC_assoc : (∑ r : Fin (spec.s + spec.m_x), ∑ c : Fin (spec.s + spec.m_x),
        ((concatZX (extractZ spec X) (extractX spec X) r : ℤ) : ℝ) * (spec.C_zx r c : ℝ) *
          ((concatZX (extractZ spec X) (extractX spec X) c : ℤ) : ℝ)) =
      ∑ r : Fin (spec.s + spec.m_x), ∑ c : Fin (spec.s + spec.m_x),
        (spec.C_zx r c : ℝ) * ((concatZX (extractZ spec X) (extractX spec X) r : ℤ) : ℝ) *
          ((concatZX (extractZ spec X) (extractX spec X) c : ℤ) : ℝ) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hL_assoc : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        (X r : ℝ) * ((sbPhaseMat spec e0Mask branchDigits termVec freqDigits r c : ℚ) : ℝ) * (X c : ℝ)) =
      ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
        ((sbPhaseMat spec e0Mask branchDigits termVec freqDigits r c : ℚ) : ℝ) * ((X r : ℝ) * (X c : ℝ)) :=
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  unfold quadPhase quadPhaseQ
  push_cast
  simp_rw [Rat.cast_sum] at hconst_split
  rw [hL_assoc, hquad_split, hlin_split, hconst_split, hC_assoc]
  linarith

set_option maxHeartbeats 600000 in
/-- Positive definiteness of `sbQuadMat` for every `Pf ≥ 1`! -/
theorem sbQuadMat_posDef {spec : ShortBoxSpec} (hv : spec.Valid) {Pf : ℕ} (hPf : 1 ≤ Pf)
    (e0Mask : ℕ) (branchDigits termVec : List ℕ) :
    ((sbQuadMat spec Pf e0Mask branchDigits termVec).map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hsymm_q : (sbQuadMat spec Pf e0Mask branchDigits termVec).transpose =
      sbQuadMat spec Pf e0Mask branchDigits termVec := by
    ext r c
    simp only [Matrix.transpose_apply, sbQuadMat, Matrix.of_apply]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · by_cases hr : r.val < spec.s <;> by_cases hc : c.val < spec.s
        · rw [dif_pos hc, dif_pos hr, dif_pos hr, dif_pos hc]
          have hA0s : (spec.A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian := hv.A₀_posDef.1
          have hrc := congrFun (congrFun hA0s ⟨r.val, hr⟩) ⟨c.val, hc⟩
          simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial] at hrc
          exact_mod_cast hrc
        · simp [hr, hc]
        · simp [hr, hc]
        · simp [hr, hc]
      · by_cases hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x
        · by_cases hc : spec.s ≤ c.val ∧ c.val < spec.s + spec.m_x
          · rw [dif_pos hc, dif_pos hr]
            by_cases heq : r.val = c.val
            · rw [if_pos heq.symm, if_pos heq]; congr 1; exact Fin.ext (by dsimp only; omega)
            · rw [if_neg (Ne.symm heq), if_neg heq]
          · rw [dif_neg hc, dif_pos hr, if_neg (by omega)]
        · by_cases hc : spec.s ≤ c.val ∧ c.val < spec.s + spec.m_x
          · rw [dif_pos hc, dif_neg hr, if_neg (by omega)]
          · rw [dif_neg hc, dif_neg hr]
    · refine Finset.sum_congr rfl fun j _ => ?_
      apply congrArg List.sum
      refine List.map_congr_left fun f _ => ?_
      exact congrFun (congrFun (f.sqMat_symm _) r) c
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun X hX => ?_⟩
  · ext r c
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact_mod_cast congrFun (congrFun hsymm_q r) c
  · -- Rewrite `X ⬝ᵥ M *ᵥ X` as `matQuad M X`:
    have hdot : star X ⬝ᵥ ((sbQuadMat spec Pf e0Mask branchDigits termVec).map (Rat.cast : ℚ → ℝ)) *ᵥ X =
        matQuad ((sbQuadMat spec Pf e0Mask branchDigits termVec).map (Rat.cast : ℚ → ℝ)) X := by
      unfold matQuad
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hdot]
    -- Compute `matQuad` explicitly as a sum of nonnegative terms!
    let homQuad (f : Aff3 spec.totalDim) : ℝ := (∑ a : Fin 3, (f.coeff a : ℝ) * X (f.idx a)) ^ 2
    have hmat_eq : matQuad ((sbQuadMat spec Pf e0Mask branchDigits termVec).map (Rat.cast : ℚ → ℝ)) X =
        matQuad (spec.A₀.map (Rat.cast : ℚ → ℝ)) (extractZ spec X) +
        (∑ q : Fin spec.m_x, (spec.g1Diag q : ℝ) * (extractX spec X q) ^ 2) +
        ∑ j : Fin spec.numConstraints,
          ((Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) *
            ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum := by
      -- Follow the exact same decomposition as `sbQuad_evalR_eq` (with shifts = 0):
      have hlist_m : ∀ (fs : List (Aff3 spec.totalDim)) (w : ℚ),
          (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
            (((fs.map fun f => f.sqMat w r c).sum : ℚ) : ℝ) * X r * X c) =
          (w : ℝ) * (fs.map homQuad).sum := by
        intro fs w
        induction fs with
        | nil => simp
        | cons f tl ih =>
          simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, Finset.sum_add_distrib, mul_add]
          have hf := f.sqMat_quad w X
          unfold matQuad at hf; simp only [Matrix.map_apply] at hf
          have hf' : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, (f.sqMat w r c : ℝ) * X r * X c) =
              ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, X r * (f.sqMat w r c : ℝ) * X c :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
          linarith
      have hmq_l : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
          X r * (((sbQuadMat spec Pf e0Mask branchDigits termVec).map (Rat.cast : ℚ → ℝ)) r c) * X c) =
          ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
            (((if hr : r.val < spec.s then
                if hc : c.val < spec.s then spec.A₀ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
               else 0 : ℚ) : ℝ) +
             ((if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
                if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0
               else 0 : ℚ) : ℝ) +
             ∑ j : Fin spec.numConstraints,
               (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                 f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ)) * X r * X c :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
          have hm : sbQuadMat spec Pf e0Mask branchDigits termVec r c =
              (if hr : r.val < spec.s then
                if hc : c.val < spec.s then spec.A₀ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0) +
              (if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
                if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0 else 0) +
              ∑ j : Fin spec.numConstraints,
                ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                  f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum := rfl
          simp only [Matrix.map_apply, hm, Rat.cast_add, Rat.cast_sum]
          ring
      have hmq_r : (∑ i : Fin spec.s, ∑ j : Fin spec.s,
          extractZ spec X i * ((spec.A₀.map (Rat.cast : ℚ → ℝ)) i j) * extractZ spec X j) =
          ∑ i : Fin spec.s, ∑ j : Fin spec.s, (spec.A₀ i j : ℝ) * extractZ spec X i * extractZ spec X j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Matrix.map_apply]; ring
      unfold matQuad
      rw [hmq_l, hmq_r]
      have hA0 : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
            ((if hr : r.val < spec.s then
                if hc : c.val < spec.s then spec.A₀ ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else 0 : ℚ) : ℝ) *
              X r * X c) =
          ∑ i : Fin spec.s, ∑ j : Fin spec.s, (spec.A₀ i j : ℝ) * extractZ spec X i * extractZ spec X j := by
        have hemb : ∀ (g : Fin spec.totalDim → ℝ),
            (∀ r : Fin spec.totalDim, ¬ r.val < spec.s → g r = 0) →
            ∑ r : Fin spec.totalDim, g r =
              ∑ i : Fin spec.s, g ⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ := by
          intro g hg
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fun i : Fin spec.s =>
              (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
          · exact Finset.sum_image (g := fun i : Fin spec.s =>
              (⟨i.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim))
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          · intro r _ hr; apply hg r; intro hlt
            exact hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [hemb _ (fun r hr => Finset.sum_eq_zero fun c _ => by simp [hr])]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hemb _ (fun c hc => by simp [hc])]
        refine Finset.sum_congr rfl fun j _ => by simp [extractZ]
      have hg1 : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
            ((if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
                if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0 else 0 : ℚ) : ℝ) *
              X r * X c) =
          ∑ q : Fin spec.m_x, (spec.g1Diag q : ℝ) * (extractX spec X q) ^ 2 := by
        have hdiag : ∀ r : Fin spec.totalDim,
            (∑ c : Fin spec.totalDim,
              ((if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
                  if r.val = c.val then spec.g1Diag ⟨r.val - spec.s, by omega⟩ else 0 else 0 : ℚ) : ℝ) *
                X r * X c) =
            if hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x then
              (spec.g1Diag ⟨r.val - spec.s, by omega⟩ : ℝ) * (X r) ^ 2 else 0 := by
          intro r
          by_cases hr : spec.s ≤ r.val ∧ r.val < spec.s + spec.m_x
          · rw [dif_pos hr, Finset.sum_eq_single r]
            · simp [hr]; ring
            · intro c _ hne; have : r.val ≠ c.val := fun h => hne (Fin.ext h.symm); simp [hr, this]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · rw [dif_neg hr]; exact Finset.sum_eq_zero fun c _ => by simp [hr]
        simp_rw [hdiag]
        rw [← Finset.sum_subset (s₁ := Finset.univ.image fun q : Fin spec.m_x =>
            (⟨spec.s + q.val, by have := spec.s_add_mx_le_totalDim; omega⟩ : Fin spec.totalDim)) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          refine Finset.sum_congr rfl fun q _ => by
            have hcond : spec.s ≤ spec.s + q.val ∧ spec.s + q.val < spec.s + spec.m_x := by omega
            rw [dif_pos hcond]; simp [extractX]
        · intro r _ hr; rw [dif_neg]; rintro ⟨h1, h2⟩
          exact hr (Finset.mem_image.mpr ⟨⟨r.val - spec.s, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
      have hJ : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
            (∑ j : Fin spec.numConstraints,
              (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) : ℝ) * X r * X c) =
          ∑ j : Fin spec.numConstraints,
            ((Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) *
              ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum := by
        have h1 : ∀ r c : Fin spec.totalDim,
            (∑ j : Fin spec.numConstraints,
              (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) : ℝ) * X r * X c =
            ∑ j : Fin spec.numConstraints,
              (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c := fun r c => by
          rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [h1]
        have hswap : (∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim, ∑ j : Fin spec.numConstraints,
            (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
              f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c) =
            ∑ j : Fin spec.numConstraints, ∑ r : Fin spec.totalDim, ∑ c : Fin spec.totalDim,
              (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c := by
          trans ∑ r : Fin spec.totalDim, ∑ j : Fin spec.numConstraints, ∑ c : Fin spec.totalDim,
              (((sbConstraintAff3 spec e0Mask branchDigits termVec j).map fun f =>
                f.sqMat ((Pf : ℚ) / ((sbCutoffAt spec j + 1 : ℕ) : ℚ)) r c).sum : ℚ) * X r * X c
          · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hlist_m]; push_cast; rfl
      have hdist : ∀ (g₁ g₂ g₃ : Fin spec.totalDim → Fin spec.totalDim → ℝ),
          (∑ r, ∑ c, (g₁ r c + g₂ r c + g₃ r c) * X r * X c) =
          (∑ r, ∑ c, g₁ r c * X r * X c) + (∑ r, ∑ c, g₂ r c * X r * X c) + (∑ r, ∑ c, g₃ r c * X r * X c) := fun _ _ _ => by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hdist, hA0, hg1]
      simp_rw [Rat.cast_sum]
      rw [hJ]
    rw [hmat_eq]
    -- Every term in `hmat_eq` is `≥ 0`! Suppose the sum is `≤ 0` and derive `X = 0`!
    have hPf_pos : (0 : ℝ) < (Pf : ℝ) := by exact_mod_cast hPf
    have hA0_nn : 0 ≤ matQuad (spec.A₀.map (Rat.cast : ℚ → ℝ)) (extractZ spec X) := by
      by_cases hz : extractZ spec X = 0
      · rw [hz]; unfold matQuad; simp
      · have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hv.A₀_posDef).2 hz
        have hd : star (extractZ spec X) ⬝ᵥ (spec.A₀.map (Rat.cast : ℚ → ℝ)) *ᵥ extractZ spec X =
            matQuad (spec.A₀.map (Rat.cast : ℚ → ℝ)) (extractZ spec X) := by
          unfold matQuad; simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        linarith
    have hg1_nn : 0 ≤ ∑ q : Fin spec.m_x, (spec.g1Diag q : ℝ) * (extractX spec X q) ^ 2 :=
      Finset.sum_nonneg fun q _ => mul_nonneg (by exact_mod_cast hv.g1_diag_nonneg q) (sq_nonneg _)
    have hJ_nn : ∀ j : Fin spec.numConstraints,
        0 ≤ ((Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) *
          ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum := fun j =>
      mul_nonneg (by positivity) (List.sum_nonneg fun y hy => by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy; exact sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ j : Fin spec.numConstraints,
        ((Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) *
          ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum :=
      Finset.sum_nonneg fun j _ => hJ_nn j
    by_contra hle
    push Not at hle
    -- Each component must be `0`!
    have hA0_zero : matQuad (spec.A₀.map (Rat.cast : ℚ → ℝ)) (extractZ spec X) = 0 := by linarith
    have hJ_zero : ∀ j : Fin spec.numConstraints,
        ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum = 0 := by
      intro j
      have hj0 : ((Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) *
          ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum = 0 := by
        have hle_sum : ((Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) *
            ((sbConstraintAff3 spec e0Mask branchDigits termVec j).map homQuad).sum ≤
            ∑ j' : Fin spec.numConstraints,
              ((Pf : ℝ) / ((sbCutoffAt spec j' + 1 : ℕ) : ℝ)) *
                ((sbConstraintAff3 spec e0Mask branchDigits termVec j').map homQuad).sum :=
          Finset.single_le_sum (fun j' _ => hJ_nn j') (Finset.mem_univ j)
        have := hJ_nn j
        linarith
      have hpos : (0 : ℝ) < (Pf : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ) := by positivity
      exact (mul_eq_zero.mp hj0).resolve_left hpos.ne'
    -- 1. `z = 0`:
    have hz0 : ∀ i : Fin spec.s, extractZ spec X i = 0 := by
      by_contra hne
      have hzn : extractZ spec X ≠ 0 := fun h => hne fun i => congrFun h i
      have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hv.A₀_posDef).2 hzn
      have hd : star (extractZ spec X) ⬝ᵥ (spec.A₀.map (Rat.cast : ℚ → ℝ)) *ᵥ extractZ spec X =
          matQuad (spec.A₀.map (Rat.cast : ℚ → ℝ)) (extractZ spec X) := by
        unfold matQuad; simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      linarith
    -- 2. `x = 0` (from `j = 0`):
    have htot_pos : 0 < spec.totalDim := by
      have := spec.s_add_mx_le_totalDim; have := hv.mx_pos; omega
    have hx0 : ∀ q : Fin spec.m_x, extractX spec X q = 0 := by
      have hj0 := hJ_zero ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩
      unfold sbConstraintAff3 at hj0
      rw [dif_pos htot_pos] at hj0
      simp only [ite_true, List.map_ofFn, List.sum_ofFn] at hj0
      intro q
      have hq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hj0 q (Finset.mem_univ q)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Rat.cast_one, one_mul,
        Rat.cast_zero, zero_mul, add_zero] at hq
      exact sq_eq_zero_iff.mp hq
    -- 3. By strong induction on index `k < spec.totalDim`, `X ⟨k, hk⟩ = 0`!
    have hX0 : ∀ k (hk : k < spec.totalDim), X ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        by_cases h1 : k < spec.s
        · exact hz0 ⟨k, h1⟩
        · by_cases h2 : k < spec.s + spec.m_x
          · have heq : (⟨k, hk⟩ : Fin spec.totalDim) =
                ⟨spec.s + (k - spec.s), by have := spec.s_add_mx_le_totalDim; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq]; exact hx0 ⟨k - spec.s, by omega⟩
          · -- `k` lies in layer `t` (`v_t` or `w_t`)!
            have hmx_pos : 0 < spec.m_x := hv.mx_pos
            set rem := k - (spec.s + spec.m_x)
            set t := rem / (2 * spec.m_x)
            set off := rem % (2 * spec.m_x)
            have ht : t < spec.depth := by
              unfold ShortBoxSpec.totalDim at hk
              have hrem : rem < 2 * spec.m_x * spec.depth := by
                have : spec.m_x * (2 * spec.depth + 1) = spec.m_x + 2 * spec.m_x * spec.depth := by ring
                omega
              exact Nat.div_lt_of_lt_mul (by linarith)
            have hjs := hJ_zero ⟨2 * t + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
            unfold sbConstraintAff3 at hjs
            rw [dif_pos htot_pos] at hjs
            have hne0 : 2 * t + 1 ≠ 0 := by omega
            have hnel : 2 * t + 1 ≠ 2 * spec.depth + 1 := by omega
            have hdiv : (2 * t + 1 - 1) / 2 = t := by omega
            have hmod : (2 * t + 1 - 1) % 2 = 0 := by omega
            simp only [hne0, hnel, ite_false, hdiv, ht, dite_true, hmod, ite_true,
              List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn] at hjs
            have ⟨hs1_0, hs2_0⟩ := (add_eq_zero_iff_of_nonneg
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hjs
            have hw_zero : ∀ q : Fin spec.m_x, extractW spec X t ht q = 0 := by
              intro q
              have hq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs2_0 q (Finset.mem_univ q)
              dsimp only [Function.comp_apply, homQuad] at hq
              simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Rat.cast_one, one_mul,
                Rat.cast_zero, zero_mul, add_zero] at hq
              exact sq_eq_zero_iff.mp hq
            by_cases hoff : off < spec.m_x
            · -- `k` is `v_{t, off}`! Use `yVar < s + m_x * (2*t + 1) ≤ k` + `w_{t, off} = 0`!
              let q : Fin spec.m_x := ⟨off, hoff⟩
              have hk_eq : k = spec.s + spec.m_x * (2 * t + 1) + q.val := by
                have hdm := Nat.div_add_mod rem (2 * spec.m_x)
                have h1' : spec.m_x * (2 * t + 1) = spec.m_x + 2 * spec.m_x * t := by ring
                have h2' : 2 * spec.m_x * t + off = rem := hdm
                have h3' : spec.s + spec.m_x + rem = k := by dsimp only [rem]; omega
                change k = spec.s + spec.m_x * (2 * t + 1) + off
                linarith
              have hq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs1_0 q (Finset.mem_univ q)
              dsimp only [Function.comp_apply, homQuad] at hq
              simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Rat.cast_one, one_mul,
                Rat.cast_neg, Rat.cast_intCast] at hq
              have hy_lt : (yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q).1 < k := by
                have := yVar_idx_lt spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q
                omega
              have hy_zero : X ⟨(yVar spec.s spec.m_x spec.lo spec.hi e0Mask branchDigits t q).1,
                  yVar_idx_lt_totalDim spec e0Mask branchDigits ht.le q⟩ = 0 := ih _ hy_lt _
              have hw_q : X ⟨spec.s + spec.m_x * (2 * t + 2) + q.val, _⟩ = 0 := hw_zero q
              have hlin0 := sq_eq_zero_iff.mp hq
              rw [hy_zero, hw_q] at hlin0
              set B_r : ℝ := (((spec.sched.getD t (0, 0)).1 ^ 2 + 1 : ℕ) : ℝ)
              have hBpos : (0 : ℝ) < B_r := by unfold B_r; positivity
              have hv_lt : spec.s + spec.m_x * (2 * t + 1) + q.val < spec.totalDim := by
                rw [← hk_eq]; exact hk
              have hv_eq0 : X ⟨spec.s + spec.m_x * (2 * t + 1) + q.val, hv_lt⟩ = 0 := by
                simp only [Int.cast_natCast, zero_add, mul_zero, add_zero] at hlin0
                exact (mul_eq_zero.mp hlin0).resolve_left (neg_ne_zero.mpr hBpos.ne')
              have hfin : (⟨k, hk⟩ : Fin spec.totalDim) =
                  ⟨spec.s + spec.m_x * (2 * t + 1) + q.val, hv_lt⟩ := Fin.ext hk_eq
              rw [hfin]; exact hv_eq0
            · -- `k` is `w_{t, off - m_x}`!
              have hoff2 : off < 2 * spec.m_x := Nat.mod_lt rem (by omega)
              let q : Fin spec.m_x := ⟨off - spec.m_x, by omega⟩
              have hk_eq : k = spec.s + spec.m_x * (2 * t + 2) + q.val := by
                have hdm := Nat.div_add_mod rem (2 * spec.m_x)
                have h1' : spec.m_x * (2 * t + 2) = 2 * spec.m_x + 2 * spec.m_x * t := by ring
                have h2' : 2 * spec.m_x * t + off = rem := hdm
                have h3' : spec.s + spec.m_x + rem = k := by dsimp only [rem]; omega
                have h4' : off - spec.m_x + spec.m_x = off := by omega
                change k = spec.s + spec.m_x * (2 * t + 2) + (off - spec.m_x)
                linarith
              have hw_lt : spec.s + spec.m_x * (2 * t + 2) + q.val < spec.totalDim := by
                rw [← hk_eq]; exact hk
              have hfin : (⟨k, hk⟩ : Fin spec.totalDim) =
                  ⟨spec.s + spec.m_x * (2 * t + 2) + q.val, hw_lt⟩ := Fin.ext hk_eq
              rw [hfin]; exact hw_zero q
    exact hX (funext fun i => hX0 i.val i.isLt)

/-- Explicit polynomial-bit-length mass bound exponent for `ShortBoxSpec`. -/
def sbMassBits (spec : ShortBoxSpec) : ℕ :=
  let m₀ := spec.m_x * spec.B₀ ^ 2
  spec.b₀ + spec.m_x * (2 * m₀ + 4).size +
    2 * spec.m_x * (spec.sched.map fun p => (2 * shellCutoff p.1 spec.m_x + 4).size).sum

/-- Helper: finite product of summable nonnegative functions over `Fin n`. -/
private lemma summable_pi_prod (n : ℕ) (h : Fin n → (ℤ × ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hnn : ∀ i, ∀ p, 0 ≤ h i p) (hsum : ∀ i, Summable (h i)) (hle : ∀ i, (∑' p, h i p) ≤ C) :
    Summable (fun F : Fin n → ℤ × ℤ => ∏ i : Fin n, h i (F i)) ∧
    (∑' F : Fin n → ℤ × ℤ, ∏ i : Fin n, h i (F i)) ≤ C ^ n := by
  induction n with
  | zero =>
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    rw [tsum_fintype, Finset.sum_eq_single Fin.elim0]
    · simp
    · intro g _ hne; exact (hne (funext fun i => i.elim0)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  | succ n ihn =>
    obtain ⟨htl_sum, htl_le⟩ := ihn (fun i => h i.succ)
      (fun i => hnn i.succ) (fun i => hsum i.succ) (fun i => hle i.succ)
    let eC : (ℤ × ℤ) × (Fin n → ℤ × ℤ) ≃ (Fin (n + 1) → ℤ × ℤ) :=
      Fin.consEquiv (fun _ => ℤ × ℤ)
    have hpair_sum : Summable (fun p : (ℤ × ℤ) × (Fin n → ℤ × ℤ) =>
        h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i)) := by
      rw [summable_prod_of_nonneg (f := fun p : (ℤ × ℤ) × (Fin n → ℤ × ℤ) =>
        h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i))
        (fun p => mul_nonneg (hnn 0 p.1) (Finset.prod_nonneg fun i _ => hnn i.succ (p.2 i)))]
      refine ⟨fun a => htl_sum.mul_left (h 0 a), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hsum 0).mul_right _
    have hcomp : (fun F : Fin (n + 1) → ℤ × ℤ => ∏ i : Fin (n + 1), h i (F i)) ∘ eC =
        fun p : (ℤ × ℤ) × (Fin n → ℤ × ℤ) => h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i) := by
      funext p; simp [eC, Fin.prod_univ_succ]
    have hsum_n1 : Summable (fun F : Fin (n + 1) → ℤ × ℤ => ∏ i : Fin (n + 1), h i (F i)) := by
      rw [← eC.summable_iff, hcomp]; exact hpair_sum
    refine ⟨hsum_n1, ?_⟩
    rw [← eC.tsum_eq (fun F : Fin (n + 1) → ℤ × ℤ => ∏ i : Fin (n + 1), h i (F i))]
    have hts_c : (∑' c : (ℤ × ℤ) × (Fin n → ℤ × ℤ), ∏ i : Fin (n + 1), h i (eC c i)) =
        ∑' p : (ℤ × ℤ) × (Fin n → ℤ × ℤ), h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i) :=
      tsum_congr fun p => congrFun hcomp p
    rw [hts_c, hpair_sum.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, pow_succ']
    exact mul_le_mul (hle 0) htl_le (tsum_nonneg fun _ => Finset.prod_nonneg fun i _ => hnn i.succ _) hC

set_option maxHeartbeats 3200000 in
/-- Triangular Fubini mass bound:
`∑'_{X : Fin totalDim → ℤ} exp(-π (G₀(z) + G₁(x) + (1/2) * potential(X))) ≤ 2 ^ sbMassBits spec`! -/
theorem sbMass_le {spec : ShortBoxSpec} (hv : spec.Valid)
    (e0Mask : ℕ) (branchDigits termVec : List ℕ) :
    let pot (X : Fin spec.totalDim → ℤ) : ℝ :=
      DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0Mask branchDigits termVec X)
    let f (X : Fin spec.totalDim → ℤ) : ℝ :=
      Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
        spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) + pot X / 2))
    Summable f ∧ (∑' X : Fin spec.totalDim → ℤ, f X) ≤ (2 : ℝ) ^ sbMassBits spec := by
  intro pot f
  -- Reindex `Fin totalDim → ℤ` as `(z, x, vw)` via an explicit `Equiv`!
  let eBlock : (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
      (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) ≃ (Fin spec.totalDim → ℤ) :=
    { toFun := fun ⟨z, x, vw⟩ idx =>
        if h1 : idx.val < spec.s then z ⟨idx.val, h1⟩
        else if h2 : idx.val < spec.s + spec.m_x then x ⟨idx.val - spec.s, by omega⟩
        else
          let rem := idx.val - (spec.s + spec.m_x)
          let t := rem / (2 * spec.m_x)
          let off := rem % (2 * spec.m_x)
          if ht : t < spec.depth then
            if hq : off < spec.m_x then (vw ⟨t, ht⟩).1 ⟨off, hq⟩
            else (vw ⟨t, ht⟩).2 ⟨off - spec.m_x, by
              have hmx := hv.mx_pos
              have hoff : off < 2 * spec.m_x := Nat.mod_lt rem (by omega)
              omega⟩
          else 0
      invFun := fun X => (extractZ spec X, extractX spec X,
        fun t => (extractV spec X t.val t.isLt, extractW spec X t.val t.isLt))
      left_inv := fun ⟨z, x, vw⟩ => by
        have hmx : 0 < spec.m_x := hv.mx_pos
        refine Prod.ext (funext fun i => by simp only [extractZ, i.isLt, dite_true])
          (Prod.ext (funext fun q => by
              simp only [extractX]
              rw [dif_neg (by omega), dif_pos (by omega)]
              congr 1; exact Fin.ext (by simp))
            (funext fun t => Prod.ext (funext fun q => ?_) (funext fun q => ?_)))
        · simp only [extractV]
          have h1 : ¬ (spec.s + spec.m_x * (2 * t.val + 1) + q.val < spec.s) := by omega
          have h2 : ¬ (spec.s + spec.m_x * (2 * t.val + 1) + q.val < spec.s + spec.m_x) := by
            have : spec.m_x ≤ spec.m_x * (2 * t.val + 1) := Nat.le_mul_of_pos_right _ (by omega)
            omega
          rw [dif_neg h1, dif_neg h2]
          have hrem : spec.s + spec.m_x * (2 * t.val + 1) + q.val - (spec.s + spec.m_x) =
              2 * spec.m_x * t.val + q.val := by
            have : spec.m_x * (2 * t.val + 1) = spec.m_x + 2 * spec.m_x * t.val := by ring
            omega
          have hdiv : (2 * spec.m_x * t.val + q.val) / (2 * spec.m_x) = t.val := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (2 * spec.m_x * t.val + q.val) % (2 * spec.m_x) = q.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp only [hrem, hdiv, hmod, t.isLt, dite_true, q.isLt]
        · simp only [extractW]
          have h1 : ¬ (spec.s + spec.m_x * (2 * t.val + 2) + q.val < spec.s) := by omega
          have h2 : ¬ (spec.s + spec.m_x * (2 * t.val + 2) + q.val < spec.s + spec.m_x) := by
            have : spec.m_x ≤ spec.m_x * (2 * t.val + 2) := Nat.le_mul_of_pos_right _ (by omega)
            omega
          rw [dif_neg h1, dif_neg h2]
          have hrem : spec.s + spec.m_x * (2 * t.val + 2) + q.val - (spec.s + spec.m_x) =
              2 * spec.m_x * t.val + (spec.m_x + q.val) := by
            have : spec.m_x * (2 * t.val + 2) = spec.m_x + 2 * spec.m_x * t.val + spec.m_x := by ring
            omega
          have hdiv : (2 * spec.m_x * t.val + (spec.m_x + q.val)) / (2 * spec.m_x) = t.val := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (2 * spec.m_x * t.val + (spec.m_x + q.val)) % (2 * spec.m_x) = spec.m_x + q.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hnot : ¬ (spec.m_x + q.val < spec.m_x) := by omega
          simp only [hrem, hdiv, hmod, t.isLt, dite_true, hnot, dite_false, Nat.add_sub_cancel_left]
      right_inv := fun X => by
        have hmx : 0 < spec.m_x := hv.mx_pos
        funext idx
        by_cases h1 : idx.val < spec.s
        · simp only [h1, dite_true, extractZ]
        · by_cases h2 : idx.val < spec.s + spec.m_x
          · simp only [h1, h2, dite_false, dite_true, extractX]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · simp only [h1, h2, dite_false]
            set rem := idx.val - (spec.s + spec.m_x)
            set t := rem / (2 * spec.m_x)
            set off := rem % (2 * spec.m_x)
            have ht : t < spec.depth := by
              have hlt := idx.isLt; unfold ShortBoxSpec.totalDim at hlt
              have hrem : rem < 2 * spec.m_x * spec.depth := by
                have : spec.m_x * (2 * spec.depth + 1) = spec.m_x + 2 * spec.m_x * spec.depth := by ring
                omega
              exact Nat.div_lt_of_lt_mul (by linarith)
            rw [dif_pos ht]
            have hdm := Nat.div_add_mod rem (2 * spec.m_x)
            by_cases hq : off < spec.m_x
            · rw [dif_pos hq]; simp only [extractV]
              congr 1; exact Fin.ext (by
                change spec.s + spec.m_x * (2 * t + 1) + off = idx.val
                have h1' : spec.m_x * (2 * t + 1) = spec.m_x + 2 * spec.m_x * t := by ring
                have h2' : 2 * spec.m_x * t + off = rem := hdm
                have h3' : spec.s + spec.m_x + rem = idx.val := by dsimp only [rem]; omega
                linarith)
            · rw [dif_neg hq]; simp only [extractW]
              have hoff2 : off < 2 * spec.m_x := Nat.mod_lt rem (by omega)
              congr 1; exact Fin.ext (by
                change spec.s + spec.m_x * (2 * t + 2) + (off - spec.m_x) = idx.val
                have h1' : spec.m_x * (2 * t + 2) = 2 * spec.m_x + 2 * spec.m_x * t := by ring
                have h2' : 2 * spec.m_x * t + off = rem := hdm
                have h3' : spec.s + spec.m_x + rem = idx.val := by dsimp only [rem]; omega
                have h4' : off - spec.m_x + spec.m_x = off := by omega
                linarith) }
  -- Define the separable upper-bound majorant `M(z, x, vw)` that drops `G₁(x)`, `J_{win,t}`, `J_{term}`:
  let m₀ := spec.m_x * spec.B₀ ^ 2
  let shellFactor (t : ℕ) (ht : t < spec.depth) (y_t v_t w_t : Fin spec.m_x → ℤ) : ℝ :=
    let A_t := (spec.sched.getD t (0, 0)).1
    let B_t : ℝ := ((A_t ^ 2 + 1 : ℕ) : ℝ)
    let H_t := shellCutoff A_t spec.m_x
    Real.exp (-Real.pi * (∑ q : Fin spec.m_x,
      (((y_t q : ℝ) - B_t * (v_t q : ℝ) - (A_t : ℝ) * (w_t q : ℝ)) ^ 2 + (w_t q : ℝ) ^ 2)) /
      (2 * ((H_t + 1 : ℕ) : ℝ)))
  -- 1-layer shell sum bound: for ANY fixed `y_t : Fin m_x → ℤ`,
  -- `Summable (fun vw => shellFactor t ht y_t vw.1 vw.2)` and its `tsum ≤ (2 * H_t + 4)^(2 * m_x)`!
  have hlayer_bound : ∀ (t : ℕ) (ht : t < spec.depth) (y_t : Fin spec.m_x → ℤ),
      let H_t := shellCutoff (spec.sched.getD t (0, 0)).1 spec.m_x
      Summable (fun vw : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) => shellFactor t ht y_t vw.1 vw.2) ∧
      (∑' vw : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ), shellFactor t ht y_t vw.1 vw.2) ≤
        ((2 * H_t + 4 : ℕ) : ℝ) ^ (2 * spec.m_x) := by
    intro t ht y_t H_t
    set A_t := (spec.sched.getD t (0, 0)).1
    set B_t : ℝ := ((A_t ^ 2 + 1 : ℕ) : ℝ)
    have hB_ge1 : (1 : ℝ) ≤ B_t := by
      unfold B_t; exact_mod_cast (by omega : 1 ≤ A_t ^ 2 + 1)
    have hH_pos : (0 : ℝ) < (2 * ((H_t + 1 : ℕ) : ℝ)) := by positivity
    -- Factor over `q : Fin m_x` and then `(v q, w q)`:
    have h1d_vw : ∀ q : Fin spec.m_x,
        let gq : ℤ × ℤ → ℝ := fun p =>
          Real.exp (-Real.pi * (((y_t q : ℝ) - B_t * (p.1 : ℝ) - (A_t : ℝ) * (p.2 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) /
            (2 * ((H_t + 1 : ℕ) : ℝ)))
        Summable gq ∧ (∑' p : ℤ × ℤ, gq p) ≤ ((2 * H_t + 4 : ℕ) : ℝ) ^ 2 := by
      intro q gq
      set c_w : ℝ := 1 / (2 * ((H_t + 1 : ℕ) : ℝ))
      set c_v : ℝ := B_t ^ 2 / (2 * ((H_t + 1 : ℕ) : ℝ))
      have hcw : 0 < c_w := by unfold c_w; positivity
      have hcv : 0 < c_v := by unfold c_v; positivity
      have hfac : ∀ v w : ℤ, gq (v, w) =
          Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2) *
          Real.exp (-Real.pi * c_v * ((v : ℝ) - ((y_t q : ℝ) - (A_t : ℝ) * (w : ℝ)) / B_t) ^ 2) := fun v w => by
        unfold gq c_w c_v
        rw [← Real.exp_add]
        congr 1
        have hBne : B_t ≠ 0 := by linarith
        field_simp [hBne]
        ring
      have hv_sum : ∀ w : ℤ,
          Summable (fun v : ℤ => Real.exp (-Real.pi * c_v * ((v : ℝ) - ((y_t q : ℝ) - (A_t : ℝ) * (w : ℝ)) / B_t) ^ 2)) ∧
          (∑' v : ℤ, Real.exp (-Real.pi * c_v * ((v : ℝ) - ((y_t q : ℝ) - (A_t : ℝ) * (w : ℝ)) / B_t) ^ 2)) ≤
            2 + 1 / √c_v := fun w => by
        simpa [mul_assoc] using tsum_int_gaussian_le hcv (((y_t q : ℝ) - (A_t : ℝ) * (w : ℝ)) / B_t)
      have hw_sum : Summable (fun w : ℤ => Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2)) ∧
          (∑' w : ℤ, Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2)) ≤ 2 + 1 / √c_w := by
        simpa [mul_assoc] using tsum_int_gaussian_le hcw 0
      have hsq_le : 2 + 1 / √c_w ≤ ((2 * H_t + 4 : ℕ) : ℝ) ∧ 2 + 1 / √c_v ≤ ((2 * H_t + 4 : ℕ) : ℝ) := by
        have h1 : 1 / √c_w = √(2 * ((H_t + 1 : ℕ) : ℝ)) := by
          unfold c_w; rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
        have h2 : 1 / √c_v = √(2 * ((H_t + 1 : ℕ) : ℝ)) / B_t := by
          unfold c_v; rw [Real.sqrt_div (sq_nonneg B_t), Real.sqrt_sq (by linarith), one_div_div]
        have h3 : √(2 * ((H_t + 1 : ℕ) : ℝ)) ≤ 2 * ((H_t + 1 : ℕ) : ℝ) := by
          have hH1 : (1 : ℝ) ≤ ((H_t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ H_t + 1)
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        have h4 : √(2 * ((H_t + 1 : ℕ) : ℝ)) / B_t ≤ √(2 * ((H_t + 1 : ℕ) : ℝ)) :=
          div_le_self (Real.sqrt_nonneg _) hB_ge1
        rw [h1, h2]
        push_cast at h3 h4 ⊢; constructor <;> linarith
      -- Summability on `ℤ × ℤ` via `Equiv.prodComm` + `summable_prod_of_nonneg`:
      let gq' : ℤ × ℤ → ℝ := fun p => gq (p.2, p.1)
      have hinner_sum : ∀ w : ℤ, Summable (fun v : ℤ => gq' (w, v)) := fun w => by
        have heq : (fun v : ℤ => gq' (w, v)) = fun (v : ℤ) =>
            Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2) *
            Real.exp (-Real.pi * c_v * ((v : ℝ) - ((y_t q : ℝ) - (A_t : ℝ) * (w : ℝ)) / B_t) ^ 2) :=
          funext fun v => by simpa [gq'] using hfac v w
        rw [heq]; exact (hv_sum w).1.mul_left _
      have hinner_le : ∀ w : ℤ, (∑' v : ℤ, gq' (w, v)) ≤
          Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2) * (2 + 1 / √c_v) := fun w => by
        have heq : (fun v : ℤ => gq' (w, v)) = fun (v : ℤ) =>
            Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2) *
            Real.exp (-Real.pi * c_v * ((v : ℝ) - ((y_t q : ℝ) - (A_t : ℝ) * (w : ℝ)) / B_t) ^ 2) :=
          funext fun v => by simpa [gq'] using hfac v w
        rw [heq, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hv_sum w).2 (Real.exp_pos _).le
      have houter_sum : Summable (fun w : ℤ => ∑' v : ℤ, gq' (w, v)) :=
        (hw_sum.1.mul_right (2 + 1 / √c_v)).of_nonneg_of_le
          (fun w => tsum_nonneg fun _ => (Real.exp_pos _).le) hinner_le
      have hgq'_sum : Summable gq' :=
        (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr ⟨hinner_sum, houter_sum⟩
      have hgq_sum : Summable gq := by
        have hcomp : gq = gq' ∘ Equiv.prodComm ℤ ℤ := funext fun p => rfl
        rw [hcomp]; exact hgq'_sum.comp_injective (Equiv.prodComm ℤ ℤ).injective
      refine ⟨hgq_sum, ?_⟩
      have hts_eq : (∑' p : ℤ × ℤ, gq p) = ∑' p : ℤ × ℤ, gq' p := by
        change (∑' p : ℤ × ℤ, gq' (Equiv.prodComm ℤ ℤ p)) = _
        exact (Equiv.prodComm ℤ ℤ).tsum_eq gq'
      rw [hts_eq, hgq'_sum.tsum_prod]
      calc (∑' w : ℤ, ∑' v : ℤ, gq' (w, v))
          ≤ ∑' w : ℤ, Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2) * (2 + 1 / √c_v) :=
            houter_sum.tsum_le_tsum hinner_le (hw_sum.1.mul_right _)
        _ = (∑' w : ℤ, Real.exp (-Real.pi * c_w * ((w : ℝ) - 0) ^ 2)) * (2 + 1 / √c_v) :=
            tsum_mul_right
        _ ≤ (2 + 1 / √c_w) * (2 + 1 / √c_v) :=
            mul_le_mul_of_nonneg_right hw_sum.2 (by positivity)
        _ ≤ ((2 * H_t + 4 : ℕ) : ℝ) * ((2 * H_t + 4 : ℕ) : ℝ) :=
            mul_le_mul hsq_le.1 hsq_le.2 (by positivity) (by positivity)
        _ = ((2 * H_t + 4 : ℕ) : ℝ) ^ 2 := (sq _).symm
    -- Factor `shellFactor` across `q : Fin m_x` using `Equiv.arrowProdEquivProdArrow`:
    let eQ : (Fin spec.m_x → ℤ × ℤ) ≃ (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    let gq (q : Fin spec.m_x) (p : ℤ × ℤ) : ℝ :=
      Real.exp (-Real.pi * (((y_t q : ℝ) - B_t * (p.1 : ℝ) - (A_t : ℝ) * (p.2 : ℝ)) ^ 2 + (p.2 : ℝ) ^ 2) /
        (2 * ((H_t + 1 : ℕ) : ℝ)))
    have hprod_eq : ∀ f_q : Fin spec.m_x → ℤ × ℤ,
        shellFactor t ht y_t (eQ f_q).1 (eQ f_q).2 = ∏ q : Fin spec.m_x, gq q (f_q q) := fun f_q => by
      dsimp only [shellFactor, gq, eQ]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, Finset.sum_div]
      rfl
    obtain ⟨hpi_s, hpi_le⟩ := summable_pi_prod spec.m_x gq (((2 * H_t + 4 : ℕ) : ℝ) ^ 2) (by positivity)
      (fun _ _ => (Real.exp_pos _).le) (fun q => (h1d_vw q).1) (fun q => (h1d_vw q).2)
    have hcomp_s : (fun vw : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) => shellFactor t ht y_t vw.1 vw.2) ∘ eQ =
        fun f_q => ∏ q : Fin spec.m_x, gq q (f_q q) := funext hprod_eq
    have hsum_vw : Summable (fun vw : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) =>
        shellFactor t ht y_t vw.1 vw.2) := by
      rw [← eQ.summable_iff, hcomp_s]; exact hpi_s
    refine ⟨hsum_vw, ?_⟩
    have hts_eQ : (∑' vw : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ), shellFactor t ht y_t vw.1 vw.2) =
        ∑' f_q : Fin spec.m_x → ℤ × ℤ, ∏ q : Fin spec.m_x, gq q (f_q q) := by
      rw [← eQ.tsum_eq (fun vw : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) => shellFactor t ht y_t vw.1 vw.2)]
      exact tsum_congr hprod_eq
    rw [hts_eQ]
    calc (∑' f_q : Fin spec.m_x → ℤ × ℤ, ∏ q : Fin spec.m_x, gq q (f_q q))
        ≤ (((2 * H_t + 4 : ℕ) : ℝ) ^ 2) ^ spec.m_x := hpi_le
      _ = ((2 * H_t + 4 : ℕ) : ℝ) ^ (2 * spec.m_x) := by rw [← pow_mul]
  -- Now peel the `spec.depth` layers from inside out for fixed `(z, x)`!
  have hlayers_peel : ∀ (k : ℕ) (hk : k ≤ spec.depth) (z : Fin spec.s → ℤ) (x : Fin spec.m_x → ℤ)
      (vw_pre : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)),
      let maj (vw_suf : Fin k → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) : ℝ :=
        let vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
          if hr : r.val < spec.depth - k then vw_pre r
          else vw_suf ⟨r.val - (spec.depth - k), by omega⟩
        let X := eBlock (z, x, vw)
        ∏ r ∈ Finset.Ico (spec.depth - k) spec.depth,
          if hr : r < spec.depth then
            shellFactor r hr (evalY spec e0Mask branchDigits hr.le X)
              (extractV spec X r hr) (extractW spec X r hr)
          else 1
      Summable maj ∧
      (∑' vw_suf, maj vw_suf) ≤
        ∏ r ∈ Finset.Ico (spec.depth - k) spec.depth,
          ((2 * shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 4 : ℕ) : ℝ) ^ (2 * spec.m_x) := by
    -- Helper: `evalY` at level `t` depends only on `x` and `vw[0..t-1]`:
    have hevalY_eq : ∀ (t : ℕ) (ht : t ≤ spec.depth) (z : Fin spec.s → ℤ) (x : Fin spec.m_x → ℤ)
        (v₁ v₂ : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ))
        (hv_eq : ∀ r : Fin spec.depth, r.val < t → v₁ r = v₂ r),
        evalY spec e0Mask branchDigits ht (eBlock (z, x, v₁)) =
        evalY spec e0Mask branchDigits ht (eBlock (z, x, v₂)) := by
      intro t ht z x
      induction t with
      | zero =>
        intro v₁ v₂ _; funext q
        simp only [evalY, yVar]
        change extractX spec (eBlock (z, x, v₁)) q + _ = extractX spec (eBlock (z, x, v₂)) q + _
        have h1 : extractX spec (eBlock (z, x, v₁)) q = x q :=
          congrArg (fun p => p.2.1 q) (eBlock.left_inv (z, x, v₁))
        have h2 : extractX spec (eBlock (z, x, v₂)) q = x q :=
          congrArg (fun p => p.2.1 q) (eBlock.left_inv (z, x, v₂))
        rw [h1, h2]
      | succ t iht =>
        intro v₁ v₂ hv_eq; funext q
        simp only [evalY, yVar]
        split_ifs
        · exact congrFun (iht (by omega) v₁ v₂ (fun r hr => hv_eq r (by omega))) q
        · change extractV spec (eBlock (z, x, v₁)) t (by omega) q + 0 =
            extractV spec (eBlock (z, x, v₂)) t (by omega) q + 0
          have h1 : extractV spec (eBlock (z, x, v₁)) t (by omega) q = (v₁ ⟨t, by omega⟩).1 q :=
            congrArg (fun p => (p.2.2 ⟨t, by omega⟩).1 q) (eBlock.left_inv (z, x, v₁))
          have h2 : extractV spec (eBlock (z, x, v₂)) t (by omega) q = (v₂ ⟨t, by omega⟩).1 q :=
            congrArg (fun p => (p.2.2 ⟨t, by omega⟩).1 q) (eBlock.left_inv (z, x, v₂))
          rw [h1, h2, hv_eq ⟨t, by omega⟩ (by dsimp only; omega)]
    intro k
    induction k with
    | zero =>
      intro hk z x vw_pre
      dsimp only
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty]
      refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
      rw [tsum_fintype]
      simp
    | succ k ihk =>
      intro hk z x vw_pre
      set t := spec.depth - (k + 1)
      have ht : t < spec.depth := by omega
      have ht1 : spec.depth - k = t + 1 := by omega
      set y_t := evalY spec e0Mask branchDigits ht.le (eBlock (z, x, vw_pre))
      set C_rest : ℝ := ∏ r ∈ Finset.Ico (t + 1) spec.depth,
        ((2 * shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 4 : ℕ) : ℝ) ^ (2 * spec.m_x)
      have hC_rest_nn : 0 ≤ C_rest := Finset.prod_nonneg fun _ _ => by positivity
      let eC : ((Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) ×
          (Fin k → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) ≃
          (Fin (k + 1) → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) :=
        Fin.consEquiv (fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ))
      let maj (vw_suf : Fin (k + 1) → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) : ℝ :=
        let vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
          if hr : r.val < t then vw_pre r else vw_suf ⟨r.val - t, by omega⟩
        let X := eBlock (z, x, vw)
        ∏ r ∈ Finset.Ico t spec.depth,
          if hr : r < spec.depth then
            shellFactor r hr (evalY spec e0Mask branchDigits hr.le X)
              (extractV spec X r hr) (extractW spec X r hr)
          else 1
      have hmaj_split : ∀ vw_t vw_tl,
          let vw_pre' : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) :=
            fun r => if r.val = t then vw_t else vw_pre r
          let vw' : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
            if hr : r.val < spec.depth - k then vw_pre' r
            else vw_tl ⟨r.val - (spec.depth - k), by omega⟩
          maj (eC (vw_t, vw_tl)) =
            shellFactor t ht y_t vw_t.1 vw_t.2 *
            ∏ r ∈ Finset.Ico (spec.depth - k) spec.depth,
              if hr : r < spec.depth then
                shellFactor r hr (evalY spec e0Mask branchDigits hr.le (eBlock (z, x, vw')))
                  (extractV spec (eBlock (z, x, vw')) r hr) (extractW spec (eBlock (z, x, vw')) r hr)
              else 1 := by
        intro vw_t vw_tl
        dsimp only [maj]
        have hico : Finset.Ico t spec.depth = insert t (Finset.Ico (t + 1) spec.depth) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.prod_insert (by simp), dif_pos ht]
        have hvw_eq : (fun r : Fin spec.depth =>
            if hr : r.val < t then vw_pre r else eC (vw_t, vw_tl) ⟨r.val - t, by omega⟩) =
            (fun r : Fin spec.depth =>
            if hr : r.val < spec.depth - k then (if r.val = t then vw_t else vw_pre r)
            else vw_tl ⟨r.val - (spec.depth - k), by omega⟩) := by
          funext r
          by_cases h1 : r.val < t
          · rw [dif_pos h1, dif_pos (by omega), if_neg (by omega)]
          · rw [dif_neg h1]
            by_cases h2 : r.val = t
            · rw [dif_pos (by omega), if_pos h2]
              have hz : (⟨r.val - t, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (show r.val - t = 0 by omega)
              rw [hz]; dsimp only [eC, Fin.consEquiv]
              exact Fin.cons_zero (α := fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) vw_t vw_tl
            · rw [dif_neg (by omega)]
              have hs : (⟨r.val - t, by omega⟩ : Fin (k + 1)) =
                  Fin.succ ⟨r.val - (spec.depth - k), by omega⟩ := Fin.ext (by simp; omega)
              rw [hs]; dsimp only [eC, Fin.consEquiv, Equiv.coe_fn_mk]
              exact Fin.cons_succ (α := fun _ => (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) vw_t vw_tl _
        rw [hvw_eq]
        refine congrArg₂ (· * ·) ?_ (Finset.prod_congr (congrArg (fun a => Finset.Ico a spec.depth) ht1.symm) fun _ _ => rfl)
        · set vw' : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) := fun r =>
            if hr : r.val < spec.depth - k then (if r.val = t then vw_t else vw_pre r)
            else vw_tl ⟨r.val - (spec.depth - k), by omega⟩
          have hy_same : evalY spec e0Mask branchDigits ht.le (eBlock (z, x, vw')) = y_t :=
            hevalY_eq t ht.le z x vw' vw_pre fun r hr => by
              dsimp only [vw']; rw [dif_pos (by omega), if_neg (by omega)]
          have hv_same : extractV spec (eBlock (z, x, vw')) t ht = vw_t.1 := by
            have hinv : extractV spec (eBlock (z, x, vw')) t ht = (vw' ⟨t, ht⟩).1 :=
              congrArg (fun p => (p.2.2 ⟨t, ht⟩).1) (eBlock.left_inv (z, x, vw'))
            rw [hinv]; dsimp only [vw']; rw [dif_pos (by omega), if_pos rfl]
          have hw_same : extractW spec (eBlock (z, x, vw')) t ht = vw_t.2 := by
            have hinv : extractW spec (eBlock (z, x, vw')) t ht = (vw' ⟨t, ht⟩).2 :=
              congrArg (fun p => (p.2.2 ⟨t, ht⟩).2) (eBlock.left_inv (z, x, vw'))
            rw [hinv]; dsimp only [vw']; rw [dif_pos (by omega), if_pos rfl]
          rw [hy_same, hv_same, hw_same]
      have hlayer_t := hlayer_bound t ht y_t
      have hpair_sum : Summable (fun p => maj (eC p)) := by
        rw [summable_prod_of_nonneg (fun p => Finset.prod_nonneg fun r _ => by
          split_ifs; exact (Real.exp_pos _).le; exact zero_le_one)]
        refine ⟨fun vw_t => ?_, ?_⟩
        · obtain ⟨htl_s, _⟩ := ihk (by omega) z x (fun r => if r.val = t then vw_t else vw_pre r)
          have heq : (fun vw_tl => maj (eC (vw_t, vw_tl))) = fun vw_tl =>
              shellFactor t ht y_t vw_t.1 vw_t.2 * _ := funext (hmaj_split vw_t)
          rw [heq]; exact htl_s.mul_left _
        · have hbound : ∀ vw_t, (∑' vw_tl, maj (eC (vw_t, vw_tl))) ≤
              shellFactor t ht y_t vw_t.1 vw_t.2 * C_rest := fun vw_t => by
            obtain ⟨_, htl_le⟩ := ihk (by omega) z x (fun r => if r.val = t then vw_t else vw_pre r)
            have heq : (fun vw_tl => maj (eC (vw_t, vw_tl))) = fun vw_tl =>
                shellFactor t ht y_t vw_t.1 vw_t.2 * _ := funext (hmaj_split vw_t)
            rw [heq, tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (by simpa [C_rest, ht1] using htl_le) (Real.exp_pos _).le
          exact (hlayer_t.1.mul_right C_rest).of_nonneg_of_le
            (fun vw_t => tsum_nonneg fun _ => Finset.prod_nonneg fun r _ => by
              split_ifs; exact (Real.exp_pos _).le; exact zero_le_one) hbound
      have hmaj_sum : Summable maj := by rw [← eC.summable_iff]; exact hpair_sum
      refine ⟨hmaj_sum, ?_⟩
      have hico_c : Finset.Ico t spec.depth = insert t (Finset.Ico (t + 1) spec.depth) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [← eC.tsum_eq, hpair_sum.tsum_prod, hico_c, Finset.prod_insert (by simp)]
      have hbound : ∀ vw_t, (∑' vw_tl, maj (eC (vw_t, vw_tl))) ≤
          shellFactor t ht y_t vw_t.1 vw_t.2 * C_rest := fun vw_t => by
        obtain ⟨_, htl_le⟩ := ihk (by omega) z x (fun r => if r.val = t then vw_t else vw_pre r)
        have heq : (fun vw_tl => maj (eC (vw_t, vw_tl))) = fun vw_tl =>
            shellFactor t ht y_t vw_t.1 vw_t.2 * _ := funext (hmaj_split vw_t)
        rw [heq, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (by simpa [C_rest, ht1] using htl_le) (Real.exp_pos _).le
      set F_out : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) → ℝ :=
        fun vw_t => ∑' vw_tl, maj (eC (vw_t, vw_tl))
      set G_out : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ) → ℝ :=
        fun vw_t => shellFactor t ht y_t vw_t.1 vw_t.2 * C_rest
      have houter_s : Summable F_out :=
        (hlayer_t.1.mul_right C_rest).of_nonneg_of_le
          (fun vw_t => tsum_nonneg fun _ => Finset.prod_nonneg fun r _ => by
            split_ifs; exact (Real.exp_pos _).le; exact zero_le_one) hbound
      have hr_s : Summable G_out := hlayer_t.1.mul_right C_rest
      have hstep1 : (∑' vw_t, F_out vw_t) ≤ ∑' vw_t, G_out vw_t :=
        houter_s.tsum_le_tsum hbound hr_s
      have hstep2 : (∑' vw_t, G_out vw_t) =
          (∑' vw_t : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ), shellFactor t ht y_t vw_t.1 vw_t.2) * C_rest :=
        tsum_mul_right
      have hstep3 : (∑' vw_t : (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ), shellFactor t ht y_t vw_t.1 vw_t.2) * C_rest ≤
          ((2 * shellCutoff (spec.sched.getD t (0, 0)).1 spec.m_x + 4 : ℕ) : ℝ) ^ (2 * spec.m_x) * C_rest :=
        mul_le_mul_of_nonneg_right hlayer_t.2 hC_rest_nn
      exact hstep1.trans (hstep2.le.trans hstep3)
  -- Now assemble the full majorant `M(z, x, vw) = exp(-π G₀(z)) * exp(-π ∑ x_q^2 / (2*(m₀+1))) * ∏_r shellFactor_r`!
  let C_layers : ℝ := ∏ r ∈ Finset.Ico 0 spec.depth,
    ((2 * shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 4 : ℕ) : ℝ) ^ (2 * spec.m_x)
  have hC_layers_nn : 0 ≤ C_layers := Finset.prod_nonneg fun _ _ => by positivity
  let M_full : (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
      (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) → ℝ := fun ⟨z, x, vw⟩ =>
    let X := eBlock (z, x, vw)
    Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
    Real.exp (-Real.pi * (∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / (2 * ((m₀ + 1 : ℕ) : ℝ))) *
    ∏ r ∈ Finset.Ico 0 spec.depth,
      if hr : r < spec.depth then
        shellFactor r hr (evalY spec e0Mask branchDigits hr.le X)
          (extractV spec X r hr) (extractW spec X r hr)
      else 1
  -- Pointwise bound `f (eBlock p) ≤ M_full p`:
  have hf_le_M : ∀ p, f (eBlock p) ≤ M_full p := by
    rintro ⟨z, x, vw⟩
    set X := eBlock (z, x, vw)
    have hX_z : extractZ spec X = z := congrArg Prod.fst (eBlock.left_inv (z, x, vw))
    have hX_x : extractX spec X = x := congrArg (fun p => p.2.1) (eBlock.left_inv (z, x, vw))
    dsimp only [f, M_full, pot]
    rw [hX_z, hX_x]
    -- Collapse RHS exponentials into a single `Real.exp`:
    have hrhs_exp :
        Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
        Real.exp (-Real.pi * (∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / (2 * ((m₀ + 1 : ℕ) : ℝ))) *
        (∏ r ∈ Finset.Ico 0 spec.depth,
          if hr : r < spec.depth then
            shellFactor r hr (evalY spec e0Mask branchDigits hr.le X)
              (extractV spec X r hr) (extractW spec X r hr)
          else 1) =
        Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)) +
          ((∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / ((m₀ + 1 : ℕ) : ℝ) +
            ∑ r ∈ Finset.Ico 0 spec.depth,
              if hr : r < spec.depth then
                ((sbEvalJ spec e0Mask branchDigits termVec X
                  ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
                  ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ))
              else 0) / 2)) := by
      have hprod_exp :
          (∏ r ∈ Finset.Ico 0 spec.depth,
            if hr : r < spec.depth then
              shellFactor r hr (evalY spec e0Mask branchDigits hr.le X)
                (extractV spec X r hr) (extractW spec X r hr)
            else 1) =
          Real.exp (∑ r ∈ Finset.Ico 0 spec.depth,
            if hr : r < spec.depth then
              -Real.pi * ((sbEvalJ spec e0Mask branchDigits termVec X
                ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
                (2 * ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ)))
            else 0) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r < spec.depth
        · rw [dif_pos hr, dif_pos hr]
          dsimp only [shellFactor]
          congr 1
          have hcast := sbEvalJ_cast_shell spec e0Mask branchDigits termVec X r hr
          dsimp only at hcast
          have hcr : (sbEvalJ spec e0Mask branchDigits termVec X
              ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) =
              ∑ q : Fin spec.m_x,
                (((evalY spec e0Mask branchDigits hr.le X q : ℝ) -
                  (((spec.sched.getD r (0, 0)).1 ^ 2 + 1 : ℕ) : ℝ) * ((extractV spec X r hr q : ℤ) : ℝ) -
                  ((spec.sched.getD r (0, 0)).1 : ℝ) * ((extractW spec X r hr q : ℤ) : ℝ)) ^ 2 +
                  ((extractW spec X r hr q : ℤ) : ℝ) ^ 2) := by
            exact_mod_cast hcast
          rw [hcr]; ring
        · rw [dif_neg hr, dif_neg hr, Real.exp_zero]
      rw [hprod_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hsum_pull : (∑ r ∈ Finset.Ico 0 spec.depth,
          if hr : r < spec.depth then
            -Real.pi * ((sbEvalJ spec e0Mask branchDigits termVec X
              ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
              (2 * ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ)))
          else 0) =
          -Real.pi * ((∑ r ∈ Finset.Ico 0 spec.depth,
            if hr : r < spec.depth then
              (sbEvalJ spec e0Mask branchDigits termVec X
                ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
                ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ)
            else 0) / 2) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [hsum_pull]; ring
    rw [hrhs_exp]
    apply Real.exp_le_exp.mpr
    have hg1_nn : 0 ≤ spec.g1R (fun q => (x q : ℝ)) := hv.g1_nonneg _
    -- Compare the subset sum `{0} ∪ {2*r + 1}` with `DampedFilter.potential` (all `j : Fin numConstraints`):
    have hpot_ge :
        (∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / ((m₀ + 1 : ℕ) : ℝ) +
        (∑ r ∈ Finset.Ico 0 spec.depth,
          if hr : r < spec.depth then
            (sbEvalJ spec e0Mask branchDigits termVec X
              ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
              ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ)
          else 0) ≤
        DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0Mask branchDigits termVec X) := by
      unfold DampedFilter.potential
      let S_sub : Finset (Fin spec.numConstraints) :=
        insert ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩
          ((Finset.range spec.depth).image fun r =>
            if hr : r < spec.depth then ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
            else ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩)
      set g_pot : Fin spec.numConstraints → ℝ := fun j =>
        (sbEvalJ spec e0Mask branchDigits termVec X j : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)
      have hterm0 : (∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / ((m₀ + 1 : ℕ) : ℝ) =
          g_pot ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ := by
        dsimp only [g_pot]
        rw [sbCutoffAt_zero]
        have hc := sbEvalJ_cast_zero spec e0Mask branchDigits termVec X
        rw [hX_x] at hc
        have hcr : (sbEvalJ spec e0Mask branchDigits termVec X ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) =
            ∑ q : Fin spec.m_x, (x q : ℝ) ^ 2 := by exact_mod_cast hc
        rw [hcr]
      have hsub_sum :
          (∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / ((m₀ + 1 : ℕ) : ℝ) +
          (∑ r ∈ Finset.Ico 0 spec.depth,
            if hr : r < spec.depth then
              (sbEvalJ spec e0Mask branchDigits termVec X
                ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
                ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ)
            else 0) =
          ∑ j ∈ S_sub, g_pot j := by
        rw [hterm0, Finset.sum_insert]
        · refine congrArg (g_pot ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ + ·) ?_
          rw [Nat.Ico_zero_eq_range, Finset.sum_image]
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hrl : r < spec.depth := Finset.mem_range.mp hr
            rw [dif_pos hrl, dif_pos hrl]
            dsimp only [g_pot]
            rw [sbCutoffAt_shell spec r hrl]
          · intro r₁ hr₁ r₂ hr₂ hEq
            have h1 : r₁ < spec.depth := Finset.mem_range.mp hr₁
            have h2 : r₂ < spec.depth := Finset.mem_range.mp hr₂
            dsimp only at hEq
            rw [dif_pos h1, dif_pos h2] at hEq
            have hv := congrArg Fin.val hEq; dsimp at hv; omega
        · intro hmem
          obtain ⟨r, hr, hEq⟩ := Finset.mem_image.mp hmem
          have hrl : r < spec.depth := Finset.mem_range.mp hr
          rw [dif_pos hrl] at hEq
          have hv := congrArg Fin.val hEq; dsimp at hv; omega
      rw [hsub_sum]
      change ∑ j ∈ S_sub, g_pot j ≤ ∑ j ∈ Finset.univ, g_pot j
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_sub)
        (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hle_exp : affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)) +
        ((∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / ((m₀ + 1 : ℕ) : ℝ) +
          ∑ r ∈ Finset.Ico 0 spec.depth,
            if hr : r < spec.depth then
              (sbEvalJ spec e0Mask branchDigits termVec X
                ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ : ℝ) /
                ((shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 1 : ℕ) : ℝ)
            else 0) / 2 ≤
        affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)) + spec.g1R (fun q => (x q : ℝ)) +
          DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0Mask branchDigits termVec X) / 2 := by
      linarith
    have := mul_le_mul_of_nonneg_left hle_exp Real.pi_pos.le
    linarith
  -- Sum `M_full` over `vw`, then `x`, then `z`!
  set c_x : ℝ := 1 / (2 * ((m₀ + 1 : ℕ) : ℝ))
  have hcx : 0 < c_x := by unfold c_x; positivity
  obtain ⟨hx_sum, hx_le⟩ := tsum_gaussian_norm_le (s := spec.m_x) hcx
    (fun x => c_x * ∑ q : Fin spec.m_x, (x q) ^ 2) (fun _ => 0) (fun _ => le_rfl)
  have hx_eq : ∀ x : Fin spec.m_x → ℤ,
      Real.exp (-Real.pi * (∑ q : Fin spec.m_x, (x q : ℝ) ^ 2) / (2 * ((m₀ + 1 : ℕ) : ℝ))) =
      Real.exp (-Real.pi * (c_x * ∑ q : Fin spec.m_x, ((x q : ℝ) - 0) ^ 2)) := fun x => by
    unfold c_x; congr 1; simp only [sub_zero]; ring
  have hcx_base : 2 + 1 / √c_x ≤ ((2 * m₀ + 4 : ℕ) : ℝ) := by
    have h1 : 1 / √c_x = √(2 * ((m₀ + 1 : ℕ) : ℝ)) := by
      unfold c_x; rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
    have hm1 : (1 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m₀
    have h2 : √(2 * ((m₀ + 1 : ℕ) : ℝ)) ≤ 2 * ((m₀ + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    push_cast at h1 h2 ⊢; linarith
  have hM_x_sum : ∀ z : Fin spec.s → ℤ,
      Summable (fun xvw : (Fin spec.m_x → ℤ) × (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) =>
        M_full (z, xvw.1, xvw.2)) ∧
      (∑' xvw : (Fin spec.m_x → ℤ) × (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)),
        M_full (z, xvw.1, xvw.2)) ≤
        Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
          ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers := by
    intro z
    have hM_nn : ∀ x vw, 0 ≤ M_full (z, x, vw) := fun x vw =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Finset.prod_nonneg fun r _ => by split_ifs; exact (Real.exp_pos _).le; exact zero_le_one)
    have hvw_s : ∀ x, Summable (fun vw => M_full (z, x, vw)) ∧
        (∑' vw, M_full (z, x, vw)) ≤
          Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
          Real.exp (-Real.pi * (c_x * ∑ q : Fin spec.m_x, ((x q : ℝ) - 0) ^ 2)) * C_layers := by
      intro x
      obtain ⟨hl_s, hl_le⟩ := hlayers_peel spec.depth le_rfl z x (fun _ => (0, 0))
      have hsame : (fun vw => M_full (z, x, vw)) = fun vw =>
          (Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
           Real.exp (-Real.pi * (c_x * ∑ q : Fin spec.m_x, ((x q : ℝ) - 0) ^ 2))) *
          (∏ r ∈ Finset.Ico (spec.depth - spec.depth) spec.depth,
            if hr : r < spec.depth then
              shellFactor r hr (evalY spec e0Mask branchDigits hr.le (eBlock (z, x, fun r' =>
                  if hr' : r'.val < spec.depth - spec.depth then (0, 0)
                  else vw ⟨r'.val - (spec.depth - spec.depth), by omega⟩)))
                (extractV spec (eBlock (z, x, fun r' =>
                  if hr' : r'.val < spec.depth - spec.depth then (0, 0)
                  else vw ⟨r'.val - (spec.depth - spec.depth), by omega⟩)) r hr)
                (extractW spec (eBlock (z, x, fun r' =>
                  if hr' : r'.val < spec.depth - spec.depth then (0, 0)
                  else vw ⟨r'.val - (spec.depth - spec.depth), by omega⟩)) r hr)
            else 1) := by
        funext vw; dsimp only [M_full]; rw [hx_eq x]
        simp only [Nat.sub_self, Nat.not_lt_zero, dite_false, Nat.sub_zero, Fin.eta]
      refine ⟨by rw [hsame]; exact hl_s.mul_left _, ?_⟩
      rw [hsame, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (by simpa [C_layers, Nat.sub_self] using hl_le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hdom_x : Summable (fun x : Fin spec.m_x → ℤ =>
        Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
          Real.exp (-Real.pi * (c_x * ∑ q : Fin spec.m_x, ((x q : ℝ) - 0) ^ 2)) * C_layers) :=
      (hx_sum.mul_left (Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))))).mul_right C_layers
    have houter_x : Summable (fun x => ∑' vw, M_full (z, x, vw)) :=
      hdom_x.of_nonneg_of_le (fun x => tsum_nonneg fun vw => hM_nn x vw) fun x => (hvw_s x).2
    have hprod_x : Summable (fun xvw : (Fin spec.m_x → ℤ) × (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) => M_full (z, xvw.1, xvw.2)) :=
      (summable_prod_of_nonneg (fun p => hM_nn p.1 p.2)).mpr ⟨fun x => (hvw_s x).1, houter_x⟩
    refine ⟨hprod_x, ?_⟩
    rw [hprod_x.tsum_prod]
    calc (∑' x : Fin spec.m_x → ℤ, ∑' vw, M_full (z, x, vw))
        ≤ ∑' x : Fin spec.m_x → ℤ, Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
            Real.exp (-Real.pi * (c_x * ∑ q : Fin spec.m_x, ((x q : ℝ) - 0) ^ 2)) * C_layers :=
          Summable.tsum_le_tsum (fun x => (hvw_s x).2) houter_x hdom_x
      _ = Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
            (∑' x : Fin spec.m_x → ℤ, Real.exp (-Real.pi * (c_x * ∑ q : Fin spec.m_x, ((x q : ℝ) - 0) ^ 2))) * C_layers := by
          rw [tsum_mul_right, tsum_mul_left]
      _ ≤ Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
            (2 + 1 / √c_x) ^ spec.m_x * C_layers := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx_le (Real.exp_pos _).le) hC_layers_nn
      _ ≤ Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
            ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcx_base spec.m_x)
              (Real.exp_pos _).le) hC_layers_nn
  -- Finally sum over `z : Fin spec.s → ℤ`!
  have hM_nn : ∀ p, 0 ≤ M_full p := fun ⟨_, _, _⟩ =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Finset.prod_nonneg fun r _ => by split_ifs; exact (Real.exp_pos _).le; exact zero_le_one)
  have hdom_z : Summable (fun z : Fin spec.s → ℤ =>
      Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
        ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers) :=
    (hv.G₀_summable.mul_right (((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x)).mul_right C_layers
  have houter_z : Summable (fun z =>
      ∑' xvw : (Fin spec.m_x → ℤ) × (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)),
        M_full (z, xvw.1, xvw.2)) :=
    hdom_z.of_nonneg_of_le
      (fun z => tsum_nonneg fun xvw => hM_nn (z, xvw.1, xvw.2)) (fun z => (hM_x_sum z).2)
  have hM_sum : Summable M_full :=
    (summable_prod_of_nonneg hM_nn).mpr ⟨fun z => (hM_x_sum z).1, houter_z⟩
  have hf_comp_sum : Summable (f ∘ eBlock) :=
    hM_sum.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hf_le_M
  have hf_sum : Summable f := by rw [← eBlock.summable_iff]; exact hf_comp_sum
  refine ⟨hf_sum, ?_⟩
  rw [← eBlock.tsum_eq]
  have hts_le : (∑' p, f (eBlock p)) ≤ (2 : ℝ) ^ spec.b₀ * ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers :=
    calc (∑' p, f (eBlock p))
        ≤ ∑' p, M_full p := hf_comp_sum.tsum_le_tsum hf_le_M hM_sum
      _ = ∑' z : Fin spec.s → ℤ, ∑' xvw : (Fin spec.m_x → ℤ) × (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)),
            M_full (z, xvw.1, xvw.2) := hM_sum.tsum_prod
      _ ≤ ∑' z : Fin spec.s → ℤ, Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ))) *
            ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers :=
          Summable.tsum_le_tsum (fun z => (hM_x_sum z).2) houter_z hdom_z
      _ = (∑' z : Fin spec.s → ℤ, Real.exp (-Real.pi * affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)))) *
            ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers := by
          rw [tsum_mul_right, tsum_mul_right]
      _ ≤ (2 : ℝ) ^ spec.b₀ * ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv.G₀_mass (by positivity)) hC_layers_nn
  -- Bound `((2 * m₀ + 4)^m_x) * C_layers ≤ 2^(m_x * (2*m₀+4).size + 2*m_x * ∑ (2*H_t+4).size)`:
  have hm0_pow : ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x ≤ (2 : ℝ) ^ (spec.m_x * (2 * m₀ + 4).size) := by
    rw [mul_comm spec.m_x, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_size_self (2 * m₀ + 4)).le) _
  have hCl_pow : C_layers ≤ (2 : ℝ) ^ (2 * spec.m_x *
      (spec.sched.map fun p => (2 * shellCutoff p.1 spec.m_x + 4).size).sum) := by
    unfold C_layers
    have hsum_eq : (spec.sched.map fun p => (2 * shellCutoff p.1 spec.m_x + 4).size).sum =
        ∑ r ∈ Finset.Ico 0 spec.depth, (2 * shellCutoff (spec.sched.getD r (0, 0)).1 spec.m_x + 4).size := by
      rw [Nat.Ico_zero_eq_range]
      have hlen : spec.sched.length = spec.depth := rfl
      have h1 : ∀ (l : List (ℕ × ℕ)),
          (l.map fun p => (2 * shellCutoff p.1 spec.m_x + 4).size).sum =
          ∑ r ∈ Finset.range l.length, (2 * shellCutoff (l.getD r (0, 0)).1 spec.m_x + 4).size := by
        intro l
        induction l with
        | nil => simp
        | cons a tl iht =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', iht]
          simp [add_comm]
      exact h1 spec.sched
    rw [hsum_eq, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r _ => ?_
    rw [mul_comm (2 * spec.m_x), pow_mul (2 : ℝ)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (Nat.lt_size_self _).le) (2 * spec.m_x)
  calc (∑' p, f (eBlock p))
      ≤ (2 : ℝ) ^ spec.b₀ * ((2 * m₀ + 4 : ℕ) : ℝ) ^ spec.m_x * C_layers := hts_le
    _ ≤ (2 : ℝ) ^ spec.b₀ * (2 : ℝ) ^ (spec.m_x * (2 * m₀ + 4).size) *
          (2 : ℝ) ^ (2 * spec.m_x * (spec.sched.map fun p => (2 * shellCutoff p.1 spec.m_x + 4).size).sum) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm0_pow (by positivity)) hCl_pow hC_layers_nn (by positivity)
    _ = (2 : ℝ) ^ sbMassBits spec := by
        unfold sbMassBits; rw [pow_add, pow_add]

end Sqrt12.ShortBoxMath

#print axioms Sqrt12.ShortBoxMath.termVecIter_bijection
#print axioms Sqrt12.ShortBoxMath.card_terminalPoints_le
#print axioms Sqrt12.ShortBoxMath.P.termVecNext
#print axioms Sqrt12.ShortBoxMath.shortBox_pointwise_identity
#print axioms Sqrt12.ShortBoxMath.sbQuad_evalR_eq
#print axioms Sqrt12.ShortBoxMath.sbPhase_eval_eq
#print axioms Sqrt12.ShortBoxMath.sbQuadMat_posDef
#print axioms Sqrt12.ShortBoxMath.sbMass_le
