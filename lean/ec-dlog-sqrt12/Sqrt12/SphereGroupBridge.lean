import Sqrt12.SphereGroupExp

/-!
# Sphere Group Bridge: Computed Shell Weights, Quad-Region Bijection, & Multi-Factor Lemma 6.2

This module bridges the concrete `GroupSpec` / `NodeInputBridge` representation over
`targetBox G.dim C` to the exact multi-factor cleared Tate-sector identity over any
commutative ring `R` (in particular `LiftedRing p e fLift`):

1. **Section 1 (`computedClearedShellWeights`)**:
   Constructs `ClearedShellWeights A S` directly from the polynomial-time computable
   `ShellWeightPT.computeShellWeights A (S j).card`, proves the lifted-ring mod reduction
   identity `((w % p^(e+1) : ℤ) : LiftedRing p e fLift) = (w : LiftedRing p e fLift)`, and
   proves the exact parity identity for `NodeInputBridge.baseSignAff`.
2. **Section 2 (Quad-Region ↔ `shell × repDomain` Bijection)**:
   Proves the exact bijection between the nonzero quadratic-table support in
   `targetBox G.dim (G.boundC M₀)` and
   `shell G.k₀ G.J_sh × {pz ∈ repDomain (groupActive G) M (2*G.g) 0 G.V_top | ∀ c front, Odd (asm pz c)}`,
   showing that the product of `G.quadTables (p^(e+1))` weights cast into `LiftedRing p e fLift`
   equals `W.pathWeight 0 pz.1` identically on support and `0` off support.
3. **Section 3 (Multi-Factor Cleared Lemma 6.2 — `group_cleared_tate_sum_eq`)**:
   Applies `TateSphereBridge.lemma_6_2_multi_factor_cleared` with the explicit top-ball cutoff
   `sphereVTop G.A G.g G.K_deg G.numCoords` and first-paired-front reflection `T_flip` to prove
   that for ANY commutative ring `R` with nilpotent `t` (`t^(K+1) = 0`), summing the shell-weighted
   cone/theta terms over `repDomain` equals `(W.totalDen (2*G.g) 0 : R)` times the exact product
   of `h₀` ordinary theta sums and `G.σ.length` slope-sector sums!
-/

namespace Sqrt12.SphereGroupBridge

open Polynomial Finset
open ECIdentity.Residue ECIdentity.Duplication ECIdentity.Cone
open ECIdentity.Boxes hiding window
open ECIdentity.Sector hiding energy
open Sqrt12.PadicLift Sqrt12.ModularShell Sqrt12.ShellWeightPT
open Sqrt12.TateSphereBridge Sqrt12.NodeTypes Sqrt12.QuadFormBuild
open Sqrt12.GroupLayout Sqrt12.NodeInputBridge Sqrt12.SphereGroupExp

/-! ## Section 1: Concrete `ClearedShellWeights` & Ring/Sign Helpers -/

section ComputedWeights

/-- Concrete `ClearedShellWeights` constructed directly from `ShellWeightPT.computeShellWeights`! -/
noncomputable def computedClearedShellWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (S : ℕ → Finset ι) : ClearedShellWeights A S where
  den := fun j => (computeShellWeights A (S j).card).1
  den_pos := fun j => computeShellWeights_den_pos A (S j).card
  weight := fun j e => (computeShellWeights A (S j).card).2.getD e.val 0
  sum_paths_int := by
    classical
    intro m j y
    haveI : NeZero (A ^ 2 + 1) := ⟨Nat.succ_ne_zero _⟩
    let M : ℕ → ℕ := fun n => shellCutoff A (S n).card
    let L := quadratic 0 S M
    let den : ℕ → ℕ := fun n => (computeShellWeights A (S n).card).1
    let wt : ∀ n, Fin (M n + 1) → ℤ := fun n e => (computeShellWeights A (S n).card).2.getD e.val 0
    let c_rat : ∀ n, Fin (M n + 1) → ℚ := fun n e => (wt n e : ℚ) / (den n : ℚ)
    have hnorm : L.Normalized (A ^ 2 + 1) (A : ℤ) (fun n d => c_rat n (tag 0 (M n) d)) := by
      intro n y'
      let h := (S n).card
      let e : (S n) ≃ Fin h := (S n).equivFin
      let w : S n → ZMod (A ^ 2 + 1) := L.residue (A ^ 2 + 1) n y'
      -- Rewrite sum over choices by grouping on `tag 0 (M n) d`
      have hfib : (∑ d ∈ L.choices (A ^ 2 + 1) (A : ℤ) n y', c_rat n (tag 0 (M n) d)) =
          ∑ k : Fin (M n + 1),
            c_rat n k * coefficients ℚ 0 (A ^ 2 + 1) (A : ℤ) S M n w k := by
        have hch : L.choices (A ^ 2 + 1) (A : ℤ) n y' =
            (layer 0 (S n) (M n)).filter (fun d => L.digitResidue (A ^ 2 + 1) (A : ℤ) n d = w) := rfl
        rw [hch]
        -- Partition by `tag 0 (M n)`
        rw [← Finset.sum_fiberwise_of_maps_to (g := tag 0 (M n)) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2]),
          Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
      -- Connect `coefficients` to `shellCount A h (w ∘ e.symm)` (same bijection as `ModularShell`)
      have hcard : ∀ k : Fin (M n + 1),
          coefficients ℚ 0 (A ^ 2 + 1) (A : ℤ) S M n w k =
          shellCount A h (w ∘ e.symm) k := by
        intro k
        simp only [coefficients, fiberCount, shellCount_eq_card]
        congr 1
        refine Finset.card_bij
          (fun d _ => (fun i : Fin h => d.1 (e.symm i).val, fun i : Fin h => d.2 (e.symm i).val))
          ?_ ?_ ?_
        · intro d hd
          obtain ⟨h0, hw, hE⟩ := (tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ) S M n w k d).mp (by simp only [Finset.mem_filter] at hd ⊢; exact hd)
          rw [mem_shellSet_iff]
          refine ⟨fun i => hw (e.symm i), ?_⟩
          rw [← hE, energy]
          have hsum_act : (∑ i : ι, Q 0 (d.1 i) (d.2 i)) =
              ∑ i ∈ S n, (d.1 i ^ 2 + d.2 i ^ 2) := by
            rw [← Finset.sum_subset (Finset.subset_univ (S n))]
            · refine Finset.sum_congr rfl fun i _ => by simp [Q]
            · intro i _ hi; obtain ⟨h1, h2⟩ := h0 i hi; simp [Q, h1, h2]
          rw [hsum_act, ← Finset.sum_coe_sort (S n)]
          exact Equiv.sum_comp e.symm (fun i : S n => d.1 i.val ^ 2 + d.2 i.val ^ 2)
        · intro d₁ hd₁ d₂ hd₂ hEq
          obtain ⟨h0₁, _, _⟩ := (tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ) S M n w k d₁).mp (by simp only [Finset.mem_filter] at hd₁ ⊢; exact hd₁)
          obtain ⟨h0₂, _, _⟩ := (tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ) S M n w k d₂).mp (by simp only [Finset.mem_filter] at hd₂ ⊢; exact hd₂)
          have hEq1 : ∀ i : Fin h, d₁.1 (e.symm i).val = d₂.1 (e.symm i).val :=
            fun i => congrFun (congrArg Prod.fst hEq) i
          have hEq2 : ∀ i : Fin h, d₁.2 (e.symm i).val = d₂.2 (e.symm i).val :=
            fun i => congrFun (congrArg Prod.snd hEq) i
          apply Prod.ext <;> funext i
          · by_cases hi : i ∈ S n
            · simpa using hEq1 (e ⟨i, hi⟩)
            · rw [(h0₁ i hi).1, (h0₂ i hi).1]
          · by_cases hi : i ∈ S n
            · simpa using hEq2 (e ⟨i, hi⟩)
            · rw [(h0₁ i hi).2, (h0₂ i hi).2]
        · intro vw hvw
          obtain ⟨hw, hsum⟩ := (mem_shellSet_iff A h (w ∘ e.symm) k.val vw).mp hvw
          let d : Digit ι :=
            (fun i => if hi : i ∈ S n then vw.1 (e ⟨i, hi⟩) else 0,
             fun i => if hi : i ∈ S n then vw.2 (e ⟨i, hi⟩) else 0)
          refine ⟨d, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            have key := tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ) S M n w k d
            simp only [Finset.mem_filter] at key
            apply key.mpr
            refine ⟨fun i hi => by simp [d, hi], fun i => ?_, ?_⟩
            · have hi := hw (e i)
              simp only [d, i.property, ↓reduceDIte, Function.comp_apply, Equiv.symm_apply_apply] at hi ⊢
              exact hi
            · unfold energy
              have hsum_act : (∑ i : ι, Q 0 (d.1 i) (d.2 i)) =
                  ∑ i ∈ S n, (d.1 i ^ 2 + d.2 i ^ 2) := by
                rw [← Finset.sum_subset (Finset.subset_univ (S n))]
                · refine Finset.sum_congr rfl fun i _ => by simp [Q]
                · intro i _ hi; simp [d, Q, hi]
              rw [hsum_act, ← Finset.sum_coe_sort (S n)]
              have hcomp := Equiv.sum_comp e.symm (fun i : S n => d.1 i.val ^ 2 + d.2 i.val ^ 2)
              rw [← hcomp]
              have hmatch : (∑ i : Fin h, (d.1 (e.symm i).val ^ 2 + d.2 (e.symm i).val ^ 2)) =
                  ∑ i : Fin h, (vw.1 i ^ 2 + vw.2 i ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [d, (e.symm i).property]
              rw [hmatch, hsum]
          · apply Prod.ext <;> funext i <;> simp [d, (e.symm i).property]
      rw [hfib]
      simp_rw [hcard]
      have hcorr := computeShellWeights_correct A h (w ∘ e.symm)
      have hDpos : (0 : ℚ) < (den n : ℚ) := Nat.cast_pos.mpr (computeShellWeights_den_pos A h)
      have hlen : (computeShellWeights A h).2.length = M n + 1 := computeShellWeights_length A h
      have hwt_eq : ∀ k : Fin (M n + 1),
          (wt n k : ℚ) = (((computeShellWeights A h).2[k.val]! : ℤ) : ℚ) := by
        intro k
        have hlt : k.val < (computeShellWeights A h).2.length := by omega
        change (((computeShellWeights A h).2.getD k.val 0 : ℤ) : ℚ) = _
        rw [List.getD_eq_getElem _ _ hlt, getElem!_pos (computeShellWeights A h).2 k.val hlt]
      have hsum_eq : (∑ k : Fin (M n + 1), c_rat n k * shellCount A h (w ∘ e.symm) k) =
          (∑ k : Fin (M n + 1), (((computeShellWeights A h).2[k.val]! : ℤ) : ℚ) *
            shellCount A h (w ∘ e.symm) k) / (den n : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [c_rat, hwt_eq k, div_mul_eq_mul_div]
      rw [hsum_eq, hcorr, div_self hDpos.ne']
    have hsw := L.sum_weights (A ^ 2 + 1) (A : ℤ) hnorm m j y
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_natCast, Nat.cast_prod]
    have hmul : (∑ p ∈ L.paths (A ^ 2 + 1) (A : ℤ) m j y,
        ((∏ t : Fin m, wt (j + t.val) (tag 0 (M (j + t.val)) (p t)) : ℤ) : ℚ)) =
        (∏ t : Fin m, (den (j + t.val) : ℚ)) *
          ∑ p ∈ L.paths (A ^ 2 + 1) (A : ℤ) m j y,
            ∏ t : Fin m, c_rat (j + t.val) (tag 0 (M (j + t.val)) (p t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Int.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hne : (den (j + t.val) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (computeShellWeights_den_pos A (S (j + t.val)).card).ne'
      simp [c_rat, mul_div_cancel₀ _ hne]
    rw [hmul]
    change (∏ t : Fin m, (den (j + t.val) : ℚ)) *
        (∑ p ∈ L.paths (A ^ 2 + 1) (A : ℤ) m j y,
          Schedule.weight (fun n d => c_rat n (tag 0 (M n) d)) j p) = _
    rw [hsw, mul_one]

/-- Reducing an integer modulo `p^(e+1)` does not change its image in `LiftedRing p e fLift`. -/
lemma int_mod_cast_liftedRing {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]} (w : ℤ) :
    ((w % ((p ^ (e + 1) : ℕ) : ℤ) : ℤ) : LiftedRing p e fLift) =
      (w : LiftedRing p e fLift) := by
  have hdiv : w = ((p ^ (e + 1) : ℕ) : ℤ) * (w / ((p ^ (e + 1) : ℕ) : ℤ)) +
      w % ((p ^ (e + 1) : ℕ) : ℤ) := (Int.mul_ediv_add_emod w _).symm
  have hzero : (((p ^ (e + 1) : ℕ) : ℤ) : LiftedRing p e fLift) = 0 := by
    have h1 : (((p ^ (e + 1) : ℕ) : ZMod (p ^ (e + 1)))) = 0 := ZMod.natCast_self _
    have h2 : (((p ^ (e + 1) : ℕ) : LiftedRing p e fLift)) =
        AdjoinRoot.of fLift ((p ^ (e + 1) : ℕ) : ZMod (p ^ (e + 1))) :=
      (map_natCast (AdjoinRoot.of fLift) _).symm
    rw [Int.cast_natCast, h2, h1, map_zero]
  conv_rhs => rw [hdiv]
  rw [Int.cast_add, Int.cast_mul, hzero, zero_mul, zero_add]

/-- Exact evaluation of `NodeInputBridge.baseSignAff`. -/
lemma baseSignAff_evalZ_eq (G : GroupSpec) (z : Fin G.dim → ℤ) :
    (baseSignAff G).evalZ G.dim z =
      (∑ μ : Fin G.h₀, (G.coordAff μ.val).evalZ G.dim z) +
      (∑ ν : Fin G.σ.length,
        ((G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.1.evalZ G.dim z)) := by
  unfold baseSignAff
  have hfold_ord : ∀ (l : List ℕ) (init : AffForm),
      (l.foldl (fun acc μ => affAdd G.dim acc (G.coordAff μ)) init).evalZ G.dim z =
        init.evalZ G.dim z + (l.map fun μ => (G.coordAff μ).evalZ G.dim z).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, affAdd_evalZ]
      ring
  have hfold_cone : ∀ (l : List (Fin G.σ.length)) (init : AffForm),
      (l.foldl (fun acc ν =>
          let (lA, nuA, _) := G.coneTripleAff ν.val
          affAdd G.dim acc (affAdd G.dim lA nuA)) init).evalZ G.dim z =
        init.evalZ G.dim z +
          (l.map fun ν =>
            (G.coneTripleAff ν.val).1.evalZ G.dim z +
              (G.coneTripleAff ν.val).2.1.evalZ G.dim z).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, affAdd_evalZ]
      ring
  rw [hfold_cone, hfold_ord, affZero_evalZ, zero_add, ← Fin.sum_univ_def]
  congr 1
  rw [Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- Parity sign `if k % 2 = 0 then 1 else -1` equals `ECIdentity.Boxes.zp (-1 : Rˣ) k` in any ring `R`. -/
lemma sign_parity_eq_zp {R : Type*} [CommRing R] (k : ℤ) :
    ((if k % 2 = 0 then (1 : ℤ) else -1) : R) = ECIdentity.Boxes.zp (-1 : Rˣ) k := by
  unfold ECIdentity.Boxes.zp
  have hsq : ((-1 : Rˣ) ^ (2 : ℤ)) = 1 := by
    change ((-1 : Rˣ) ^ (2 : ℕ)) = 1
    ext; simp
  have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hrem with h0 | h1
  · rw [if_pos h0, Int.cast_one]
    have hk : ((-1 : Rˣ) ^ k) = 1 := by rw [hdiv, h0, add_zero, zpow_mul, hsq, one_zpow]
    rw [hk]; rfl
  · rw [if_neg (by omega)]
    have hk : ((-1 : Rˣ) ^ k) = -1 := by
      rw [hdiv, h1, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    rw [hk]; simp

end ComputedWeights

/-! ## Section 2: Quad-Region ↔ `shell × repDomain` Bijection -/

section QuadBijection

/-- Active coordinate finset at digit level `t` for a `GroupSpec`. -/
def groupActive (G : GroupSpec) (t : ℕ) : Finset (Fin G.numCoords) :=
  Finset.univ.filter fun c : Fin G.numCoords => t < (G.coords[c.val]'c.isLt).levels

lemma groupActive_antitone (G : GroupSpec) : Antitone (groupActive G) := by
  intro t₁ t₂ hle c hc
  simp only [groupActive, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  omega

lemma groupActive_mem_iff (G : GroupSpec) (t : ℕ) (c : Fin G.numCoords) :
    c ∈ groupActive G t ↔ t < (G.coords[c.val]'c.isLt).levels := by
  simp [groupActive]

lemma groupActive_card_eq (G : GroupSpec) (t : ℕ) :
    (groupActive G t).card = (G.activeAtLevel t).length := by
  have hnodup : (G.activeAtLevel t).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold groupActive
  refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [GroupSpec.activeAtLevel, List.mem_toFinset, List.mem_filter, List.mem_range,
      List.getElem?_eq_getElem c.isLt, decide_eq_true_eq]
    exact ⟨c.isLt, hc⟩
  · intro c₁ _ c₂ _ h; exact Fin.ext h
  · intro n hn
    simp only [GroupSpec.activeAtLevel, List.mem_toFinset, List.mem_filter, List.mem_range] at hn
    obtain ⟨hn_lt, hpred⟩ := hn
    rw [List.getElem?_eq_getElem hn_lt, decide_eq_true_eq] at hpred
    exact ⟨⟨n, hn_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩, rfl⟩

lemma groupCoords_levels_le (G : GroupSpec) (c : Fin G.numCoords) :
    (G.coords[c.val]'c.isLt).levels ≤ 2 * G.g := by
  have hmem : G.coords[c.val]'c.isLt ∈
      List.replicate G.h₀ ⟨G.g, false⟩ ++ G.σ.flatMap (coneCoords G.g) :=
    List.getElem_mem c.isLt
  simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
  rcases hmem with ⟨_, hEq⟩ | ⟨sc, _, hsc⟩
  · rw [hEq]; dsimp only; omega
  · cases sc with
    | front =>
      simp [coneCoords] at hsc
      rcases hsc with hEq | hEq
      · rw [hEq]; dsimp only; omega
      · rw [hEq]
    | middle j =>
      simp [coneCoords] at hsc
      rcases hsc with hEq | hEq | hEq <;> (rw [hEq]; dsimp only; have := j.isLt; omega)
    | back =>
      simp [coneCoords] at hsc
      rw [hsc]; dsimp only; omega

lemma groupCoords_front_levels_pos (G : GroupSpec) (hg : 1 ≤ G.g) (c : Fin G.numCoords)
    (hf : (G.coords[c.val]'c.isLt).isFrontL = true) :
    1 ≤ (G.coords[c.val]'c.isLt).levels := by
  have hmem : G.coords[c.val]'c.isLt ∈
      List.replicate G.h₀ ⟨G.g, false⟩ ++ G.σ.flatMap (coneCoords G.g) :=
    List.getElem_mem c.isLt
  simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
  rcases hmem with ⟨_, hEq⟩ | ⟨sc, _, hsc⟩
  · rw [hEq] at hf; simp at hf
  · cases sc with
    | front =>
      simp [coneCoords] at hsc
      rcases hsc with hEq | hEq
      · rw [hEq]; exact hg
      · rw [hEq] at hf; simp at hf
    | middle j =>
      simp [coneCoords] at hsc
      rcases hsc with hEq | hEq | hEq <;> (rw [hEq] at hf; simp at hf)
    | back =>
      simp [coneCoords] at hsc
      rw [hsc] at hf; simp at hf

/-- `L.depth 0 (2 * G.g) c = (G.coords[c]).levels` for `L = quadratic 0 (groupActive G) M`. -/
lemma group_depth_eq_levels (G : GroupSpec) (M : ℕ → ℕ) (c : Fin G.numCoords) :
    (quadratic 0 (groupActive G) M).depth 0 (2 * G.g) c = (G.coords[c.val]'c.isLt).levels := by
  unfold Schedule.depth quadratic
  simp only [zero_add]
  have hle : (G.coords[c.val]'c.isLt).levels ≤ 2 * G.g := groupCoords_levels_le G c
  have hfil : ((Finset.univ : Finset (Fin (2 * G.g))).filter fun t => c ∈ groupActive G t.val) =
      (Finset.univ : Finset (Fin (2 * G.g))).filter fun t => t.val < (G.coords[c.val]'c.isLt).levels := by
    ext t; simp [groupActive]
  rw [hfil]
  refine (Finset.card_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin (G.coords[c.val]'c.isLt).levels))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)).trans
    (Fintype.card_fin _)

/-- Exact evaluation of `G.effVAff c t` over `ℤ` for non-front or `t ≥ 1`. -/
lemma effVAff_plain_evalZ (G : GroupSpec) {c t : ℕ} (hc : c < G.numCoords)
    (ht : t < (G.coords[c]'hc).levels)
    (hplain : ¬ ((G.coords[c]'hc).isFrontL = true ∧ t = 0)) (z : Fin G.dim → ℤ) :
    (G.effVAff c t).evalZ G.dim z = z ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩ := by
  unfold GroupSpec.effVAff
  rw [List.getElem?_eq_getElem hc]
  dsimp only
  rw [if_neg hplain]
  exact affVar_evalZ G.dim ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩ z

/-- Exact evaluation of `G.effVAff c 0` over `ℤ` when `isFrontL = true` and `1 ≤ levels`. -/
lemma effVAff_front0_evalZ (G : GroupSpec) {c : ℕ} (hc : c < G.numCoords)
    (hfront : (G.coords[c]'hc).isFrontL = true) (hlev : 1 ≤ (G.coords[c]'hc).levels)
    (z : Fin G.dim → ℤ) :
    (G.effVAff c 0).evalZ G.dim z =
      1 + 2 * z ⟨G.digitVVar c 0, G.digitVVar_lt hc (by omega)⟩ -
      z ⟨G.topVar c, G.topVar_lt hc⟩ -
      ∑ j : Fin ((G.coords[c]'hc).levels - 1),
        z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by omega)⟩ := by
  have hR := G.effVAff_front0_evalR_fin hc hfront hlev (fun i => (z i : ℝ))
  apply Int.cast_injective (α := ℝ)
  rw [← QuadFormBuild.AffForm.evalR_int]
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Int.cast_sum] using hR

/-- Exact evaluation of `G.effWAff c t` over `ℤ`. -/
lemma effWAff_evalZ (G : GroupSpec) {c t : ℕ} (hc : c < G.numCoords)
    (ht : t < (G.coords[c]'hc).levels) (z : Fin G.dim → ℤ) :
    (G.effWAff c t).evalZ G.dim z = z ⟨G.digitWVar c t, G.digitWVar_lt hc ht⟩ := by
  unfold GroupSpec.effWAff
  exact affVar_evalZ G.dim ⟨G.digitWVar c t, G.digitWVar_lt hc ht⟩ z

/-- Exact evaluation of `G.coordAff c` over `ℤ` in terms of `effVAff`, `effWAff`, and `topVar`. -/
lemma coordAff_evalZ_eq (G : GroupSpec) (c : Fin G.numCoords) (z : Fin G.dim → ℤ) :
    (G.coordAff c.val).evalZ G.dim z =
      (∑ t : Fin (G.coords[c.val]'c.isLt).levels,
        (G.B : ℤ) ^ t.val *
          ((G.effVAff c.val t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c.val t.val).evalZ G.dim z)) +
      (G.B : ℤ) ^ (G.coords[c.val]'c.isLt).levels * z ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ := by
  unfold GroupSpec.coordAff
  rw [List.getElem?_eq_getElem c.isLt]
  dsimp only
  have hfold : ∀ (m : ℕ) (init : AffForm),
      ((List.range m).foldl (fun acc t =>
        affAdd G.dim acc (affScale G.dim ((G.B : ℤ) ^ t)
          (affAdd G.dim (G.effVAff c.val t) (affScale G.dim (G.A : ℤ) (G.effWAff c.val t))))) init).evalZ G.dim z =
      init.evalZ G.dim z +
        ∑ t : Fin m, (G.B : ℤ) ^ t.val *
          ((G.effVAff c.val t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c.val t.val).evalZ G.dim z) := by
    intro m
    induction m with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        affAdd_evalZ, affScale_evalZ, affAdd_evalZ, affScale_evalZ, ih, Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      ring
  rw [hfold, affScale_evalZ, affVar_evalZ G.dim ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ z, add_comm]

/-- Forward map from `z : Fin G.dim → ℤ` to `(x, (p, z_top))` in
`(Fin G.k₀ → ℤ) × ((Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ))`. -/
def groupPointToShellRep (G : GroupSpec) (z : Fin G.dim → ℤ) :
    (Fin G.k₀ → ℤ) × ((Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ)) :=
  let x : Fin G.k₀ → ℤ := fun i => z ⟨i.val, G.sphereVar_lt i.isLt⟩
  let p : Fin (2 * G.g) → Digit (Fin G.numCoords) := fun t =>
    (fun c => if t.val < (G.coords[c.val]'c.isLt).levels then (G.effVAff c.val t.val).evalZ G.dim z else 0,
     fun c => if t.val < (G.coords[c.val]'c.isLt).levels then (G.effWAff c.val t.val).evalZ G.dim z else 0)
  let zTop : Fin G.numCoords → ℤ := fun c => z ⟨G.topVar c.val, G.topVar_lt c.isLt⟩
  (x, (p, zTop))

/-- Inverse map from `(x, (p, z_top))` back to `z : Fin G.dim → ℤ`, using exact parity inversion
on `.front` coordinates' level-0 `v`-variable! -/
noncomputable def shellRepToGroupPoint (G : GroupSpec)
    (x : Fin G.k₀ → ℤ)
    (pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ)) :
    Fin G.dim → ℤ := fun idx =>
  if h1 : idx.val < G.k₀ then x ⟨idx.val, h1⟩
  else if h2 : idx.val < G.k₀ + G.numCoords then
    pz.2 ⟨idx.val - G.k₀, by omega⟩
  else
    -- Unique `(c, t, isW)` from `G.var_partition`
    let hpart := (G.var_partition idx).resolve_left h1
      |>.resolve_left (by rintro ⟨c, hc, hEq⟩; unfold GroupSpec.topVar at hEq; omega)
    let c := Classical.choose hpart
    let hspec := Classical.choose_spec hpart
    let t := Classical.choose hspec.2
    let ht_spec := Classical.choose_spec hspec.2
    let hc : c < G.numCoords := hspec.1
    let ht : t < (G.coords[c]'hc).levels := ht_spec.1
    let ht2g : t < 2 * G.g := lt_of_lt_of_le ht (groupCoords_levels_le G ⟨c, hc⟩)
    if idx.val = G.digitVVar c t then
      if (G.coords[c]'hc).isFrontL ∧ t = 0 then
        let lev := (G.coords[c]'hc).levels
        let v0 := (pz.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) ht2g⟩).1 ⟨c, hc⟩
        let restSum := ∑ j : Fin (lev - 1),
          (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by have := j.isLt; dsimp only [lev] at this ⊢; omega)
            (groupCoords_levels_le G ⟨c, hc⟩)⟩).1 ⟨c, hc⟩
        (v0 + pz.2 ⟨c, hc⟩ + restSum - 1) / 2
      else
        (pz.1 ⟨t, ht2g⟩).1 ⟨c, hc⟩
    else
      (pz.1 ⟨t, ht2g⟩).2 ⟨c, hc⟩

/-- Key assembly identity: `L.assemble G.B G.A 0 p z_top c = (G.coordAff c).evalZ G.dim z`! -/
theorem groupPointToShellRep_assemble (G : GroupSpec) (M : ℕ → ℕ) (z : Fin G.dim → ℤ)
    (c : Fin G.numCoords) :
    let rep := groupPointToShellRep G z
    (quadratic 0 (groupActive G) M).assemble G.B (G.A : ℤ) 0 rep.2.1 rep.2.2 c =
      (G.coordAff c.val).evalZ G.dim z := by
  intro rep
  have hant : Antitone (quadratic 0 (groupActive G) M).active := groupActive_antitone G
  rw [Schedule.assemble_decreasing _ _ _ hant, group_depth_eq_levels, coordAff_evalZ_eq]
  congr 1
  set lev := (G.coords[c.val]'c.isLt).levels
  have hlev_le : lev ≤ 2 * G.g := groupCoords_levels_le G c
  rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin (2 * G.g) => t.val < lev) Finset.univ)]
  · refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin lev))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun t ht => ?_)
    have hlt : t.val < (G.coords[c.val]'c.isLt).levels := (Finset.mem_filter.mp ht).2
    simp only [Schedule.low, quadratic, groupActive, Finset.mem_filter, Finset.mem_univ, true_and,
      zero_add, hlt, ↓reduceIte, rep, groupPointToShellRep]
  · intro t _ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
    have hnot : ¬ t.val < (G.coords[c.val]'c.isLt).levels := by omega
    simp [Schedule.low, quadratic, groupActive, hnot]

/-- Every `.front` coordinate assembled from `z` is ODD when `Even G.A` and `1 ≤ G.g`! -/
lemma groupPointToShellRep_front_odd (G : GroupSpec) (hA : Even G.A) (hg : 1 ≤ G.g)
    (z : Fin G.dim → ℤ) (c : Fin G.numCoords) (hf : (G.coords[c.val]'c.isLt).isFrontL = true) :
    Odd ((G.coordAff c.val).evalZ G.dim z) := by
  have hlev := groupCoords_front_levels_pos G hg c hf
  have hspec := G.frontLAff_spec hA c.isLt hf hlev z
  refine ⟨(G.frontLAff c.val).evalZ G.dim z - 1, ?_⟩
  omega

/-- Injectivity helpers for variable indices in `G.dim`. -/
private lemma digitVar_injective (G : GroupSpec) {c₁ t₁ c₂ t₂ : ℕ}
    (hc₁ : c₁ < G.numCoords) (ht₁ : t₁ < (G.coords[c₁]'hc₁).levels)
    (hc₂ : c₂ < G.numCoords) (ht₂ : t₂ < (G.coords[c₂]'hc₂).levels)
    (hEq : G.digitPairOffset c₁ + t₁ = G.digitPairOffset c₂ + t₂) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have h1 := G.digitPairOffset_mono hc₁ hlt
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 := G.digitPairOffset_mono hc₂ hgt
    omega

/-- Explicit evaluation of `shellRepToGroupPoint` on sphere, top, `V`, and `W` variables! -/
lemma shellRepToGroupPoint_sphere (G : GroupSpec) (x : Fin G.k₀ → ℤ)
    (pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ)) (i : Fin G.k₀) :
    shellRepToGroupPoint G x pz ⟨i.val, G.sphereVar_lt i.isLt⟩ = x i := by
  unfold shellRepToGroupPoint
  rw [dif_pos i.isLt]

lemma shellRepToGroupPoint_top (G : GroupSpec) (x : Fin G.k₀ → ℤ)
    (pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ)) (c : Fin G.numCoords) :
    shellRepToGroupPoint G x pz ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ = pz.2 c := by
  unfold shellRepToGroupPoint GroupSpec.topVar
  have h1 : ¬ (G.k₀ + c.val < G.k₀) := by omega
  have h2 : G.k₀ + c.val < G.k₀ + G.numCoords := by omega
  rw [dif_neg h1, dif_pos h2]
  exact congrArg pz.2 (Fin.ext (by dsimp only; omega))

lemma shellRepToGroupPoint_digitV (G : GroupSpec) (x : Fin G.k₀ → ℤ)
    (pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ))
    (c : Fin G.numCoords) {t : ℕ} (ht : t < (G.coords[c.val]'c.isLt).levels) :
    shellRepToGroupPoint G x pz ⟨G.digitVVar c.val t, G.digitVVar_lt c.isLt ht⟩ =
      if (G.coords[c.val]'c.isLt).isFrontL ∧ t = 0 then
        ((pz.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le ht (groupCoords_levels_le G c))⟩).1 c +
          pz.2 c +
          (∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) (groupCoords_levels_le G c)⟩).1 c) - 1) / 2
      else
        (pz.1 ⟨t, lt_of_lt_of_le ht (groupCoords_levels_le G c)⟩).1 c := by
  set idx : Fin G.dim := ⟨G.digitVVar c.val t, G.digitVVar_lt c.isLt ht⟩
  unfold shellRepToGroupPoint
  have h1 : ¬ idx.val < G.k₀ := by dsimp only [idx, GroupSpec.digitVVar]; omega
  have h2 : ¬ idx.val < G.k₀ + G.numCoords := by dsimp only [idx, GroupSpec.digitVVar]; omega
  rw [dif_neg h1, dif_neg h2]
  dsimp only
  set hpart := (G.var_partition idx).resolve_left h1
    |>.resolve_left (by rintro ⟨c', hc', hEq⟩; unfold GroupSpec.topVar at hEq; omega)
  set c' := Classical.choose hpart
  have hspec := Classical.choose_spec hpart
  set t' := Classical.choose hspec.2
  have ht_spec := Classical.choose_spec hspec.2
  have hct : c' = c.val ∧ t' = t := by
    rcases ht_spec.2 with hV | hW
    · have hpair : G.digitPairOffset c' + t' = G.digitPairOffset c.val + t := by
        dsimp only [idx, c', t', GroupSpec.digitVVar] at hV ⊢; omega
      exact digitVar_injective G hspec.1 ht_spec.1 c.isLt ht hpair
    · exfalso
      have : G.digitVVar c.val t = G.digitWVar c' t' := hW
      dsimp only [GroupSpec.digitVVar, GroupSpec.digitWVar] at this
      omega
  obtain ⟨hc_eq, ht_eq⟩ := hct
  have hidxV : idx.val = G.digitVVar c' t' := by rw [hc_eq, ht_eq]
  rw [if_pos hidxV]
  have haux : ∀ (c1 : ℕ) (hc1 : c1 < G.numCoords) (t1 : ℕ) (ht1 : t1 < (G.coords[c1]'hc1).levels),
      c1 = c.val → t1 = t →
      (if (G.coords[c1]'hc1).isFrontL ∧ t1 = 0 then
        ((pz.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le ht1 (groupCoords_levels_le G ⟨c1, hc1⟩))⟩).1 ⟨c1, hc1⟩ +
          pz.2 ⟨c1, hc1⟩ +
          (∑ j : Fin ((G.coords[c1]'hc1).levels - 1),
            (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by have := j.isLt; dsimp only; omega) (groupCoords_levels_le G ⟨c1, hc1⟩)⟩).1 ⟨c1, hc1⟩) - 1) / 2
      else
        (pz.1 ⟨t1, lt_of_lt_of_le ht1 (groupCoords_levels_le G ⟨c1, hc1⟩)⟩).1 ⟨c1, hc1⟩) =
      (if (G.coords[c.val]'c.isLt).isFrontL ∧ t = 0 then
        ((pz.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le ht (groupCoords_levels_le G c))⟩).1 c +
          pz.2 c +
          (∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) (groupCoords_levels_le G c)⟩).1 c) - 1) / 2
      else
        (pz.1 ⟨t, lt_of_lt_of_le ht (groupCoords_levels_le G c)⟩).1 c) := by
    intro c1 hc1 t1 ht1 hc' ht'
    subst hc'; subst ht'
    rfl
  exact haux c' hspec.1 t' ht_spec.1 hc_eq ht_eq

lemma shellRepToGroupPoint_digitW (G : GroupSpec) (x : Fin G.k₀ → ℤ)
    (pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ))
    (c : Fin G.numCoords) {t : ℕ} (ht : t < (G.coords[c.val]'c.isLt).levels) :
    shellRepToGroupPoint G x pz ⟨G.digitWVar c.val t, G.digitWVar_lt c.isLt ht⟩ =
      (pz.1 ⟨t, lt_of_lt_of_le ht (groupCoords_levels_le G c)⟩).2 c := by
  set idx : Fin G.dim := ⟨G.digitWVar c.val t, G.digitWVar_lt c.isLt ht⟩
  unfold shellRepToGroupPoint
  have h1 : ¬ idx.val < G.k₀ := by dsimp only [idx, GroupSpec.digitWVar]; omega
  have h2 : ¬ idx.val < G.k₀ + G.numCoords := by dsimp only [idx, GroupSpec.digitWVar]; omega
  rw [dif_neg h1, dif_neg h2]
  dsimp only
  set hpart := (G.var_partition idx).resolve_left h1
    |>.resolve_left (by rintro ⟨c', hc', hEq⟩; unfold GroupSpec.topVar at hEq; omega)
  set c' := Classical.choose hpart
  have hspec := Classical.choose_spec hpart
  set t' := Classical.choose hspec.2
  have ht_spec := Classical.choose_spec hspec.2
  have hct : c' = c.val ∧ t' = t := by
    rcases ht_spec.2 with hV | hW
    · exfalso
      have : G.digitWVar c.val t = G.digitVVar c' t' := hV
      dsimp only [GroupSpec.digitVVar, GroupSpec.digitWVar] at this
      omega
    · have hpair : G.digitPairOffset c' + t' = G.digitPairOffset c.val + t := by
        dsimp only [idx, c', t', GroupSpec.digitWVar] at hW ⊢; omega
      exact digitVar_injective G hspec.1 ht_spec.1 c.isLt ht hpair
  obtain ⟨hc_eq, ht_eq⟩ := hct
  have hidxNotV : idx.val ≠ G.digitVVar c' t' := by
    rw [hc_eq, ht_eq]
    dsimp only [idx, GroupSpec.digitVVar, GroupSpec.digitWVar]
    omega
  rw [if_neg hidxNotV]
  have haux : ∀ (c1 : ℕ) (hc1 : c1 < G.numCoords) (t1 : ℕ) (ht1 : t1 < (G.coords[c1]'hc1).levels),
      c1 = c.val → t1 = t →
      (pz.1 ⟨t1, lt_of_lt_of_le ht1 (groupCoords_levels_le G ⟨c1, hc1⟩)⟩).2 ⟨c1, hc1⟩ =
      (pz.1 ⟨t, lt_of_lt_of_le ht (groupCoords_levels_le G c)⟩).2 c := by
    intro c1 hc1 t1 ht1 hc' ht'
    subst hc'; subst ht'
    rfl
  exact haux c' hspec.1 t' ht_spec.1 hc_eq ht_eq

/-- Left inverse: `shellRepToGroupPoint G (rep.1) (rep.2) = z` for EVERY `z : Fin G.dim → ℤ`! -/
theorem shellRepToGroupPoint_left_inv (G : GroupSpec) (z : Fin G.dim → ℤ) :
    let rep := groupPointToShellRep G z
    shellRepToGroupPoint G rep.1 rep.2 = z := by
  intro rep
  funext idx
  rcases G.var_partition idx with hi | ⟨c, hc, hEq⟩ | ⟨c, hc, t, ht, hEq | hEq⟩
  · have hidx : idx = ⟨idx.val, G.sphereVar_lt hi⟩ := rfl
    rw [hidx, shellRepToGroupPoint_sphere G rep.1 rep.2 ⟨idx.val, hi⟩]
    rfl
  · have hidx : idx = ⟨G.topVar c, G.topVar_lt hc⟩ := Fin.ext hEq
    rw [hidx, shellRepToGroupPoint_top G rep.1 rep.2 ⟨c, hc⟩]
    rfl
  · have hidx : idx = ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩ := Fin.ext hEq
    rw [hidx, shellRepToGroupPoint_digitV G rep.1 rep.2 ⟨c, hc⟩ ht]
    by_cases hf : (G.coords[c]'hc).isFrontL ∧ t = 0
    · rw [if_pos hf]
      obtain ⟨hfront, rfl⟩ := hf
      have hlev : 1 ≤ (G.coords[c]'hc).levels := by omega
      have hv0 : (rep.2.1 ⟨0, lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le ht (groupCoords_levels_le G ⟨c, hc⟩))⟩).1 ⟨c, hc⟩ =
          (G.effVAff c 0).evalZ G.dim z := by
        simp [rep, groupPointToShellRep, ht]
      have hrest : ∀ j : Fin ((G.coords[c]'hc).levels - 1),
          (rep.2.1 ⟨j.val + 1, lt_of_lt_of_le (by have := j.isLt; dsimp only; omega) (groupCoords_levels_le G ⟨c, hc⟩)⟩).1 ⟨c, hc⟩ =
            z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by omega)⟩ := by
        intro j
        have hj : j.val + 1 < (G.coords[c]'hc).levels := by omega
        simp only [rep, groupPointToShellRep, hj, ↓reduceIte]
        exact effVAff_plain_evalZ G hc hj (by simp) z
      simp_rw [hv0, hrest]
      rw [effVAff_front0_evalZ G hc hfront hlev z]
      change (1 + 2 * z ⟨G.digitVVar c 0, _⟩ - z ⟨G.topVar c, _⟩ -
          ∑ j : Fin ((G.coords[c]'hc).levels - 1), z ⟨G.digitVVar c (j.val + 1), _⟩ +
          z ⟨G.topVar c, _⟩ +
          ∑ j : Fin ((G.coords[c]'hc).levels - 1), z ⟨G.digitVVar c (j.val + 1), _⟩ - 1) / 2 = _
      omega
    · rw [if_neg hf]
      simp only [rep, groupPointToShellRep, ht, ↓reduceIte]
      exact effVAff_plain_evalZ G hc ht hf z
  · have hidx : idx = ⟨G.digitWVar c t, G.digitWVar_lt hc ht⟩ := Fin.ext hEq
    rw [hidx, shellRepToGroupPoint_digitW G rep.1 rep.2 ⟨c, hc⟩ ht]
    simp only [rep, groupPointToShellRep, ht, ↓reduceIte]
    exact effWAff_evalZ G hc ht z

/-- Right inverse: for ANY `(x, pz)` with `pz ∈ repDomain` and all `.front` assembled coords odd,
`groupPointToShellRep G (shellRepToGroupPoint G x pz) = (x, pz)`! -/
theorem groupPointToShellRep_right_inv (G : GroupSpec) (hA : Even G.A) (hg : 1 ≤ G.g)
    (M : ℕ → ℕ) (V : ℕ) (x : Fin G.k₀ → ℤ)
    (pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ))
    (hpz : pz ∈ repDomain (groupActive G) M (2 * G.g) 0 V)
    (hodd : ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true →
      Odd ((quadratic 0 (groupActive G) M).assemble G.B (G.A : ℤ) 0 pz.1 pz.2 c)) :
    groupPointToShellRep G (shellRepToGroupPoint G x pz) = (x, pz) := by
  let z := shellRepToGroupPoint G x pz
  have hBodd : Odd G.B := by
    unfold GroupSpec.B
    exact (hA.pow_of_ne_zero (by decide)).add_odd odd_one
  have hp_zero : ∀ (t : Fin (2 * G.g)) (c : Fin G.numCoords),
      ¬ t.val < (G.coords[c.val]'c.isLt).levels → (pz.1 t).1 c = 0 ∧ (pz.1 t).2 c = 0 := by
    intro t c hnot
    have hlay := ((mem_repDomain _ _ _ _ _ _).mp hpz).1 t
    have h0 := ((mem_layer (Or.inl rfl) _ _ _).mp hlay).2 c
    apply h0
    simp [groupActive, hnot]
  apply Prod.ext
  · funext i
    exact shellRepToGroupPoint_sphere G x pz i
  · apply Prod.ext
    · funext t
      apply Prod.ext <;> funext c
      · dsimp only [groupPointToShellRep]
        by_cases ht : t.val < (G.coords[c.val]'c.isLt).levels
        · rw [if_pos ht]
          by_cases hf : (G.coords[c.val]'c.isLt).isFrontL ∧ t.val = 0
          · obtain ⟨hfront, ht0⟩ := hf
            have ht_eq : t = ⟨0, lt_of_le_of_lt (Nat.zero_le _) t.isLt⟩ := Fin.ext ht0
            rw [ht0]
            have hlev : 1 ≤ (G.coords[c.val]'c.isLt).levels := groupCoords_front_levels_pos G hg c hfront
            rw [effVAff_front0_evalZ G c.isLt hfront hlev z]
            dsimp only [z]
            rw [shellRepToGroupPoint_digitV G x pz c (by omega : 0 < (G.coords[c.val]'c.isLt).levels)]
            rw [if_pos ⟨hfront, rfl⟩, shellRepToGroupPoint_top G x pz c]
            have hrest : ∀ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
                shellRepToGroupPoint G x pz ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩ =
                  (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) (groupCoords_levels_le G c)⟩).1 c := by
              intro j
              rw [shellRepToGroupPoint_digitV G x pz c (by omega : j.val + 1 < (G.coords[c.val]'c.isLt).levels)]
              simp
            simp_rw [hrest]
            -- Prove parity: `v0 + zTop + restSum` is ODD because `assemble pz c` is ODD!
            have hsum_odd : Odd ((pz.1 ⟨0, by omega⟩).1 c + pz.2 c +
                ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
                  (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) (groupCoords_levels_le G c)⟩).1 c) := by
              have hasm_odd := hodd c hfront
              have hant : Antitone (quadratic 0 (groupActive G) M).active := groupActive_antitone G
              rw [Schedule.assemble_decreasing _ _ _ hant, group_depth_eq_levels] at hasm_odd
              -- Compare `assemble` mod 2 with `v0 + zTop + restSum`!
              have hmod2 : ∀ n : ℕ, ((G.B : ℤ) ^ n) % 2 = 1 := by
                intro n; obtain ⟨k, hk⟩ := hBodd.pow (n := n); have : (G.B : ℤ) ^ n = 2 * k + 1 := by exact_mod_cast hk
                omega
              have hA2 : (G.A : ℤ) % 2 = 0 := by obtain ⟨k, hk⟩ := hA; omega
              have heven_diff : Even (
                  ((∑ s : Fin (2 * G.g), (G.B : ℤ) ^ s.val * (quadratic 0 (groupActive G) M).low (G.A : ℤ) (0 + s.val) (pz.1 s) c) +
                    (G.B : ℤ) ^ (G.coords[c.val]'c.isLt).levels * pz.2 c) -
                  ((pz.1 ⟨0, by omega⟩).1 c + pz.2 c +
                    ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
                      (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) (groupCoords_levels_le G c)⟩).1 c)) := by
                -- Split the sum over `Fin (2*G.g)` to `s < levels`
                set lev := (G.coords[c.val]'c.isLt).levels
                have hlev_le : lev ≤ 2 * G.g := groupCoords_levels_le G c
                have hsum_eq : (∑ s : Fin (2 * G.g), (G.B : ℤ) ^ s.val *
                      (quadratic 0 (groupActive G) M).low (G.A : ℤ) (0 + s.val) (pz.1 s) c) =
                    ∑ s : Fin lev, (G.B : ℤ) ^ s.val *
                      ((pz.1 ⟨s.val, by omega⟩).1 c + (G.A : ℤ) * (pz.1 ⟨s.val, by omega⟩).2 c) := by
                  rw [← Finset.sum_subset (Finset.filter_subset (fun s : Fin (2 * G.g) => s.val < lev) Finset.univ)]
                  · refine Finset.sum_bij (fun s hs => (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin lev))
                      (fun _ _ => Finset.mem_univ _)
                      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
                      (fun s hs => ?_)
                    have hlt : s.val < (G.coords[c.val]'c.isLt).levels := (Finset.mem_filter.mp hs).2
                    simp [Schedule.low, quadratic, groupActive, hlt]
                  · intro s _ hs
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs
                    have hnot : ¬ s.val < (G.coords[c.val]'c.isLt).levels := by omega
                    simp [Schedule.low, quadratic, groupActive, hnot]
                rw [hsum_eq]
                -- Rewrite `v0 + restSum` as `∑ s : Fin lev, (pz.1 s).1 c`
                have hv_sum : (pz.1 ⟨0, by omega⟩).1 c +
                    (∑ j : Fin (lev - 1), (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) hlev_le⟩).1 c) =
                    ∑ s : Fin lev, (pz.1 ⟨s.val, by omega⟩).1 c := by
                  have hlev_eq : lev = (lev - 1) + 1 := by omega
                  have hbij : (∑ s : Fin lev, (pz.1 ⟨s.val, by omega⟩).1 c) =
                      (pz.1 ⟨0, by omega⟩).1 c +
                      ∑ j : Fin (lev - 1), (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) hlev_le⟩).1 c := by
                    have h1 := Fin.sum_univ_succ (n := lev - 1)
                      (f := fun k : Fin ((lev - 1) + 1) => (pz.1 ⟨k.val, by omega⟩).1 c)
                    have h2 : (∑ s : Fin lev, (pz.1 ⟨s.val, by omega⟩).1 c) =
                        ∑ k : Fin ((lev - 1) + 1), (pz.1 ⟨k.val, by omega⟩).1 c := by
                      refine Finset.sum_bij (fun s _ => ⟨s.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
                        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
                    rw [h2, h1]
                    rfl
                  exact hbij.symm
                have hrew : ((∑ s : Fin lev, (G.B : ℤ) ^ s.val *
                      ((pz.1 ⟨s.val, by omega⟩).1 c + (G.A : ℤ) * (pz.1 ⟨s.val, by omega⟩).2 c)) +
                    (G.B : ℤ) ^ lev * pz.2 c) -
                    ((pz.1 ⟨0, by omega⟩).1 c + pz.2 c +
                      ∑ j : Fin (lev - 1), (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) hlev_le⟩).1 c) =
                    (∑ s : Fin lev, (((G.B : ℤ) ^ s.val - 1) * (pz.1 ⟨s.val, by omega⟩).1 c +
                      (G.B : ℤ) ^ s.val * (G.A : ℤ) * (pz.1 ⟨s.val, by omega⟩).2 c)) +
                    ((G.B : ℤ) ^ lev - 1) * pz.2 c := by
                  have hadd_comm : (pz.1 ⟨0, by omega⟩).1 c + pz.2 c +
                      ∑ j : Fin (lev - 1), (pz.1 ⟨j.val + 1, lt_of_lt_of_le (by omega) hlev_le⟩).1 c =
                      (∑ s : Fin lev, (pz.1 ⟨s.val, by omega⟩).1 c) + pz.2 c := by
                    rw [← hv_sum]; ring
                  rw [hadd_comm]
                  have hsub_sum : (∑ s : Fin lev, (G.B : ℤ) ^ s.val *
                        ((pz.1 ⟨s.val, by omega⟩).1 c + (G.A : ℤ) * (pz.1 ⟨s.val, by omega⟩).2 c)) -
                      (∑ s : Fin lev, (pz.1 ⟨s.val, by omega⟩).1 c) =
                      ∑ s : Fin lev, (((G.B : ℤ) ^ s.val - 1) * (pz.1 ⟨s.val, by omega⟩).1 c +
                        (G.B : ℤ) ^ s.val * (G.A : ℤ) * (pz.1 ⟨s.val, by omega⟩).2 c) := by
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun s _ => by ring
                  linarith
                rw [hrew]
                refine Even.add ?_ ?_
                · refine Finset.even_sum _ fun s _ => Even.add ?_ ?_
                  · exact Even.mul_right (Int.even_iff.mpr (by have := hmod2 s.val; omega)) _
                  · exact Even.mul_right (Even.mul_left (Int.even_iff.mpr hA2) _) _
                · exact Even.mul_right (Int.even_iff.mpr (by have := hmod2 lev; omega)) _
              obtain ⟨k1, hk1⟩ := hasm_odd
              obtain ⟨k2, hk2⟩ := heven_diff
              exact ⟨k1 - k2, by omega⟩
            obtain ⟨k, hk⟩ := hsum_odd
            rw [ht_eq]
            omega
          · rw [effVAff_plain_evalZ G c.isLt ht hf z]
            dsimp only [z]
            rw [shellRepToGroupPoint_digitV G x pz c ht, if_neg hf]
        · rw [if_neg ht, (hp_zero t c ht).1]
      · dsimp only [groupPointToShellRep]
        by_cases ht : t.val < (G.coords[c.val]'c.isLt).levels
        · rw [if_pos ht, effWAff_evalZ G c.isLt ht z]
          dsimp only [z]
          rw [shellRepToGroupPoint_digitW G x pz c ht]
        · rw [if_neg ht, (hp_zero t c ht).2]
    · funext c
      exact shellRepToGroupPoint_top G x pz c

/-- Exact quadratic-form evaluations of `G.sphereTable`, `G.levelTable`, and `G.topBallTable`
in terms of `groupPointToShellRep G z`! -/
lemma sphereTable_evalZ (G : GroupSpec) (z : Fin G.dim → ℤ) :
    G.sphereTable.qForm.evalZ G.dim z = ∑ i : Fin G.k₀, (groupPointToShellRep G z).1 i ^ 2 := by
  unfold GroupSpec.sphereTable
  rw [quadSum_evalZ, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_def, affSqToQuad_evalZ]
  rw [affVar_evalZ G.dim ⟨i.val, G.sphereVar_lt i.isLt⟩ z]
  rfl

lemma topBallTable_evalZ (G : GroupSpec) (z : Fin G.dim → ℤ) :
    G.topBallTable.qForm.evalZ G.dim z = ∑ c : Fin G.numCoords, (groupPointToShellRep G z).2.2 c ^ 2 := by
  unfold GroupSpec.topBallTable
  rw [quadSum_evalZ, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def, affSqToQuad_evalZ]
  rw [affVar_evalZ G.dim ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ z]
  rfl

lemma levelTable_evalZ (G : GroupSpec) (M₀ : ℕ) (t : Fin (2 * G.g)) (z : Fin G.dim → ℤ) :
    (G.levelTable M₀ t.val).qForm.evalZ G.dim z =
      energy 0 ((groupPointToShellRep G z).2.1 t) := by
  unfold GroupSpec.levelTable energy
  rw [quadSum_evalZ]
  have hflat : ∀ l : List ℕ,
      ((l.flatMap fun c => [affSqToQuad G.dim (G.effVAff c t.val),
        affSqToQuad G.dim (G.effWAff c t.val)]).map fun q => q.evalZ G.dim z).sum =
      (l.map fun c => (G.effVAff c t.val).evalZ G.dim z ^ 2 +
        (G.effWAff c t.val).evalZ G.dim z ^ 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero, affSqToQuad_evalZ, ih]
  rw [hflat]
  -- Convert `activeAtLevel t` list sum to `Finset.sum` over `groupActive G t`
  have hnodup : (G.activeAtLevel t.val).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnodup]
  have hact_sum : (∑ c : Fin G.numCoords, Q 0 (((groupPointToShellRep G z).2.1 t).1 c)
        (((groupPointToShellRep G z).2.1 t).2 c)) =
      ∑ c ∈ groupActive G t.val,
        ((G.effVAff c.val t.val).evalZ G.dim z ^ 2 + (G.effWAff c.val t.val).evalZ G.dim z ^ 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (groupActive G t.val))]
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hlt := (groupActive_mem_iff G t.val c).mp hc
      simp [Q, groupPointToShellRep, hlt]
    · intro c _ hc
      have hnot : ¬ t.val < (G.coords[c.val]'c.isLt).levels := by
        simpa [groupActive] using hc
      simp [Q, groupPointToShellRep, hnot]
  rw [hact_sum]
  symm
  refine Finset.sum_bij (fun c _ => c.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    have hlt := (groupActive_mem_iff G t.val c).mp hc
    simp only [GroupSpec.activeAtLevel, List.mem_toFinset, List.mem_filter, List.mem_range,
      List.getElem?_eq_getElem c.isLt, decide_eq_true_eq]
    exact ⟨c.isLt, hlt⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro n hn
    simp only [GroupSpec.activeAtLevel, List.mem_toFinset, List.mem_filter, List.mem_range] at hn
    obtain ⟨hn_lt, hpred⟩ := hn
    rw [List.getElem?_eq_getElem hn_lt, decide_eq_true_eq] at hpred
    exact ⟨⟨n, hn_lt⟩, (groupActive_mem_iff G t.val ⟨n, hn_lt⟩).mpr hpred, rfl⟩

/-- **Exact Quad-Support Weight Identity over `LiftedRing p e fLift`**:
For ANY `z : Fin G.dim → ℤ`, the product of `G.quadTables (p^(e+1))` weights at `z`, cast into
`LiftedRing p e fLift`, equals `W.pathWeight 0 rep.2.1` when `rep.1 ∈ shell G.k₀ G.J_sh` and
`rep.2 ∈ repDomain (groupActive G) M (2 * G.g) 0 G.V_top`, and equals `0` otherwise! -/
theorem groupQuadTables_weight_eq_lifted {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]}
    (G : GroupSpec) (z : Fin G.dim → ℤ) :
    let M₀ := p ^ (e + 1)
    let S := groupActive G
    let M := fun t => shellCutoff G.A (S t).card
    let W := computedClearedShellWeights G.A S
    let rep := groupPointToShellRep G z
    ((((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod : ℤ) :
        LiftedRing p e fLift) =
      if rep.1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ∧
          rep.2 ∈ repDomain S M (2 * G.g) 0 G.V_top then
        W.pathWeight (R := LiftedRing p e fLift) 0 rep.2.1
      else 0 := by
  intro M₀ S M W rep
  -- Expand product of `G.quadTables M₀`
  have hprod : ((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod =
      G.sphereTable.weightAt (G.sphereTable.qForm.evalZ G.dim z) *
      (∏ t : Fin (2 * G.g), (G.levelTable M₀ t.val).weightAt ((G.levelTable M₀ t.val).qForm.evalZ G.dim z)) *
      G.topBallTable.weightAt (G.topBallTable.qForm.evalZ G.dim z) := by
    unfold GroupSpec.quadTables
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, List.map_map]
    rw [← List.map_coe_finRange_eq_range, List.map_map, ← Fin.prod_univ_def]
    rfl
  -- Sphere table weight
  have hsph : G.sphereTable.weightAt (G.sphereTable.qForm.evalZ G.dim z) =
      if rep.1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) then 1 else 0 := by
    rw [sphereTable_evalZ]
    unfold QuadTableData.weightAt GroupSpec.sphereTable
    dsimp only
    have hnn : 0 ≤ ∑ i : Fin G.k₀, rep.1 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hmem : rep.1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ↔
        (∑ i : Fin G.k₀, rep.1 i ^ 2) = (G.J_sh : ℤ) := by
      simp [ECIdentity.Shell.mem_shell, ECIdentity.Balanced.normSq]
    simp only [hmem]
    change (if 0 ≤ ∑ i : Fin G.k₀, rep.1 i ^ 2 ∧ ∑ i : Fin G.k₀, rep.1 i ^ 2 ≤ (G.J_sh : ℤ) then
        (List.ofFn fun u : Fin (G.J_sh + 1) => if u.val = G.J_sh then (1 : ℤ) else 0).getD
          (∑ i : Fin G.k₀, rep.1 i ^ 2).toNat 0
      else 0) = _
    by_cases hle : (∑ i : Fin G.k₀, rep.1 i ^ 2) ≤ (G.J_sh : ℤ)
    · rw [if_pos ⟨hnn, hle⟩]
      have hlt : (∑ i : Fin G.k₀, rep.1 i ^ 2).toNat < G.J_sh + 1 := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
      by_cases heq : (∑ i : Fin G.k₀, rep.1 i ^ 2) = (G.J_sh : ℤ)
      · rw [if_pos (by omega), if_pos heq]
      · rw [if_neg (by omega), if_neg heq]
    · rw [if_neg (by omega), if_neg (by omega)]
  -- Top ball table weight
  have htop : G.topBallTable.weightAt (G.topBallTable.qForm.evalZ G.dim z) =
      if ∑ c : Fin G.numCoords, rep.2.2 c ^ 2 ≤ (G.V_top : ℤ) then 1 else 0 := by
    rw [topBallTable_evalZ]
    unfold QuadTableData.weightAt GroupSpec.topBallTable
    dsimp only
    change (if 0 ≤ ∑ c : Fin G.numCoords, rep.2.2 c ^ 2 ∧ ∑ c : Fin G.numCoords, rep.2.2 c ^ 2 ≤ (G.V_top : ℤ) then
        (List.replicate (G.V_top + 1) (1 : ℤ)).getD (∑ c : Fin G.numCoords, rep.2.2 c ^ 2).toNat 0
      else 0) = _
    have hnn : 0 ≤ ∑ c : Fin G.numCoords, rep.2.2 c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    by_cases hle : ∑ c : Fin G.numCoords, rep.2.2 c ^ 2 ≤ (G.V_top : ℤ)
    · rw [if_pos ⟨hnn, hle⟩, if_pos hle]
      have hlt : (∑ c : Fin G.numCoords, rep.2.2 c ^ 2).toNat < G.V_top + 1 := by omega
      simp [List.getD_eq_getElem?_getD, hlt]
    · rw [if_neg (by omega), if_neg hle]
  -- Level `t` weight (cast to `LiftedRing`)
  have hlev : ∀ t : Fin (2 * G.g),
      (((G.levelTable M₀ t.val).weightAt ((G.levelTable M₀ t.val).qForm.evalZ G.dim z) : ℤ) :
          LiftedRing p e fLift) =
      if rep.2.1 t ∈ layer 0 (S t.val) (M t.val) then
        (W.weight t.val (tag 0 (M t.val) (rep.2.1 t)) : LiftedRing p e fLift)
      else 0 := by
    intro t
    rw [levelTable_evalZ G M₀ t z]
    have hcard : (G.activeAtLevel t.val).length = (S t.val).card := (groupActive_card_eq G t.val).symm
    have h0_off : ∀ c : Fin G.numCoords, c ∉ S t.val →
        (rep.2.1 t).1 c = 0 ∧ (rep.2.1 t).2 c = 0 := by
      intro c hc
      have hnot : ¬ t.val < (G.coords[c.val]'c.isLt).levels := by simpa [S, groupActive] using hc
      simp [rep, groupPointToShellRep, hnot]
    have hmem_lay : rep.2.1 t ∈ layer 0 (S t.val) (M t.val) ↔ energy 0 (rep.2.1 t) ≤ (M t.val : ℤ) := by
      rw [mem_layer (Or.inl rfl)]
      exact ⟨fun h => h.1, fun h => ⟨h, h0_off⟩⟩
    have hE_nn : 0 ≤ energy 0 (rep.2.1 t) := by
      unfold energy; exact Finset.sum_nonneg fun c _ => by simp [Q]; positivity
    simp only [hmem_lay]
    change (((G.levelTable M₀ t.val).weightAt (energy 0 (rep.2.1 t)) : ℤ) : LiftedRing p e fLift) = _
    unfold QuadTableData.weightAt GroupSpec.levelTable
    dsimp only
    simp only [hcard]
    dsimp only [M]
    by_cases hle : energy 0 (rep.2.1 t) ≤ (shellCutoff G.A (S t.val).card : ℤ)
    · rw [if_pos ⟨hE_nn, hle⟩, if_pos hle]
      have htag : (tag 0 (shellCutoff G.A (S t.val).card) (rep.2.1 t)).val = (energy 0 (rep.2.1 t)).toNat := by
        unfold tag
        simp [hle]
      have hlen : (computeShellWeights G.A (S t.val).card).2.length = shellCutoff G.A (S t.val).card + 1 :=
        computeShellWeights_length G.A (S t.val).card
      have hlt : (energy 0 (rep.2.1 t)).toNat < (computeShellWeights G.A (S t.val).card).2.length := by
        omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some, W, computedClearedShellWeights, htag]
      exact int_mod_cast_liftedRing _
    · rw [if_neg (by omega), if_neg hle, Int.cast_zero]
  -- Combine all factors!
  rw [hprod, Int.cast_mul, Int.cast_mul, Int.cast_prod, hsph, htop]
  simp_rw [hlev]
  by_cases hcond : rep.1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ∧
      rep.2 ∈ repDomain S M (2 * G.g) 0 G.V_top
  · obtain ⟨hx, hrep⟩ := hcond
    obtain ⟨hlay, hball⟩ := (mem_repDomain S M (2 * G.g) 0 G.V_top rep.2).mp hrep
    rw [if_pos hx, if_pos hball, if_pos (And.intro hx hrep), Int.cast_one, one_mul, mul_one]
    unfold ClearedShellWeights.pathWeight
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht := hlay t
    simp only [zero_add] at ht
    rw [if_pos ht]
    have h0 : 0 + t.val = t.val := Nat.zero_add t.val
    dsimp only [M]
    generalize 0 + t.val = n at *
    subst h0
    rfl
  · rw [if_neg hcond]
    by_cases hx : rep.1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ)
    · have hnot : ¬ rep.2 ∈ repDomain S M (2 * G.g) 0 G.V_top := fun h => hcond ⟨hx, h⟩
      rw [mem_repDomain] at hnot
      push Not at hnot
      by_cases hall : ∀ t : Fin (2 * G.g), rep.2.1 t ∈ layer 0 (S t.val) (M t.val)
      · have hgt : ¬ ∑ c : Fin G.numCoords, rep.2.2 c ^ 2 ≤ (G.V_top : ℤ) := by
          have := hnot (by simpa using hall); omega
        rw [if_neg hgt, Int.cast_zero, mul_zero]
      · push Not at hall
        obtain ⟨t₀, ht₀⟩ := hall
        have hprod0 : (∏ t : Fin (2 * G.g),
            if rep.2.1 t ∈ layer 0 (S t.val) (M t.val) then
              (W.weight t.val (tag 0 (M t.val) (rep.2.1 t)) : LiftedRing p e fLift)
            else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)
        rw [hprod0, mul_zero, zero_mul]
    · rw [if_neg hx, Int.cast_zero, zero_mul, zero_mul]

/-- **Master Bijection Sum Theorem (`groupQuadSupport_sum_eq_shell_repDomain`)**:
For ANY function `F : (Fin G.k₀ → ℤ) → (Fin G.numCoords → ℤ) → LiftedRing p e fLift` that vanishes
whenever any `.front` coordinate is even, summing `((wt_z : ℤ) : R) * F (spherePart z) (asm z)`
over `z ∈ targetBox G.dim (G.boundC (p^(e+1)))` equals the exact `shell × repDomain` sum! -/
theorem groupQuadSupport_sum_eq_shell_repDomain {p e : ℕ} {fLift : (ZMod (p ^ (e + 1)))[X]}
    (G : GroupSpec) (hg : 1 ≤ G.g) (hA : Even G.A)
    (F : (Fin G.k₀ → ℤ) → (Fin G.numCoords → ℤ) → LiftedRing p e fLift)
    (hF_even : ∀ x y, (∃ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true ∧ ¬ Odd (y c)) →
      F x y = 0) :
    let M₀ := p ^ (e + 1)
    let C := G.boundC M₀
    let S := groupActive G
    let M := fun t => shellCutoff G.A (S t).card
    let W := computedClearedShellWeights G.A S
    let L := quadratic 0 S M
    (∑ z ∈ targetBox G.dim C,
      ((((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod : ℤ) :
          LiftedRing p e fLift) *
        F (fun i => z ⟨i.val, G.sphereVar_lt i.isLt⟩) (fun c => (G.coordAff c.val).evalZ G.dim z)) =
    ∑ x ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ),
      ∑ pz ∈ repDomain S M (2 * G.g) 0 G.V_top,
        W.pathWeight (R := LiftedRing p e fLift) 0 pz.1 * F x (L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2) := by
  classical
  intro M₀ C S M W L
  -- Rewrite LHS weights via `groupQuadTables_weight_eq_lifted`
  have hlhs : ∀ z ∈ targetBox G.dim C,
      ((((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod : ℤ) :
          LiftedRing p e fLift) *
        F (fun i => z ⟨i.val, G.sphereVar_lt i.isLt⟩) (fun c => (G.coordAff c.val).evalZ G.dim z) =
      if (groupPointToShellRep G z).1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ∧
          (groupPointToShellRep G z).2 ∈ repDomain S M (2 * G.g) 0 G.V_top then
        W.pathWeight (R := LiftedRing p e fLift) 0 (groupPointToShellRep G z).2.1 *
          F (groupPointToShellRep G z).1
            (L.assemble G.B (G.A : ℤ) 0 (groupPointToShellRep G z).2.1 (groupPointToShellRep G z).2.2)
      else 0 := by
    intro z _
    rw [groupQuadTables_weight_eq_lifted G z]
    split_ifs with hc
    · congr 2
      funext c
      exact (groupPointToShellRep_assemble G M z c).symm
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hlhs]
  have hsum_fil : (∑ z ∈ targetBox G.dim C,
      if (groupPointToShellRep G z).1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ∧
          (groupPointToShellRep G z).2 ∈ repDomain S M (2 * G.g) 0 G.V_top then
        W.pathWeight (R := LiftedRing p e fLift) 0 (groupPointToShellRep G z).2.1 *
          F (groupPointToShellRep G z).1
            (L.assemble G.B (G.A : ℤ) 0 (groupPointToShellRep G z).2.1 (groupPointToShellRep G z).2.2)
      else 0) =
      ∑ z ∈ (targetBox G.dim C).filter (fun z =>
          (groupPointToShellRep G z).1 ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ∧
          (groupPointToShellRep G z).2 ∈ repDomain S M (2 * G.g) 0 G.V_top),
        W.pathWeight (R := LiftedRing p e fLift) 0 (groupPointToShellRep G z).2.1 *
          F (groupPointToShellRep G z).1
            (L.assemble G.B (G.A : ℤ) 0 (groupPointToShellRep G z).2.1 (groupPointToShellRep G z).2.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
  rw [hsum_fil, ← Finset.sum_product']
  -- Filter RHS to odd-front `(x, pz)` since `F x (asm pz) = 0` when any front coord is even!
  let oddPred : (Fin G.k₀ → ℤ) × ((Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ)) → Prop :=
    fun xpz => ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true →
      Odd (L.assemble G.B (G.A : ℤ) 0 xpz.2.1 xpz.2.2 c)
  have hrhs_fil :
      (∑ xpz ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ×ˢ repDomain S M (2 * G.g) 0 G.V_top,
        W.pathWeight (R := LiftedRing p e fLift) 0 xpz.2.1 *
          F xpz.1 (L.assemble G.B (G.A : ℤ) 0 xpz.2.1 xpz.2.2)) =
      ∑ xpz ∈ (ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ) ×ˢ repDomain S M (2 * G.g) 0 G.V_top).filter oddPred,
        W.pathWeight (R := LiftedRing p e fLift) 0 xpz.2.1 *
          F xpz.1 (L.assemble G.B (G.A : ℤ) 0 xpz.2.1 xpz.2.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro xpz hmem hnot
    have hnot_odd : ¬ oddPred xpz := fun ho => hnot (Finset.mem_filter.mpr ⟨hmem, ho⟩)
    unfold oddPred at hnot_odd
    push Not at hnot_odd
    obtain ⟨c, hc, hev⟩ := hnot_odd
    rw [hF_even xpz.1 (L.assemble G.B (G.A : ℤ) 0 xpz.2.1 xpz.2.2) ⟨c, hc, Int.not_odd_iff_even.mpr hev⟩,
      mul_zero]
  rw [hrhs_fil]
  -- Exact bijection via `groupPointToShellRep` / `shellRepToGroupPoint`!
  refine Finset.sum_bij (fun z _ => groupPointToShellRep G z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨_, hx, hrep⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hrep⟩, fun c hf => ?_⟩
    rw [groupPointToShellRep_assemble G M z c]
    exact groupPointToShellRep_front_odd G hA hg z c hf
  · intro z₁ _ z₂ _ hEq
    have h1 := shellRepToGroupPoint_left_inv G z₁
    have h2 := shellRepToGroupPoint_left_inv G z₂
    dsimp only at h1 h2
    rw [← h1, ← h2, hEq]
  · intro xpz hxpz
    obtain ⟨hprod, hodd⟩ := Finset.mem_filter.mp hxpz
    obtain ⟨hx, hrep⟩ := Finset.mem_product.mp hprod
    let z := shellRepToGroupPoint G xpz.1 xpz.2
    have hrt : groupPointToShellRep G z = xpz :=
      groupPointToShellRep_right_inv G hA hg M G.V_top xpz.1 xpz.2 hrep hodd
    have hquad_ok : ∀ t ∈ G.quadTables M₀, 0 ≤ t.qForm.evalZ G.dim z ∧ t.qForm.evalZ G.dim z ≤ (t.cutoff : ℤ) := by
      intro tbl htbl
      unfold GroupSpec.quadTables at htbl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at htbl
      rcases htbl with (rfl | ⟨t, ht, rfl⟩) | rfl
      · rw [sphereTable_evalZ, hrt]
        have hx' := (ECIdentity.Shell.mem_shell.mp hx)
        dsimp only [GroupSpec.sphereTable, ECIdentity.Balanced.normSq] at hx' ⊢
        exact ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, le_of_eq hx'⟩
      · rw [levelTable_evalZ G M₀ ⟨t, ht⟩ z, hrt]
        have hlay := ((mem_repDomain _ _ _ _ _ _).mp hrep).1 ⟨t, ht⟩
        have hE := ((mem_layer (Or.inl rfl) _ _ _).mp hlay).1
        have hnn : 0 ≤ energy 0 (xpz.2.1 ⟨t, ht⟩) :=
          Finset.sum_nonneg fun c _ => by simp [Q]; positivity
        dsimp only [GroupSpec.levelTable, M, S] at hE ⊢
        simp only [zero_add] at hE
        rw [groupActive_card_eq G t] at hE
        exact ⟨hnn, hE⟩
      · rw [topBallTable_evalZ, hrt]
        have hball := ((mem_repDomain _ _ _ _ _ _).mp hrep).2
        dsimp only [GroupSpec.topBallTable]
        exact ⟨Finset.sum_nonneg fun c _ => sq_nonneg _, hball⟩
    have hz_box : z ∈ targetBox G.dim C := by
      have hbound := G.inQuadRegion_boundC M₀ hg z hquad_ok
      simp only [targetBox, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      exact abs_le.mp (hbound i)
    exact ⟨z, Finset.mem_filter.mpr ⟨hz_box, hrt.symm ▸ hx, hrt.symm ▸ hrep⟩, hrt⟩

end QuadBijection

/-! ## Section 3: Multi-Factor Cleared Lemma 6.2 (`group_cleared_tate_sum_eq`) -/

section MultiFactorCleared

/-- Explicit top-ball cutoff `V_top` for a `GroupSpec` with parameters `(A, g, K, numCoords)`:
guarantees `top_mem_topBall` for EVERY unpaired target vector in `Ω`, while remaining
polynomial in `K / Y^2`, `B`, `numCoords`, `H_max` (ZERO factor of `Y`)! -/
def sphereVTop (A g K numCoords : ℕ) : ℕ :=
  let B := A ^ 2 + 1
  let Y := B ^ g
  let qK := K / (Y * Y) + 1
  let H_max := shellCutoff A numCoords
  let perCoord := max (2 * qK + 4 * Nat.sqrt qK + 6) B +
    ((1 + A) * Nat.sqrt (2 * H_max)) / A ^ 2 + 4
  numCoords * perCoord ^ 2

/-- Coordinate index of ordinary theta index `μ < G.h₀` in `Fin G.numCoords`. -/
lemma ordCoord_lt (G : GroupSpec) {μ : ℕ} (hμ : μ < G.h₀) : μ < G.numCoords := by
  unfold GroupSpec.numCoords GroupSpec.coords
  simp only [List.length_append, List.length_replicate]
  omega

/-- Coordinate index bounds for cone factor `ν < G.σ.length`. -/
lemma coneCoordStart_add_lt (G : GroupSpec) {ν j : ℕ} (hν : ν < G.σ.length)
    (hj : j < (coneCoords G.g (G.σ[ν]'hν)).length) :
    G.coneCoordStart ν + j < G.numCoords := by
  unfold GroupSpec.coneCoordStart GroupSpec.numCoords GroupSpec.coords
  rw [List.length_append, List.length_replicate, List.length_flatMap]
  have hsplit : G.σ = G.σ.take ν ++ [G.σ[ν]'hν] ++ G.σ.drop (ν + 1) := by
    conv_lhs => rw [← List.take_append_drop ν G.σ]
    rw [List.append_assoc]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := hν)]
    rfl
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

/-- `G.coords` at `G.coneCoordStart ν + j` equals `(coneCoords G.g G.σ[ν])[j]`! -/
lemma coords_at_cone (G : GroupSpec) {ν j : ℕ} (hν : ν < G.σ.length)
    (hj : j < (coneCoords G.g (G.σ[ν]'hν)).length) :
    G.coords[G.coneCoordStart ν + j]'(coneCoordStart_add_lt G hν hj) =
      (coneCoords G.g (G.σ[ν]'hν))[j]'hj := by
  have hsplit : G.σ = G.σ.take ν ++ [G.σ[ν]'hν] ++ G.σ.drop (ν + 1) := by
    conv_lhs => rw [← List.take_append_drop ν G.σ]
    rw [List.append_assoc]
    congr 1
    rw [← List.cons_getElem_drop_succ (h := hν)]
    rfl
  have hcoords : G.coords =
      (List.replicate G.h₀ ⟨G.g, false⟩ ++ (G.σ.take ν).flatMap (coneCoords G.g)) ++
      coneCoords G.g (G.σ[ν]'hν) ++
      (G.σ.drop (ν + 1)).flatMap (coneCoords G.g) := by
    unfold GroupSpec.coords
    conv_lhs => rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
  have hpre_len : (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν).flatMap (coneCoords G.g)).length =
      G.coneCoordStart ν := by
    unfold GroupSpec.coneCoordStart
    rw [List.length_append, List.length_replicate, List.length_flatMap]
  have hidx : G.coords[G.coneCoordStart ν + j]'(coneCoordStart_add_lt G hν hj) =
      ((List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν).flatMap (coneCoords G.g)) ++
        coneCoords G.g (G.σ[ν]'hν) ++
        (G.σ.drop (ν + 1)).flatMap (coneCoords G.g))[G.coneCoordStart ν + j]'(by rw [← hcoords]; exact coneCoordStart_add_lt G hν hj) := by
    congr 1
  rw [hidx, List.getElem_append_left (by rw [List.length_append, hpre_len]; omega),
    List.getElem_append_right (by rw [hpre_len]; omega)]
  congr 1; omega

/-- Helper: partition of `Fin G.numCoords` into ordinary coords `0 .. h₀ - 1` and cone coords `(ν, j)`. -/
lemma numCoords_partition (G : GroupSpec) (c : Fin G.numCoords) :
    (c.val < G.h₀) ∨
    (∃ (ν : Fin G.σ.length) (j : ℕ) (_ : j < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length),
      c.val = G.coneCoordStart ν.val + j) := by
  by_cases h0 : c.val < G.h₀
  · exact Or.inl h0
  · right
    have hlt_flat : c.val - G.h₀ < (G.σ.flatMap (coneCoords G.g)).length := by
      have hc : c.val < (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ G.σ.flatMap (coneCoords G.g)).length := c.isLt
      rw [List.length_append, List.length_replicate] at hc
      omega
    have hgen : ∀ (l : List (SectorChoice G.g)) (k : ℕ),
        k < (l.flatMap (coneCoords G.g)).length →
        ∃ (ν : Fin l.length) (j : ℕ) (_ : j < (coneCoords G.g (l[ν.val]'ν.isLt)).length),
          k = ((l.take ν.val).map fun sc => (coneCoords G.g sc).length).sum + j := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a rest ih =>
        intro k hk
        rw [List.flatMap_cons, List.length_append] at hk
        by_cases ha : k < (coneCoords G.g a).length
        · exact ⟨⟨0, by simp⟩, k, ha, by simp⟩
        · obtain ⟨⟨ν, hν⟩, j, hj, hEq⟩ := ih (k - (coneCoords G.g a).length) (by omega)
          refine ⟨⟨ν + 1, by simp; omega⟩, j, hj, ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at hEq ⊢
          omega
    obtain ⟨ν, j, hj, hEq⟩ := hgen G.σ (c.val - G.h₀) hlt_flat
    refine ⟨ν, j, hj, ?_⟩
    unfold GroupSpec.coneCoordStart
    omega

/-- Disjointness of cone coordinate blocks! -/
lemma coneCoordStart_inj (G : GroupSpec) {ν₁ ν₂ : Fin G.σ.length} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < (coneCoords G.g (G.σ[ν₁.val]'ν₁.isLt)).length)
    (hj₂ : j₂ < (coneCoords G.g (G.σ[ν₂.val]'ν₂.isLt)).length)
    (hEq : G.coneCoordStart ν₁.val + j₁ = G.coneCoordStart ν₂.val + j₂) :
    ν₁ = ν₂ ∧ j₁ = j₂ := by
  have hmono : ∀ (a b : ℕ) (hab : a < b) (hb : b ≤ G.σ.length),
      G.coneCoordStart a + (coneCoords G.g (G.σ[a]'(lt_of_lt_of_le hab hb))).length ≤ G.coneCoordStart b := by
    intro a b hab hb
    unfold GroupSpec.coneCoordStart
    have htake : G.σ.take b = G.σ.take a ++ [G.σ[a]'(lt_of_lt_of_le hab hb)] ++ (G.σ.drop (a + 1)).take (b - (a + 1)) := by
      have h1 : G.σ.take b = (G.σ.take a ++ G.σ.drop a).take b := by rw [List.take_append_drop]
      have hlen_a : (G.σ.take a).length = a := List.length_take_of_le (by omega)
      rw [h1, List.take_append, List.take_of_length_le (by omega), hlen_a]
      have hdrop : G.σ.drop a = G.σ[a]'(lt_of_lt_of_le hab hb) :: G.σ.drop (a + 1) :=
        List.drop_eq_getElem_cons (lt_of_lt_of_le hab hb)
      rw [hdrop, show b - a = (b - (a + 1)) + 1 by omega, List.take_succ_cons, List.append_assoc]
      rfl
    rw [htake]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    omega
  rcases lt_trichotomy ν₁.val ν₂.val with hlt | heq | hgt
  · have := hmono ν₁.val ν₂.val hlt (by omega); omega
  · exact ⟨Fin.ext heq, by rw [heq] at hEq; omega⟩
  · have := hmono ν₂.val ν₁.val hgt (by omega); omega

lemma coneCoordStart_lt_numCoords (G : GroupSpec) (ν : Fin G.σ.length) :
    G.coneCoordStart ν.val < G.numCoords := by
  have hlen : 0 < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length := by
    cases G.σ[ν.val]'ν.isLt <;> simp [coneCoords]
  simpa using coneCoordStart_add_lt G ν.isLt hlen

/-- Extract `(l_ν, ν_ν, k_ν)` directly from an assembled vector `y : Fin G.numCoords → ℤ`! -/
def coneTripleOfY (G : GroupSpec) (y : Fin G.numCoords → ℤ) (ν : Fin G.σ.length) : ℤ × ℤ × ℤ :=
  let c0 := G.coneCoordStart ν.val
  let b : ℤ := (G.b_cone.getD ν.val 1 : ℤ)
  match hσ : G.σ[ν.val]'ν.isLt with
  | .front =>
    have h0 : c0 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 0) (by simp [hσ, coneCoords])
    have h1 : c0 + 1 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
    let l := (y ⟨c0, h0⟩ + 1) / 2
    let w := y ⟨c0 + 1, h1⟩
    (l, 0, w - b * l)
  | .middle _ =>
    have h0 : c0 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 0) (by simp [hσ, coneCoords])
    have h1 : c0 + 1 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
    have h2 : c0 + 2 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
    (y ⟨c0, h0⟩, y ⟨c0 + 1, h1⟩, y ⟨c0 + 2, h2⟩)
  | .back =>
    have h0 : c0 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 0) (by simp [hσ, coneCoords])
    have h1 : c0 + 1 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
    have h2 : c0 + 2 < G.numCoords := by
      simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
    (y ⟨c0, h0⟩, y ⟨c0 + 1, h1⟩, y ⟨c0 + 2, h2⟩)

lemma coneTripleOfY_front (G : GroupSpec) (y : Fin G.numCoords → ℤ) (ν : Fin G.σ.length)
    (hσ : G.σ[ν.val]'ν.isLt = .front) :
    coneTripleOfY G y ν =
      ((y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ + 1) / 2,
       0,
       y ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩ -
         (G.b_cone.getD ν.val 1 : ℤ) *
         ((y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ + 1) / 2)) := by
  unfold coneTripleOfY
  split <;> rename_i heq
  · rfl
  · rw [hσ] at heq; cases heq
  · rw [hσ] at heq; cases heq

lemma coneTripleOfY_middle (G : GroupSpec) (y : Fin G.numCoords → ℤ) (ν : Fin G.σ.length)
    {m : Fin G.g} (hσ : G.σ[ν.val]'ν.isLt = .middle m) :
    coneTripleOfY G y ν =
      (y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩,
       y ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩,
       y ⟨G.coneCoordStart ν.val + 2, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])⟩) := by
  unfold coneTripleOfY
  split
  · next heq => cases (hσ.symm.trans heq)
  · rfl
  · next heq => cases (hσ.symm.trans heq)

lemma coneTripleOfY_back (G : GroupSpec) (y : Fin G.numCoords → ℤ) (ν : Fin G.σ.length)
    (hσ : G.σ[ν.val]'ν.isLt = .back) :
    coneTripleOfY G y ν =
      (y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩,
       y ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩,
       y ⟨G.coneCoordStart ν.val + 2, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])⟩) := by
  unfold coneTripleOfY
  split
  · next heq => cases (hσ.symm.trans heq)
  · next _ heq => cases (hσ.symm.trans heq)
  · rfl

/-- `coneTripleOfY` on `y c = (G.coordAff c).evalZ G.dim z` matches `G.coneTripleAff` identically! -/
lemma coneTripleOfY_eq_coneTripleAff (G : GroupSpec) (hA : Even G.A) (hg : 1 ≤ G.g)
    (z : Fin G.dim → ℤ) (ν : Fin G.σ.length) :
    coneTripleOfY G (fun c => (G.coordAff c.val).evalZ G.dim z) ν =
      ((G.coneTripleAff ν.val).1.evalZ G.dim z,
       (G.coneTripleAff ν.val).2.1.evalZ G.dim z,
       (G.coneTripleAff ν.val).2.2.evalZ G.dim z) := by
  unfold coneTripleOfY GroupSpec.coneTripleAff
  rw [List.getElem?_eq_getElem ν.isLt]
  dsimp only
  split
  · next hσ =>
    have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
    have hinfo := coords_at_cone G ν.isLt (j := 0) (by simp [hσ, coneCoords])
    simp only [hσ, coneCoords, add_zero] at hinfo
    have hinfo' : G.coords[G.coneCoordStart ν.val]'hc0 = ⟨G.g, true⟩ := hinfo
    have hfront : (G.coords[G.coneCoordStart ν.val]'hc0).isFrontL = true := by rw [hinfo']
    have hlev : 1 ≤ (G.coords[G.coneCoordStart ν.val]'hc0).levels := by rw [hinfo']; exact hg
    have hspec := G.frontLAff_spec hA hc0 hfront hlev z
    have hl : ((G.coordAff (G.coneCoordStart ν.val)).evalZ G.dim z + 1) / 2 =
        (G.frontLAff (G.coneCoordStart ν.val)).evalZ G.dim z := by omega
    simp only [hσ]
    rw [hl, affZero_evalZ, affSub_evalZ, affScale_evalZ]
  · next j hσ => simp [hσ]
  · next hσ => simp [hσ]

set_option maxHeartbeats 800000 in
/-- Exact per-coordinate upper bound on any unpaired target vector `y`! -/
private lemma target_coord_bound (G : GroupSpec) (_hg : 1 ≤ G.g) (hA : 1 ≤ G.A)
    (hK : 0 < G.K_deg)
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    (y : Fin G.numCoords → ℤ)
    (hord : ∀ μ : Fin G.h₀, ECIdentity.Duplication.degree (y ⟨μ.val, ordCoord_lt G μ.isLt⟩) ≤ G.K_deg)
    (hcone : ∀ ν : Fin G.σ.length,
      let (l, nv, k) := coneTripleOfY G y ν
      let b := G.b_cone.getD ν.val 1
      match G.σ[ν.val]'ν.isLt with
      | .front =>
        Odd (y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩) ∧
        ECIdentity.Duplication.degree l ≤ G.K_deg ∧ 0 ≤ k ∧ (ECIdentity.Cone.reflect b (l, k)).2 < 0
      | .middle j =>
        between (G.K_deg : ℤ) ((G.B : ℤ) ^ j.val) ((G.B : ℤ) ^ (j.val + 1)) nv k ≠ 0 ∧
        coneDegree l nv k ≤ G.K_deg
      | .back =>
        back (G.K_deg : ℤ) ((G.B : ℤ) ^ G.g) nv k ≠ 0 ∧
        coneDegree l nv k ≤ G.K_deg) :
    let Y := G.B ^ G.g
    let qK := G.K_deg / (Y * Y) + 1
    ∀ c : Fin G.numCoords,
      |y c| ≤ ((max (2 * qK + 4 * Nat.sqrt qK + 6) G.B * G.B ^ (G.coords[c.val]'c.isLt).levels : ℕ) : ℤ) := by
  intro Y qK c
  have hBpos : 0 < G.B := by unfold GroupSpec.B; positivity
  have hYpos : 0 < Y := pow_pos hBpos G.g
  have hYY : 0 < Y * Y := mul_pos hYpos hYpos
  have hK_le : G.K_deg ≤ qK * (Y * Y) := by
    have := Nat.lt_mul_div_succ G.K_deg hYY
    dsimp only [qK]; nlinarith
  have hq_le : qK ≤ (Nat.sqrt qK + 1) ^ 2 := by rw [sq]; exact (Nat.lt_succ_sqrt qK).le
  have hsqK_le : 4 * G.K_deg ≤ (2 * (Nat.sqrt qK + 1) * Y) ^ 2 := by
    calc 4 * G.K_deg ≤ 4 * (qK * (Y * Y)) := by omega
      _ ≤ 4 * ((Nat.sqrt qK + 1) ^ 2 * (Y * Y)) := by
          exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hq_le)
      _ = (2 * (Nat.sqrt qK + 1) * Y) ^ 2 := by ring
  have h8K_le : 8 * G.K_deg + 1 ≤ (4 * (Nat.sqrt qK + 1) * Y) ^ 2 := by
    have h1 : 1 ≤ (Nat.sqrt qK + 1) ^ 2 := by nlinarith
    have hmul1 : qK * (Y * Y) ≤ (Nat.sqrt qK + 1) ^ 2 * (Y * Y) := Nat.mul_le_mul_right _ hq_le
    have hmul2 : Y * Y ≤ (Nat.sqrt qK + 1) ^ 2 * (Y * Y) := by
      simpa using Nat.mul_le_mul_right (Y * Y) h1
    calc 8 * G.K_deg + 1 ≤ 8 * (qK * (Y * Y)) + Y * Y := by omega
      _ ≤ 8 * ((Nat.sqrt qK + 1) ^ 2 * (Y * Y)) + (Nat.sqrt qK + 1) ^ 2 * (Y * Y) := by omega
      _ ≤ 16 * ((Nat.sqrt qK + 1) ^ 2 * (Y * Y)) := by omega
      _ = (4 * (Nat.sqrt qK + 1) * Y) ^ 2 := by ring
  -- Helper: `a^2 ≤ M^2 → |a| ≤ M`
  have habs_of_sq : ∀ (a : ℤ) (M : ℕ), a ^ 2 ≤ (M : ℤ) ^ 2 → |a| ≤ (M : ℤ) := by
    intro a M h
    rw [← sq_abs] at h
    exact (sq_le_sq₀ (abs_nonneg a) (Nat.cast_nonneg M)).mp h
  have h2sq : 2 * (Nat.sqrt qK + 1) ≤ max (2 * qK + 4 * Nat.sqrt qK + 6) G.B :=
    le_trans (by omega) (le_max_left _ _)
  have h4sq : 4 * (Nat.sqrt qK + 1) ≤ max (2 * qK + 4 * Nat.sqrt qK + 6) G.B :=
    le_trans (by omega) (le_max_left _ _)
  have h2qK : 2 * qK + 1 ≤ max (2 * qK + 4 * Nat.sqrt qK + 6) G.B :=
    le_trans (by omega) (le_max_left _ _)
  rcases numCoords_partition G c with h0 | ⟨ν, j, hj, hEq⟩
  · -- Ordinary coordinate `μ < G.h₀`
    have hdeg : ECIdentity.Duplication.degree (y c) ≤ G.K_deg := by simpa using hord ⟨c.val, h0⟩
    have htw := ECIdentity.Duplication.twice_degree (y c)
    have hle2 : y c * (y c - 1) ≤ 2 * (G.K_deg : ℤ) := by omega
    have hsq := (theta_window (by omega : (0 : ℤ) < G.K_deg) hle2).2.1
    have hlev : (G.coords[c.val]'c.isLt).levels = G.g := by
      have hget : G.coords[c.val]'c.isLt = ⟨G.g, false⟩ := by
        unfold GroupSpec.coords
        erw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      rw [hget]
    rw [hlev]
    have habs : |y c| ≤ ((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) := by
      apply habs_of_sq
      have : (4 * (G.K_deg : ℤ)) ≤ (((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) ^ 2) := by
        exact_mod_cast hsqK_le
      linarith
    exact habs.trans (by exact_mod_cast Nat.mul_le_mul_right Y h2sq)
  · -- Cone coordinate `(ν, j)`
    have hinfo := coords_at_cone G ν.isLt hj
    have hc_eq : c = ⟨G.coneCoordStart ν.val + j, coneCoordStart_add_lt G ν.isLt hj⟩ := Fin.ext hEq
    have hlev_eq : (G.coords[c.val]'c.isLt).levels = ((coneCoords G.g (G.σ[ν.val]'ν.isLt))[j]'hj).levels := by
      rw [hc_eq]; exact congrArg CoordInfo.levels hinfo
    rw [hlev_eq]
    have hcn := hcone ν
    dsimp only at hcn
    have hsc_eq : ∃ sc, G.σ[ν.val]'ν.isLt = sc := ⟨_, rfl⟩
    obtain ⟨sc, hσ⟩ := hsc_eq
    cases sc with
    | front =>
      have hj' : j < (coneCoords G.g .front).length := by simpa [hσ] using hj
      have hlev_f : ((coneCoords G.g (G.σ[ν.val]'ν.isLt))[j]'hj).levels = ((coneCoords G.g .front)[j]'hj').levels := by
        simp [hσ]
      rw [hlev_f]
      simp only [hσ] at hcn hj' ⊢
      obtain ⟨hodd, hdeg, hk0, href⟩ := hcn
      have htri := coneTripleOfY_front G y ν hσ
      rw [htri] at hdeg hk0 href
      dsimp only at hdeg hk0 href
      set l := (y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ + 1) / 2
      set w := y ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩
      set b := G.b_cone.getD ν.val 1
      have hL_eq : y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ = 2 * l - 1 := by
        obtain ⟨m, hm⟩ := hodd; omega
      have htw := ECIdentity.Duplication.twice_degree l
      have hhe : twicePower l 0 (w - (b : ℤ) * l) ≤ 2 * (G.K_deg : ℤ) := by
        unfold twicePower; omega
      have hfront_ne : ECIdentity.Sector.front (G.K_deg : ℤ) 0 (w - (b : ℤ) * l) ≠ 0 := by
        rw [front_cutoff (by omega) hhe, if_pos ⟨rfl, hk0⟩]; decide
      have hunp := unpaired_bounds (by omega : (0 : ℤ) < G.K_deg) hfront_ne hhe
        (by exact_mod_cast hb_le ν) href
      simp only [coneCoords, List.length_cons, List.length_nil] at hj'
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · -- `L_ν = 2*l - 1`, `levels = G.g`
        dsimp only [coneCoords]
        have hyc : y c = 2 * l - 1 := by
          have : c = ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ := Fin.ext (by omega)
          rw [this, hL_eq]
        rw [hyc]
        have habs : |2 * l - 1| ≤ ((4 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) := by
          apply habs_of_sq
          have : (8 * (G.K_deg : ℤ) + 1) ≤ (((4 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) ^ 2) := by
            exact_mod_cast h8K_le
          linarith [hunp.2.2.1]
        exact habs.trans (by exact_mod_cast Nat.mul_le_mul_right Y h4sq)
      · -- `w_ν`, `levels = 2 * G.g`
        dsimp only [coneCoords]
        have hyc : y c = w := by
          have : c = ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩ := Fin.ext hEq
          rw [this]
        rw [hyc]
        have hw_eq : (b : ℤ) * l + (w - (b : ℤ) * l) = w := by ring
        have hw_le : |w| ≤ 2 * (G.K_deg : ℤ) := by rw [← hw_eq]; exact hunp.2.2.2.2.2
        have hY2 : G.B ^ (2 * G.g) = Y * Y := by dsimp only [Y]; rw [← pow_add, two_mul]
        change |w| ≤ ((max (2 * qK + 4 * Nat.sqrt qK + 6) G.B * G.B ^ (2 * G.g) : ℕ) : ℤ)
        rw [hY2]
        have h2K : 2 * G.K_deg ≤ (2 * qK) * (Y * Y) := by nlinarith [hK_le]
        have h2q : 2 * qK ≤ max (2 * qK + 4 * Nat.sqrt qK + 6) G.B :=
          le_trans (by omega) (le_max_left _ _)
        exact hw_le.trans (by exact_mod_cast h2K.trans (Nat.mul_le_mul_right (Y * Y) h2q))
    | middle m =>
      have hj' : j < (coneCoords G.g (.middle m)).length := by simpa [hσ] using hj
      have hlev_f : ((coneCoords G.g (G.σ[ν.val]'ν.isLt))[j]'hj).levels = ((coneCoords G.g (.middle m))[j]'hj').levels := by
        simp [hσ]
      rw [hlev_f]
      simp only [hσ] at hcn hj' ⊢
      obtain ⟨hbet, hdeg⟩ := hcn
      have htri := coneTripleOfY_middle G y ν hσ
      rw [htri] at hbet hdeg
      dsimp only at hbet hdeg
      set l := y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩
      set nv := y ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩
      set k := y ⟨G.coneCoordStart ν.val + 2, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])⟩
      have hXpos : (0 : ℤ) < (G.B : ℤ) ^ m.val := pow_pos (by exact_mod_cast hBpos) _
      have hXY : (G.B : ℤ) ^ m.val ≤ (G.B : ℤ) ^ (m.val + 1) := by
        rw [pow_succ]; nlinarith [show (1 : ℤ) ≤ (G.B : ℤ) by exact_mod_cast hBpos]
      have hq : quadrant nv k ≠ 0 := (between_sign (by omega) hXpos hXY hbet) ▸ hbet
      have hhe : twicePower l nv k ≤ 2 * (G.K_deg : ℤ) := by
        have hcd := coneDegree_eq hq l
        unfold twicePower; omega
      have hmb := middle_bounds (by omega : (0 : ℤ) < G.K_deg) hXpos hXY hbet hhe
      have heb := energy_bounds hq hhe
      simp only [coneCoords, List.length_cons, List.length_nil] at hj'
      have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj012 with rfl | rfl | rfl
      · -- `l`, `levels = G.g`
        change |y c| ≤ ((max (2 * qK + 4 * Nat.sqrt qK + 6) G.B * Y : ℕ) : ℤ)
        have hyc : y c = l := by
          have : c = ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ := Fin.ext (by omega)
          rw [this]
        rw [hyc]
        have hsq := (theta_window (by omega : (0 : ℤ) < G.K_deg) heb.1).2.1
        have habs : |l| ≤ ((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) := by
          apply habs_of_sq
          have : (4 * (G.K_deg : ℤ)) ≤ (((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) ^ 2) := by
            exact_mod_cast hsqK_le
          linarith
        exact habs.trans (by exact_mod_cast Nat.mul_le_mul_right Y h2sq)
      · -- `nv`, `levels = m.val`
        change |y c| ≤ ((max (2 * qK + 4 * Nat.sqrt qK + 6) G.B * G.B ^ m.val : ℕ) : ℤ)
        have hyc : y c = nv := by
          have : c = ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩ := Fin.ext hEq
          rw [this]
        rw [hyc]
        have hnv : |nv| ≤ (G.B : ℤ) ^ (m.val + 1) := by linarith [hmb.2.2.1, abs_nonneg nv]
        have hpow : (G.B : ℤ) ^ (m.val + 1) = ((G.B * G.B ^ m.val : ℕ) : ℤ) := by
          push_cast; rw [pow_succ, mul_comm]
        rw [hpow] at hnv
        exact hnv.trans (by exact_mod_cast Nat.mul_le_mul_right (G.B ^ m.val) (le_max_right _ G.B))
      · -- `k`, `levels = 2 * G.g - m.val`
        change |y c| ≤ ((max (2 * qK + 4 * Nat.sqrt qK + 6) G.B * G.B ^ (2 * G.g - m.val) : ℕ) : ℤ)
        have hyc : y c = k := by
          have : c = ⟨G.coneCoordStart ν.val + 2, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])⟩ := Fin.ext hEq
          rw [this]
        rw [hyc]
        have hbm : (G.B : ℤ) ^ m.val * (G.B : ℤ) ^ (2 * G.g - m.val) = ((Y * Y : ℕ) : ℤ) := by
          rw [← pow_add, show m.val + (2 * G.g - m.val) = 2 * G.g by have := m.isLt; omega]
          dsimp only [Y]; push_cast; rw [← pow_add, two_mul]
        have hk_bound : 2 * (G.B : ℤ) ^ m.val * |k| ≤
            2 * (G.B : ℤ) ^ m.val * (((2 * qK + 1) * G.B ^ (2 * G.g - m.val) : ℕ) : ℤ) := by
          have h1 : 4 * (G.K_deg : ℤ) ≤ 4 * (qK : ℤ) * ((Y * Y : ℕ) : ℤ) := by
            have : 4 * G.K_deg ≤ 4 * qK * (Y * Y) := by nlinarith [hK_le]
            exact_mod_cast this
          have h2 : (1 : ℤ) ≤ (G.B : ℤ) ^ (2 * G.g - m.val) := by
            exact_mod_cast Nat.one_le_pow _ _ hBpos
          have h3 : (G.B : ℤ) ^ m.val ≤ 2 * (G.B : ℤ) ^ m.val * (G.B : ℤ) ^ (2 * G.g - m.val) := by
            nlinarith [hXpos, h2]
          push_cast
          nlinarith [hmb.2.2.2.2.2, h1, h3, hbm]
        have hk_le : |k| ≤ (((2 * qK + 1) * G.B ^ (2 * G.g - m.val) : ℕ) : ℤ) :=
          le_of_mul_le_mul_left hk_bound (by linarith [hXpos])
        exact hk_le.trans (by exact_mod_cast Nat.mul_le_mul_right (G.B ^ (2 * G.g - m.val)) h2qK)
    | back =>
      have hj' : j < (coneCoords G.g .back).length := by simpa [hσ] using hj
      have hlev_f : ((coneCoords G.g (G.σ[ν.val]'ν.isLt))[j]'hj).levels = ((coneCoords G.g .back)[j]'hj').levels := by
        simp [hσ]
      rw [hlev_f]
      simp only [hσ] at hcn hj' ⊢
      obtain ⟨hbck, hdeg⟩ := hcn
      have htri := coneTripleOfY_back G y ν hσ
      rw [htri] at hbck hdeg
      dsimp only at hbck hdeg
      set l := y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩
      set nv := y ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩
      set k := y ⟨G.coneCoordStart ν.val + 2, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])⟩
      have hYposZ : (0 : ℤ) < (G.B : ℤ) ^ G.g := pow_pos (by exact_mod_cast hBpos) _
      have hq : quadrant nv k ≠ 0 := (back_sign (by omega) hYposZ hbck) ▸ hbck
      have hhe : twicePower l nv k ≤ 2 * (G.K_deg : ℤ) := by
        have hcd := coneDegree_eq hq l
        unfold twicePower; omega
      have hbb := back_bounds (by omega : (0 : ℤ) < G.K_deg) hYposZ hbck hhe
      have heb := energy_bounds hq hhe
      simp only [coneCoords, List.length_cons, List.length_nil] at hj'
      have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj012 with rfl | rfl | rfl
      · -- `l`, `levels = G.g`
        dsimp only [coneCoords]
        have hyc : y c = l := by
          have : c = ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ := Fin.ext (by omega)
          rw [this]
        rw [hyc]
        have hsq := (theta_window (by omega : (0 : ℤ) < G.K_deg) heb.1).2.1
        have habs : |l| ≤ ((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) := by
          apply habs_of_sq
          have : (4 * (G.K_deg : ℤ)) ≤ (((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) ^ 2) := by
            exact_mod_cast hsqK_le
          linarith
        exact habs.trans (by exact_mod_cast Nat.mul_le_mul_right Y h2sq)
      · -- `nv`, `levels = G.g`
        dsimp only [coneCoords]
        have hyc : y c = nv := by
          have : c = ⟨G.coneCoordStart ν.val + 1, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])⟩ := Fin.ext hEq
          rw [this]
        rw [hyc]
        have habs : |nv| ≤ ((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) := by
          apply habs_of_sq
          have : (2 * (G.K_deg : ℤ)) ≤ (((2 * (Nat.sqrt qK + 1) * Y : ℕ) : ℤ) ^ 2) := by
            have : 2 * G.K_deg ≤ (2 * (Nat.sqrt qK + 1) * Y) ^ 2 := by omega
            exact_mod_cast this
          linarith [hbb.2.1]
        exact habs.trans (by exact_mod_cast Nat.mul_le_mul_right Y h2sq)
      · -- `k`, `levels = G.g`
        dsimp only [coneCoords]
        have hyc : y c = k := by
          have : c = ⟨G.coneCoordStart ν.val + 2, by simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])⟩ := Fin.ext hEq
          rw [this]
        rw [hyc]
        have hk_bound : 2 * (G.B : ℤ) ^ G.g * |k| ≤
            2 * (G.B : ℤ) ^ G.g * (((2 * qK + 1) * G.B ^ G.g : ℕ) : ℤ) := by
          have h1 : 4 * (G.K_deg : ℤ) ≤ 4 * (qK : ℤ) * ((Y * Y : ℕ) : ℤ) := by
            have : 4 * G.K_deg ≤ 4 * qK * (Y * Y) := by nlinarith [hK_le]
            exact_mod_cast this
          have hYY_eq : ((Y * Y : ℕ) : ℤ) = (G.B : ℤ) ^ G.g * (G.B : ℤ) ^ G.g := by
            dsimp only [Y]; push_cast; rfl
          have h2 : (1 : ℤ) ≤ (G.B : ℤ) ^ G.g := by exact_mod_cast hYpos
          push_cast
          nlinarith [hbb.2.2.2.2, h1, hYY_eq, hYposZ, h2]
        have hk_le : |k| ≤ (((2 * qK + 1) * G.B ^ G.g : ℕ) : ℤ) :=
          le_of_mul_le_mul_left hk_bound (by linarith [hYposZ])
        exact hk_le.trans (by exact_mod_cast Nat.mul_le_mul_right Y h2qK)

set_option maxHeartbeats 1200000 in
/-- **Multi-Factor Cleared Lemma 6.2 (`group_cleared_tate_sum_eq`)**:
Over ANY commutative ring `R` with nilpotent `t` (`t^(G.K_deg + 1) = 0`), any ordinary unit
arguments `argOrd : Fin G.h₀ → Rˣ`, and any cone unit arguments `argQuot : Fin G.σ.length → Rˣ`,
summing the shell-weighted, sector-filtered, parity-masked group summand over
`repDomain (groupActive G) M (2 * G.g) 0 G.V_top` equals `(W.totalDen (2 * G.g) 0 : R)` times
the exact product of `h₀` ordinary theta sums and `G.σ.length` slope-sector sums! -/
theorem group_cleared_tate_sum_eq {R : Type*} [CommRing R]
    (G : GroupSpec) (hg : 1 ≤ G.g) (hA : 1 ≤ G.A) (hK : 0 < G.K_deg)
    (hb_pos : ∀ ν : Fin G.σ.length, 0 < G.b_cone.getD ν.val 1)
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    (hV_top : sphereVTop G.A G.g G.K_deg G.numCoords ≤ G.V_top)
    {t : R} (ht : t ^ (G.K_deg + 1) = 0)
    (argOrd : Fin G.h₀ → Rˣ) (argQuot : Fin G.σ.length → Rˣ)
    {U V : ℕ} (hU : G.K_deg < tri (U + 1))
    (hV : ∀ ν : Fin G.σ.length, G.b_cone.getD ν.val 1 * (U + 1) + G.K_deg + 1 ≤ V) :
    let S := groupActive G
    let M := fun j => shellCutoff G.A (S j).card
    let W := computedClearedShellWeights G.A S
    let L := quadratic 0 S M
    let F (y : Fin G.numCoords → ℤ) : R :=
      if ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true → Odd (y c) then
        (∏ μ : Fin G.h₀,
          let l := y ⟨μ.val, ordCoord_lt G μ.isLt⟩
          zp (-1 : Rˣ) l * t ^ ECIdentity.Duplication.degree l * zp (argOrd μ) l) *
        (∏ ν : Fin G.σ.length,
          let (l, nv, k) := coneTripleOfY G y ν
          let b := G.b_cone.getD ν.val 1
          let ind : ℤ :=
            (match G.σ[ν.val]'ν.isLt with
            | .front => if 0 ≤ k then 1 else 0
            | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k)
          (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
            zp (argQuot ν) ((b : ℤ) * l + k))
      else 0
    (∑ pz ∈ repDomain S M (2 * G.g) 0 G.V_top,
      W.pathWeight (R := R) 0 pz.1 * F (L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2)) =
    (W.totalDen (2 * G.g) 0 : R) *
      ((∏ μ : Fin G.h₀, ∑ l ∈ spanIdx G.K_deg,
          zp (-1 : Rˣ) l * t ^ ECIdentity.Duplication.degree l * zp (argOrd μ) l) *
       (∏ ν : Fin G.σ.length,
          ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
            sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) t (argQuot ν)
              (G.b_cone.getD ν.val 1) l nv (w - (G.b_cone.getD ν.val 1 : ℤ) * l))) := by
  classical
  intro S M W L F
  have hBpos : 0 < G.B := by unfold GroupSpec.B; positivity
  have hYpos : 0 < G.B ^ G.g := pow_pos hBpos G.g
  set Y := G.B ^ G.g
  set qK := G.K_deg / (Y * Y) + 1
  set perCoordMax := max (2 * qK + 4 * Nat.sqrt qK + 6) G.B
  -- Define the exact finite unpaired target set `Ω ⊆ Fin G.numCoords → ℤ`!
  let boxΩ : Finset (Fin G.numCoords → ℤ) :=
    Fintype.piFinset fun c : Fin G.numCoords =>
      Icc (-((perCoordMax * G.B ^ (G.coords[c.val]'c.isLt).levels : ℕ) : ℤ))
          (((perCoordMax * G.B ^ (G.coords[c.val]'c.isLt).levels : ℕ) : ℤ))
  let isTarget (y : Fin G.numCoords → ℤ) : Prop :=
    (∀ μ : Fin G.h₀, ECIdentity.Duplication.degree (y ⟨μ.val, ordCoord_lt G μ.isLt⟩) ≤ G.K_deg) ∧
    (∀ ν : Fin G.σ.length,
      let (l, nv, k) := coneTripleOfY G y ν
      let b := G.b_cone.getD ν.val 1
      match G.σ[ν.val]'ν.isLt with
      | .front =>
        Odd (y ⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩) ∧
        ECIdentity.Duplication.degree l ≤ G.K_deg ∧ 0 ≤ k ∧ (ECIdentity.Cone.reflect b (l, k)).2 < 0
      | .middle j =>
        between (G.K_deg : ℤ) ((G.B : ℤ) ^ j.val) ((G.B : ℤ) ^ (j.val + 1)) nv k ≠ 0 ∧
        coneDegree l nv k ≤ G.K_deg
      | .back =>
        back (G.K_deg : ℤ) ((G.B : ℤ) ^ G.g) nv k ≠ 0 ∧
        coneDegree l nv k ≤ G.K_deg)
  let Ω : Finset (Fin G.numCoords → ℤ) := boxΩ.filter isTarget
  have hmem_Ω : ∀ y, y ∈ Ω ↔ isTarget y := by
    intro y
    simp only [Ω, Finset.mem_filter, and_iff_right_iff_imp]
    intro hT
    simp only [boxΩ, Fintype.mem_piFinset, Finset.mem_Icc]
    intro c
    exact abs_le.mp (target_coord_bound G hg hA hK hb_le y hT.1 hT.2 c)
  -- Step 1: Verify `hcov` (`top_mem_topBall`) for every `y ∈ Ω`!
  have hcov : ∀ y ∈ Ω, ∀ p ∈ L.paths G.B (G.A : ℤ) (2 * G.g) 0 y,
      L.top G.B (G.A : ℤ) (2 * G.g) 0 y p ∈ topBall (Fin G.numCoords) G.V_top := by
    intro y hy p hp
    have hT := (hmem_Ω y).mp hy
    let Y_b : Fin G.numCoords → ℕ := fun c => perCoordMax * G.B ^ (G.coords[c.val]'c.isLt).levels
    have hy_b : ∀ c, |y c| ≤ (Y_b c : ℤ) := fun c => target_coord_bound G hg hA hK hb_le y hT.1 hT.2 c
    have hH : ∀ t : Fin (2 * G.g), M (0 + t.val) ≤ shellCutoff G.A G.numCoords := by
      intro t
      dsimp only [M]
      simp only [zero_add]
      have hcard_le : (S t.val).card ≤ G.numCoords := by
        simpa using (Finset.card_le_univ (S t.val))
      unfold shellCutoff
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hcard_le)
    have htb := top_mem_topBall G.A hA S M (2 * G.g) 0 (shellCutoff G.A G.numCoords) hH Y_b hy_b hp
    rw [mem_topBall] at htb ⊢
    refine htb.trans ?_
    exact_mod_cast (show (∑ c : Fin G.numCoords,
        (topCoordBound G.A (shellCutoff G.A G.numCoords) (G.B ^ L.depth 0 (2 * G.g) c) (Y_b c)) ^ 2) ≤ G.V_top by
      refine le_trans ?_ hV_top
      unfold sphereVTop
      dsimp only [Y, qK, perCoordMax]
      calc (∑ c : Fin G.numCoords,
            (topCoordBound G.A (shellCutoff G.A G.numCoords) (G.B ^ L.depth 0 (2 * G.g) c) (Y_b c)) ^ 2)
          ≤ ∑ _c : Fin G.numCoords,
              (perCoordMax + ((1 + G.A) * Nat.sqrt (2 * shellCutoff G.A G.numCoords)) / G.A ^ 2 + 4) ^ 2 := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hdep : L.depth 0 (2 * G.g) c = (G.coords[c.val]'c.isLt).levels :=
              group_depth_eq_levels G M c
            rw [hdep]
            have hdiv : Y_b c / G.B ^ (G.coords[c.val]'c.isLt).levels = perCoordMax :=
              Nat.mul_div_cancel perCoordMax (pow_pos hBpos _)
            unfold topCoordBound
            rw [hdiv]
            exact Nat.pow_le_pow_left (by omega) 2
        _ = G.numCoords *
              (perCoordMax + ((1 + G.A) * Nat.sqrt (2 * shellCutoff G.A G.numCoords)) / G.A ^ 2 + 4) ^ 2 := by
            simp)
  -- Step 2: Define `T_flip y` = `{c_L(ν*)}` for the first `.front` factor `ν*` that is paired!
  let isPairedFront (y : Fin G.numCoords → ℤ) (ν : Fin G.σ.length) : Prop :=
    match G.σ[ν.val]'ν.isLt with
    | .front =>
      let (l, _, k) := coneTripleOfY G y ν
      let b := G.b_cone.getD ν.val 1
      0 ≤ k ∧ 0 ≤ (ECIdentity.Cone.reflect b (l, k)).2
    | _ => False
  let T_flip (y : Fin G.numCoords → ℤ) : Finset (Fin G.numCoords) :=
    if h : ∃ ν : Fin G.σ.length, isPairedFront y ν then
      let ν0 := Finset.min' (Finset.univ.filter (isPairedFront y))
        (by obtain ⟨ν, hν⟩ := h; exact ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩⟩)
      have hc0 : G.coneCoordStart ν0.val < G.numCoords := coneCoordStart_lt_numCoords G ν0
      {⟨G.coneCoordStart ν0.val, hc0⟩}
    else ∅
  -- Step 3: Verify `hcancel` for every `pz ∈ repDomain` with `y = L.assemble ... ∉ Ω`!
  have hcancel : ∀ pz ∈ (repDomain S M (2 * G.g) 0 G.V_top).filter
      (fun pz => L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2 ∉ Ω),
      let y := L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2
      let y' := ECIdentity.Residue.reflect (T_flip y) y
      F y = 0 ∨ (y' ∉ Ω ∧ T_flip y' = T_flip y ∧ y' ≠ y ∧ F y + F y' = 0) := by
    intro pz hpz
    have hy_notΩ : L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2 ∉ Ω := (Finset.mem_filter.mp hpz).2
    set y := L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2
    by_cases hFy : F y = 0
    · exact Or.inl hFy
    · right
      -- Since `F y ≠ 0`, all `.front` coordinates are odd, all degrees ≤ K, and all indicators ≠ 0!
      have hodd_all : ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true → Odd (y c) := by
        by_contra hno; exact hFy (by unfold F; rw [if_neg hno])
      have hFy_ne : (∏ μ : Fin G.h₀,
          let l := y ⟨μ.val, ordCoord_lt G μ.isLt⟩
          zp (-1 : Rˣ) l * t ^ ECIdentity.Duplication.degree l * zp (argOrd μ) l) *
        (∏ ν : Fin G.σ.length,
          let (l, nv, k) := coneTripleOfY G y ν
          let b := G.b_cone.getD ν.val 1
          let ind : ℤ :=
            (match G.σ[ν.val]'ν.isLt with
            | .front => if 0 ≤ k then 1 else 0
            | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k)
          (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
            zp (argQuot ν) ((b : ℤ) * l + k)) ≠ 0 := by
        simpa only [F, if_pos hodd_all] using hFy
      have hpow0 : ∀ d : ℕ, G.K_deg < d → t ^ d = 0 := by
        intro d hd
        have : d = (G.K_deg + 1) + (d - (G.K_deg + 1)) := by omega
        rw [this, pow_add, ht, zero_mul]
      have hord_ok : ∀ μ : Fin G.h₀, ECIdentity.Duplication.degree (y ⟨μ.val, ordCoord_lt G μ.isLt⟩) ≤ G.K_deg := by
        intro μ
        by_contra hgt
        push Not at hgt
        apply hFy_ne
        rw [Finset.prod_eq_zero (Finset.mem_univ μ) (by dsimp only; rw [hpow0 _ hgt, mul_zero, zero_mul]), zero_mul]
      have hcone_deg : ∀ ν : Fin G.σ.length,
          let (l, nv, k) := coneTripleOfY G y ν
          coneDegree l nv k ≤ G.K_deg := by
        intro ν
        by_contra hgt
        push Not at hgt
        apply hFy_ne
        rw [Finset.prod_eq_zero (Finset.mem_univ ν) (by
          dsimp only at hgt ⊢; rw [hpow0 _ hgt, mul_zero, zero_mul]), mul_zero]
      have hcone_ind : ∀ ν : Fin G.σ.length,
          let (_, nv, k) := coneTripleOfY G y ν
          (match G.σ[ν.val]'ν.isLt with
           | .front => if 0 ≤ k then (1 : ℤ) else (0 : ℤ)
           | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k) ≠ (0 : ℤ) := by
        intro ν h0
        apply hFy_ne
        have hzero : (let (l, nv, k) := coneTripleOfY G y ν;
            let b := G.b_cone.getD ν.val 1;
            let ind : ℤ := match G.σ[ν.val]'ν.isLt with
              | .front => if 0 ≤ k then 1 else 0
              | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
            (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
              zp (argQuot ν) ((b : ℤ) * l + k)) = 0 := by
          change (Int.cast (match G.σ[ν.val]'ν.isLt with
              | .front => if 0 ≤ (coneTripleOfY G y ν).2.2 then (1 : ℤ) else 0
              | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc
                  (coneTripleOfY G y ν).2.1 (coneTripleOfY G y ν).2.2) : R) * _ * _ * _ = 0
          change (match G.σ[ν.val]'ν.isLt with
              | .front => if 0 ≤ (coneTripleOfY G y ν).2.2 then (1 : ℤ) else 0
              | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc
                  (coneTripleOfY G y ν).2.1 (coneTripleOfY G y ν).2.2) = 0 at h0
          rw [h0, Int.cast_zero, zero_mul, zero_mul, zero_mul]
        rw [Finset.prod_eq_zero (Finset.mem_univ ν) hzero, mul_zero]
      -- Since `y ∉ Ω` and all degrees & indicators hold, some `.front` factor MUST be paired!
      have hex_pair : ∃ ν : Fin G.σ.length, isPairedFront y ν := by
        by_contra hno_pair
        push Not at hno_pair
        apply hy_notΩ
        rw [hmem_Ω]
        refine ⟨hord_ok, fun ν => ?_⟩
        have hnp := hno_pair ν
        have hind := hcone_ind ν
        have hcd := hcone_deg ν
        unfold isPairedFront at hnp
        cases hσ : G.σ[ν.val]'ν.isLt with
        | front =>
          simp only [hσ] at hnp hind hcd ⊢
          have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
          have hinfo := coords_at_cone G ν.isLt (j := 0) (by simp [hσ, coneCoords])
          simp only [hσ, coneCoords, add_zero] at hinfo
          have hinfo' : G.coords[G.coneCoordStart ν.val]'hc0 = ⟨G.g, true⟩ := hinfo
          have hf0 : (G.coords[G.coneCoordStart ν.val]'hc0).isFrontL = true := by rw [hinfo']
          have hodd0 := hodd_all ⟨G.coneCoordStart ν.val, hc0⟩ hf0
          have hk0 : 0 ≤ (coneTripleOfY G y ν).2.2 := by by_contra hlt; rw [if_neg hlt] at hind; exact hind rfl
          have hnv0 : (coneTripleOfY G y ν).2.1 = 0 := by rw [coneTripleOfY_front G y ν hσ]
          have hdl : ECIdentity.Duplication.degree (coneTripleOfY G y ν).1 ≤ G.K_deg := by
            unfold coneDegree at hcd; rw [hnv0] at hcd; omega
          exact ⟨hodd0, hdl, hk0, by push Not at hnp; exact hnp hk0⟩
        | middle j =>
          simp only [hσ] at hind hcd ⊢
          exact ⟨hind, hcd⟩
        | back =>
          simp only [hσ] at hind hcd ⊢
          exact ⟨hind, hcd⟩
      -- Let `ν0` be the minimal paired `.front` factor
      set S_pf := Finset.univ.filter (isPairedFront y)
      have hne_pf : S_pf.Nonempty := by
        obtain ⟨ν, hν⟩ := hex_pair
        exact ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩⟩
      set ν0 := S_pf.min' hne_pf
      have hν0_pf : isPairedFront y ν0 := (Finset.mem_filter.mp (Finset.min'_mem S_pf hne_pf)).2
      have hσ0 : G.σ[ν0.val]'ν0.isLt = .front := by
        unfold isPairedFront at hν0_pf
        cases h : G.σ[ν0.val]'ν0.isLt with
        | front => rfl
        | middle _ => simp [h] at hν0_pf
        | back => simp [h] at hν0_pf
      have hc0 : G.coneCoordStart ν0.val < G.numCoords := coneCoordStart_lt_numCoords G ν0
      set c_flip : Fin G.numCoords := ⟨G.coneCoordStart ν0.val, hc0⟩
      have hT_eq : T_flip y = {c_flip} := by
        unfold T_flip; rw [dif_pos hex_pair]
      set y' := ECIdentity.Residue.reflect (T_flip y) y
      have hy'_at : ∀ c : Fin G.numCoords, y' c = if c = c_flip then -y c else y c := by
        intro c; simp [y', hT_eq, ECIdentity.Residue.reflect]
      -- Effect of reflection on EVERY cone triple and ordinary coordinate!
      have hord_same : ∀ μ : Fin G.h₀, y' ⟨μ.val, ordCoord_lt G μ.isLt⟩ = y ⟨μ.val, ordCoord_lt G μ.isLt⟩ := by
        intro μ
        rw [hy'_at]
        have hne : (⟨μ.val, ordCoord_lt G μ.isLt⟩ : Fin G.numCoords) ≠ c_flip := by
          intro h; have := congrArg Fin.val h; dsimp only [c_flip, GroupSpec.coneCoordStart] at this; omega
        rw [if_neg hne]
      have hcone_other : ∀ ν : Fin G.σ.length, ν ≠ ν0 → coneTripleOfY G y' ν = coneTripleOfY G y ν := by
        intro ν hne
        have hneq_j : ∀ j (hj : j < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length),
            (⟨G.coneCoordStart ν.val + j, coneCoordStart_add_lt G ν.isLt hj⟩ : Fin G.numCoords) ≠ c_flip := by
          intro j hj hEq
          have hv : G.coneCoordStart ν.val + j = G.coneCoordStart ν0.val + 0 := by
            simpa [c_flip] using congrArg Fin.val hEq
          have h0 : 0 < (coneCoords G.g (G.σ[ν0.val]'ν0.isLt)).length := by simp [hσ0, coneCoords]
          exact hne (coneCoordStart_inj G hj h0 hv).1
        obtain ⟨sc, hσ⟩ : ∃ sc, G.σ[ν.val]'ν.isLt = sc := ⟨_, rfl⟩
        cases sc with
        | front =>
          rw [coneTripleOfY_front G y' ν hσ, coneTripleOfY_front G y ν hσ]
          have h0 : (⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ : Fin G.numCoords) ≠ c_flip :=
            hneq_j 0 (by simp [hσ, coneCoords])
          have h1 := hneq_j 1 (by simp [hσ, coneCoords])
          simp only [hy'_at, h0, h1, ↓reduceIte]
        | middle j =>
          rw [coneTripleOfY_middle G y' ν hσ, coneTripleOfY_middle G y ν hσ]
          have h0 : (⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ : Fin G.numCoords) ≠ c_flip :=
            hneq_j 0 (by simp [hσ, coneCoords])
          have h1 := hneq_j 1 (by simp [hσ, coneCoords])
          have h2 := hneq_j 2 (by simp [hσ, coneCoords])
          simp only [hy'_at, h0, h1, h2, ↓reduceIte]
        | back =>
          rw [coneTripleOfY_back G y' ν hσ, coneTripleOfY_back G y ν hσ]
          have h0 : (⟨G.coneCoordStart ν.val, coneCoordStart_lt_numCoords G ν⟩ : Fin G.numCoords) ≠ c_flip :=
            hneq_j 0 (by simp [hσ, coneCoords])
          have h1 := hneq_j 1 (by simp [hσ, coneCoords])
          have h2 := hneq_j 2 (by simp [hσ, coneCoords])
          simp only [hy'_at, h0, h1, h2, ↓reduceIte]
      -- Effect of reflection on `ν0`: sends `(l, 0, k)` to `(1 - l, 0, k + b * (2 * l - 1))`!
      have hinfo0 := coords_at_cone G ν0.isLt (j := 0) (by simp [hσ0, coneCoords])
      simp only [hσ0, coneCoords, add_zero] at hinfo0
      have hinfo0' : G.coords[c_flip.val]'c_flip.isLt = ⟨G.g, true⟩ := hinfo0
      have hodd_cflip : Odd (y c_flip) := hodd_all c_flip (by rw [hinfo0'])
      set b0 := G.b_cone.getD ν0.val 1
      have hcone_ν0 : coneTripleOfY G y' ν0 =
          ((ECIdentity.Cone.reflect b0 ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)).1,
           0,
           (ECIdentity.Cone.reflect b0 ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)).2) := by
        rw [coneTripleOfY_front G y' ν0 hσ0, coneTripleOfY_front G y ν0 hσ0]
        unfold ECIdentity.Cone.reflect
        have h1ne : (⟨G.coneCoordStart ν0.val + 1, by simpa [hσ0, coneCoords] using coneCoordStart_add_lt G ν0.isLt (j := 1) (by simp [hσ0, coneCoords])⟩ : Fin G.numCoords) ≠ c_flip := by
          intro h; have := congrArg Fin.val h; dsimp only [c_flip] at this; omega
        have h0eq : (⟨G.coneCoordStart ν0.val, coneCoordStart_lt_numCoords G ν0⟩ : Fin G.numCoords) = c_flip := rfl
        simp only [hy'_at, h0eq, ↓reduceIte, h1ne]
        obtain ⟨m, hm⟩ := hodd_cflip
        have hl' : (-y c_flip + 1) / 2 = 1 - (y c_flip + 1) / 2 := by omega
        rw [hl']
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [b0]; ring
      have hpf_iff : ∀ ν : Fin G.σ.length, isPairedFront y' ν ↔ isPairedFront y ν := by
        intro ν
        by_cases hν : ν = ν0
        · subst hν
          unfold isPairedFront
          simp only [hσ0, hcone_ν0]
          have href2 := (ECIdentity.Cone.reflect_properties b0
            ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)).1
          dsimp only [b0] at href2 ⊢
          rw [href2]
          tauto
        · unfold isPairedFront
          rw [hcone_other ν hν]
      -- Now all 4 properties of `hcancel` follow immediately!
      have hy'_notΩ : y' ∉ Ω := by
        intro hmem
        have hT' := ((hmem_Ω y').mp hmem).2 ν0
        simp only [hσ0] at hT'
        have hpf' := (hpf_iff ν0).mpr hν0_pf
        unfold isPairedFront at hpf'
        simp only [hσ0] at hpf'
        omega
      have hT_same : T_flip y' = T_flip y := by
        have hfil : Finset.univ.filter (isPairedFront y') = S_pf := by
          ext ν; simp [S_pf, hpf_iff ν]
        have hex' : ∃ ν, isPairedFront y' ν := ⟨ν0, (hpf_iff ν0).mpr hν0_pf⟩
        unfold T_flip
        rw [dif_pos hex', dif_pos hex_pair]
        ext
        simp [hfil, S_pf]
      have hy'_ne : y' ≠ y := by
        intro hEq
        have hcf := congrFun hEq c_flip
        rw [hy'_at, if_pos rfl] at hcf
        obtain ⟨m, hm⟩ := hodd_cflip
        omega
      have hF_add : F y + F y' = 0 := by
        have hodd_all' : ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true → Odd (y' c) := by
          intro c hf
          rw [hy'_at]
          split_ifs
          · exact Odd.neg (hodd_all c hf)
          · exact hodd_all c hf
        dsimp only [F]
        rw [if_pos hodd_all, if_pos hodd_all']
        have hord_prod : (∏ μ : Fin G.h₀,
            zp (-1 : Rˣ) (y' ⟨μ.val, ordCoord_lt G μ.isLt⟩) *
              t ^ ECIdentity.Duplication.degree (y' ⟨μ.val, ordCoord_lt G μ.isLt⟩) *
              zp (argOrd μ) (y' ⟨μ.val, ordCoord_lt G μ.isLt⟩)) =
            (∏ μ : Fin G.h₀,
            zp (-1 : Rˣ) (y ⟨μ.val, ordCoord_lt G μ.isLt⟩) *
              t ^ ECIdentity.Duplication.degree (y ⟨μ.val, ordCoord_lt G μ.isLt⟩) *
              zp (argOrd μ) (y ⟨μ.val, ordCoord_lt G μ.isLt⟩)) :=
          Finset.prod_congr rfl fun μ _ => by rw [hord_same μ]
        rw [hord_prod, ← mul_add]
        suffices hcone_add :
            (∏ ν : Fin G.σ.length,
              let (l, nv, k) := coneTripleOfY G y ν
              let b := G.b_cone.getD ν.val 1
              let ind : ℤ := match G.σ[ν.val]'ν.isLt with
                | .front => if 0 ≤ k then 1 else 0
                | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
              (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
                zp (argQuot ν) ((b : ℤ) * l + k)) +
            (∏ ν : Fin G.σ.length,
              let (l, nv, k) := coneTripleOfY G y' ν
              let b := G.b_cone.getD ν.val 1
              let ind : ℤ := match G.σ[ν.val]'ν.isLt with
                | .front => if 0 ≤ k then 1 else 0
                | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
              (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
                zp (argQuot ν) ((b : ℤ) * l + k)) = 0 by
          rw [hcone_add, mul_zero]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ν0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ ν0)]
        have herase : (∏ ν ∈ Finset.univ.erase ν0,
              let (l, nv, k) := coneTripleOfY G y' ν
              let b := G.b_cone.getD ν.val 1
              let ind : ℤ := match G.σ[ν.val]'ν.isLt with
                | .front => if 0 ≤ k then 1 else 0
                | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
              (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
                zp (argQuot ν) ((b : ℤ) * l + k)) =
            (∏ ν ∈ Finset.univ.erase ν0,
              let (l, nv, k) := coneTripleOfY G y ν
              let b := G.b_cone.getD ν.val 1
              let ind : ℤ := match G.σ[ν.val]'ν.isLt with
                | .front => if 0 ≤ k then 1 else 0
                | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
              (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
                zp (argQuot ν) ((b : ℤ) * l + k)) :=
          Finset.prod_congr rfl fun ν hν => by rw [hcone_other ν (Finset.ne_of_mem_erase hν)]
        rw [herase, ← add_mul]
        -- Show the `ν0` factor sums to 0!
        have hν0_add :
            ((let (l, nv, k) := coneTripleOfY G y ν0
              let b := G.b_cone.getD ν0.val 1
              let ind : ℤ := match G.σ[ν0.val]'ν0.isLt with
                | .front => if 0 ≤ k then 1 else 0
                | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
              (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
                zp (argQuot ν0) ((b : ℤ) * l + k)) +
             (let (l, nv, k) := coneTripleOfY G y' ν0
              let b := G.b_cone.getD ν0.val 1
              let ind : ℤ := match G.σ[ν0.val]'ν0.isLt with
                | .front => if 0 ≤ k then 1 else 0
                | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
              (Int.cast ind : R) * zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
                zp (argQuot ν0) ((b : ℤ) * l + k))) = 0 := by
          unfold isPairedFront at hν0_pf
          simp only [hσ0] at hν0_pf ⊢
          rw [hcone_ν0]
          dsimp only [b0]
          have hnv0 : (coneTripleOfY G y ν0).2.1 = 0 := by rw [coneTripleOfY_front G y ν0 hσ0]
          rw [hnv0, if_pos hν0_pf.1, if_pos hν0_pf.2, Int.cast_one, one_mul, one_mul, add_zero, add_zero]
          have href_p := ECIdentity.Cone.reflect_properties b0
            ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)
          have hcd_eq : coneDegree (ECIdentity.Cone.reflect b0 ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)).1 0
              (ECIdentity.Cone.reflect b0 ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)).2 =
              coneDegree (coneTripleOfY G y ν0).1 0 (coneTripleOfY G y ν0).2.2 := by
            unfold coneDegree; simp [href_p.2.2.1]
          rw [hcd_eq, href_p.2.2.2]
          have hsgn_neg : zp (-1 : Rˣ) (ECIdentity.Cone.reflect b0 ((coneTripleOfY G y ν0).1, (coneTripleOfY G y ν0).2.2)).1 =
              -(zp (-1 : Rˣ) (coneTripleOfY G y ν0).1) := by
            dsimp only [ECIdentity.Cone.reflect]
            have h1 : (1 - (coneTripleOfY G y ν0).1 : ℤ) = 1 + -((coneTripleOfY G y ν0).1) := by ring
            rw [h1, zp_add, ECIdentity.Cone.minus_one_neg]
            have hm1 : zp (-1 : Rˣ) 1 = -1 := by simp [zp]
            rw [hm1]; ring
          rw [hsgn_neg]; ring
        rw [hν0_add, zero_mul]
      exact ⟨hy'_notΩ, hT_same, hy'_ne, hF_add⟩
  -- Step 4: Apply `lemma_6_2_multi_factor_cleared`!
  refine (lemma_6_2_multi_factor_cleared W (2 * G.g) 0 G.V_top Ω F hcov T_flip hcancel).trans ?_
  congr 1
  -- Step 5: Factor `∑ y ∈ Ω, F y` into the product of `h₀` ordinary theta sums and `G.σ.length` sector sums!
  -- Each factor on `Ω` is independent because ordinary coords and cone blocks partition `Fin G.numCoords`!
  have hord_eq : ∀ μ : Fin G.h₀,
      (∑ l ∈ (spanIdx G.K_deg).filter (fun l => ECIdentity.Duplication.degree l ≤ G.K_deg),
        zp (-1 : Rˣ) l * t ^ ECIdentity.Duplication.degree l * zp (argOrd μ) l) =
      ∑ l ∈ spanIdx G.K_deg, zp (-1 : Rˣ) l * t ^ ECIdentity.Duplication.degree l * zp (argOrd μ) l := by
    intro μ
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
    have hgt : G.K_deg < ECIdentity.Duplication.degree l := by
      by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨‹_›, by omega⟩)
    have : t ^ ECIdentity.Duplication.degree l = 0 := by
      have hd : ECIdentity.Duplication.degree l = (G.K_deg + 1) + (ECIdentity.Duplication.degree l - (G.K_deg + 1)) := by omega
      rw [hd, pow_add, ht, zero_mul]
    rw [this, mul_zero, zero_mul]
  -- Define each factor's finite target domain and show `Ω` is the exact product of `domOrd` and `domCone`!
  let domOrd : Finset ℤ := (spanIdx G.K_deg).filter (fun l => ECIdentity.Duplication.degree l ≤ G.K_deg)
  let domCone (ν : Fin G.σ.length) : Finset (ℤ × ℤ × ℤ) :=
    let b := G.b_cone.getD ν.val 1
    match G.σ[ν.val]'ν.isLt with
    | .front =>
      ((spanIdx U ×ˢ window V).filter fun lw =>
        ECIdentity.Duplication.degree lw.1 ≤ G.K_deg ∧ 0 ≤ lw.2 - (b : ℤ) * lw.1 ∧
          (ECIdentity.Cone.reflect b (lw.1, lw.2 - (b : ℤ) * lw.1)).2 < 0).image
        fun lw => (2 * lw.1 - 1, lw.2, 0)
    | .middle j =>
      ((spanIdx U ×ˢ window U ×ˢ window (2 * G.K_deg + 1)).filter fun lnk =>
        between (G.K_deg : ℤ) ((G.B : ℤ) ^ j.val) ((G.B : ℤ) ^ (j.val + 1)) lnk.2.1 lnk.2.2 ≠ 0 ∧
        coneDegree lnk.1 lnk.2.1 lnk.2.2 ≤ G.K_deg)
    | .back =>
      ((spanIdx U ×ˢ window U ×ˢ window (2 * G.K_deg + 1)).filter fun lnk =>
        back (G.K_deg : ℤ) ((G.B : ℤ) ^ G.g) lnk.2.1 lnk.2.2 ≠ 0 ∧
        coneDegree lnk.1 lnk.2.1 lnk.2.2 ≤ G.K_deg)
  have hpow0 : ∀ d : ℕ, G.K_deg < d → t ^ d = 0 := by
    intro d hd
    have : d = (G.K_deg + 1) + (d - (G.K_deg + 1)) := by omega
    rw [this, pow_add, ht, zero_mul]
  have h2tri : ∀ n : ℕ, 2 * tri n = n * (n + 1) := fun n => by
    unfold tri
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hU_mem : ∀ l : ℤ, ECIdentity.Duplication.degree l ≤ G.K_deg → l ∈ spanIdx U := by
    intro l hdl
    simp only [spanIdx, Finset.mem_Icc]
    have htw := ECIdentity.Duplication.twice_degree l
    have htri : 2 * tri (U + 1) = (U + 1) * (U + 2) := h2tri (U + 1)
    by_contra hnot
    have hcases : l ≤ -(U : ℤ) - 1 ∨ (U : ℤ) + 2 ≤ l := by omega
    rcases hcases with hle | hge
    · have hprod : ((U + 1 : ℕ) : ℤ) * ((U + 2 : ℕ) : ℤ) ≤ l * (l - 1) := by
        push_cast; nlinarith
      omega
    · have hprod : ((U + 1 : ℕ) : ℤ) * ((U + 2 : ℕ) : ℤ) ≤ l * (l - 1) := by
        push_cast; nlinarith
      omega
  have hdeg_spanK : ∀ l : ℤ, ECIdentity.Duplication.degree l ≤ G.K_deg → l ∈ spanIdx G.K_deg := by
    intro l hdl
    simp only [spanIdx, Finset.mem_Icc]
    have htw := ECIdentity.Duplication.twice_degree l
    have hsq := (theta_window (l := l) (by omega : (0 : ℤ) < G.K_deg) (by omega)).2.1
    have hle : l ^ 2 ≤ ((G.K_deg : ℤ) + 1) ^ 2 := by nlinarith
    have habs : |l| ≤ (G.K_deg : ℤ) + 1 := by
      rw [← sq_abs] at hle
      exact (sq_le_sq₀ (abs_nonneg l) (by omega)).mp hle
    have hneg : -(G.K_deg : ℤ) ≤ l := by
      by_contra hlt
      have : l ≤ -(G.K_deg : ℤ) - 1 := by omega
      have : l * (l - 1) ≥ ((G.K_deg : ℤ) + 1) * ((G.K_deg : ℤ) + 2) := by nlinarith
      nlinarith
    exact ⟨hneg, (abs_le.mp habs).2⟩
  have hcone_mem_bounds : ∀ (l nv k : ℤ), quadrant nv k ≠ 0 → nv ≠ 0 → coneDegree l nv k ≤ G.K_deg →
      l ∈ spanIdx U ∧ nv ∈ window U ∧ k ∈ window (2 * G.K_deg + 1) := by
    intro l nv k hq hnv_ne hcd
    have hdl : ECIdentity.Duplication.degree l ≤ G.K_deg := by unfold coneDegree at hcd; omega
    have hdnv : ECIdentity.Duplication.degree (-nv) ≤ G.K_deg := by unfold coneDegree at hcd; omega
    have hnv_span := hU_mem (-nv) hdnv
    simp only [spanIdx, Finset.mem_Icc] at hnv_span
    have hnv_win : nv ∈ window U := by
      simp only [window, Finset.mem_Icc]
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hnv_eq : nv = -((U : ℤ) + 1) := by omega
      have hk_neg : k < 0 := by
        unfold quadrant at hq; split_ifs at hq <;> omega
      have hprod_ge : ((U : ℤ) + 1) ≤ nv * k := by nlinarith
      have htri_eq : ECIdentity.Duplication.degree (-nv) = tri U := by
        rw [hnv_eq]; unfold ECIdentity.Duplication.degree tri
        have : -(-((U : ℤ) + 1)) * (-(-((U : ℤ) + 1)) - 1) = ((U * (U + 1) : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, Int.toNat_natCast]
      have htri_succ : tri (U + 1) = tri U + (U + 1) := by
        have h1 := h2tri U; have h2 := h2tri (U + 1); nlinarith
      unfold coneDegree at hcd
      have hto : U + 1 ≤ (nv * k).toNat := by omega
      omega
    have hk_win : k ∈ window (2 * G.K_deg + 1) := by
      simp only [window, Finset.mem_Icc]
      have hnn : 0 ≤ nv * k := product_nonnegative hq
      have hle : nv * k ≤ (G.K_deg : ℤ) := by unfold coneDegree at hcd; omega
      have h1 : |nv| * |k| ≤ (G.K_deg : ℤ) := by rw [← abs_mul, abs_of_nonneg hnn]; exact hle
      have hnv1 : 1 ≤ |nv| := by have := abs_pos.mpr hnv_ne; omega
      have hk_abs : |k| ≤ (G.K_deg : ℤ) := by nlinarith [abs_nonneg k]
      have := abs_le.mp hk_abs
      omega
    exact ⟨hU_mem l hdl, hnv_win, hk_win⟩
  -- Per-factor evaluation on `domCone ν` equals the exact `sectorTerm` triple sum!
  have hcone_sum_eq : ∀ ν : Fin G.σ.length,
      (∑ p ∈ domCone ν,
        let b := G.b_cone.getD ν.val 1
        match G.σ[ν.val]'ν.isLt with
        | .front =>
          let l := (p.1 + 1) / 2
          let k := p.2.1 - (b : ℤ) * l
          ((if 0 ≤ k then (1 : ℤ) else 0) : R) * zp (-1 : Rˣ) l * t ^ coneDegree l 0 k *
            zp (argQuot ν) ((b : ℤ) * l + k)
        | sc =>
          (sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc p.2.1 p.2.2 : R) *
            zp (-1 : Rˣ) (p.1 + p.2.1) * t ^ coneDegree p.1 p.2.1 p.2.2 *
            zp (argQuot ν) ((b : ℤ) * p.1 + p.2.2)) =
      ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
        sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) t (argQuot ν)
          (G.b_cone.getD ν.val 1) l nv (w - (G.b_cone.getD ν.val 1 : ℤ) * l) := by
    intro ν
    set b := G.b_cone.getD ν.val 1
    have hb_posν : 0 < b := hb_pos ν
    have hVν : b * (U + 1) + G.K_deg + 1 ≤ V := hV ν
    -- Helper: simplify `sectorTerm` when `coneDegree ≤ K` vs `> K`
    have hst_eq : ∀ sc l nv k,
        sectorTerm G.K_deg (G.B : ℤ) G.g sc t (argQuot ν) b l nv k =
          if coneDegree l nv k ≤ G.K_deg then
            (sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k : R) *
              zp (-1 : Rˣ) (l + nv) * t ^ coneDegree l nv k *
              zp (argQuot ν) ((b : ℤ) * l + k)
          else 0 := by
      intro sc l nv k
      unfold sectorTerm
      split_ifs with hle
      · rfl
      · rw [hpow0 _ (by omega)]; ring
    cases hσ : G.σ[ν.val]'ν.isLt with
    | front =>
      -- On `.front`, only `nv = 0` survives (by `front_cutoff`), and paired `(l, w)` cancel by involution!
      dsimp only [domCone]
      simp only [hσ]
      rw [Finset.sum_image (by
        intro a _ a' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) h.2.1)]
      -- Collapse RHS `nv ∈ window U` to `nv = 0`
      have hrhs_nv0 :
          (∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
            sectorTerm G.K_deg (G.B : ℤ) G.g .front t (argQuot ν) b l nv (w - (b : ℤ) * l)) =
          ∑ lw ∈ (spanIdx U ×ˢ window V).filter (fun lw => ECIdentity.Duplication.degree lw.1 ≤ G.K_deg ∧ 0 ≤ lw.2 - (b : ℤ) * lw.1),
            zp (-1 : Rˣ) lw.1 * t ^ ECIdentity.Duplication.degree lw.1 * zp (argQuot ν) lw.2 := by
        have h0mem : (0 : ℤ) ∈ window U := by simp [window]
        have hsum_nv : ∀ l ∈ spanIdx U,
            (∑ nv ∈ window U, ∑ w ∈ window V,
              sectorTerm G.K_deg (G.B : ℤ) G.g .front t (argQuot ν) b l nv (w - (b : ℤ) * l)) =
            ∑ w ∈ window V,
              if ECIdentity.Duplication.degree l ≤ G.K_deg ∧ 0 ≤ w - (b : ℤ) * l then
                zp (-1 : Rˣ) l * t ^ ECIdentity.Duplication.degree l * zp (argQuot ν) w
              else 0 := by
          intro l _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single (0 : ℤ)]
          · rw [hst_eq]
            have hcd0 : coneDegree l 0 (w - (b : ℤ) * l) = ECIdentity.Duplication.degree l := by
              unfold coneDegree; simp [ECIdentity.Duplication.degree]
            rw [hcd0, add_zero, show (b : ℤ) * l + (w - (b : ℤ) * l) = w by ring]
            by_cases hdl : ECIdentity.Duplication.degree l ≤ G.K_deg
            · rw [if_pos hdl]
              have htw := ECIdentity.Duplication.twice_degree l
              have hhe : twicePower l 0 (w - (b : ℤ) * l) ≤ 2 * (G.K_deg : ℤ) := by
                unfold twicePower; omega
              have hfc : sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g .front 0 (w - (b : ℤ) * l) =
                  if 0 ≤ w - (b : ℤ) * l then 1 else 0 := by
                simp [sectorIndicator]
              rw [hfc]
              by_cases hk0 : 0 ≤ w - (b : ℤ) * l
              · rw [if_pos hk0, if_pos ⟨hdl, hk0⟩, Int.cast_one, one_mul]
              · rw [if_neg hk0, if_neg (fun h => hk0 h.2), Int.cast_zero, zero_mul, zero_mul, zero_mul]
            · simp [hdl]
          · intro nv _ hnv0
            rw [hst_eq]
            split_ifs with hcd
            · by_cases hind : sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g .front nv (w - (b : ℤ) * l) = 0
              · simp [hind]
              · exfalso
                simp only [sectorIndicator] at hind
                split_ifs at hind with h
                · exact hnv0 h.1
                · exact hind rfl
            · rfl
          · intro h0; exact (h0 h0mem).elim
        rw [Finset.sum_congr rfl hsum_nv, ← Finset.sum_product', ← Finset.sum_filter]
      rw [hrhs_nv0]
      -- Split into unpaired + paired, and cancel paired by `(l, w) ↦ (1 - l, w)`!
      let P_base := (spanIdx U ×ˢ window V).filter (fun lw => ECIdentity.Duplication.degree lw.1 ≤ G.K_deg ∧ 0 ≤ lw.2 - (b : ℤ) * lw.1)
      have hsplit := (Finset.sum_filter_add_sum_filter_not P_base
        (fun lw => (ECIdentity.Cone.reflect b (lw.1, lw.2 - (b : ℤ) * lw.1)).2 < 0)
        (fun lw => zp (-1 : Rˣ) lw.1 * t ^ ECIdentity.Duplication.degree lw.1 * zp (argQuot ν) lw.2)).symm
      rw [hsplit]
      have hpaired0 :
          (∑ lw ∈ P_base.filter (fun lw => ¬ (ECIdentity.Cone.reflect b (lw.1, lw.2 - (b : ℤ) * lw.1)).2 < 0),
            zp (-1 : Rˣ) lw.1 * t ^ ECIdentity.Duplication.degree lw.1 * zp (argQuot ν) lw.2) = 0 := by
        refine Finset.sum_involution (fun lw _ => (1 - lw.1, lw.2)) ?_ ?_ ?_ ?_
        · intro lw _
          have hdeg : ECIdentity.Duplication.degree (1 - lw.1) = ECIdentity.Duplication.degree lw.1 := by
            unfold ECIdentity.Duplication.degree; rw [show (1 - lw.1) * (1 - lw.1 - 1) = lw.1 * (lw.1 - 1) by ring]
          have hsgn : zp (-1 : Rˣ) (1 - lw.1) = -zp (-1 : Rˣ) lw.1 := by
            rw [show (1 - lw.1 : ℤ) = 1 + -lw.1 by ring, zp_add, ECIdentity.Cone.minus_one_neg]
            have : zp (-1 : Rˣ) 1 = -1 := by simp [zp]
            rw [this]; ring
          rw [hdeg, hsgn]; ring
        · intro ⟨l, w⟩ _ _ hEq; simp only [Prod.mk.injEq] at hEq; omega
        · intro lw hlw
          simp only [P_base, Finset.mem_filter, Finset.mem_product, spanIdx, window, Finset.mem_Icc,
            not_lt, ECIdentity.Cone.reflect] at hlw ⊢
          have hdeg : ECIdentity.Duplication.degree (1 - lw.1) = ECIdentity.Duplication.degree lw.1 := by
            unfold ECIdentity.Duplication.degree; rw [show (1 - lw.1) * (1 - lw.1 - 1) = lw.1 * (lw.1 - 1) by ring]
          refine ⟨⟨⟨⟨by omega, by omega⟩, hlw.1.1.2⟩, hdeg ▸ hlw.1.2.1, ?_⟩, ?_⟩
          · linarith [hlw.2]
          · linarith [hlw.1.2.2]
        · intro lw _; exact Prod.ext (by ring) rfl
      rw [hpaired0, add_zero]
      have hfil_eq : P_base.filter (fun lw => (ECIdentity.Cone.reflect b (lw.1, lw.2 - (b : ℤ) * lw.1)).2 < 0) =
          (spanIdx U ×ˢ window V).filter (fun lw =>
            ECIdentity.Duplication.degree lw.1 ≤ G.K_deg ∧ 0 ≤ lw.2 - (b : ℤ) * lw.1 ∧
            (ECIdentity.Cone.reflect b (lw.1, lw.2 - (b : ℤ) * lw.1)).2 < 0) := by
        ext lw; simp [P_base, and_assoc]
      rw [hfil_eq]
      refine Finset.sum_congr rfl fun lw hlw => ?_
      have hk0 := (Finset.mem_filter.mp hlw).2.2.1
      have hl : (2 * lw.1 - 1 + 1) / 2 = lw.1 := by omega
      have hcd0 : coneDegree lw.1 0 (lw.2 - (b : ℤ) * lw.1) = ECIdentity.Duplication.degree lw.1 := by
        unfold coneDegree; simp [ECIdentity.Duplication.degree]
      simp only [hl, hcd0, if_pos hk0, Int.cast_one, one_mul,
        show (b : ℤ) * lw.1 + (lw.2 - (b : ℤ) * lw.1) = lw.2 by ring]
    | middle j =>
      dsimp only [domCone]
      simp only [hσ]
      -- Rewrite RHS via `w = b * l + k` bijection to `(l, nv, k) ∈ domCone ν`!
      symm
      rw [← Finset.sum_product', ← Finset.sum_product']
      let P_rhs := (spanIdx U ×ˢ window U) ×ˢ window V
      have hfilt_rhs :
          (∑ p ∈ P_rhs, sectorTerm G.K_deg (G.B : ℤ) G.g (.middle j) t (argQuot ν) b p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1)) =
          ∑ p ∈ P_rhs.filter (fun p =>
              between (G.K_deg : ℤ) ((G.B : ℤ) ^ j.val) ((G.B : ℤ) ^ (j.val + 1)) p.1.2 (p.2 - (b : ℤ) * p.1.1) ≠ 0 ∧
              coneDegree p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) ≤ G.K_deg),
            (sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g (.middle j) p.1.2 (p.2 - (b : ℤ) * p.1.1) : R) *
              zp (-1 : Rˣ) (p.1.1 + p.1.2) * t ^ coneDegree p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) *
              zp (argQuot ν) p.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hst_eq]
        by_cases hc : between (G.K_deg : ℤ) ((G.B : ℤ) ^ j.val) ((G.B : ℤ) ^ (j.val + 1)) p.1.2 (p.2 - (b : ℤ) * p.1.1) ≠ 0 ∧
            coneDegree p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) ≤ G.K_deg
        · rw [if_pos hc, if_pos hc.2, show (b : ℤ) * p.1.1 + (p.2 - (b : ℤ) * p.1.1) = p.2 by ring]
        · rw [if_neg hc]
          split_ifs with hle
          · have h0 : between (G.K_deg : ℤ) ((G.B : ℤ) ^ j.val) ((G.B : ℤ) ^ (j.val + 1)) p.1.2 (p.2 - (b : ℤ) * p.1.1) = 0 := by
              by_contra hne; exact hc ⟨hne, hle⟩
            simp [sectorIndicator, h0]
          · rfl
      rw [hfilt_rhs]
      refine Finset.sum_bij (fun p _ => (p.1.1, p.1.2, p.2 - (b : ℤ) * p.1.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hmem, hbet, hcd⟩ := Finset.mem_filter.mp hp
        have hX : (0 : ℤ) < (G.B : ℤ) ^ j.val := pow_pos (by exact_mod_cast hBpos) _
        have hXY : (G.B : ℤ) ^ j.val ≤ (G.B : ℤ) ^ (j.val + 1) := by
          rw [pow_succ]; nlinarith [show (1 : ℤ) ≤ (G.B : ℤ) by exact_mod_cast hBpos]
        have hq : quadrant p.1.2 (p.2 - (b : ℤ) * p.1.1) ≠ 0 := (between_sign (by omega) hX hXY hbet) ▸ hbet
        have hnv_ne : p.1.2 ≠ 0 := (middle_range (by omega) hX hXY hbet).1
        have hmb := hcone_mem_bounds p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) hq hnv_ne hcd
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmb.1, Finset.mem_product.mpr ⟨hmb.2.1, hmb.2.2⟩⟩, hbet, hcd⟩
      · intro p₁ _ p₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        rcases p₁ with ⟨⟨l1, n1⟩, w1⟩; rcases p₂ with ⟨⟨l2, n2⟩, w2⟩
        dsimp only at hEq
        obtain ⟨rfl, rfl, hw⟩ := hEq
        exact Prod.ext rfl (by omega)
      · intro lnk hlnk
        obtain ⟨hmem, hbet, hcd⟩ := Finset.mem_filter.mp hlnk
        obtain ⟨hl, hmem2⟩ := Finset.mem_product.mp hmem
        obtain ⟨hnv, _⟩ := Finset.mem_product.mp hmem2
        have hX : (0 : ℤ) < (G.B : ℤ) ^ j.val := pow_pos (by exact_mod_cast hBpos) _
        have hXY : (G.B : ℤ) ^ j.val ≤ (G.B : ℤ) ^ (j.val + 1) := by
          rw [pow_succ]; nlinarith [show (1 : ℤ) ≤ (G.B : ℤ) by exact_mod_cast hBpos]
        have hq : quadrant lnk.2.1 lnk.2.2 ≠ 0 := (between_sign (by omega) hX hXY hbet) ▸ hbet
        have hnv_ne : lnk.2.1 ≠ 0 := (middle_range (by omega) hX hXY hbet).1
        have hk_le : |lnk.2.2| ≤ (G.K_deg : ℤ) := by
          have hnn := product_nonnegative hq
          have hle : lnk.2.1 * lnk.2.2 ≤ (G.K_deg : ℤ) := by unfold coneDegree at hcd; omega
          have h1 : |lnk.2.1| * |lnk.2.2| ≤ (G.K_deg : ℤ) := by rw [← abs_mul, abs_of_nonneg hnn]; exact hle
          have hnv1 : 1 ≤ |lnk.2.1| := by have := abs_pos.mpr hnv_ne; omega
          nlinarith [abs_nonneg lnk.2.2]
        have hw_mem : (b : ℤ) * lnk.1 + lnk.2.2 ∈ window V := by
          simp only [spanIdx, window, Finset.mem_Icc] at hl ⊢
          have hl_abs : |lnk.1| ≤ (U : ℤ) + 1 := abs_le.mpr ⟨by omega, hl.2⟩
          have hbl : |(b : ℤ) * lnk.1| ≤ (b : ℤ) * ((U : ℤ) + 1) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
            exact mul_le_mul_of_nonneg_left hl_abs (Nat.cast_nonneg b)
          have hw_abs : |(b : ℤ) * lnk.1 + lnk.2.2| ≤ (V : ℤ) :=
            (abs_add_le _ _).trans (by
              have hV_cast : (b : ℤ) * ((U : ℤ) + 1) + (G.K_deg : ℤ) + 1 ≤ (V : ℤ) := by exact_mod_cast hVν
              linarith)
          exact abs_le.mp hw_abs
        refine ⟨((lnk.1, lnk.2.1), (b : ℤ) * lnk.1 + lnk.2.2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hl, hnv⟩, hw_mem⟩, ?_⟩
          simpa only [add_sub_cancel_left] using And.intro hbet hcd
        · simp only [add_sub_cancel_left]
      · intro p _
        dsimp only
        rw [show (b : ℤ) * p.1.1 + (p.2 - (b : ℤ) * p.1.1) = p.2 by ring]
    | back =>
      dsimp only [domCone]
      simp only [hσ]
      symm
      rw [← Finset.sum_product', ← Finset.sum_product']
      let P_rhs := (spanIdx U ×ˢ window U) ×ˢ window V
      have hfilt_rhs :
          (∑ p ∈ P_rhs, sectorTerm G.K_deg (G.B : ℤ) G.g .back t (argQuot ν) b p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1)) =
          ∑ p ∈ P_rhs.filter (fun p =>
              back (G.K_deg : ℤ) ((G.B : ℤ) ^ G.g) p.1.2 (p.2 - (b : ℤ) * p.1.1) ≠ 0 ∧
              coneDegree p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) ≤ G.K_deg),
            (sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g .back p.1.2 (p.2 - (b : ℤ) * p.1.1) : R) *
              zp (-1 : Rˣ) (p.1.1 + p.1.2) * t ^ coneDegree p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) *
              zp (argQuot ν) p.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hst_eq]
        by_cases hc : back (G.K_deg : ℤ) ((G.B : ℤ) ^ G.g) p.1.2 (p.2 - (b : ℤ) * p.1.1) ≠ 0 ∧
            coneDegree p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) ≤ G.K_deg
        · rw [if_pos hc, if_pos hc.2, show (b : ℤ) * p.1.1 + (p.2 - (b : ℤ) * p.1.1) = p.2 by ring]
        · rw [if_neg hc]
          split_ifs with hle
          · have h0 : back (G.K_deg : ℤ) ((G.B : ℤ) ^ G.g) p.1.2 (p.2 - (b : ℤ) * p.1.1) = 0 := by
              by_contra hne; exact hc ⟨hne, hle⟩
            simp [sectorIndicator, h0]
          · rfl
      rw [hfilt_rhs]
      refine Finset.sum_bij (fun p _ => (p.1.1, p.1.2, p.2 - (b : ℤ) * p.1.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hbck, hcd⟩ := Finset.mem_filter.mp hp
        have hY_z : (0 : ℤ) < (G.B : ℤ) ^ G.g := pow_pos (by exact_mod_cast hBpos) _
        have hq : quadrant p.1.2 (p.2 - (b : ℤ) * p.1.1) ≠ 0 := (back_sign (by omega) hY_z hbck) ▸ hbck
        have hnv_ne : p.1.2 ≠ 0 := by
          rcases (back_exact (by omega) hY_z).mp hbck with h1 | h2 <;> omega
        have hmb := hcone_mem_bounds p.1.1 p.1.2 (p.2 - (b : ℤ) * p.1.1) hq hnv_ne hcd
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmb.1, Finset.mem_product.mpr ⟨hmb.2.1, hmb.2.2⟩⟩, hbck, hcd⟩
      · intro p₁ _ p₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        rcases p₁ with ⟨⟨l1, n1⟩, w1⟩; rcases p₂ with ⟨⟨l2, n2⟩, w2⟩
        dsimp only at hEq
        obtain ⟨rfl, rfl, hw⟩ := hEq
        exact Prod.ext rfl (by omega)
      · intro lnk hlnk
        obtain ⟨hmem, hbck, hcd⟩ := Finset.mem_filter.mp hlnk
        obtain ⟨hl, hmem2⟩ := Finset.mem_product.mp hmem
        obtain ⟨hnv, _⟩ := Finset.mem_product.mp hmem2
        have hY_z : (0 : ℤ) < (G.B : ℤ) ^ G.g := pow_pos (by exact_mod_cast hBpos) _
        have hq : quadrant lnk.2.1 lnk.2.2 ≠ 0 := (back_sign (by omega) hY_z hbck) ▸ hbck
        have hnv_ne : lnk.2.1 ≠ 0 := by
          rcases (back_exact (by omega) hY_z).mp hbck with h1 | h2 <;> omega
        have hk_le : |lnk.2.2| ≤ (G.K_deg : ℤ) := by
          have hnn := product_nonnegative hq
          have hle : lnk.2.1 * lnk.2.2 ≤ (G.K_deg : ℤ) := by unfold coneDegree at hcd; omega
          have h1 : |lnk.2.1| * |lnk.2.2| ≤ (G.K_deg : ℤ) := by rw [← abs_mul, abs_of_nonneg hnn]; exact hle
          have hnv1 : 1 ≤ |lnk.2.1| := by have := abs_pos.mpr hnv_ne; omega
          nlinarith [abs_nonneg lnk.2.2]
        have hw_mem : (b : ℤ) * lnk.1 + lnk.2.2 ∈ window V := by
          simp only [spanIdx, window, Finset.mem_Icc] at hl ⊢
          have hl_abs : |lnk.1| ≤ (U : ℤ) + 1 := abs_le.mpr ⟨by omega, hl.2⟩
          have hbl : |(b : ℤ) * lnk.1| ≤ (b : ℤ) * ((U : ℤ) + 1) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
            exact mul_le_mul_of_nonneg_left hl_abs (Nat.cast_nonneg b)
          have hw_abs : |(b : ℤ) * lnk.1 + lnk.2.2| ≤ (V : ℤ) :=
            (abs_add_le _ _).trans (by
              have hV_cast : (b : ℤ) * ((U : ℤ) + 1) + (G.K_deg : ℤ) + 1 ≤ (V : ℤ) := by exact_mod_cast hVν
              linarith)
          exact abs_le.mp hw_abs
        refine ⟨((lnk.1, lnk.2.1), (b : ℤ) * lnk.1 + lnk.2.2), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hl, hnv⟩, hw_mem⟩, ?_⟩
          simpa only [add_sub_cancel_left] using And.intro hbck hcd
        · simp only [add_sub_cancel_left]
      · intro p _
        dsimp only
        rw [show (b : ℤ) * p.1.1 + (p.2 - (b : ℤ) * p.1.1) = p.2 by ring]
  -- Finally, match `∑ y ∈ Ω, F y` with `(∏ μ, ∑ l ∈ domOrd, ...) * (∏ ν, ∑ p ∈ domCone ν, ...)`!
  rw [← Finset.prod_congr rfl (fun μ _ => hord_eq μ), ← Finset.prod_congr rfl (fun ν _ => hcone_sum_eq ν),
    Finset.prod_univ_sum, Finset.prod_univ_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  let yAt (y : Fin G.numCoords → ℤ) (k : ℕ) : ℤ :=
    if hk : k < G.numCoords then y ⟨k, hk⟩ else 0
  have hyAt : ∀ (y : Fin G.numCoords → ℤ) (k : ℕ) (hk : k < G.numCoords),
      yAt y k = y ⟨k, hk⟩ := fun y k hk => dif_pos hk
  let toProd (y : Fin G.numCoords → ℤ) : (Fin G.h₀ → ℤ) × (Fin G.σ.length → ℤ × ℤ × ℤ) :=
    (fun μ => y ⟨μ.val, ordCoord_lt G μ.isLt⟩,
     fun ν =>
       let c0 := G.coneCoordStart ν.val
       match G.σ[ν.val]'ν.isLt with
       | .front => (yAt y c0, yAt y (c0 + 1), 0)
       | .middle _ => (yAt y c0, yAt y (c0 + 1), yAt y (c0 + 2))
       | .back => (yAt y c0, yAt y (c0 + 1), yAt y (c0 + 2)))
  refine Finset.sum_bij (fun y _ => toProd y) ?_ ?_ ?_ ?_
  · -- Maps `Ω` into `piFinset domOrd ×ˢ piFinset domCone`
    intro y hy
    have hT := (hmem_Ω y).mp hy
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun μ => ?_, Fintype.mem_piFinset.mpr fun ν => ?_⟩
    · exact Finset.mem_filter.mpr ⟨hdeg_spanK _ (hT.1 μ), hT.1 μ⟩
    · have hcn := hT.2 ν
      dsimp only [toProd, domCone]
      cases hσ : G.σ[ν.val]'ν.isLt with
      | front =>
        simp only [hσ] at hcn ⊢
        obtain ⟨hodd, hdeg, hk0, href⟩ := hcn
        set c0 := G.coneCoordStart ν.val
        have hc0 : c0 < G.numCoords := coneCoordStart_lt_numCoords G ν
        have hc1 : c0 + 1 < G.numCoords := by
          simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
        rw [hyAt y c0 hc0, hyAt y (c0 + 1) hc1]
        set l := (y ⟨c0, hc0⟩ + 1) / 2
        set w := y ⟨c0 + 1, hc1⟩
        set b := G.b_cone.getD ν.val 1
        have htri : coneTripleOfY G y ν = (l, 0, w - (b : ℤ) * l) := coneTripleOfY_front G y ν hσ
        rw [htri] at hdeg hk0 href
        dsimp only at hdeg hk0 href
        have hL_eq : 2 * l - 1 = y ⟨c0, hc0⟩ := by
          obtain ⟨m, hm⟩ := hodd
          have hm' : y ⟨c0, hc0⟩ = 2 * m + 1 := hm
          dsimp only [l]; rw [hm']; omega
        have hl_mem : l ∈ spanIdx U := hU_mem l hdeg
        have htw := ECIdentity.Duplication.twice_degree l
        have hhe : twicePower l 0 (w - (b : ℤ) * l) ≤ 2 * (G.K_deg : ℤ) := by unfold twicePower; omega
        have hfront_ne : ECIdentity.Sector.front (G.K_deg : ℤ) 0 (w - (b : ℤ) * l) ≠ 0 := by
          rw [front_cutoff (by omega) hhe, if_pos ⟨rfl, hk0⟩]; decide
        have hunp := unpaired_bounds (by omega : (0 : ℤ) < G.K_deg) hfront_ne hhe
          (by exact_mod_cast hb_le ν) href
        have hw_mem : w ∈ window V := by
          simp only [spanIdx, window, Finset.mem_Icc] at hl_mem ⊢
          have hw_eq : (b : ℤ) * l + (w - (b : ℤ) * l) = w := by ring
          have hw_lo : (b : ℤ) * l ≤ w := by rw [← hw_eq]; exact hunp.2.2.2.1
          have hw_hi : w < (b : ℤ) * (1 - l) := by rw [← hw_eq]; exact hunp.2.2.2.2.1
          have hV_cast : (b : ℤ) * ((U : ℤ) + 1) + (G.K_deg : ℤ) + 1 ≤ (V : ℤ) := by exact_mod_cast hV ν
          have h1 : -((b : ℤ) * ((U : ℤ) + 1)) ≤ (b : ℤ) * l := by nlinarith [Int.natCast_nonneg b]
          have h2 : (b : ℤ) * (1 - l) ≤ (b : ℤ) * ((U : ℤ) + 1) := by nlinarith [Int.natCast_nonneg b]
          exact ⟨by linarith, by linarith⟩
        refine Finset.mem_image.mpr ⟨(l, w), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hl_mem, hw_mem⟩, hdeg, hk0, href⟩, ?_⟩
        simp [hL_eq]
      | middle j =>
        simp only [hσ] at hcn ⊢
        obtain ⟨hbet, hcd⟩ := hcn
        have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
        have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
          simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
        have hc2 : G.coneCoordStart ν.val + 2 < G.numCoords := by
          simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
        rw [hyAt y _ hc0, hyAt y _ hc1, hyAt y _ hc2]
        rw [coneTripleOfY_middle G y ν hσ] at hbet hcd
        dsimp only at hbet hcd
        have hX : (0 : ℤ) < (G.B : ℤ) ^ j.val := pow_pos (by exact_mod_cast hBpos) _
        have hXY : (G.B : ℤ) ^ j.val ≤ (G.B : ℤ) ^ (j.val + 1) := by
          rw [pow_succ]; nlinarith [show (1 : ℤ) ≤ (G.B : ℤ) by exact_mod_cast hBpos]
        have hq := (between_sign (by omega) hX hXY hbet) ▸ hbet
        have hnv_ne := (middle_range (by omega) hX hXY hbet).1
        have hmb := hcone_mem_bounds _ _ _ hq hnv_ne hcd
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmb.1, Finset.mem_product.mpr ⟨hmb.2.1, hmb.2.2⟩⟩, hbet, hcd⟩
      | back =>
        simp only [hσ] at hcn ⊢
        obtain ⟨hbck, hcd⟩ := hcn
        have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
        have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
          simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
        have hc2 : G.coneCoordStart ν.val + 2 < G.numCoords := by
          simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
        rw [hyAt y _ hc0, hyAt y _ hc1, hyAt y _ hc2]
        rw [coneTripleOfY_back G y ν hσ] at hbck hcd
        dsimp only at hbck hcd
        have hY_z : (0 : ℤ) < (G.B : ℤ) ^ G.g := pow_pos (by exact_mod_cast hBpos) _
        have hq := (back_sign (by omega) hY_z hbck) ▸ hbck
        have hnv_ne : y ⟨G.coneCoordStart ν.val + 1, hc1⟩ ≠ 0 := by
          rcases (back_exact (by omega) hY_z).mp hbck with h1 | h2 <;> omega
        have hmb := hcone_mem_bounds _ _ _ hq hnv_ne hcd
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmb.1, Finset.mem_product.mpr ⟨hmb.2.1, hmb.2.2⟩⟩, hbck, hcd⟩
  · -- Injectivity of `toProd`
    intro y₁ _ y₂ _ hEq
    funext c
    rcases numCoords_partition G c with h0 | ⟨ν, j, hj, hcEq⟩
    · have h1 := congrFun (congrArg Prod.fst hEq) ⟨c.val, h0⟩
      exact h1
    · have h2 := congrFun (congrArg Prod.snd hEq) ν
      dsimp only [toProd] at h2
      have hc_lt : G.coneCoordStart ν.val + j < G.numCoords := coneCoordStart_add_lt G ν.isLt hj
      have hc_fin : c = ⟨G.coneCoordStart ν.val + j, hc_lt⟩ := Fin.ext hcEq
      cases hσ : G.σ[ν.val]'ν.isLt with
      | front =>
        simp only [hσ, coneCoords, List.length_cons, List.length_nil] at h2 hj
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · rw [hc_fin]; have := (Prod.mk.inj h2).1; simpa only [add_zero, hyAt _ _ (coneCoordStart_lt_numCoords G ν)] using this
        · rw [hc_fin]; have := (Prod.mk.inj (Prod.mk.inj h2).2).1; simpa only [hyAt _ _ hc_lt] using this
      | middle m =>
        simp only [hσ, coneCoords, List.length_cons, List.length_nil] at h2 hj
        have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj012 with rfl | rfl | rfl
        · rw [hc_fin]; have := (Prod.mk.inj h2).1; simpa only [add_zero, hyAt _ _ (coneCoordStart_lt_numCoords G ν)] using this
        · rw [hc_fin]; have := (Prod.mk.inj (Prod.mk.inj h2).2).1; simpa only [hyAt _ _ hc_lt] using this
        · rw [hc_fin]; have := (Prod.mk.inj (Prod.mk.inj h2).2).2; simpa only [hyAt _ _ hc_lt] using this
      | back =>
        simp only [hσ, coneCoords, List.length_cons, List.length_nil] at h2 hj
        have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj012 with rfl | rfl | rfl
        · rw [hc_fin]; have := (Prod.mk.inj h2).1; simpa only [add_zero, hyAt _ _ (coneCoordStart_lt_numCoords G ν)] using this
        · rw [hc_fin]; have := (Prod.mk.inj (Prod.mk.inj h2).2).1; simpa only [hyAt _ _ hc_lt] using this
        · rw [hc_fin]; have := (Prod.mk.inj (Prod.mk.inj h2).2).2; simpa only [hyAt _ _ hc_lt] using this
  · -- Surjectivity of `toProd` onto `piFinset domOrd ×ˢ piFinset domCone`
    intro oc hoc
    obtain ⟨ho, hc⟩ := Finset.mem_product.mp hoc
    have ho' := Fintype.mem_piFinset.mp ho
    have hc' := Fintype.mem_piFinset.mp hc
    let y : Fin G.numCoords → ℤ := fun c =>
      if h0 : c.val < G.h₀ then oc.1 ⟨c.val, h0⟩
      else
        let hpart := (numCoords_partition G c).resolve_left h0
        let ν := Classical.choose hpart
        let j := Classical.choose (Classical.choose_spec hpart)
        if j = 0 then (oc.2 ν).1 else if j = 1 then (oc.2 ν).2.1 else (oc.2 ν).2.2
    have hy_ord : ∀ μ : Fin G.h₀, y ⟨μ.val, ordCoord_lt G μ.isLt⟩ = oc.1 μ := fun μ => by
      simp [y, μ.isLt]
    have hy_cone : ∀ (ν : Fin G.σ.length) (j : ℕ) (hj : j < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length),
        y ⟨G.coneCoordStart ν.val + j, coneCoordStart_add_lt G ν.isLt hj⟩ =
          if j = 0 then (oc.2 ν).1 else if j = 1 then (oc.2 ν).2.1 else (oc.2 ν).2.2 := by
      intro ν j hj
      set c : Fin G.numCoords := ⟨G.coneCoordStart ν.val + j, coneCoordStart_add_lt G ν.isLt hj⟩
      have hnot0 : ¬ c.val < G.h₀ := by
        change ¬ (G.coneCoordStart ν.val + j < G.h₀)
        unfold GroupSpec.coneCoordStart; omega
      dsimp only [y]
      rw [dif_neg hnot0]
      set hpart := (numCoords_partition G c).resolve_left hnot0
      set ν' := Classical.choose hpart
      set j' := Classical.choose (Classical.choose_spec hpart)
      have hj'_spec := Classical.choose_spec (Classical.choose_spec hpart)
      obtain ⟨hj'_lt, hEq⟩ := hj'_spec
      have huniq := coneCoordStart_inj G hj'_lt hj (by simpa [c] using hEq.symm)
      have hν' : ν' = ν := huniq.1
      have hj' : j' = j := huniq.2
      change (if j' = 0 then (oc.2 ν').1 else if j' = 1 then (oc.2 ν').2.1 else (oc.2 ν').2.2) = _
      rw [hν', hj']
    have htoProd : toProd y = oc := by
      apply Prod.ext
      · funext μ; exact hy_ord μ
      · funext ν
        dsimp only [toProd]
        have hmemν := hc' ν
        dsimp only [domCone] at hmemν
        cases hσ : G.σ[ν.val]'ν.isLt with
        | front =>
          simp only [hσ] at hmemν ⊢
          have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
          have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
            simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
          rw [hyAt y _ hc0, hyAt y _ hc1]
          have h0 := hy_cone ν 0 (by simp [hσ, coneCoords])
          have h1 := hy_cone ν 1 (by simp [hσ, coneCoords])
          simp only [add_zero, ↓reduceIte, one_ne_zero] at h0 h1
          obtain ⟨lw, _, hlw⟩ := Finset.mem_image.mp hmemν
          rw [h0, h1, ← hlw]
        | middle m =>
          simp only [hσ] at hmemν ⊢
          have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
          have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
            simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
          have hc2 : G.coneCoordStart ν.val + 2 < G.numCoords := by
            simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
          rw [hyAt y _ hc0, hyAt y _ hc1, hyAt y _ hc2]
          have h0 := hy_cone ν 0 (by simp [hσ, coneCoords])
          have h1 := hy_cone ν 1 (by simp [hσ, coneCoords])
          have h2 := hy_cone ν 2 (by simp [hσ, coneCoords])
          simp only [add_zero, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
          rw [h0, h1, h2]
        | back =>
          simp only [hσ] at hmemν ⊢
          have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
          have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
            simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
          have hc2 : G.coneCoordStart ν.val + 2 < G.numCoords := by
            simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
          rw [hyAt y _ hc0, hyAt y _ hc1, hyAt y _ hc2]
          have h0 := hy_cone ν 0 (by simp [hσ, coneCoords])
          have h1 := hy_cone ν 1 (by simp [hσ, coneCoords])
          have h2 := hy_cone ν 2 (by simp [hσ, coneCoords])
          simp only [add_zero, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
          rw [h0, h1, h2]
    refine ⟨y, ?_, htoProd⟩
    rw [hmem_Ω]
    refine ⟨fun μ => by rw [hy_ord μ]; exact (Finset.mem_filter.mp (ho' μ)).2, fun ν => ?_⟩
    have hmemν := hc' ν
    dsimp only [domCone] at hmemν
    cases hσ : G.σ[ν.val]'ν.isLt with
    | front =>
      simp only [hσ] at hmemν ⊢
      obtain ⟨lw, hlw_mem, hlw_eq⟩ := Finset.mem_image.mp hmemν
      obtain ⟨_, hdeg, hk0, href⟩ := Finset.mem_filter.mp hlw_mem
      have h0 := hy_cone ν 0 (by simp [hσ, coneCoords])
      have h1 := hy_cone ν 1 (by simp [hσ, coneCoords])
      simp only [add_zero, ↓reduceIte, one_ne_zero, ← hlw_eq] at h0 h1
      have htri : coneTripleOfY G y ν = (lw.1, 0, lw.2 - (G.b_cone.getD ν.val 1 : ℤ) * lw.1) := by
        rw [coneTripleOfY_front G y ν hσ, h0, h1]
        have hl : (2 * lw.1 - 1 + 1) / 2 = lw.1 := by omega
        rw [hl]
      rw [htri]
      refine ⟨?_, hdeg, hk0, href⟩
      rw [h0]; exact ⟨lw.1 - 1, by omega⟩
    | middle m =>
      simp only [hσ] at hmemν ⊢
      obtain ⟨_, hbet, hcd⟩ := Finset.mem_filter.mp hmemν
      have h0 := hy_cone ν 0 (by simp [hσ, coneCoords])
      have h1 := hy_cone ν 1 (by simp [hσ, coneCoords])
      have h2 := hy_cone ν 2 (by simp [hσ, coneCoords])
      simp only [add_zero, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
      have htri : coneTripleOfY G y ν = oc.2 ν := by
        rw [coneTripleOfY_middle G y ν hσ, h0, h1, h2]
      rw [htri]; exact ⟨hbet, hcd⟩
    | back =>
      simp only [hσ] at hmemν ⊢
      obtain ⟨_, hbck, hcd⟩ := Finset.mem_filter.mp hmemν
      have h0 := hy_cone ν 0 (by simp [hσ, coneCoords])
      have h1 := hy_cone ν 1 (by simp [hσ, coneCoords])
      have h2 := hy_cone ν 2 (by simp [hσ, coneCoords])
      simp only [add_zero, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
      have htri : coneTripleOfY G y ν = oc.2 ν := by
        rw [coneTripleOfY_back G y ν hσ, h0, h1, h2]
      rw [htri]; exact ⟨hbck, hcd⟩
  · -- Pointwise summand agreement on `Ω`!
    intro y hy
    have hT := (hmem_Ω y).mp hy
    have hodd_all : ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true → Odd (y c) := by
      intro c hf
      rcases numCoords_partition G c with h0 | ⟨ν, j, hj, hcEq⟩
      · exfalso
        have hget : G.coords[c.val]'c.isLt = ⟨G.g, false⟩ := by
          unfold GroupSpec.coords
          erw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        rw [hget] at hf; simp at hf
      · have hinfo := coords_at_cone G ν.isLt hj
        have hc_fin : c = ⟨G.coneCoordStart ν.val + j, coneCoordStart_add_lt G ν.isLt hj⟩ := Fin.ext hcEq
        have hf' : ((coneCoords G.g (G.σ[ν.val]'ν.isLt))[j]'hj).isFrontL = true := by
          rw [hc_fin] at hf
          rwa [hinfo] at hf
        cases hσ : G.σ[ν.val]'ν.isLt with
        | front =>
          simp only [hσ, coneCoords, List.length_cons, List.length_nil] at hj hf'
          have hj0 : j = 0 := by
            have hj01 : j = 0 ∨ j = 1 := by omega
            rcases hj01 with rfl | rfl
            · rfl
            · simp at hf'
          subst hj0
          have hcn := hT.2 ν
          simp only [hσ] at hcn
          simpa [hc_fin] using hcn.1
        | middle m =>
          simp only [hσ, coneCoords, List.length_cons, List.length_nil] at hj hf'
          have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hj012 with rfl | rfl | rfl <;> simp at hf'
        | back =>
          simp only [hσ, coneCoords, List.length_cons, List.length_nil] at hj hf'
          have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hj012 with rfl | rfl | rfl <;> simp at hf'
    dsimp only [F, toProd]
    rw [if_pos hodd_all]
    congr 1
    refine Finset.prod_congr rfl fun ν _ => ?_
    cases hσ : G.σ[ν.val]'ν.isLt with
    | front =>
      have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
      have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
        simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
      rw [coneTripleOfY_front G y ν hσ]
      simp only [hyAt y _ hc0, hyAt y _ hc1, add_zero]
      split_ifs <;> simp
    | middle m =>
      have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
      have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
        simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
      have hc2 : G.coneCoordStart ν.val + 2 < G.numCoords := by
        simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
      rw [coneTripleOfY_middle G y ν hσ]
      simp only [hyAt y _ hc0, hyAt y _ hc1, hyAt y _ hc2]
    | back =>
      have hc0 : G.coneCoordStart ν.val < G.numCoords := coneCoordStart_lt_numCoords G ν
      have hc1 : G.coneCoordStart ν.val + 1 < G.numCoords := by
        simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 1) (by simp [hσ, coneCoords])
      have hc2 : G.coneCoordStart ν.val + 2 < G.numCoords := by
        simpa [hσ, coneCoords] using coneCoordStart_add_lt G ν.isLt (j := 2) (by simp [hσ, coneCoords])
      rw [coneTripleOfY_back G y ν hσ]
      simp only [hyAt y _ hc0, hyAt y _ hc1, hyAt y _ hc2]

end MultiFactorCleared

end Sqrt12.SphereGroupBridge

#print axioms Sqrt12.SphereGroupBridge.computedClearedShellWeights
#print axioms Sqrt12.SphereGroupBridge.groupQuadTables_weight_eq_lifted
#print axioms Sqrt12.SphereGroupBridge.groupQuadSupport_sum_eq_shell_repDomain
#print axioms Sqrt12.SphereGroupBridge.group_cleared_tate_sum_eq
