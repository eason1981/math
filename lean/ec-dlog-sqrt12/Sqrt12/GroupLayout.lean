import Sqrt12.QuadFormBuild
import Sqrt12.ShellWeightPT
import Sqrt12.TateSphereBridge
import Mathlib.Tactic

/-!
# Group Coordinate Layout, Quadratic Tables, `PosDef`/Mass Bounds, & Sign Separation (`GroupLayout`)

Constructs the exact integer variable layout `Fin dim → ℤ`, quadratic constraint tables
(`groupQuadTables`), affine interval constraints (`groupAffIntervals`), and linear sign form
(`groupSignAff`) for one `(chain_step, slope_choice σ, sign_choice τ)` group of Theorem 1.2:
1. **Variable layout (`GroupSpec`, `CoordInfo`, `groupDim`):**
   - `0 .. k₀ - 1`: sphere digits `x_0, ..., x_{k₀ - 1}`
   - `k₀ .. k₀ + numCoords - 1`: top variables `z_top(c)`
   - `k₀ + numCoords .. dim - 1`: redundant base-`B` (`B = A^2 + 1`) digit pairs `(v_{c,t}, w_{c,t})`
     where for `.front` coordinates `L_ν` at `t = 0`, the slot holds the parity-substitution
     variable `z'_ν` and `v_eff = 1 + 2 * z'_ν - (∑_{t=1}^{g-1} v_{c,t} + z_top(c))`.
2. **Quadratic tables (`groupQuadTables`):**
   - Sphere table `∑ x_i^2 = J_sh` (when `k₀ > 0`)
   - `2 * g` level tables using `ShellWeightPT.computeShellWeights A h_t` reduced mod `M₀`
   - Top-ball table `∑ z_top(c)^2 ≤ V_top` (when `numCoords > 0`)
3. **Perfect-square coercivity (`tri_square_lower_bound`, `groupPotential_lowerBound`,
   `groupPotential_quad_lowerBound`, `groupQuad_box_bound`):**
   Proves `tables_nonneg_real`, `potential_posDef`, `mass_summable`, `mass_bound`, and `quad_box`
   simultaneously via the exact identity
   `2g(2g+1)(u - s)^2 + (2g+1)s^2 - 2g u^2 = (2g u - (2g+1)s)^2 ≥ 0`!
4. **Affine intervals & sign separation (`groupAffIntervals`, `sign_separation_sum_eq`):**
   Constructs the `h₁` affine intervals for `(σ, τ)` and proves exact telescoping to
   `∏ ν, (if σ ν = .front then ind(k_ν ≥ 0) else sectorIndicator K B g (σ ν) ν_ν k_ν)`.
-/

namespace Sqrt12.GroupLayout

open Finset BigOperators Matrix
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.ShellWeightPT Sqrt12.TateSphereBridge
open Sqrt12.ModularShell ECIdentity.Sector

/-! ## Section 1: Group Specification & Variable Indexing -/

/-- Specification of one `(chain_step, slope_choice)` group's combinatorial parameters. -/
structure GroupSpec where
  k₀ : ℕ
  J_sh : ℕ
  h₀ : ℕ
  h₁ : ℕ
  g : ℕ
  A : ℕ
  K_deg : ℕ
  V_top : ℕ
  σ : List (SectorChoice g)
  b_cone : List ℕ
  deriving DecidableEq

/-- Base `B = A^2 + 1`. -/
def GroupSpec.B (G : GroupSpec) : ℕ := G.A ^ 2 + 1

/-- Metadata for one represented integer coordinate (`l_μ`, `L_ν`, `w_ν`, `l_ν`, `ν_ν`, or `k_ν`). -/
structure CoordInfo where
  levels : ℕ
  isFrontL : Bool
  deriving DecidableEq

/-- Coordinates contributed by one cone factor with slope choice `sc`. -/
def coneCoords (g : ℕ) (sc : SectorChoice g) : List CoordInfo :=
  match sc with
  | .front => [⟨g, true⟩, ⟨2 * g, false⟩]
  | .middle j => [⟨g, false⟩, ⟨j.val, false⟩, ⟨2 * g - j.val, false⟩]
  | .back => [⟨g, false⟩, ⟨g, false⟩, ⟨g, false⟩]

/-- Complete ordered list of represented integer coordinates for `G`:
first `h₀` ordinary theta coordinates `l_μ`, then the cone coordinates for each `sc ∈ G.σ`. -/
def GroupSpec.coords (G : GroupSpec) : List CoordInfo :=
  List.replicate G.h₀ ⟨G.g, false⟩ ++ G.σ.flatMap (coneCoords G.g)

def GroupSpec.numCoords (G : GroupSpec) : ℕ := G.coords.length

/-- Offset in the digit-pair array for coordinate `c < numCoords`. -/
def GroupSpec.digitPairOffset (G : GroupSpec) (c : ℕ) : ℕ :=
  ((G.coords.take c).map CoordInfo.levels).sum

/-- Total number of `(coord, level)` digit pairs across all coordinates. -/
def GroupSpec.totalDigitPairs (G : GroupSpec) : ℕ :=
  (G.coords.map CoordInfo.levels).sum

/-- Total integer lattice dimension `dim` for `G`. -/
def GroupSpec.dim (G : GroupSpec) : ℕ :=
  G.k₀ + G.numCoords + 2 * G.totalDigitPairs

/-- Variable index of sphere coordinate `x_i` (`i < k₀`). -/
def GroupSpec.sphereVar (i : ℕ) : ℕ := i

/-- Variable index of top variable `z_top(c)` (`c < numCoords`). -/
def GroupSpec.topVar (G : GroupSpec) (c : ℕ) : ℕ := G.k₀ + c

/-- Variable index of `v_{c, t}` (or `z'_ν` if `c.isFrontL` and `t = 0`). -/
def GroupSpec.digitVVar (G : GroupSpec) (c t : ℕ) : ℕ :=
  G.k₀ + G.numCoords + 2 * (G.digitPairOffset c + t)

/-- Variable index of `w_{c, t}`. -/
def GroupSpec.digitWVar (G : GroupSpec) (c t : ℕ) : ℕ :=
  G.k₀ + G.numCoords + 2 * (G.digitPairOffset c + t) + 1

theorem GroupSpec.digitPairOffset_add_lt (G : GroupSpec) {c t : ℕ}
    (hc : c < G.numCoords) (ht : t < (G.coords[c]'hc).levels) :
    G.digitPairOffset c + t < G.totalDigitPairs := by
  unfold GroupSpec.digitPairOffset GroupSpec.totalDigitPairs
  have hsplit : G.coords = G.coords.take c ++ (G.coords[c]'hc :: G.coords.drop (c + 1)) := by
    rw [← List.drop_eq_getElem_cons hc, List.take_append_drop]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem GroupSpec.digitPairOffset_mono (G : GroupSpec) {c₁ c₂ : ℕ}
    (hc₁ : c₁ < G.numCoords) (hlt : c₁ < c₂) :
    G.digitPairOffset c₁ + (G.coords[c₁]'hc₁).levels ≤ G.digitPairOffset c₂ := by
  unfold GroupSpec.digitPairOffset
  have htake : G.coords.take c₂ =
      G.coords.take c₁ ++ (G.coords[c₁]'hc₁ :: (G.coords.drop (c₁ + 1)).take (c₂ - (c₁ + 1))) := by
    have h1 : G.coords.take (c₁ + 1) = G.coords.take c₁ ++ [G.coords[c₁]'hc₁] :=
      List.take_succ_eq_append_getElem hc₁
    have h2 : c₁ + 1 ≤ c₂ := by omega
    have h3 : G.coords.take c₂ = G.coords.take (c₁ + 1) ++ (G.coords.drop (c₁ + 1)).take (c₂ - (c₁ + 1)) := by
      have := List.take_add (l := G.coords) (i := c₁ + 1) (j := c₂ - (c₁ + 1))
      rwa [Nat.add_sub_cancel' h2] at this
    rw [h3, h1, List.append_assoc, List.singleton_append]
  rw [htake]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem GroupSpec.sphereVar_lt (G : GroupSpec) {i : ℕ} (hi : i < G.k₀) :
    GroupSpec.sphereVar i < G.dim := by
  unfold GroupSpec.sphereVar GroupSpec.dim; omega

theorem GroupSpec.topVar_lt (G : GroupSpec) {c : ℕ} (hc : c < G.numCoords) :
    G.topVar c < G.dim := by
  unfold GroupSpec.topVar GroupSpec.dim; omega

theorem GroupSpec.digitVVar_lt (G : GroupSpec) {c t : ℕ}
    (hc : c < G.numCoords) (ht : t < (G.coords[c]'hc).levels) :
    G.digitVVar c t < G.dim := by
  have := G.digitPairOffset_add_lt hc ht
  unfold GroupSpec.digitVVar GroupSpec.dim; omega

theorem GroupSpec.digitWVar_lt (G : GroupSpec) {c t : ℕ}
    (hc : c < G.numCoords) (ht : t < (G.coords[c]'hc).levels) :
    G.digitWVar c t < G.dim := by
  have := G.digitPairOffset_add_lt hc ht
  unfold GroupSpec.digitWVar GroupSpec.dim; omega

/-- Every coordinate `i < G.dim` belongs to EXACTLY one of the four disjoint blocks:
`sphere`, `top`, `digitV`, or `digitW`! -/
theorem GroupSpec.var_partition (G : GroupSpec) (idx : Fin G.dim) :
    (idx.val < G.k₀) ∨
    (∃ c, ∃ (_ : c < G.numCoords), idx.val = G.topVar c) ∨
    (∃ c, ∃ (hc : c < G.numCoords), ∃ t, ∃ (_ : t < (G.coords[c]'hc).levels),
      idx.val = G.digitVVar c t ∨ idx.val = G.digitWVar c t) := by
  by_cases h1 : idx.val < G.k₀
  · exact Or.inl h1
  · by_cases h2 : idx.val < G.k₀ + G.numCoords
    · exact Or.inr (Or.inl ⟨idx.val - G.k₀, by omega, by unfold GroupSpec.topVar; omega⟩)
    · right; right
      have hrem : idx.val - (G.k₀ + G.numCoords) < 2 * G.totalDigitPairs := by
        have := idx.isLt; unfold GroupSpec.dim at this; omega
      set p := (idx.val - (G.k₀ + G.numCoords)) / 2
      have hp : p < G.totalDigitPairs := by omega
      -- Find unique `c < numCoords` with `digitPairOffset c ≤ p < digitPairOffset c + levels c`
      suffices ∃ c, ∃ (hc : c < G.numCoords),
          G.digitPairOffset c ≤ p ∧ p < G.digitPairOffset c + (G.coords[c]'hc).levels by
        obtain ⟨c, hc, hlo, hhi⟩ := this
        refine ⟨c, hc, p - G.digitPairOffset c, by omega, ?_⟩
        unfold GroupSpec.digitVVar GroupSpec.digitWVar
        by_cases hev : (idx.val - (G.k₀ + G.numCoords)) % 2 = 0
        · left; omega
        · right; omega
      -- Induction over `c` from `0` to `numCoords`:
      have hex : ∀ k ≤ G.numCoords, p < ((G.coords.take k).map CoordInfo.levels).sum →
          ∃ c, ∃ (hc : c < G.numCoords),
            G.digitPairOffset c ≤ p ∧ p < G.digitPairOffset c + (G.coords[c]'hc).levels := by
        intro k hk hpk
        induction k with
        | zero => simp at hpk
        | succ k ih =>
          have hklt : k < G.numCoords := by omega
          have htake : G.coords.take (k + 1) = G.coords.take k ++ [G.coords[k]'hklt] :=
            List.take_succ_eq_append_getElem hklt
          rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hpk
          by_cases hlt : p < ((G.coords.take k).map CoordInfo.levels).sum
          · exact ih (by omega) hlt
          · exact ⟨k, hklt, by unfold GroupSpec.digitPairOffset; omega,
              by unfold GroupSpec.digitPairOffset; omega⟩
      exact hex G.numCoords le_rfl (by simpa [GroupSpec.numCoords, GroupSpec.totalDigitPairs] using hp)

theorem GroupSpec.totalDigitPairs_eq (G : GroupSpec) :
    G.totalDigitPairs = (G.h₀ + 3 * G.σ.length) * G.g := by
  unfold GroupSpec.totalDigitPairs GroupSpec.coords
  rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hflat : ∀ l : List (SectorChoice G.g),
      ((l.flatMap (coneCoords G.g)).map CoordInfo.levels).sum = 3 * l.length * G.g := by
    intro l
    induction l with
    | nil => simp
    | cons sc rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons, ih]
      cases sc with
      | front => simp [coneCoords]; ring
      | middle j =>
        have hj : j.val ≤ 2 * G.g := by have := j.isLt; omega
        simp only [coneCoords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have h3 : G.g + j.val + (2 * G.g - j.val) = 3 * G.g := by omega
        linarith
      | back => simp [coneCoords]; ring
  rw [hflat]
  ring

theorem GroupSpec.numCoords_le (G : GroupSpec) :
    G.numCoords ≤ G.h₀ + 3 * G.σ.length := by
  unfold GroupSpec.numCoords GroupSpec.coords
  rw [List.length_append, List.length_replicate]
  have hlen : ∀ l : List (SectorChoice G.g), (l.flatMap (coneCoords G.g)).length ≤ 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons sc rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hsc : (coneCoords G.g sc).length ≤ 3 := by cases sc <;> simp [coneCoords]
      omega
  have := hlen G.σ; omega

theorem GroupSpec.dim_le (G : GroupSpec) :
    G.dim ≤ G.k₀ + (G.h₀ + 3 * G.σ.length) * (2 * G.g + 1) := by
  have h1 := G.numCoords_le
  have h2 := G.totalDigitPairs_eq
  unfold GroupSpec.dim
  nlinarith

/-! ## Section 2: Effective Digits, Assembled Coordinates, and Quadratic Tables -/

/-- Effective `v`-digit affine form at coordinate `c`, level `t`:
- If `(coords[c]).isFrontL` and `t = 0`:
  `1 + 2 * z'_ν - (∑_{t'=1}^{levels-1} v_{c,t'} + z_top(c))` (parity substitution!)
- Otherwise: the plain variable `v_{c, t}`! -/
def GroupSpec.effVAff (G : GroupSpec) (c t : ℕ) : AffForm :=
  match G.coords[c]? with
  | some info =>
    if info.isFrontL ∧ t = 0 then
      let base : AffForm := affAdd G.dim (affConst G.dim 1)
        (affScale G.dim 2 (affVar G.dim (G.digitVVar c 0)))
      let subTop : AffForm := affSub G.dim base (affVar G.dim (G.topVar c))
      (List.range (info.levels - 1)).foldl (fun acc j =>
        affSub G.dim acc (affVar G.dim (G.digitVVar c (j + 1)))) subTop
    else
      affVar G.dim (G.digitVVar c t)
  | none => affZero G.dim

/-- Effective `v`-digit evaluation over `ℝ` (using `Fin (info.levels - 1)` for clean bounds). -/
theorem GroupSpec.effVAff_front0_evalR_fin (G : GroupSpec) {c : ℕ} (hc : c < G.numCoords)
    (hfront : (G.coords[c]'hc).isFrontL = true) (hlev : 1 ≤ (G.coords[c]'hc).levels)
    (x : Fin G.dim → ℝ) :
    (G.effVAff c 0).evalR G.dim x =
      1 + 2 * x ⟨G.digitVVar c 0, G.digitVVar_lt hc (by omega)⟩ -
        x ⟨G.topVar c, G.topVar_lt hc⟩ -
        ∑ j : Fin ((G.coords[c]'hc).levels - 1),
          x ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by omega)⟩ := by
  unfold GroupSpec.effVAff
  rw [List.getElem?_eq_getElem hc]
  simp only [hfront, and_self, ↓reduceIte]
  set info := G.coords[c]'hc
  have hinfo : info.levels = (G.coords[c]'hc).levels := rfl
  have hfold : ∀ m (hm : m ≤ info.levels - 1) (init : AffForm),
      ((List.range m).foldl (fun acc j =>
        affSub G.dim acc (affVar G.dim (G.digitVVar c (j + 1)))) init).evalR G.dim x =
      init.evalR G.dim x -
        ∑ j : Fin m, x ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ := by
    intro m hm init
    induction m generalizing init with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        affSub_evalR, ih (by omega) init, Fin.sum_univ_castSucc]
      have hvar : (affVar G.dim (G.digitVVar c (m + 1))).evalR G.dim x =
          x ⟨G.digitVVar c (m + 1), G.digitVVar_lt hc (by omega)⟩ :=
        affVar_evalR G.dim ⟨G.digitVVar c (m + 1), G.digitVVar_lt hc (by omega)⟩ x
      rw [hvar]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  rw [hfold (info.levels - 1) le_rfl]
  rw [affSub_evalR, affAdd_evalR, affConst_evalR, affScale_evalR,
    affVar_evalR G.dim ⟨G.digitVVar c 0, G.digitVVar_lt hc (by omega)⟩ x,
    affVar_evalR G.dim ⟨G.topVar c, G.topVar_lt hc⟩ x]
  push_cast; ring

theorem GroupSpec.effVAff_plain_evalR (G : GroupSpec) {c t : ℕ} (hc : c < G.numCoords)
    (ht : t < (G.coords[c]'hc).levels)
    (hnot : ¬ ((G.coords[c]'hc).isFrontL = true ∧ t = 0))
    (x : Fin G.dim → ℝ) :
    (G.effVAff c t).evalR G.dim x = x ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩ := by
  unfold GroupSpec.effVAff
  rw [List.getElem?_eq_getElem hc]
  simp only [hnot, ↓reduceIte]
  exact affVar_evalR G.dim ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩ x

/-- Effective `w`-digit affine form at coordinate `c`, level `t`. -/
def GroupSpec.effWAff (G : GroupSpec) (c t : ℕ) : AffForm :=
  affVar G.dim (G.digitWVar c t)

/-- Assembled integer coordinate `y_c(z) = ∑_{t < levels} B^t (v_{c,t} + A * w_{c,t}) + B^levels * z_top(c)`
as an exact `AffForm`! -/
def GroupSpec.coordAff (G : GroupSpec) (c : ℕ) : AffForm :=
  match G.coords[c]? with
  | some info =>
    let Bz : ℤ := (G.B : ℤ)
    let Az : ℤ := (G.A : ℤ)
    let topTerm := affScale G.dim (Bz ^ info.levels) (affVar G.dim (G.topVar c))
    (List.range info.levels).foldl (fun acc t =>
      let digit := affAdd G.dim (G.effVAff c t) (affScale G.dim Az (G.effWAff c t))
      affAdd G.dim acc (affScale G.dim (Bz ^ t) digit)) topTerm
  | none => affZero G.dim

/-- For a `.front` coordinate `L_ν` (where `A` is even and `B` is odd),
`l_ν = (L_ν + 1) / 2` is ALSO an exact integral `AffForm`! -/
def GroupSpec.frontLAff (G : GroupSpec) (c : ℕ) : AffForm :=
  match G.coords[c]? with
  | some info =>
    let Bz : ℤ := (G.B : ℤ)
    let Ahalf : ℤ := ((G.A / 2 : ℕ) : ℤ)
    -- `l_ν = 1 + z'_ν + (A/2)*w_{c,0} + ∑_{t=1}^{levels-1} (((B^t - 1)/2)*v_{c,t} + B^t*(A/2)*w_{c,t})
    --         + ((B^levels - 1)/2)*z_top(c)`
    let init :=
      affAdd G.dim
        (affAdd G.dim (affConst G.dim 1) (affVar G.dim (G.digitVVar c 0)))
        (affAdd G.dim
          (affScale G.dim Ahalf (G.effWAff c 0))
          (affScale G.dim ((Bz ^ info.levels - 1) / 2) (affVar G.dim (G.topVar c))))
    (List.range (info.levels - 1)).foldl (fun acc j =>
      let t := j + 1
      let term := affAdd G.dim
        (affScale G.dim ((Bz ^ t - 1) / 2) (affVar G.dim (G.digitVVar c t)))
        (affScale G.dim (Bz ^ t * Ahalf) (G.effWAff c t))
      affAdd G.dim acc term) init
  | none => affZero G.dim

/-- Exact parity identity: when `Even G.A` and `1 ≤ info.levels`,
`2 * (G.frontLAff c).evalZ G.dim z - 1 = (G.coordAff c).evalZ G.dim z`! -/
theorem GroupSpec.frontLAff_spec (G : GroupSpec) (hA : Even G.A) {c : ℕ}
    (hc : c < G.numCoords) (hfront : (G.coords[c]'hc).isFrontL = true)
    (hlev : 1 ≤ (G.coords[c]'hc).levels) (z : Fin G.dim → ℤ) :
    2 * (G.frontLAff c).evalZ G.dim z - 1 = (G.coordAff c).evalZ G.dim z := by
  have hBodd : Odd G.B := by
    unfold GroupSpec.B
    exact (hA.pow_of_ne_zero (by decide)).add_odd odd_one
  have hBpow_even : ∀ t : ℕ, 2 * (((G.B : ℤ) ^ t - 1) / 2) = (G.B : ℤ) ^ t - 1 := by
    intro t
    have ho : Odd (G.B ^ t) := hBodd.pow
    obtain ⟨m, hm⟩ := ho
    have hcast : (G.B : ℤ) ^ t = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
    omega
  have hA_even : 2 * (((G.A / 2 : ℕ) : ℤ)) = (G.A : ℤ) := by
    obtain ⟨k, hk⟩ := hA; omega
  set info := G.coords[c]'hc
  have hinfo : info.levels = (G.coords[c]'hc).levels := rfl
  -- Evaluate `coordAff` and `frontLAff` via their `List.range` folds
  unfold GroupSpec.frontLAff GroupSpec.coordAff
  rw [List.getElem?_eq_getElem hc]
  dsimp only
  have hfold_coord : ∀ m (hm : m ≤ info.levels) (init : AffForm),
      ((List.range m).foldl (fun acc t =>
        affAdd G.dim acc (affScale G.dim ((G.B : ℤ) ^ t)
          (affAdd G.dim (G.effVAff c t) (affScale G.dim (G.A : ℤ) (G.effWAff c t))))) init).evalZ G.dim z =
      init.evalZ G.dim z +
        ∑ t : Fin m, (G.B : ℤ) ^ t.val *
          ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z) := by
    intro m hm init
    induction m generalizing init with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        affAdd_evalZ, affScale_evalZ, affAdd_evalZ, affScale_evalZ, ih (by omega) init,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  have hfold_front : ∀ m (hm : m ≤ info.levels - 1) (init : AffForm),
      ((List.range m).foldl (fun acc j =>
        affAdd G.dim acc (affAdd G.dim
          (affScale G.dim (((G.B : ℤ) ^ (j + 1) - 1) / 2) (affVar G.dim (G.digitVVar c (j + 1))))
          (affScale G.dim ((G.B : ℤ) ^ (j + 1) * ((G.A / 2 : ℕ) : ℤ)) (G.effWAff c (j + 1))))) init).evalZ G.dim z =
      init.evalZ G.dim z +
        ∑ j : Fin m,
          ((((G.B : ℤ) ^ (j.val + 1) - 1) / 2) * z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ +
           ((G.B : ℤ) ^ (j.val + 1) * ((G.A / 2 : ℕ) : ℤ)) *
             z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩) := by
    intro m hm init
    induction m generalizing init with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        affAdd_evalZ, affAdd_evalZ, affScale_evalZ, affScale_evalZ,
        affVar_evalZ G.dim ⟨G.digitVVar c (m + 1), G.digitVVar_lt hc (by omega)⟩ z,
        effWAff, affVar_evalZ G.dim ⟨G.digitWVar c (m + 1), G.digitWVar_lt hc (by omega)⟩ z,
        ih (by omega) init, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; ring
  rw [hfold_coord info.levels le_rfl, hfold_front (info.levels - 1) le_rfl]
  -- Split `Fin info.levels` into `0` and `Fin (info.levels - 1)`!
  obtain ⟨m, hm⟩ : ∃ m, info.levels = m + 1 := ⟨info.levels - 1, by omega⟩
  have hsub1 : info.levels - 1 = m := by omega
  have hsum_split : (∑ t : Fin info.levels, (G.B : ℤ) ^ t.val *
      ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z)) =
      ((G.effVAff c 0).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c 0).evalZ G.dim z) +
      ∑ j : Fin (info.levels - 1), (G.B : ℤ) ^ (j.val + 1) *
        (z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ +
         (G.A : ℤ) * z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩) := by
    have heq : (∑ t : Fin info.levels, (G.B : ℤ) ^ t.val *
        ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z)) =
        ∑ t : Fin (m + 1), (G.B : ℤ) ^ t.val *
          ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z) := by
      refine Finset.sum_equiv (finCongr hm) (by simp) (fun t _ => by simp)
    rw [heq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    congr 1
    refine Finset.sum_equiv (finCongr hsub1.symm) (by simp) fun j _ => ?_
    have hnot : ¬ ((G.coords[c]'hc).isFrontL = true ∧ j.val + 1 = 0) := by omega
    have hv : (G.effVAff c (j.val + 1)).evalZ G.dim z =
        z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ := by
      have hr := G.effVAff_plain_evalR hc (by have := j.isLt; omega) hnot (fun i => (z i : ℝ))
      rw [AffForm.evalR_int] at hr
      exact_mod_cast hr
    have hw : (G.effWAff c (j.val + 1)).evalZ G.dim z =
        z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩ :=
      affVar_evalZ G.dim ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩ z
    simp only [finCongr_apply, Fin.val_cast, hv, hw]
  rw [hsum_split]
  have hv0 : (G.effVAff c 0).evalZ G.dim z =
      1 + 2 * z ⟨G.digitVVar c 0, G.digitVVar_lt hc (by omega)⟩ -
        z ⟨G.topVar c, G.topVar_lt hc⟩ -
        ∑ j : Fin (info.levels - 1),
          z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ := by
    have hr := G.effVAff_front0_evalR_fin hc hfront hlev (fun i => (z i : ℝ))
    rw [AffForm.evalR_int] at hr
    exact_mod_cast hr
  rw [hv0]
  simp only [affAdd_evalZ, affConst_evalZ, affScale_evalZ, effWAff,
    affVar_evalZ G.dim ⟨G.digitVVar c 0, G.digitVVar_lt hc (by omega)⟩ z,
    affVar_evalZ G.dim ⟨G.digitWVar c 0, G.digitWVar_lt hc (by omega)⟩ z,
    affVar_evalZ G.dim ⟨G.topVar c, G.topVar_lt hc⟩ z]
  have hsum_mul : 2 * (∑ j : Fin (info.levels - 1),
      ((((G.B : ℤ) ^ (j.val + 1) - 1) / 2) * z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ +
       ((G.B : ℤ) ^ (j.val + 1) * ((G.A / 2 : ℕ) : ℤ)) *
         z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩)) =
      (∑ j : Fin (info.levels - 1), (G.B : ℤ) ^ (j.val + 1) *
        (z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ +
         (G.A : ℤ) * z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩)) -
      (∑ j : Fin (info.levels - 1), z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb := hBpow_even (j.val + 1)
    have h1 : 2 * (((G.B : ℤ) ^ (j.val + 1) - 1) / 2) * z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ =
        ((G.B : ℤ) ^ (j.val + 1) - 1) * z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by have := j.isLt; omega)⟩ := by
      rw [hb]
    have h2 : 2 * (((G.A / 2 : ℕ) : ℤ)) * ((G.B : ℤ) ^ (j.val + 1) *
        z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩) =
        (G.A : ℤ) * ((G.B : ℤ) ^ (j.val + 1) *
          z ⟨G.digitWVar c (j.val + 1), G.digitWVar_lt hc (by have := j.isLt; omega)⟩) := by
      rw [hA_even]
    linarith [h1, h2]
  have htop_ev := hBpow_even info.levels
  have htop_mul : 2 * (((G.B : ℤ) ^ info.levels - 1) / 2) * z ⟨G.topVar c, G.topVar_lt hc⟩ =
      ((G.B : ℤ) ^ info.levels - 1) * z ⟨G.topVar c, G.topVar_lt hc⟩ := by rw [htop_ev]
  have hw0_mul : 2 * ((G.A / 2 : ℕ) : ℤ) * z ⟨G.digitWVar c 0, G.digitWVar_lt hc (by omega)⟩ =
      (G.A : ℤ) * z ⟨G.digitWVar c 0, G.digitWVar_lt hc (by omega)⟩ := by rw [hA_even]
  have hB0 : (G.B : ℤ) ^ info.levels * z ⟨G.topVar c, G.topVar_lt hc⟩ - z ⟨G.topVar c, G.topVar_lt hc⟩ =
      ((G.B : ℤ) ^ info.levels - 1) * z ⟨G.topVar c, G.topVar_lt hc⟩ := by ring
  linarith [hsum_mul, htop_mul, hw0_mul, hB0]

/-! ### Quadratic Constraint Tables (`groupQuadTables`) -/

/-- Sphere shell quadratic table: `∑_{i < k₀} x_i^2 = J_sh` with indicator weights `[0, ..., 0, 1]`. -/
def GroupSpec.sphereTable (G : GroupSpec) : QuadTableData :=
  let qf := quadSum G.dim ((List.range G.k₀).map fun i => affSqToQuad G.dim (affVar G.dim i))
  let wts := List.ofFn fun u : Fin (G.J_sh + 1) => if u.val = G.J_sh then (1 : ℤ) else 0
  ⟨qf, G.J_sh, wts⟩

/-- Active coordinate indices at digit level `t < 2 * g`. -/
def GroupSpec.activeAtLevel (G : GroupSpec) (t : ℕ) : List ℕ :=
  (List.range G.numCoords).filter fun c =>
    match G.coords[c]? with
    | some info => decide (t < info.levels)
    | none => false

/-- Level-`t` shell quadratic table using `ShellWeightPT.computeShellWeights G.A h_t` reduced mod `M₀`. -/
def GroupSpec.levelTable (G : GroupSpec) (M₀ : ℕ) (t : ℕ) : QuadTableData :=
  let act := G.activeAtLevel t
  let h := act.length
  let qf := quadSum G.dim (act.flatMap fun c =>
    [affSqToQuad G.dim (G.effVAff c t), affSqToQuad G.dim (G.effWAff c t)])
  let H := ModularShell.shellCutoff G.A h
  let rawWts := (ShellWeightPT.computeShellWeights G.A h).2
  let wts := rawWts.map fun w => w % (M₀ : ℤ)
  ⟨qf, H, wts⟩

/-- Top-ball quadratic table: `∑_{c < numCoords} z_top(c)^2 ≤ V_top` with all-1 weights. -/
def GroupSpec.topBallTable (G : GroupSpec) : QuadTableData :=
  let qf := quadSum G.dim ((List.range G.numCoords).map fun c =>
    affSqToQuad G.dim (affVar G.dim (G.topVar c)))
  ⟨qf, G.V_top, List.replicate (G.V_top + 1) 1⟩

/-- Complete list of quadratic tables for `G`: sphere table + `2 * g` level tables + top-ball table. -/
def GroupSpec.quadTables (G : GroupSpec) (M₀ : ℕ) : List QuadTableData :=
  [G.sphereTable] ++ ((List.range (2 * G.g)).map (G.levelTable M₀)) ++ [G.topBallTable]

theorem GroupSpec.quadTables_length (G : GroupSpec) (M₀ : ℕ) :
    (G.quadTables M₀).length = 2 * G.g + 2 := by
  simp [GroupSpec.quadTables]

theorem GroupSpec.quadTables_nonempty (G : GroupSpec) (M₀ : ℕ) :
    1 ≤ (G.quadTables M₀).length := by
  rw [G.quadTables_length]; omega

theorem GroupSpec.quadTables_weights_len (G : GroupSpec) (M₀ : ℕ) :
    ∀ t ∈ G.quadTables M₀, t.weights.length = t.cutoff + 1 := by
  intro t ht
  unfold GroupSpec.quadTables at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ht
  rcases ht with (rfl | ⟨lev, _, rfl⟩) | rfl
  · simp [GroupSpec.sphereTable]
  · simp [GroupSpec.levelTable, ShellWeightPT.computeShellWeights_length]
  · simp [GroupSpec.topBallTable]

theorem GroupSpec.quadTables_weights_bound (G : GroupSpec) {M₀ : ℕ} (hM : 1 ≤ M₀) :
    ∀ t ∈ G.quadTables M₀, ∀ w ∈ t.weights, |w| ≤ (M₀ : ℤ) := by
  intro t ht w hw
  unfold GroupSpec.quadTables at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ht
  rcases ht with (rfl | ⟨lev, _, rfl⟩) | rfl
  · simp only [GroupSpec.sphereTable, List.mem_ofFn] at hw
    obtain ⟨u, rfl⟩ := hw
    split_ifs
    · simp; omega
    · simp
  · simp only [GroupSpec.levelTable, List.mem_map] at hw
    obtain ⟨raw, _, rfl⟩ := hw
    have hM0 : (0 : ℤ) < (M₀ : ℤ) := by omega
    have hnn := Int.emod_nonneg raw hM0.ne'
    have hlt := Int.emod_lt_of_pos raw hM0
    rw [abs_of_nonneg hnn]
    omega
  · simp only [GroupSpec.topBallTable, List.mem_replicate] at hw
    rw [hw.2]; simp; omega

theorem GroupSpec.quadTables_nonneg_real (G : GroupSpec) (M₀ : ℕ) :
    ∀ t ∈ G.quadTables M₀, ∀ x : Fin G.dim → ℝ, 0 ≤ t.qForm.evalR G.dim x := by
  have hsum_nn : ∀ (qs : List QuadFormData) (x : Fin G.dim → ℝ),
      (∀ q ∈ qs, 0 ≤ q.evalR G.dim x) → 0 ≤ (quadSum G.dim qs).evalR G.dim x := by
    intro qs x hq
    rw [quadSum_evalR]
    exact List.sum_nonneg fun r hr => by
      rw [List.mem_map] at hr
      obtain ⟨q, hqm, rfl⟩ := hr
      exact hq q hqm
  intro t ht x
  unfold GroupSpec.quadTables at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ht
  rcases ht with (rfl | ⟨lev, _, rfl⟩) | rfl
  · refine hsum_nn _ x fun q hq => ?_
    rw [List.mem_map] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact affSqToQuad_evalR_nonneg _ _ _
  · refine hsum_nn _ x fun q hq => ?_
    rw [List.mem_flatMap] at hq
    obtain ⟨c, _, hqm⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl <;> exact affSqToQuad_evalR_nonneg _ _ _
  · refine hsum_nn _ x fun q hq => ?_
    rw [List.mem_map] at hq
    obtain ⟨c, _, rfl⟩ := hq
    exact affSqToQuad_evalR_nonneg _ _ _

/-! ## Section 3: Exact Perfect-Square Coercivity (`PosDef`, `mass_bound`, `quad_box`) -/

/-- **Elementary Perfect-Square Identity** (`(2m u - (2m+1) s)^2 ≥ 0`):
for any `m : ℕ` (`m ≥ 1`), `u : ℝ`, and `a : Fin m → ℝ`:
`(u - ∑ j, a j)^2 + ∑ j, (a j)^2 ≥ (1 / (2 * m + 1)) * u^2 + (1 / 2) * ∑ j, (a j)^2`! -/
theorem tri_square_lower_bound {m : ℕ} (u : ℝ) (a : Fin m → ℝ) :
    (1 / (2 * (m : ℝ) + 1)) * u ^ 2 + (1 / 2) * ∑ j : Fin m, (a j) ^ 2 ≤
      (u - ∑ j : Fin m, a j) ^ 2 + ∑ j : Fin m, (a j) ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hcs : (∑ j : Fin m, a j) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, (a j) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ => (1 : ℝ)) a
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] using h
    set s : ℝ := ∑ j : Fin m, a j
    set Q : ℝ := ∑ j : Fin m, (a j) ^ 2
    have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    -- Clear denominator `2 * m * (2 * m + 1) > 0`:
    -- `2m(2m+1)((u-s)^2 + (1/2)Q) - 2m u^2 ≥ 2m(2m+1)(u-s)^2 + (2m+1) s^2 - 2m u^2 = (2m u - (2m+1) s)^2 ≥ 0`!
    have hsq : 0 ≤ (2 * (m : ℝ) * u - (2 * (m : ℝ) + 1) * s) ^ 2 := sq_nonneg _
    have hstep1 : 2 * (m : ℝ) * u ^ 2 ≤
        2 * (m : ℝ) * (2 * (m : ℝ) + 1) * (u - s) ^ 2 + (2 * (m : ℝ) + 1) * s ^ 2 := by
      linarith [hsq]
    have hstep2 : (2 * (m : ℝ) + 1) * s ^ 2 ≤ (2 * (m : ℝ) + 1) * ((m : ℝ) * Q) :=
      mul_le_mul_of_nonneg_left hcs hden.le
    have hstep3 : 2 * (m : ℝ) * u ^ 2 ≤
        2 * (m : ℝ) * (2 * (m : ℝ) + 1) * ((u - s) ^ 2 + (1 / 2) * Q) := by
      nlinarith [hstep1, hstep2]
    have hstep4 : u ^ 2 ≤ (2 * (m : ℝ) + 1) * ((u - s) ^ 2 + (1 / 2) * Q) := by
      have : 0 < 2 * (m : ℝ) := by positivity
      nlinarith
    have hstep5 : (1 / (2 * (m : ℝ) + 1)) * u ^ 2 ≤ (u - s) ^ 2 + (1 / 2) * Q := by
      rw [one_div, inv_mul_le_iff₀ hden]; exact hstep4
    linarith

/-- Maximum `cutoff + 1` across all tables in `G.quadTables M₀` (at least `1`). -/
def GroupSpec.maxCutoffPlusOne (G : GroupSpec) (M₀ : ℕ) : ℕ :=
  ((G.quadTables M₀).map fun t => t.cutoff + 1).foldl max 1

theorem GroupSpec.cutoff_plus_one_le_max (G : GroupSpec) (M₀ : ℕ) {t : QuadTableData}
    (ht : t ∈ G.quadTables M₀) :
    t.cutoff + 1 ≤ G.maxCutoffPlusOne M₀ := by
  unfold GroupSpec.maxCutoffPlusOne
  have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init ∧ ∀ a ∈ l, a ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (max init x)
      refine ⟨(le_max_left _ _).trans h1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact h2 a hmem
  exact (hfold _ 1).2 (t.cutoff + 1) (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem GroupSpec.maxCutoffPlusOne_pos (G : GroupSpec) (M₀ : ℕ) :
    1 ≤ G.maxCutoffPlusOne M₀ := by
  unfold GroupSpec.maxCutoffPlusOne
  have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons x rest ih => intro init; exact (le_max_left _ _).trans (ih _)
  exact hfold _ 1

/-- Shift vector for the separable lower bound: `-1/2` at each `.front` `z'_ν` slot, `0` elsewhere! -/
noncomputable def GroupSpec.shiftVec (G : GroupSpec) (idx : Fin G.dim) : ℝ :=
  if ∃ c, ∃ (hc : c < G.numCoords), (G.coords[c]'hc).isFrontL = true ∧
      1 ≤ (G.coords[c]'hc).levels ∧ idx.val = G.digitVVar c 0
  then -((1 : ℝ) / 2) else 0

/-- **Sum-of-squares coercivity**: sum of all table `qForm.evalR` dominates
`(1 / (2 * G.g + 1)) * ∑ i : Fin G.dim, (x i - G.shiftVec i)^2`!
Requires `1 ≤ G.g` (so every `.front` coordinate has `levels = G.g ≥ 1` and all coordinates
have `levels ≤ 2 * G.g`). -/
theorem GroupSpec.sum_qForms_lowerBound (G : GroupSpec) (M₀ : ℕ) (hg : 1 ≤ G.g)
    (x : Fin G.dim → ℝ) :
    (1 / (2 * (G.g : ℝ) + 1)) * ∑ i : Fin G.dim, (x i - G.shiftVec i) ^ 2 ≤
      ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x).sum := by
  -- Every coordinate `c` has `levels ≤ 2 * G.g`, and if `isFrontL` then `levels = G.g ≥ 1`!
  have hlevels_le : ∀ c (hc : c < G.numCoords), (G.coords[c]'hc).levels ≤ 2 * G.g := by
    intro c hc
    have hmem : G.coords[c]'hc ∈ G.coords := List.getElem_mem hc
    generalize G.coords[c]'hc = info at hmem ⊢
    unfold GroupSpec.coords at hmem
    rw [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨sc, _, hsc⟩
    · dsimp only; omega
    · cases sc with
      | front =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl <;> (dsimp only; omega)
      | middle j =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl | rfl <;> (dsimp only; have := j.isLt; omega)
      | back =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl | rfl <;> (dsimp only; omega)
  have hfront_lev : ∀ c (hc : c < G.numCoords), (G.coords[c]'hc).isFrontL = true →
      (G.coords[c]'hc).levels = G.g := by
    intro c hc hfr
    have hmem : G.coords[c]'hc ∈ G.coords := List.getElem_mem hc
    generalize G.coords[c]'hc = info at hmem hfr ⊢
    unfold GroupSpec.coords at hmem
    rw [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
    rcases hmem with ⟨_, rfl⟩ | ⟨sc, _, hsc⟩
    · simp at hfr
    · cases sc with
      | front =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl
        · rfl
        · simp at hfr
      | middle j =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl | rfl <;> simp at hfr
      | back =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with rfl | rfl | rfl <;> simp at hfr
  -- Express RHS as exact sum over sphere vars + top vars + all `(c, t)` pairs of `effV^2 + effW^2`!
  have hrhs_eq : ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x).sum =
      (∑ i : Fin G.k₀, (x ⟨i.val, G.sphereVar_lt i.isLt⟩) ^ 2) +
      (∑ c : Fin G.numCoords,
        ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
         ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
           (((G.effVAff c.val t.val).evalR G.dim x) ^ 2 +
            (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2))) := by
    unfold GroupSpec.quadTables
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, List.map_map]
    -- 1. Sphere table:
    have hsph : G.sphereTable.qForm.evalR G.dim x =
        ∑ i : Fin G.k₀, (x ⟨i.val, G.sphereVar_lt i.isLt⟩) ^ 2 := by
      unfold GroupSpec.sphereTable
      rw [quadSum_evalR, List.map_map]
      have hrange : ∀ m (hm : m ≤ G.k₀),
          ((List.range m).map (fun i => (affSqToQuad G.dim (affVar G.dim i)).evalR G.dim x)).sum =
            ∑ i : Fin m, (x ⟨i.val, G.sphereVar_lt (by omega)⟩) ^ 2 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih (by omega), Fin.sum_univ_castSucc, affSqToQuad_evalR,
            affVar_evalR G.dim ⟨m, G.sphereVar_lt (by omega)⟩ x]
          rfl
      exact hrange G.k₀ le_rfl
    -- 2. Top-ball table:
    have htop : G.topBallTable.qForm.evalR G.dim x =
        ∑ c : Fin G.numCoords, (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 := by
      unfold GroupSpec.topBallTable
      rw [quadSum_evalR, List.map_map]
      have hrange : ∀ m (hm : m ≤ G.numCoords),
          ((List.range m).map (fun c => (affSqToQuad G.dim (affVar G.dim (G.topVar c))).evalR G.dim x)).sum =
            ∑ c : Fin m, (x ⟨G.topVar c.val, G.topVar_lt (by omega)⟩) ^ 2 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton, ih (by omega), Fin.sum_univ_castSucc, affSqToQuad_evalR,
            affVar_evalR G.dim ⟨G.topVar m, G.topVar_lt (by omega)⟩ x]
          rfl
      exact hrange G.numCoords le_rfl
    -- 3. Level tables summed over `t < 2 * G.g`: swap sum over `t` and `c`!
    have hlev_sum : ((List.range (2 * G.g)).map fun t => (G.levelTable M₀ t).qForm.evalR G.dim x).sum =
        ∑ c : Fin G.numCoords, ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
          (((G.effVAff c.val t.val).evalR G.dim x) ^ 2 +
           (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2) := by
      have h1 : ∀ t < 2 * G.g,
          (G.levelTable M₀ t).qForm.evalR G.dim x =
            ∑ c : Fin G.numCoords,
              if ht : t < (G.coords[c.val]'c.isLt).levels then
                ((G.effVAff c.val t).evalR G.dim x) ^ 2 +
                (x ⟨G.digitWVar c.val t, G.digitWVar_lt c.isLt ht⟩) ^ 2
              else 0 := by
        intro t _
        unfold GroupSpec.levelTable GroupSpec.activeAtLevel
        rw [quadSum_evalR]
        have hflat : ∀ l : List ℕ, (∀ c ∈ l, c < G.numCoords) →
            (((l.filter fun c => match G.coords[c]? with | some info => decide (t < info.levels) | none => false).flatMap
              fun c => [affSqToQuad G.dim (G.effVAff c t), affSqToQuad G.dim (G.effWAff c t)]).map
              fun q => q.evalR G.dim x).sum =
            (l.map fun c =>
              if hc : c < G.numCoords then
                if ht : t < (G.coords[c]'hc).levels then
                  ((G.effVAff c t).evalR G.dim x) ^ 2 +
                  (x ⟨G.digitWVar c t, G.digitWVar_lt hc ht⟩) ^ 2
                else 0
              else 0).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons c rest ih =>
            have hc : c < G.numCoords := hl c List.mem_cons_self
            have hrest : ∀ c' ∈ rest, c' < G.numCoords := fun c' h => hl c' (List.mem_cons_of_mem _ h)
            simp only [List.filter_cons, List.getElem?_eq_getElem hc]
            by_cases ht : t < (G.coords[c]'hc).levels
            · simp only [ht, decide_true, ↓reduceIte, ↓reduceDIte, List.flatMap_cons, List.map_append,
                List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
                add_zero, affSqToQuad_evalR, ih hrest, dif_pos hc]
              rw [GroupSpec.effWAff, affVar_evalR G.dim ⟨G.digitWVar c t, G.digitWVar_lt hc ht⟩ x]
            · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, List.map_cons,
                List.sum_cons, ih hrest, dif_pos hc, zero_add]
        rw [hflat (List.range G.numCoords) (fun _ h => List.mem_range.mp h)]
        have hrange_fin : ∀ m (hm : m ≤ G.numCoords),
            ((List.range m).map fun c =>
              if hc : c < G.numCoords then
                if ht : t < (G.coords[c]'hc).levels then
                  ((G.effVAff c t).evalR G.dim x) ^ 2 +
                  (x ⟨G.digitWVar c t, G.digitWVar_lt hc ht⟩) ^ 2
                else 0
              else 0).sum =
            ∑ c : Fin m,
              if ht : t < (G.coords[c.val]'(lt_of_lt_of_le c.isLt hm)).levels then
                ((G.effVAff c.val t).evalR G.dim x) ^ 2 +
                (x ⟨G.digitWVar c.val t, G.digitWVar_lt (lt_of_lt_of_le c.isLt hm) ht⟩) ^ 2
              else 0 := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ih (by omega), Fin.sum_univ_castSucc, dif_pos (by omega)]
            rfl
        exact hrange_fin G.numCoords le_rfl
      have hsum_t : ((List.range (2 * G.g)).map fun t => (G.levelTable M₀ t).qForm.evalR G.dim x).sum =
          ∑ t : Fin (2 * G.g), ∑ c : Fin G.numCoords,
            if ht : t.val < (G.coords[c.val]'c.isLt).levels then
              ((G.effVAff c.val t.val).evalR G.dim x) ^ 2 +
              (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt ht⟩) ^ 2
            else 0 := by
        have hrange_t : ∀ m (hm : m ≤ 2 * G.g),
            ((List.range m).map fun t => (G.levelTable M₀ t).qForm.evalR G.dim x).sum =
            ∑ t : Fin m, ∑ c : Fin G.numCoords,
              if ht : t.val < (G.coords[c.val]'c.isLt).levels then
                ((G.effVAff c.val t.val).evalR G.dim x) ^ 2 +
                (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt ht⟩) ^ 2
              else 0 := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton, ih (by omega), Fin.sum_univ_castSucc, h1 m (by omega)]
            rfl
        exact hrange_t (2 * G.g) le_rfl
      rw [hsum_t, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcle := hlevels_le c.val c.isLt
      rw [← Finset.sum_subset (Finset.filter_subset (fun t : Fin (2 * G.g) => t.val < (G.coords[c.val]'c.isLt).levels) Finset.univ)]
      · refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_univ _
        · intro t₁ _ t₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro t _
          refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hcle⟩, ?_, Fin.ext rfl⟩
          simp [t.isLt]
        · intro t ht
          have ht' : t.val < (G.coords[c.val]'c.isLt).levels := (Finset.mem_filter.mp ht).2
          rw [dif_pos ht']
      · intro t _ hnot
        rw [Finset.mem_filter] at hnot
        have ht' : ¬ t.val < (G.coords[c.val]'c.isLt).levels := fun h => hnot ⟨Finset.mem_univ t, h⟩
        rw [dif_neg ht']
    rw [hsph, htop]
    simp only [Function.comp_def]
    rw [hlev_sum, Finset.sum_add_distrib]
    ring
  rw [hrhs_eq]
  -- Now lower-bound EACH coordinate block `c : Fin G.numCoords` using `tri_square_lower_bound`!
  have hblock : ∀ c : Fin G.numCoords,
      (1 / (2 * (G.g : ℝ) + 1)) *
        ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ - G.shiftVec ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
         ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
           ((x ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ -
              G.shiftVec ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩) ^ 2 +
            (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩ -
              G.shiftVec ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2)) ≤
      (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
      ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
        (((G.effVAff c.val t.val).evalR G.dim x) ^ 2 +
         (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2) := by
    intro c
    have hinv_le : (1 : ℝ) / (2 * (G.g : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (G.g : ℝ) by exact_mod_cast hg]
    have hinv_le_half : (1 : ℝ) / (2 * (G.g : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (1 : ℝ) ≤ (G.g : ℝ) by exact_mod_cast hg]
    -- `shiftVec` is `0` at `topVar`, `digitWVar`, and any non-(front,0) `digitVVar`!
    have hsh_top : G.shiftVec ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ = 0 := by
      unfold GroupSpec.shiftVec
      rw [if_neg]
      rintro ⟨c', hc', _, _, heq⟩
      dsimp only at heq
      unfold GroupSpec.topVar GroupSpec.digitVVar at heq
      have := c.isLt; omega
    have hsh_w : ∀ t : Fin (G.coords[c.val]'c.isLt).levels,
        G.shiftVec ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩ = 0 := by
      intro t
      unfold GroupSpec.shiftVec
      rw [if_neg]
      rintro ⟨c', hc', _, _, heq⟩
      dsimp only at heq
      unfold GroupSpec.digitWVar GroupSpec.digitVVar at heq
      omega
    have hsh_v_plain : ∀ t : Fin (G.coords[c.val]'c.isLt).levels,
        ¬ ((G.coords[c.val]'c.isLt).isFrontL = true ∧ t.val = 0) →
        G.shiftVec ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ = 0 := by
      intro t hnot
      unfold GroupSpec.shiftVec
      rw [if_neg]
      rintro ⟨c', hc', hfr', hlev', heq⟩
      dsimp only at heq
      unfold GroupSpec.digitVVar at heq
      have hpair : G.digitPairOffset c.val + t.val = G.digitPairOffset c' := by omega
      have hcc' : c.val = c' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := G.digitPairOffset_mono c.isLt hlt; have := t.isLt; omega
        · have := G.digitPairOffset_mono hc' hgt; omega
      subst hcc'
      have ht0 : t.val = 0 := by omega
      exact hnot ⟨hfr', ht0⟩
    by_cases hfr : (G.coords[c.val]'c.isLt).isFrontL = true
    · -- Front `L_ν` coordinate: `levels = G.g ≥ 1`! Apply `tri_square_lower_bound` with `m = G.g`!
      have hlev_eq : (G.coords[c.val]'c.isLt).levels = G.g := hfront_lev c.val c.isLt hfr
      have hlev1 : 1 ≤ (G.coords[c.val]'c.isLt).levels := by omega
      have hsh_v0 : G.shiftVec ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ = -((1 : ℝ) / 2) := by
        unfold GroupSpec.shiftVec
        rw [if_pos ⟨c.val, c.isLt, hfr, hlev1, rfl⟩]
      -- Split `∑ t : Fin levels` into `t = 0` and `j : Fin (levels - 1)`
      have hsplit_sum : ∀ f : Fin (G.coords[c.val]'c.isLt).levels → ℝ,
          ∑ t : Fin (G.coords[c.val]'c.isLt).levels, f t =
            f ⟨0, by omega⟩ + ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1), f ⟨j.val + 1, by have := j.isLt; omega⟩ := by
        intro f
        obtain ⟨m, hm⟩ : ∃ m, (G.coords[c.val]'c.isLt).levels = m + 1 :=
          ⟨(G.coords[c.val]'c.isLt).levels - 1, by omega⟩
        have hsub : (G.coords[c.val]'c.isLt).levels - 1 = m := by omega
        have h1 : (∑ t, f t) = ∑ u : Fin (m + 1), f ⟨u.val, by have := u.isLt; omega⟩ :=
          Finset.sum_equiv (finCongr hm) (by simp) (fun _ _ => rfl)
        rw [h1, Fin.sum_univ_succ]
        congr 1
        refine Finset.sum_equiv (finCongr hsub.symm) (by simp) fun j _ => rfl
      rw [hsplit_sum, hsplit_sum]
      have hsh_w0 := hsh_w ⟨0, by omega⟩
      have hsh_wr : ∀ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
          G.shiftVec ⟨G.digitWVar c.val (j.val + 1), G.digitWVar_lt c.isLt (by have := j.isLt; omega)⟩ = 0 :=
        fun j => hsh_w ⟨j.val + 1, by have := j.isLt; omega⟩
      simp only [hsh_top, hsh_w0, hsh_wr, sub_zero]
      have hv0_eq := G.effVAff_front0_evalR_fin c.isLt hfr hlev1 x
      have hv_rest : ∀ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
          (G.effVAff c.val (j.val + 1)).evalR G.dim x =
            x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩ := fun j =>
        G.effVAff_plain_evalR c.isLt (by omega) (by omega) x
      have hsh_rest : ∀ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
          G.shiftVec ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩ = 0 := fun j =>
        hsh_v_plain ⟨j.val + 1, by omega⟩ (by simp)
      simp only [hv0_eq, hv_rest, hsh_rest, hsh_v0, sub_zero, sub_neg_eq_add]
      -- Build vector `a : Fin G.g → ℝ` containing `z_top(c)` at index `0` and `v_{c, j+1}` at `j.succ`!
      let a : Fin G.g → ℝ := fun idx =>
        if h0 : idx.val = 0 then x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩
        else x ⟨G.digitVVar c.val idx.val, G.digitVVar_lt c.isLt (by omega)⟩
      have ha_sum : (∑ idx : Fin G.g, a idx) =
          x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩ := by
        obtain ⟨m, hm⟩ : ∃ m, G.g = m + 1 := ⟨G.g - 1, by omega⟩
        have hsub : (G.coords[c.val]'c.isLt).levels - 1 = m := by omega
        have h1 : (∑ idx : Fin G.g, a idx) = ∑ idx : Fin (m + 1), a ⟨idx.val, by omega⟩ :=
          Finset.sum_equiv (finCongr hm) (by simp) (fun _ _ => rfl)
        rw [h1, Fin.sum_univ_succ]
        simp only [a, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
        congr 1
        refine Finset.sum_equiv (finCongr hsub.symm) (by simp) fun j _ => rfl
      have ha_sq : (∑ idx : Fin G.g, (a idx) ^ 2) =
          (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) ^ 2 := by
        obtain ⟨m, hm⟩ : ∃ m, G.g = m + 1 := ⟨G.g - 1, by omega⟩
        have hsub : (G.coords[c.val]'c.isLt).levels - 1 = m := by omega
        have h1 : (∑ idx : Fin G.g, (a idx) ^ 2) = ∑ idx : Fin (m + 1), (a ⟨idx.val, by omega⟩) ^ 2 :=
          Finset.sum_equiv (finCongr hm) (by simp) (fun _ _ => rfl)
        rw [h1, Fin.sum_univ_succ]
        simp only [a, Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
        congr 1
        refine Finset.sum_equiv (finCongr hsub.symm) (by simp) fun j _ => rfl
      have htri := tri_square_lower_bound
        (1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩) a
      rw [ha_sum, ha_sq] at htri
      have hfour : (x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ + 1 / 2) ^ 2 ≤
          (1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩) ^ 2 := by
        nlinarith [sq_nonneg (x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ + 1 / 2)]
      have hw_sum : 0 ≤ (x ⟨G.digitWVar c.val 0, G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitWVar c.val (j.val + 1), G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 :=
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsub_eq : 1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ -
          x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ -
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩ =
          1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ -
          (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ +
            ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
              x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) := by ring
      rw [hsub_eq, Finset.sum_add_distrib]
      have hq_nn : 0 ≤ (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) ^ 2 :=
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hpos_inv : (0 : ℝ) < 1 / (2 * (G.g : ℝ) + 1) := by positivity
      have hm1 : (1 / (2 * (G.g : ℝ) + 1)) * (x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ + 1 / 2) ^ 2 ≤
          (1 / (2 * (G.g : ℝ) + 1)) * (1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩) ^ 2 :=
        mul_le_mul_of_nonneg_left hfour hpos_inv.le
      have hm2 : (1 / (2 * (G.g : ℝ) + 1)) * ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) ^ 2) ≤
          (1 / 2) * ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) ^ 2) :=
        mul_le_mul_of_nonneg_right hinv_le_half hq_nn
      have hm3 : (1 / (2 * (G.g : ℝ) + 1)) * ((x ⟨G.digitWVar c.val 0, G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitWVar c.val (j.val + 1), G.digitWVar_lt c.isLt (by omega)⟩) ^ 2) ≤
          (x ⟨G.digitWVar c.val 0, G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 +
          ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
            (x ⟨G.digitWVar c.val (j.val + 1), G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hinv_le hw_sum
        rwa [one_mul] at this
      have htot := add_le_add (add_le_add hm1 hm2) hm3
      have hcomb : (1 / (2 * (G.g : ℝ) + 1)) * (1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩) ^ 2 +
          (1 / 2) * ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
            ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
              (x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) ^ 2) +
          ((x ⟨G.digitWVar c.val 0, G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 +
            ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
              (x ⟨G.digitWVar c.val (j.val + 1), G.digitWVar_lt c.isLt (by omega)⟩) ^ 2) ≤
          (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
            ((1 + 2 * x ⟨G.digitVVar c.val 0, G.digitVVar_lt c.isLt (by omega)⟩ -
              (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ +
                ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
                  x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩)) ^ 2 +
              (x ⟨G.digitWVar c.val 0, G.digitWVar_lt c.isLt (by omega)⟩) ^ 2 +
              (∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
                (x ⟨G.digitVVar c.val (j.val + 1), G.digitVVar_lt c.isLt (by omega)⟩) ^ 2 +
              ∑ j : Fin ((G.coords[c.val]'c.isLt).levels - 1),
                (x ⟨G.digitWVar c.val (j.val + 1), G.digitWVar_lt c.isLt (by omega)⟩) ^ 2)) := by
        linarith [htri]
      linarith [htot, hcomb]
    · -- Non-front coordinate: every `effV` is plain, every `shiftVec` is `0`!
      have hv_all : ∀ t : Fin (G.coords[c.val]'c.isLt).levels,
          (G.effVAff c.val t.val).evalR G.dim x =
            x ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ := fun t =>
        G.effVAff_plain_evalR c.isLt t.isLt (fun h => hfr h.1) x
      have hsh_all : ∀ t : Fin (G.coords[c.val]'c.isLt).levels,
          G.shiftVec ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ = 0 := fun t =>
        hsh_v_plain t (fun h => hfr h.1)
      simp only [hsh_top, hsh_w, hsh_all, hv_all, sub_zero]
      have hnn : 0 ≤ (x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
          ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
            ((x ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩) ^ 2 +
             (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2) :=
        add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith [hinv_le, hnn]
  -- Now relate `∑ i : Fin G.dim, f i` to the 3 disjoint blocks (sphere + top + digits)!
  have hdim_split : ∀ f : Fin G.dim → ℝ,
      (∑ i : Fin G.dim, f i) =
        (∑ i : Fin G.k₀, f ⟨i.val, G.sphereVar_lt i.isLt⟩) +
        (∑ c : Fin G.numCoords,
          (f ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ +
           ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
             (f ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ +
              f ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩))) := by
    intro f
    -- Build explicit equivalence `Fin G.dim ≃ Fin G.k₀ ⊕ (Σ c : Fin G.numCoords, Unit ⊕ (Fin levels × Bool))`
    -- Even simpler: prove by splitting `Fin G.dim` into `Fin G.k₀`, `Fin G.numCoords`, and `Fin (2 * totalDigitPairs)`!
    let S₁ : Finset (Fin G.dim) := Finset.univ.image fun i : Fin G.k₀ => ⟨i.val, G.sphereVar_lt i.isLt⟩
    let S₂ : Finset (Fin G.dim) := Finset.univ.image fun c : Fin G.numCoords => ⟨G.topVar c.val, G.topVar_lt c.isLt⟩
    let S₃ : Finset (Fin G.dim) :=
      (Finset.univ : Finset (Fin G.numCoords)).biUnion fun c =>
        (Finset.univ : Finset (Fin (G.coords[c.val]'c.isLt).levels)).biUnion fun t =>
          {⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩,
           ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩}
    have huniv : (Finset.univ : Finset (Fin G.dim)) = S₁ ∪ (S₂ ∪ S₃) := by
      ext idx
      simp only [Finset.mem_univ, Finset.mem_union, true_iff, S₁, S₂, S₃,
        Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      rcases G.var_partition idx with h1 | ⟨c, hc, h2⟩ | ⟨c, hc, t, ht, h3⟩
      · exact Or.inl ⟨⟨idx.val, h1⟩, trivial, Fin.ext rfl⟩
      · exact Or.inr (Or.inl ⟨⟨c, hc⟩, trivial, Fin.ext h2.symm⟩)
      · rcases h3 with h3 | h3
        · exact Or.inr (Or.inr ⟨⟨c, hc⟩, trivial, ⟨t, ht⟩, trivial, Or.inl (Fin.ext h3)⟩)
        · exact Or.inr (Or.inr ⟨⟨c, hc⟩, trivial, ⟨t, ht⟩, trivial, Or.inr (Fin.ext h3)⟩)
    have hd12 : Disjoint S₁ (S₂ ∪ S₃) := by
      rw [Finset.disjoint_left]
      intro idx h1 h23
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton] at h1 h23
      obtain ⟨i, _, rfl⟩ := h1
      rcases h23 with ⟨c, _, heq⟩ | ⟨c, _, t, _, heq | heq⟩
      · have h := congrArg Fin.val heq; dsimp only at h; unfold GroupSpec.topVar at h; have := i.isLt; omega
      · have h := congrArg Fin.val heq; dsimp only at h; unfold GroupSpec.digitVVar at h; have := i.isLt; omega
      · have h := congrArg Fin.val heq; dsimp only at h; unfold GroupSpec.digitWVar at h; have := i.isLt; omega
    have hd23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro idx h2 h3
      simp only [S₂, S₃, Finset.mem_image, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton] at h2 h3
      obtain ⟨c₁, _, rfl⟩ := h2
      obtain ⟨c₂, _, t, _, heq | heq⟩ := h3
      · have h := congrArg Fin.val heq; dsimp only at h; unfold GroupSpec.topVar GroupSpec.digitVVar at h; have := c₁.isLt; omega
      · have h := congrArg Fin.val heq; dsimp only at h; unfold GroupSpec.topVar GroupSpec.digitWVar at h; have := c₁.isLt; omega
    rw [huniv, Finset.sum_union hd12, Finset.sum_union hd23]
    have hS1 : ∑ idx ∈ S₁, f idx = ∑ i : Fin G.k₀, f ⟨i.val, G.sphereVar_lt i.isLt⟩ :=
      Finset.sum_image fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h)
    have hS2 : ∑ idx ∈ S₂, f idx = ∑ c : Fin G.numCoords, f ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ :=
      Finset.sum_image fun a _ b _ h => Fin.ext (by
        have h' := congrArg Fin.val h; dsimp only at h'; unfold GroupSpec.topVar at h'; omega)
    have hS3 : ∑ idx ∈ S₃, f idx = ∑ c : Fin G.numCoords,
        ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
          (f ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ +
           f ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_pair]
          intro heq
          have h := congrArg Fin.val heq; dsimp only at h; unfold GroupSpec.digitVVar GroupSpec.digitWVar at h; omega
        · intro t₁ _ t₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro idx h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;>
            (have h := congrArg Fin.val heq; dsimp only at h; simp only [GroupSpec.digitVVar, GroupSpec.digitWVar] at h;
             exact hne (Fin.ext (by omega)))
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro idx h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        obtain ⟨t₁, _, h1⟩ := h1
        obtain ⟨t₂, _, h2⟩ := h2
        have hpair : G.digitPairOffset c₁.val + t₁.val = G.digitPairOffset c₂.val + t₂.val := by
          rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;>
            (have h := congrArg Fin.val heq; dsimp only at h; simp only [GroupSpec.digitVVar, GroupSpec.digitWVar] at h; omega)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := G.digitPairOffset_mono c₁.isLt hlt; have := t₁.isLt; omega
        · have := G.digitPairOffset_mono c₂.isLt hgt; have := t₂.isLt; omega
    rw [hS1, hS2, hS3, Finset.sum_add_distrib]
  rw [hdim_split (fun i => (x i - G.shiftVec i) ^ 2), mul_add]
  have hsph_sh : ∀ i : Fin G.k₀, G.shiftVec ⟨i.val, G.sphereVar_lt i.isLt⟩ = 0 := by
    intro i
    unfold GroupSpec.shiftVec
    rw [if_neg]
    rintro ⟨c', _, _, _, heq⟩
    dsimp only at heq
    unfold GroupSpec.digitVVar at heq
    have := i.isLt; omega
  have hsph_le : (1 / (2 * (G.g : ℝ) + 1)) *
      ∑ i : Fin G.k₀, (x ⟨i.val, G.sphereVar_lt i.isLt⟩ - G.shiftVec ⟨i.val, G.sphereVar_lt i.isLt⟩) ^ 2 ≤
      ∑ i : Fin G.k₀, (x ⟨i.val, G.sphereVar_lt i.isLt⟩) ^ 2 := by
    simp only [hsph_sh, sub_zero]
    have hinv_le : (1 : ℝ) / (2 * (G.g : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (G.g : ℝ) by exact_mod_cast hg]
    have hnn : 0 ≤ ∑ i : Fin G.k₀, (x ⟨i.val, G.sphereVar_lt i.isLt⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hcoords_le : (1 / (2 * (G.g : ℝ) + 1)) *
      (∑ c : Fin G.numCoords,
        ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩ - G.shiftVec ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
         ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
           ((x ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩ -
              G.shiftVec ⟨G.digitVVar c.val t.val, G.digitVVar_lt c.isLt t.isLt⟩) ^ 2 +
            (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩ -
              G.shiftVec ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2))) ≤
      ∑ c : Fin G.numCoords,
        ((x ⟨G.topVar c.val, G.topVar_lt c.isLt⟩) ^ 2 +
         ∑ t : Fin (G.coords[c.val]'c.isLt).levels,
           (((G.effVAff c.val t.val).evalR G.dim x) ^ 2 +
            (x ⟨G.digitWVar c.val t.val, G.digitWVar_lt c.isLt t.isLt⟩) ^ 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hblock c
  exact add_le_add hsph_le hcoords_le

/-- **Potential coercivity for `NodeInput`**: for any `inp : NodeInput` with `inp.dim = G.dim`
and `inp.quadTables = G.quadTables M₀` (where `1 ≤ G.g`):
`c_min * ∑ i, (x i - shift i)^2 ≤ inp.potentialR x` with `c_min = 1 / ((2*g + 1) * M_max)`! -/
theorem GroupSpec.potentialR_lowerBound (G : GroupSpec) (M₀ : ℕ) (hg : 1 ≤ G.g)
    (x : Fin G.dim → ℝ) :
    (1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))) *
        ∑ i : Fin G.dim, (x i - G.shiftVec i) ^ 2 ≤
      ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
  have hMpos : (0 : ℝ) < (G.maxCutoffPlusOne M₀ : ℝ) :=
    Nat.cast_pos.mpr (by have := G.maxCutoffPlusOne_pos M₀; omega)
  have hdiv : ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x).sum / (G.maxCutoffPlusOne M₀ : ℝ) ≤
      ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
    have hgen : ∀ l : List QuadTableData,
        (∀ t ∈ l, t ∈ G.quadTables M₀) →
        (l.map fun t => t.qForm.evalR G.dim x).sum / (G.maxCutoffPlusOne M₀ : ℝ) ≤
        (l.map fun t => t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, add_div]
        have ht := hl t List.mem_cons_self
        have hnn := G.quadTables_nonneg_real M₀ t ht x
        have hle : ((t.cutoff + 1 : ℕ) : ℝ) ≤ (G.maxCutoffPlusOne M₀ : ℝ) := by
          exact_mod_cast G.cutoff_plus_one_le_max M₀ ht
        have hpos_t : (0 : ℝ) < ((t.cutoff + 1 : ℕ) : ℝ) := by positivity
        have h1 : t.qForm.evalR G.dim x / (G.maxCutoffPlusOne M₀ : ℝ) ≤
            t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hnn hpos_t hle
        exact add_le_add h1 (ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))
    exact hgen (G.quadTables M₀) (fun _ h => h)
  have hsum := G.sum_qForms_lowerBound M₀ hg x
  have hstep := div_le_div_of_nonneg_right hsum hMpos.le
  have h1 : (1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))) *
      ∑ i : Fin G.dim, (x i - G.shiftVec i) ^ 2 =
      (1 / (2 * (G.g : ℝ) + 1) * ∑ i : Fin G.dim, (x i - G.shiftVec i) ^ 2) /
        (G.maxCutoffPlusOne M₀ : ℝ) := by field_simp
  rw [h1]
  exact hstep.trans hdiv

/-- **Homogeneous quadratic coercivity** (gives `PosDef` immediately via `potential_posDef_of_lowerBound`!):
for any `x : Fin G.dim → ℝ`:
`(1 / ((2*g + 1) * M_max)) * ∑ i, (x i)^2 ≤ (potentialR x + potentialR (-x)) / 2 - potentialR 0`! -/
theorem GroupSpec.potentialR_quad_lowerBound (G : GroupSpec) (M₀ : ℕ) (hg : 1 ≤ G.g)
    (x : Fin G.dim → ℝ) :
    (1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))) * ∑ i : Fin G.dim, (x i) ^ 2 ≤
      (((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum +
       ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim (-x) / ((t.cutoff + 1 : ℕ) : ℝ)).sum) / 2 -
       ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
  -- Notice: for EVERY affine form `a`, `((a(x))^2 + (a(-x))^2)/2 - (a(0))^2 = (a(x) - a(0))^2`!
  -- And for a quadratic form `q`, `((q(x) + q(-x))/2 - q(0))` is its PURE quadratic part!
  -- Even simpler: scaling `x` by `t > 0` and letting `t → ∞`, OR direct parallelogram law:
  -- Wait: for any quadratic `Q(x) = q_2(x) + q_1(x) + q_0`,
  -- `(Q(t*x) + Q(-t*x))/2 - Q(0) = t^2 * ((Q(x) + Q(-x))/2 - Q(0))`!
  -- Taking `t > 0` large gives `c * ∑ (x_i - s_i/t)^2 ≤ quad_part(x) + Q(0)/t^2`;
  -- let `t → ∞` (or just check `∀ t > 0` by `Tendsto` / `le_of_forall_pos_le_add`)!
  set P : (Fin G.dim → ℝ) → ℝ := fun y =>
    ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim y / ((t.cutoff + 1 : ℕ) : ℝ)).sum
  set c : ℝ := 1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))
  have hc : 0 < c := by
    have := G.maxCutoffPlusOne_pos M₀
    dsimp only [c]; positivity
  -- Homogeneity of `(P(t•x) + P(-t•x))/2 - P(0) = t^2 * ((P(x) + P(-x))/2 - P(0))`
  have hhom : ∀ (r : ℝ),
      (P (fun i => r * x i) + P (fun i => -(r * x i))) / 2 - P 0 =
        r ^ 2 * ((P x + P (-x)) / 2 - P 0) := by
    intro r
    have hq : ∀ (q : QuadFormData),
        (q.evalR G.dim (fun i => r * x i) + q.evalR G.dim (fun i => -(r * x i))) / 2 - q.evalR G.dim 0 =
          r ^ 2 * ((q.evalR G.dim x + q.evalR G.dim (-x)) / 2 - q.evalR G.dim 0) := by
      intro q
      unfold QuadFormData.evalR
      simp only [Pi.neg_apply, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
        zero_add, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
      have hfactor : (∑ i : Fin G.dim, ∑ j : Fin G.dim, (r * x i) * ((q.matQ G.dim i j : ℚ) : ℝ) * (r * x j)) =
          r ^ 2 * ∑ i : Fin G.dim, ∑ j : Fin G.dim, x i * ((q.matQ G.dim i j : ℚ) : ℝ) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]; ring
    have hlist : ∀ l : List QuadTableData,
        ((l.map fun t => t.qForm.evalR G.dim (fun i => r * x i) / ((t.cutoff + 1 : ℕ) : ℝ)).sum +
         (l.map fun t => t.qForm.evalR G.dim (fun i => -(r * x i)) / ((t.cutoff + 1 : ℕ) : ℝ)).sum) / 2 -
         (l.map fun t => t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ)).sum =
        r ^ 2 * (((l.map fun t => t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum +
         (l.map fun t => t.qForm.evalR G.dim (-x) / ((t.cutoff + 1 : ℕ) : ℝ)).sum) / 2 -
         (l.map fun t => t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ)).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hqt := hq t.qForm
        have hdiv : ((t.qForm.evalR G.dim (fun i => r * x i) / ((t.cutoff + 1 : ℕ) : ℝ) +
            t.qForm.evalR G.dim (fun i => -(r * x i)) / ((t.cutoff + 1 : ℕ) : ℝ)) / 2 -
            t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ)) =
            r ^ 2 * ((t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ) +
              t.qForm.evalR G.dim (-x) / ((t.cutoff + 1 : ℕ) : ℝ)) / 2 -
              t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ)) := by
          have h1 : (t.qForm.evalR G.dim (fun i => r * x i) / ((t.cutoff + 1 : ℕ) : ℝ) +
              t.qForm.evalR G.dim (fun i => -(r * x i)) / ((t.cutoff + 1 : ℕ) : ℝ)) / 2 -
              t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ) =
              ((t.qForm.evalR G.dim (fun i => r * x i) + t.qForm.evalR G.dim (fun i => -(r * x i))) / 2 -
                t.qForm.evalR G.dim 0) / ((t.cutoff + 1 : ℕ) : ℝ) := by ring
          have h2 : (t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ) +
              t.qForm.evalR G.dim (-x) / ((t.cutoff + 1 : ℕ) : ℝ)) / 2 -
              t.qForm.evalR G.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ) =
              ((t.qForm.evalR G.dim x + t.qForm.evalR G.dim (-x)) / 2 -
                t.qForm.evalR G.dim 0) / ((t.cutoff + 1 : ℕ) : ℝ) := by ring
          rw [h1, h2, hqt]; ring
        linarith
    exact hlist (G.quadTables M₀)
  -- For any `r > 0`:
  -- `c * ∑ (r*x_i)^2 = c * ∑ ((r*x_i - s_i)^2 + (-r*x_i - s_i)^2)/2 - c * ∑ s_i^2 ≤ (P(rx)+P(-rx))/2 = r^2 * Q_part + P(0)`!
  -- Wait: `(a - s)^2 + (-a - s)^2 = 2 * a^2 + 2 * s^2 ≥ 2 * a^2`!
  -- SO `c * r^2 * ∑ x_i^2 ≤ (P(rx) + P(-rx))/2 = r^2 * Q_part + P(0)` for ALL `r > 0`!
  have hfor_r : ∀ r : ℝ, 0 < r →
      c * ∑ i : Fin G.dim, (x i) ^ 2 ≤ ((P x + P (-x)) / 2 - P 0) + P 0 / r ^ 2 := by
    intro r hr
    have h1 := G.potentialR_lowerBound M₀ hg (fun i => r * x i)
    have h2 := G.potentialR_lowerBound M₀ hg (fun i => -(r * x i))
    have havg : c * ∑ i : Fin G.dim, (r * x i) ^ 2 ≤
        (P (fun i => r * x i) + P (fun i => -(r * x i))) / 2 := by
      have hsq_avg : ∑ i : Fin G.dim, (r * x i) ^ 2 ≤
          ((∑ i : Fin G.dim, (r * x i - G.shiftVec i) ^ 2) +
           (∑ i : Fin G.dim, (-(r * x i) - G.shiftVec i) ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        nlinarith [sq_nonneg (G.shiftVec i)]
      have h12 : c * (((∑ i : Fin G.dim, (r * x i - G.shiftVec i) ^ 2) +
          (∑ i : Fin G.dim, (-(r * x i) - G.shiftVec i) ^ 2)) / 2) ≤
          (P (fun i => r * x i) + P (fun i => -(r * x i))) / 2 := by linarith
      exact (mul_le_mul_of_nonneg_left hsq_avg hc.le).trans h12
    have hfac : ∑ i : Fin G.dim, (r * x i) ^ 2 = r ^ 2 * ∑ i : Fin G.dim, (x i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac] at havg
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hdiv := div_le_div_of_nonneg_right havg hr2.le
    have hhh := hhom r
    have heq1 : c * (r ^ 2 * ∑ i : Fin G.dim, (x i) ^ 2) / r ^ 2 = c * ∑ i : Fin G.dim, (x i) ^ 2 := by
      field_simp
    have heq2 : (P (fun i => r * x i) + P (fun i => -(r * x i))) / 2 / r ^ 2 =
        ((P x + P (-x)) / 2 - P 0) + P 0 / r ^ 2 := by
      have : (P (fun i => r * x i) + P (fun i => -(r * x i))) / 2 =
          r ^ 2 * ((P x + P (-x)) / 2 - P 0) + P 0 := by linarith
      rw [this]; field_simp
    rwa [heq1, heq2] at hdiv
  by_contra hlt
  push Not at hlt
  have hlt' : (P x + P (-x)) / 2 - P 0 < c * ∑ i : Fin G.dim, (x i) ^ 2 := hlt
  set δ := c * ∑ i : Fin G.dim, (x i) ^ 2 - ((P x + P (-x)) / 2 - P 0)
  have hδ : 0 < δ := by dsimp only [δ]; linarith [hlt']
  have hP0_nn : 0 ≤ P 0 :=
    List.sum_nonneg fun v hv => by
      rw [List.mem_map] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      exact div_nonneg (G.quadTables_nonneg_real M₀ t ht 0) (by positivity)
  let r : ℝ := Real.sqrt (2 * P 0 / δ) + 1
  have hr_pos : 0 < r := by positivity
  have hr2_gt : 2 * P 0 / δ < r ^ 2 := by
    have hsq : (Real.sqrt (2 * P 0 / δ)) ^ 2 = 2 * P 0 / δ := Real.sq_sqrt (by positivity)
    have h1 : Real.sqrt (2 * P 0 / δ) < r := by dsimp only [r]; linarith
    have : (Real.sqrt (2 * P 0 / δ)) ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide)
    linarith
  have hP0_lt : P 0 / r ^ 2 < δ := by
    rw [div_lt_iff₀ (sq_pos_of_pos hr_pos)]
    have hmul := mul_lt_mul_of_pos_right hr2_gt hδ
    rw [div_mul_cancel₀ _ hδ.ne'] at hmul
    linarith
  have hcontra := hfor_r r hr_pos
  dsimp only [δ] at hP0_lt
  linarith [hcontra, hP0_lt]

/-- Explicit coordinate box bound `groupBoundC` such that every `z` in `inQuadRegion` satisfies
`∀ i : Fin G.dim, |z i| ≤ groupBoundC`! -/
def GroupSpec.boundC (G : GroupSpec) (M₀ : ℕ) : ℕ :=
  Nat.sqrt ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀) + 2

theorem GroupSpec.inQuadRegion_boundC (G : GroupSpec) (M₀ : ℕ) (hg : 1 ≤ G.g)
    (z : Fin G.dim → ℤ)
    (hq : ∀ t ∈ G.quadTables M₀, 0 ≤ t.qForm.evalZ G.dim z ∧ t.qForm.evalZ G.dim z ≤ (t.cutoff : ℤ)) :
    ∀ i : Fin G.dim, |z i| ≤ (G.boundC M₀ : ℤ) := by
  have hpot_le : ((G.quadTables M₀).map fun t =>
      t.qForm.evalR G.dim (fun j => (z j : ℝ)) / ((t.cutoff + 1 : ℕ) : ℝ)).sum ≤ (2 * (G.g : ℝ) + 2) := by
    have hgen : ∀ l : List QuadTableData,
        (∀ t ∈ l, t ∈ G.quadTables M₀) →
        (l.map fun t => t.qForm.evalR G.dim (fun j => (z j : ℝ)) / ((t.cutoff + 1 : ℕ) : ℝ)).sum ≤
          (l.length : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have htz := hq t (hl t List.mem_cons_self)
        have h1 : t.qForm.evalR G.dim (fun j => (z j : ℝ)) / ((t.cutoff + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [QuadFormData.evalR_int, div_le_one (by positivity)]
          have : (t.qForm.evalZ G.dim z : ℝ) ≤ (t.cutoff : ℝ) := by exact_mod_cast htz.2
          rw [Nat.cast_add, Nat.cast_one]; linarith
        have hlen_c : ((rest.length + 1 : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by push_cast; rfl
        rw [hlen_c]
        linarith [h1, ih fun t' ht' => hl t' (List.mem_cons_of_mem _ ht')]
    have := hgen (G.quadTables M₀) (fun _ h => h)
    rw [G.quadTables_length] at this
    exact_mod_cast this
  have hlb := G.potentialR_lowerBound M₀ hg (fun j => (z j : ℝ))
  have hMpos : (0 : ℝ) < (G.maxCutoffPlusOne M₀ : ℝ) :=
    Nat.cast_pos.mpr (by have := G.maxCutoffPlusOne_pos M₀; omega)
  have hden_pos : (0 : ℝ) < (2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ) := by positivity
  intro i
  have hsingle : ((z i : ℝ) - G.shiftVec i) ^ 2 ≤ ∑ j : Fin G.dim, ((z j : ℝ) - G.shiftVec j) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((z j : ℝ) - G.shiftVec j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq_le : ((z i : ℝ) - G.shiftVec i) ^ 2 ≤
      ((2 * (G.g : ℝ) + 1) * (2 * (G.g : ℝ) + 2) * (G.maxCutoffPlusOne M₀ : ℝ)) := by
    have h1 : (1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))) *
        ((z i : ℝ) - G.shiftVec i) ^ 2 ≤ 2 * (G.g : ℝ) + 2 := by
      have := mul_le_mul_of_nonneg_left hsingle (show (0 : ℝ) ≤ 1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ)) by positivity)
      linarith
    rw [one_div, inv_mul_le_iff₀ hden_pos] at h1
    linarith
  have hsh_abs : |G.shiftVec i| ≤ 1 := by
    unfold GroupSpec.shiftVec
    split_ifs <;> norm_num
  set R : ℕ := Nat.sqrt ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀)
  have hR_sq : ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀ : ℝ) < ((R + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : (2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀ < (R + 1) * (R + 1) :=
      Nat.lt_succ_sqrt _
    have : (((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀ : ℕ) : ℝ) <
        (((R + 1) * (R + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have habs_diff : |(z i : ℝ) - G.shiftVec i| ≤ (R + 1 : ℝ) := by
    have h1 : |(z i : ℝ) - G.shiftVec i| ^ 2 < ((R + 1 : ℝ)) ^ 2 := by
      rw [sq_abs]; push_cast at hR_sq; linarith
    have h2 : |(z i : ℝ) - G.shiftVec i| < (R + 1 : ℝ) := by
      nlinarith [abs_nonneg ((z i : ℝ) - G.shiftVec i)]
    exact h2.le
  have habs_z : |(z i : ℝ)| ≤ (R : ℝ) + 2 := by
    have htri := abs_sub_abs_le_abs_sub (z i : ℝ) (G.shiftVec i)
    linarith
  have hcast : ((|z i| : ℤ) : ℝ) ≤ ((G.boundC M₀ : ℕ) : ℝ) := by
    unfold GroupSpec.boundC
    push_cast
    simpa [Int.cast_abs] using habs_z
  exact_mod_cast hcast

/-- Explicit Gaussian mass bound `groupMassBoundB` (`≥ 1`), with `massBits ≤ O(dim * log M_max) ≤ O(n)`. -/
def GroupSpec.massBoundB (G : GroupSpec) (M₀ : ℕ) : ℕ :=
  (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀) ^ G.dim

theorem GroupSpec.massBoundB_pos (G : GroupSpec) (M₀ : ℕ) :
    1 ≤ G.massBoundB M₀ :=
  Nat.one_le_pow _ _ (by omega)

theorem GroupSpec.mass_summable_and_bound (G : GroupSpec) (M₀ : ℕ) (hg : 1 ≤ G.g) :
    let pot : (Fin G.dim → ℝ) → ℝ := fun x =>
      ((G.quadTables M₀).map fun t => t.qForm.evalR G.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum
    Summable (fun z : Fin G.dim → ℤ => Real.exp (-Real.pi * pot (fun i => (z i : ℝ)) / 2)) ∧
    (∑' z : Fin G.dim → ℤ, Real.exp (-Real.pi * pot (fun i => (z i : ℝ)) / 2)) ≤
      (G.massBoundB M₀ : ℝ) := by
  intro pot
  set c : ℝ := 1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))
  have hc : 0 < c := by
    have := G.maxCutoffPlusOne_pos M₀; dsimp only [c]; positivity
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by
    have := Real.pi_gt_three; linarith
  have hlb : ∀ z : Fin G.dim → ℤ,
      ∑ i : Fin G.dim, c * ((z i : ℝ) - G.shiftVec i) ^ 2 ≤
        Real.pi * pot (fun i => (z i : ℝ)) / 2 := by
    intro z
    rw [← Finset.mul_sum]
    have h1 := G.potentialR_lowerBound M₀ hg (fun i => (z i : ℝ))
    have hpot_nn : 0 ≤ pot (fun i => (z i : ℝ)) :=
      List.sum_nonneg fun v hv => by
        rw [List.mem_map] at hv
        obtain ⟨t, ht, rfl⟩ := hv
        exact div_nonneg (G.quadTables_nonneg_real M₀ t ht _) (by positivity)
    have h2 : pot (fun i => (z i : ℝ)) ≤ Real.pi * pot (fun i => (z i : ℝ)) / 2 := by
      have hm : (1 : ℝ) * pot (fun i => (z i : ℝ)) ≤ (Real.pi / 2) * pot (fun i => (z i : ℝ)) :=
        mul_le_mul_of_nonneg_right hpi2 hpot_nn
      linarith
    exact h1.trans h2
  have hres := tsum_exp_neg_multi_le hc G.shiftVec (fun z => Real.pi * pot (fun i => (z i : ℝ)) / 2) hlb
  have hneg : ∀ z : Fin G.dim → ℤ, -(Real.pi * pot (fun i => (z i : ℝ)) / 2) = -Real.pi * pot (fun i => (z i : ℝ)) / 2 := by
    intro z; ring
  simp_rw [hneg] at hres
  refine ⟨hres.1, hres.2.trans ?_⟩
  unfold GroupSpec.massBoundB
  have hbase : 3 + 2 / c = ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ : ℕ) : ℝ) := by
    dsimp only [c]
    have hne : (2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ) ≠ 0 := by
      have := G.maxCutoffPlusOne_pos M₀; positivity
    push_cast
    field_simp
  rw [hbase, Nat.cast_pow]

/-! ## Section 4: Cone Coordinate Indexing, Affine Intervals, & Sign Separation -/

/-- Starting index in `G.coords` of cone factor `ν < G.σ.length`. -/
def GroupSpec.coneCoordStart (G : GroupSpec) (ν : ℕ) : ℕ :=
  G.h₀ + ((G.σ.take ν).map fun sc => (coneCoords G.g sc).length).sum

/-- `AffForm` for `(l_ν, ν_ν, k_ν)` of cone factor `ν < G.σ.length`:
- for `.front`: `l_ν = frontLAff`, `ν_ν = 0`, `k_ν = w_ν - b_ν * l_ν`
- for `.middle j` / `.back`: `l_ν = coordAff c0`, `ν_ν = coordAff (c0+1)`, `k_ν = coordAff (c0+2)`. -/
def GroupSpec.coneTripleAff (G : GroupSpec) (ν : ℕ) : AffForm × AffForm × AffForm :=
  let c0 := G.coneCoordStart ν
  let b : ℤ := (G.b_cone.getD ν 1 : ℤ)
  match G.σ[ν]? with
  | some .front =>
    let lA := G.frontLAff c0
    let wA := G.coordAff (c0 + 1)
    (lA, affZero G.dim, affSub G.dim wA (affScale G.dim b lA))
  | some (.middle _) =>
    (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2))
  | some .back =>
    (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2))
  | none => (affZero G.dim, affZero G.dim, affZero G.dim)

/-- Safe strict upper bound on `|a.evalZ dim z|` over `∀ i, |z i| ≤ C`, plus `1` (so strictly positive!). -/
def affAbsBound (dim C : ℕ) (a : AffForm) : ℕ :=
  a.const.natAbs + C * ((List.range dim).map fun i => (a.coeffs.getD i 0).natAbs).sum + 1

theorem affAbsBound_pos (dim C : ℕ) (a : AffForm) : 0 < affAbsBound dim C a := by
  unfold affAbsBound; omega

theorem affAbsBound_gt (dim C : ℕ) (a : AffForm) {z : Fin dim → ℤ}
    (hz : ∀ i : Fin dim, |z i| ≤ (C : ℤ)) :
    a.evalZ dim z < (affAbsBound dim C a : ℤ) := by
  have h1 : |a.const + ∑ i : Fin dim, a.coeffs.getD i.val 0 * z i| ≤
      |a.const| + |∑ i : Fin dim, a.coeffs.getD i.val 0 * z i| := abs_add_le _ _
  have h2 : |∑ i : Fin dim, a.coeffs.getD i.val 0 * z i| ≤
      ∑ i : Fin dim, |a.coeffs.getD i.val 0 * z i| :=
    Finset.abs_sum_le_sum_abs _ _
  have h3 : ∑ i : Fin dim, |a.coeffs.getD i.val 0 * z i| ≤
      ∑ i : Fin dim, ((a.coeffs.getD i.val 0).natAbs : ℤ) * (C : ℤ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, Int.abs_eq_natAbs]
    exact mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)
  have hrange : ∀ m, (((List.range m).map fun i => (a.coeffs.getD i 0).natAbs).sum : ℤ) =
      ∑ i : Fin m, ((a.coeffs.getD i.val 0).natAbs : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Nat.cast_add, ih, Fin.sum_univ_castSucc]
      rfl
  have h4 : ∑ i : Fin dim, ((a.coeffs.getD i.val 0).natAbs : ℤ) * (C : ℤ) =
      (C : ℤ) * (((List.range dim).map fun i => (a.coeffs.getD i 0).natAbs).sum : ℤ) := by
    rw [← Finset.sum_mul, mul_comm, hrange dim]
  have hc : |a.const| = (a.const.natAbs : ℤ) := Int.abs_eq_natAbs _
  have hle := le_abs_self (a.evalZ dim z)
  unfold AffForm.evalZ at hle ⊢
  unfold affAbsBound
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  linarith [h1, h2, h3, h4, hc, hle]

/-- One affine interval `[0, L_hi)` for cone factor `ν` and sign-separation bit `bit : Bool`!
For `z` in `[-C, C]^dim`, `iv.holds G.dim z` is IDENTICALLY equivalent to the half-line test:
- `.front`: `k_ν ≥ 0`
- `.middle j`, `false`: `B^(2*j) * (2 * k_ν + 1) ≤ 8 * K_deg * ν_ν`
- `.middle j`, `true`: `B^(2*(j+1)) * (2 * k_ν + 1) ≤ 8 * K_deg * ν_ν`
- `.back`, `false`: `B^(2*g) * (2 * k_ν + 1) ≤ 8 * K_deg * ν_ν`
- `.back`, `true`: `k_ν < 0`! -/
def GroupSpec.coneAffInterval (G : GroupSpec) (C : ℕ) (ν : ℕ) (bit : Bool) : AffIntervalData :=
  let (_, nuA, kA) := G.coneTripleAff ν
  let Bz : ℤ := (G.B : ℤ)
  let Kz : ℤ := (G.K_deg : ℤ)
  let twoK1 : AffForm := affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)
  let linExpr : AffForm :=
    match G.σ[ν]? with
    | some .front => kA
    | some (.middle j) =>
      let pow := if bit then Bz ^ (2 * (j.val + 1)) else Bz ^ (2 * j.val)
      affSub G.dim (affScale G.dim (8 * Kz) nuA) (affScale G.dim pow twoK1)
    | some .back =>
      if bit then
        affSub G.dim (affConst G.dim (-1)) kA
      else
        affSub G.dim (affScale G.dim (8 * Kz) nuA) (affScale G.dim (Bz ^ (2 * G.g)) twoK1)
    | none => affConst G.dim 0
  ⟨linExpr.const, linExpr.coeffs, 0, affAbsBound G.dim C linExpr⟩

theorem GroupSpec.coneAffInterval_len_pos (G : GroupSpec) (C ν : ℕ) (bit : Bool) :
    0 < (G.coneAffInterval C ν bit).len :=
  affAbsBound_pos _ _ _

/-- Exact half-line equivalence of `coneAffInterval` on `[-C, C]^dim`! -/
theorem GroupSpec.coneAffInterval_holds_iff (G : GroupSpec) (C : ℕ) {ν : ℕ}
    (hν : ν < G.σ.length) (bit : Bool) {z : Fin G.dim → ℤ}
    (hz : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ)) :
    let (_, nuA, kA) := G.coneTripleAff ν
    let nuV := nuA.evalZ G.dim z
    let kV := kA.evalZ G.dim z
    (G.coneAffInterval C ν bit).holds G.dim z ↔
      match G.σ[ν]'hν with
      | .front => 0 ≤ kV
      | .middle j =>
        if bit then ((G.B : ℤ) ^ (j.val + 1)) ^ 2 * (2 * kV + 1) ≤ 8 * (G.K_deg : ℤ) * nuV
        else ((G.B : ℤ) ^ j.val) ^ 2 * (2 * kV + 1) ≤ 8 * (G.K_deg : ℤ) * nuV
      | .back =>
        if bit then kV < 0
        else ((G.B : ℤ) ^ G.g) ^ 2 * (2 * kV + 1) ≤ 8 * (G.K_deg : ℤ) * nuV := by
  dsimp only
  unfold GroupSpec.coneAffInterval AffIntervalData.holds AffIntervalData.evalZ
  rw [List.getElem?_eq_getElem hν]
  dsimp only
  set lA := (G.coneTripleAff ν).1
  set nuA := (G.coneTripleAff ν).2.1
  set kA := (G.coneTripleAff ν).2.2
  have hgt_helper : ∀ a : AffForm, (0 ≤ a.evalZ G.dim z ∧ a.evalZ G.dim z < 0 + (affAbsBound G.dim C a : ℤ)) ↔
      0 ≤ a.evalZ G.dim z := fun a => by
    have hlt := affAbsBound_gt G.dim C a hz
    constructor
    · exact fun h => h.1
    · intro h0; exact ⟨h0, by omega⟩
  cases hsc : G.σ[ν]'hν with
  | front =>
    simpa [AffForm.evalZ] using hgt_helper kA
  | middle j =>
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h := hgt_helper (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
        (affScale G.dim ((G.B : ℤ) ^ (2 * j.val)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1))))
      change (0 ≤ _ ∧ _ < _) ↔ _
      rw [show (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * j.val)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).const +
          ∑ i : Fin G.dim, (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * j.val)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).coeffs.getD i.val 0 * z i =
          (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * j.val)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).evalZ G.dim z from rfl]
      rw [h, affSub_evalZ, affScale_evalZ, affScale_evalZ, affAdd_evalZ, affScale_evalZ, affConst_evalZ]
      have hpow : ((G.B : ℤ) ^ j.val) ^ 2 = (G.B : ℤ) ^ (2 * j.val) := by rw [← pow_mul, mul_comm]
      rw [hpow]; omega
    · have h := hgt_helper (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
        (affScale G.dim ((G.B : ℤ) ^ (2 * (j.val + 1))) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1))))
      change (0 ≤ _ ∧ _ < _) ↔ _
      rw [show (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * (j.val + 1))) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).const +
          ∑ i : Fin G.dim, (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * (j.val + 1))) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).coeffs.getD i.val 0 * z i =
          (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * (j.val + 1))) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).evalZ G.dim z from rfl]
      rw [h, affSub_evalZ, affScale_evalZ, affScale_evalZ, affAdd_evalZ, affScale_evalZ, affConst_evalZ]
      have hpow : ((G.B : ℤ) ^ (j.val + 1)) ^ 2 = (G.B : ℤ) ^ (2 * (j.val + 1)) := by rw [← pow_mul, mul_comm]
      rw [hpow]; omega
  | back =>
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have h := hgt_helper (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
        (affScale G.dim ((G.B : ℤ) ^ (2 * G.g)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1))))
      change (0 ≤ _ ∧ _ < _) ↔ _
      rw [show (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * G.g)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).const +
          ∑ i : Fin G.dim, (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * G.g)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).coeffs.getD i.val 0 * z i =
          (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * G.g)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))).evalZ G.dim z from rfl]
      rw [h, affSub_evalZ, affScale_evalZ, affScale_evalZ, affAdd_evalZ, affScale_evalZ, affConst_evalZ]
      have hpow : ((G.B : ℤ) ^ G.g) ^ 2 = (G.B : ℤ) ^ (2 * G.g) := by rw [← pow_mul, mul_comm]
      rw [hpow]; omega
    · have h := hgt_helper (affSub G.dim (affConst G.dim (-1)) kA)
      change (0 ≤ _ ∧ _ < _) ↔ _
      rw [show (affSub G.dim (affConst G.dim (-1)) kA).const +
          ∑ i : Fin G.dim, (affSub G.dim (affConst G.dim (-1)) kA).coeffs.getD i.val 0 * z i =
          (affSub G.dim (affConst G.dim (-1)) kA).evalZ G.dim z from rfl]
      rw [h, affSub_evalZ, affConst_evalZ]; omega

/-- List of affine intervals for one sign-separation tuple `τ : Fin G.σ.length → Bool`. -/
def GroupSpec.affIntervals (G : GroupSpec) (C : ℕ) (τ : Fin G.σ.length → Bool) : List AffIntervalData :=
  List.ofFn fun ν : Fin G.σ.length => G.coneAffInterval C ν.val (τ ν)

/-- Valid sign-separation tuples `τ`: for `.front` cones, only `τ ν = false` is used
(since the front sector has only ONE indicator `k_ν ≥ 0`, not a difference of two!). -/
def GroupSpec.validTaus (G : GroupSpec) : Finset (Fin G.σ.length → Bool) :=
  Finset.univ.filter fun τ => ∀ ν : Fin G.σ.length, G.σ[ν.val]'ν.isLt = .front → τ ν = false

/-- Sign of a sign-separation tuple `τ`: `(-1)^{#{ν | τ ν = true}}`. -/
def tauSign {m : ℕ} (τ : Fin m → Bool) : ℤ :=
  ∏ ν : Fin m, if τ ν then (-1 : ℤ) else 1

/-- **Exact Sign-Separation Telescoping Theorem (`sign_separation_sum_eq`)**:
For EVERY `z ∈ [-C, C]^dim`, summing `tauSign τ * (if ∀ iv ∈ affIntervals C τ, iv.holds z then 1 else 0)`
over `τ ∈ G.validTaus` equals the exact product of sector indicators
`∏ ν : Fin G.σ.length, (if sc = .front then ind(k_ν ≥ 0) else sectorIndicator K B g sc ν_ν k_ν)`! -/
theorem GroupSpec.sign_separation_sum_eq (G : GroupSpec) (C : ℕ) {z : Fin G.dim → ℤ}
    (hz : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ)) :
    (∑ τ ∈ G.validTaus,
      tauSign τ * (if ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z then (1 : ℤ) else 0)) =
    ∏ ν : Fin G.σ.length,
      let (_, nuA, kA) := G.coneTripleAff ν.val
      match G.σ[ν.val]'ν.isLt with
      | .front => if 0 ≤ kA.evalZ G.dim z then (1 : ℤ) else 0
      | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc (nuA.evalZ G.dim z) (kA.evalZ G.dim z) := by
  -- Define per-factor signed indicator `f ν b` (0 if `sc = .front` and `b = true`, else `±1_{holds}`)
  let f : Fin G.σ.length → Bool → ℤ := fun ν b =>
    if G.σ[ν.val]'ν.isLt = .front ∧ b = true then 0
    else (if b then (-1 : ℤ) else 1) * (if (G.coneAffInterval C ν.val b).holds G.dim z then 1 else 0)
  have hlhs : (∑ τ ∈ G.validTaus,
      tauSign τ * (if ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z then (1 : ℤ) else 0)) =
      ∑ τ : Fin G.σ.length → Bool, ∏ ν : Fin G.σ.length, f ν (τ ν) := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun τ : Fin G.σ.length → Bool => ∀ ν : Fin G.σ.length, G.σ[ν.val]'ν.isLt = .front → τ ν = false)
      Finset.univ)]
    · refine Finset.sum_congr rfl fun τ hτ => ?_
      have hvalid := (Finset.mem_filter.mp hτ).2
      unfold tauSign
      have hind : (if ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z then (1 : ℤ) else 0) =
          ∏ ν : Fin G.σ.length, if (G.coneAffInterval C ν.val (τ ν)).holds G.dim z then (1 : ℤ) else 0 := by
        by_cases hall : ∀ ν : Fin G.σ.length, (G.coneAffInterval C ν.val (τ ν)).holds G.dim z
        · have h1 : ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z := by
            intro iv hiv; unfold GroupSpec.affIntervals at hiv
            rw [List.mem_ofFn] at hiv; obtain ⟨ν, rfl⟩ := hiv; exact hall ν
          rw [if_pos h1, Finset.prod_eq_one fun ν _ => if_pos (hall ν)]
        · push Not at hall
          obtain ⟨ν₀, hν₀⟩ := hall
          have h1 : ¬ ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z := by
            intro h; exact hν₀ (h _ (List.mem_ofFn.mpr ⟨ν₀, rfl⟩))
          rw [if_neg h1, Finset.prod_eq_zero (Finset.mem_univ ν₀) (if_neg hν₀)]
      rw [hind, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ν _ => ?_
      have hnot : ¬ (G.σ[ν.val]'ν.isLt = .front ∧ τ ν = true) := by
        rintro ⟨hf, ht⟩; have := hvalid ν hf; rw [ht] at this; cases this
      simp [f, hnot]
    · intro τ _ hnot
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      obtain ⟨ν₀, hfr, hne⟩ := hnot (Finset.mem_univ τ)
      have ht : τ ν₀ = true := by cases h : τ ν₀ <;> simp_all
      exact Finset.prod_eq_zero (Finset.mem_univ ν₀) (by simp [f, hfr, ht])
  rw [hlhs, ← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [Fintype.sum_bool]
  have hiff_f := G.coneAffInterval_holds_iff C ν.isLt false hz
  have hiff_t := G.coneAffInterval_holds_iff C ν.isLt true hz
  dsimp only [f]
  cases hsc : G.σ[ν.val]'ν.isLt with
  | front =>
    simp only [true_and, ↓reduceIte, Bool.false_eq_true, and_false, one_mul, zero_add]
    simp only [hsc] at hiff_f
    by_cases hk : 0 ≤ (G.coneTripleAff ν.val).2.2.evalZ G.dim z
    · rw [if_pos (hiff_f.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (hiff_f.mp h)), if_neg hk]
  | middle j =>
    simp only [reduceCtorEq, false_and, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hiff_f hiff_t
    unfold sectorIndicator ECIdentity.Sector.between ECIdentity.Sector.H
    dsimp only
    by_cases h1 : ((G.B : ℤ) ^ j.val) ^ 2 * (2 * (G.coneTripleAff ν.val).2.2.evalZ G.dim z + 1) ≤
        8 * (G.K_deg : ℤ) * (G.coneTripleAff ν.val).2.1.evalZ G.dim z
    · by_cases h2 : ((G.B : ℤ) ^ (j.val + 1)) ^ 2 * (2 * (G.coneTripleAff ν.val).2.2.evalZ G.dim z + 1) ≤
          8 * (G.K_deg : ℤ) * (G.coneTripleAff ν.val).2.1.evalZ G.dim z
      · rw [if_pos (hiff_t.mpr h2), if_pos (hiff_f.mpr h1), if_pos h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 (hiff_t.mp h)), if_pos (hiff_f.mpr h1), if_pos h1, if_neg h2]; ring
    · by_cases h2 : ((G.B : ℤ) ^ (j.val + 1)) ^ 2 * (2 * (G.coneTripleAff ν.val).2.2.evalZ G.dim z + 1) ≤
          8 * (G.K_deg : ℤ) * (G.coneTripleAff ν.val).2.1.evalZ G.dim z
      · rw [if_pos (hiff_t.mpr h2), if_neg (fun h => h1 (hiff_f.mp h)), if_neg h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 (hiff_t.mp h)), if_neg (fun h => h1 (hiff_f.mp h)), if_neg h1, if_neg h2]; ring
  | back =>
    simp only [reduceCtorEq, false_and, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
    simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hiff_f hiff_t
    unfold sectorIndicator ECIdentity.Sector.back ECIdentity.Sector.H ECIdentity.Sector.Hinfty
    dsimp only
    by_cases h1 : ((G.B : ℤ) ^ G.g) ^ 2 * (2 * (G.coneTripleAff ν.val).2.2.evalZ G.dim z + 1) ≤
        8 * (G.K_deg : ℤ) * (G.coneTripleAff ν.val).2.1.evalZ G.dim z
    · by_cases h2 : (G.coneTripleAff ν.val).2.2.evalZ G.dim z < 0
      · rw [if_pos (hiff_t.mpr h2), if_pos (hiff_f.mpr h1), if_pos h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 (hiff_t.mp h)), if_pos (hiff_f.mpr h1), if_pos h1, if_neg h2]; ring
    · by_cases h2 : (G.coneTripleAff ν.val).2.2.evalZ G.dim z < 0
      · rw [if_pos (hiff_t.mpr h2), if_neg (fun h => h1 (hiff_f.mp h)), if_neg h1, if_pos h2]; ring
      · rw [if_neg (fun h => h2 (hiff_t.mp h)), if_neg (fun h => h1 (hiff_f.mp h)), if_neg h1, if_neg h2]; ring

/-- Total linear sign form `∑_μ l_μ + ∑_ν (l_ν + ν_ν) + #{ν | τ ν = true}` as an `AffForm`! -/
def GroupSpec.signAff (G : GroupSpec) (τ : Fin G.σ.length → Bool) : AffForm :=
  let ordSum : AffForm := (List.range G.h₀).foldl (fun acc μ =>
    affAdd G.dim acc (G.coordAff μ)) (affZero G.dim)
  let coneSum : AffForm := (List.finRange G.σ.length).foldl (fun acc ν =>
    let (lA, nuA, _) := G.coneTripleAff ν.val
    let extra := if τ ν then affConst G.dim 1 else affZero G.dim
    affAdd G.dim acc (affAdd G.dim (affAdd G.dim lA nuA) extra)) ordSum
  coneSum

end Sqrt12.GroupLayout

#print axioms Sqrt12.GroupLayout.GroupSpec.frontLAff_spec
#print axioms Sqrt12.GroupLayout.GroupSpec.quadTables_weights_len
#print axioms Sqrt12.GroupLayout.GroupSpec.quadTables_weights_bound
#print axioms Sqrt12.GroupLayout.GroupSpec.quadTables_nonneg_real
#print axioms Sqrt12.GroupLayout.tri_square_lower_bound
#print axioms Sqrt12.GroupLayout.GroupSpec.potentialR_lowerBound
#print axioms Sqrt12.GroupLayout.GroupSpec.potentialR_quad_lowerBound
#print axioms Sqrt12.GroupLayout.GroupSpec.inQuadRegion_boundC
#print axioms Sqrt12.GroupLayout.GroupSpec.mass_summable_and_bound
#print axioms Sqrt12.GroupLayout.GroupSpec.sign_separation_sum_eq
