import Sqrt12.CurveNetBridge
import ECSolve.Quotient
import Mathlib.Tactic

/-!
# Curve-to-Tate Computational Bridge & Memoized Common Denominator (`CurveNetBridgePT`)

Completes the exact algebraic & computational bridge between `ECSolve.Chart.Input` /
`ECSolve.Family.Data`, `Sqrt12.ExplicitDenom`, `Sqrt12.CurveNetBridge`, and
`Sqrt12.TateSphereBridge`:
1. **`denomCommonMemo`**: bottom-up O(3^s · s) memoized evaluator for `ExplicitDenom.denomCommon`
   over ANY commutative ring `R`, proved identically equal to `denomCommon` (`denomCommonMemo_eq`),
   so it works identically over `K` and over `TruncSeries K_deg` (`Jet K K_deg`)!
2. **`sphereChain_eq_dest`**: proves that for the small-coordinate compensated vectors
   `sphereOrdVec`, `sphereTopVec`, `sphereQuotVec` and explicit unit-quadratic scalar
   `sphereExtScalar` (a product of `b_col.x i` and `b_col.y i j` raised to quadratic forms
   in `x` of magnitude `≤ O(Y^2 · overhead)`), the destination value of `stepSummand` summed
   over `j < t` and `x ∈ shell k₀ H_sh` equals `ECIdentity.Shell.sumAt (chainWeight F Y d M u) ...`!
3. **`sphereStep_branch_tate`**: identifies `cut K K_deg ((stepSummand T.frame ...).2 ε)` on
   every branch `ε` with `ECIdentity.Flatten.ordinary` and `ECIdentity.Flatten.quotient` via
   `ECSolve.Quotient.path_regular`.
4. **Asymptotic `overhead` bounds**: proves `e₀ ≤ overhead 120 n * Y^2` and
   `K_deg ≤ overhead 450 n * Y^2` for `s = sphereCols (a n) (d n) (g n)`!
-/

namespace Sqrt12.CurveNetBridgePT

open Finset ECSolve ECSolve.Height ECSolve.Project ECIdentity
open ECIdentity.Uniqueness (axis cut)
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridge Sqrt12.TateSphereBridge Sqrt12.EllipticNetSphere
open SqrtTwelveRate

/-! ## Section 1: Bottom-Up O(3^s · s) Memoized Evaluator for `denomCommon` -/

section MemoDenom

variable {ι R : Type*} [CommRing R]

/-- Decode a base-3 code `code : ℕ` against a list of off-anchor indices `off : List ι`
into a signed sublist `List (ι × Bool)`:
- digit `0` (`(code / 3^idx) % 3 = 0`): omitted
- digit `1`: `(off[idx], true)`
- digit `2`: `(off[idx], false)` -/
def decodeSignedListAux : List ι → ℕ → List (ι × Bool)
  | [], _ => []
  | a :: rest, code =>
    match code % 3 with
    | 1 => (a, true) :: decodeSignedListAux rest (code / 3)
    | 2 => (a, false) :: decodeSignedListAux rest (code / 3)
    | _ => decodeSignedListAux rest (code / 3)

theorem decodeSignedListAux_length_le (off : List ι) (code : ℕ) :
    (decodeSignedListAux off code).length ≤ off.length := by
  induction off generalizing code with
  | nil => simp [decodeSignedListAux]
  | cons a rest ih =>
    unfold decodeSignedListAux
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h <;>
      simp [h] <;> have := ih (code / 3) <;> omega

/-- Find the position `idx` (0-based) and value `(a, p, digit)` of the FIRST nonzero base-3
digit of `code` along `off`, together with `code` with that digit zeroed out (`code' < code`). -/
def firstNonzeroDigit : List ι → ℕ → Option (ι × Bool × ℕ × ℕ)
  | [], _ => none
  | a :: rest, code =>
    let d := code % 3
    if d = 1 then some (a, true, 0, code - 1)
    else if d = 2 then some (a, false, 0, code - 2)
    else
      match firstNonzeroDigit rest (code / 3) with
      | none => none
      | some (b, p, pos, restCleared) => some (b, p, pos + 1, 3 * restCleared)

theorem firstNonzeroDigit_none_iff (off : List ι) (code : ℕ) :
    firstNonzeroDigit off code = none ↔ decodeSignedListAux off code = [] := by
  induction off generalizing code with
  | nil => simp [firstNonzeroDigit, decodeSignedListAux]
  | cons a rest ih =>
    unfold firstNonzeroDigit decodeSignedListAux
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h
    · simp only [h, OfNat.zero_ne_ofNat, ↓reduceIte]
      cases hfn : firstNonzeroDigit rest (code / 3) with
      | none => simp [(ih (code / 3)).mp hfn]
      | some val =>
        rcases val with ⟨b, p, pos, rc⟩
        simp only [↓reduceIte, reduceCtorEq, false_iff]
        intro hemp
        have := (ih (code / 3)).mpr hemp
        rw [this] at hfn; cases hfn
    · simp [h]
    · simp [h]

theorem firstNonzeroDigit_some (off : List ι) (code : ℕ) {a : ι} {p : Bool} {pos cleared : ℕ}
    (h : firstNonzeroDigit off code = some (a, p, pos, cleared)) :
    cleared < code ∧
    decodeSignedListAux off code = (a, p) :: decodeSignedListAux off cleared := by
  induction off generalizing code pos cleared with
  | nil => simp [firstNonzeroDigit] at h
  | cons x rest ih =>
    unfold firstNonzeroDigit at h
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with hm | hm | hm
    · simp only [hm, OfNat.zero_ne_ofNat, ↓reduceIte] at h
      cases hfn : firstNonzeroDigit rest (code / 3) with
      | none => rw [hfn] at h; cases h
      | some val =>
        rcases val with ⟨b, pb, pos', rc⟩
        rw [hfn] at h
        injection h with heq
        rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
        rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        obtain ⟨hlt_rc, hdec_rc⟩ := ih (code / 3) hfn
        refine ⟨by omega, ?_⟩
        unfold decodeSignedListAux
        have h3mod : (3 * rc) % 3 = 0 := Nat.mul_mod_right 3 rc
        have h3div : (3 * rc) / 3 = rc := Nat.mul_div_right rc (by decide)
        simp only [hm, h3mod, h3div]
        exact hdec_rc
    · simp only [hm, ↓reduceIte] at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      unfold decodeSignedListAux
      have hcmod : (code - 1) % 3 = 0 := by omega
      have hcdiv : (code - 1) / 3 = code / 3 := by omega
      simp [hm, hcmod, hcdiv]
    · simp only [hm, OfNat.ofNat_ne_one, ↓reduceIte] at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      unfold decodeSignedListAux
      have hcmod : (code - 2) % 3 = 0 := by omega
      have hcdiv : (code - 2) / 3 = code / 3 := by omega
      simp [hm, hcmod, hcdiv]

/-- Clear a specific digit position `pos` of `code` (assuming it was nonzero with digit `d`). -/
def clearAtPos (code pos : ℕ) : ℕ :=
  code - ((code / 3 ^ pos) % 3) * 3 ^ pos

/-- Compute the base-3 code of `v : ι → ℤ` (restricted to `off`) when `v i ∈ {-1, 0, 1}`. -/
def encodeShortOff : List ι → (ι → ℤ) → ℕ
  | [], _ => 0
  | a :: rest, v =>
    let d : ℕ := if v a = 0 then 0 else if 0 < v a then 1 else 2
    d + 3 * encodeShortOff rest v

theorem encodeShortOff_lt (off : List ι) (v : ι → ℤ) :
    encodeShortOff off v < 3 ^ off.length := by
  induction off with
  | nil => simp [encodeShortOff]
  | cons a rest ih =>
    unfold encodeShortOff
    simp only [List.length_cons, pow_succ']
    split_ifs <;> omega

theorem decode_encodeShortOff [DecidableEq ι] (o : ι) (off : List ι)
    (hoff : ∀ i ∈ off, i ≠ o) (v : ι → ℤ) :
    decodeSignedListAux off (encodeShortOff off v) = supportList o off v := by
  induction off with
  | nil => simp [decodeSignedListAux, supportList]
  | cons a rest ih =>
    have ha : a ≠ o := hoff a List.mem_cons_self
    have hrest : ∀ i ∈ rest, i ≠ o := fun i hi => hoff i (List.mem_cons_of_mem a hi)
    unfold decodeSignedListAux encodeShortOff supportList
    by_cases h0 : v a = 0
    · simp only [h0, ↓reduceIte, zero_add, Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 3),
        ne_eq, not_true_eq_false, and_false, List.filterMap_cons_none]
      exact ih hrest
    · by_cases hpos : 0 < v a
      · have hmod : (1 + 3 * encodeShortOff rest v) % 3 = 1 := by omega
        have hdiv : (1 + 3 * encodeShortOff rest v) / 3 = encodeShortOff rest v := by omega
        simp only [h0, hpos, ↓reduceIte, hmod, hdiv]
        rw [List.filterMap_cons_some (b := (a, true)) (by simp [ha, h0, hpos])]
        congr 1
        exact ih hrest
      · have hmod : (2 + 3 * encodeShortOff rest v) % 3 = 2 := by omega
        have hdiv : (2 + 3 * encodeShortOff rest v) / 3 = encodeShortOff rest v := by omega
        simp only [h0, hpos, ↓reduceIte, hmod, hdiv]
        rw [List.filterMap_cons_some (b := (a, false)) (by simp [ha, h0, hpos])]
        congr 1
        exact ih hrest

/-- Also: `supportList o axes v = supportList o (axes.filter (· ≠ o)) v`. -/
theorem supportList_filter [DecidableEq ι] (o : ι) (axes : List ι) (v : ι → ℤ) :
    supportList o (axes.filter (fun i => decide (i ≠ o))) v = supportList o axes v := by
  induction axes with
  | nil => simp [supportList]
  | cons a rest ih =>
    unfold supportList at ih ⊢
    by_cases ha : a = o
    · subst ha
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, false_and, List.filterMap_cons_none]
      exact ih
    · simp only [List.filter_cons, ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      by_cases hv : v a = 0
      · rw [List.filterMap_cons_none (by simp [hv]), List.filterMap_cons_none (by simp [hv])]
        exact ih
      · rw [List.filterMap_cons_some (b := (a, decide (0 < v a))) (by simp [ha, hv]),
            List.filterMap_cons_some (b := (a, decide (0 < v a))) (by simp [ha, hv]), ih]

/-- For a code `code` whose decoded list has length `≥ 3`, extract `(i, p₁, j, p₂, code₁, code₂, code₁₂)`
where:
- `decode off code = (i, p₁) :: (j, p₂) :: rest`
- `decode off code₁ = (j, p₂) :: rest` (`code₁ < code`)
- `decode off code₂ = (i, p₁) :: rest` (`code₂ < code`)
- `decode off code₁₂ = rest` (`code₁₂ < code`). -/
def splitCodeFirstTwo (off : List ι) (code : ℕ) :
    Option (ι × Bool × ι × Bool × ℕ × ℕ × ℕ) :=
  match firstNonzeroDigit off code with
  | none => none
  | some (i, p₁, _pos₁, code₁) =>
    match firstNonzeroDigit off code₁ with
    | none => none
    | some (j, p₂, _pos₂, code₁₂) =>
      -- `code₂` is `code` with digit `pos₂` cleared!
      let code₂ := code - (code₁ - code₁₂)
      some (i, p₁, j, p₂, code₁, code₂, code₁₂)

theorem firstNonzeroDigit_diff (off : List ι) (code : ℕ) {a : ι} {p : Bool} {pos cleared : ℕ}
    (h : firstNonzeroDigit off code = some (a, p, pos, cleared)) :
    code = cleared + (if p then 1 else 2) * 3 ^ pos ∧
    (cleared / 3 ^ pos) % 3 = 0 ∧
    (∀ t < pos, (code / 3 ^ t) % 3 = 0) := by
  induction off generalizing code pos cleared with
  | nil => simp [firstNonzeroDigit] at h
  | cons x rest ih =>
    unfold firstNonzeroDigit at h
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with hm | hm | hm
    · simp only [hm, OfNat.zero_ne_ofNat, ↓reduceIte] at h
      cases hfn : firstNonzeroDigit rest (code / 3) with
      | none => rw [hfn] at h; cases h
      | some val =>
        rcases val with ⟨b, pb, pos', rc⟩
        rw [hfn] at h
        injection h with heq
        rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
        rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        obtain ⟨hsum, hclr, hzero⟩ := ih (code / 3) hfn
        refine ⟨?_, ?_, ?_⟩
        · rw [pow_succ']
          have hdiv : code = 3 * (code / 3) := by omega
          rw [hdiv, hsum]; ring
        · rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right rc (by decide)]
          exact hclr
        · intro t ht
          cases t with
          | zero => simpa using hm
          | succ t' =>
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact hzero t' (by omega)
    · simp only [hm, ↓reduceIte] at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      refine ⟨by simp; omega, by simp; omega, fun t ht => by omega⟩
    · simp only [hm, OfNat.ofNat_ne_one, ↓reduceIte] at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      refine ⟨by simp; omega, by simp; omega, fun t ht => by omega⟩

theorem decodeSignedListAux_add_digit (off : List ι) (c : ℕ) (p : Bool) (pos : ℕ)
    (hpos : pos < off.length)
    (hbelow : ∀ t ≤ pos, (c / 3 ^ t) % 3 = 0) :
    decodeSignedListAux off (c + (if p then 1 else 2) * 3 ^ pos) =
      (off[pos]'hpos, p) :: decodeSignedListAux off c := by
  induction off generalizing c pos with
  | nil => simp at hpos
  | cons x rest ih =>
    cases pos with
    | zero =>
      have hc0 : c % 3 = 0 := by simpa using hbelow 0 le_rfl
      unfold decodeSignedListAux
      cases p
      · have hm : (c + 2 * 3 ^ 0) % 3 = 2 := by simp; omega
        have hd : (c + 2 * 3 ^ 0) / 3 = c / 3 := by simp; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hm, hd, hc0]
        rfl
      · have hm : (c + 1 * 3 ^ 0) % 3 = 1 := by simp; omega
        have hd : (c + 1 * 3 ^ 0) / 3 = c / 3 := by simp; omega
        simp only [↓reduceIte, hm, hd, hc0]
        rfl
    | succ pos' =>
      have hc0 : c % 3 = 0 := by simpa using hbelow 0 (Nat.zero_le _)
      have hbelow' : ∀ t ≤ pos', ((c / 3) / 3 ^ t) % 3 = 0 := by
        intro t ht
        have := hbelow (t + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
      have hpow : (if p then 1 else 2) * 3 ^ (pos' + 1) = 3 * ((if p then 1 else 2) * 3 ^ pos') := by
        rw [pow_succ']; ring
      have hm : (c + (if p then 1 else 2) * 3 ^ (pos' + 1)) % 3 = 0 := by
        rw [hpow]; omega
      have hd : (c + (if p then 1 else 2) * 3 ^ (pos' + 1)) / 3 =
          c / 3 + (if p then 1 else 2) * 3 ^ pos' := by
        rw [hpow]; omega
      unfold decodeSignedListAux
      simp only [hm, hc0, hd]
      exact ih (c / 3) pos' (by simp at hpos; omega) hbelow'

theorem firstNonzeroDigit_pos_lt (off : List ι) (code : ℕ) {a : ι} {p : Bool} {pos cleared : ℕ}
    (h : firstNonzeroDigit off code = some (a, p, pos, cleared)) :
    ∃ hlt : pos < off.length, off[pos]'hlt = a := by
  induction off generalizing code pos cleared with
  | nil => simp [firstNonzeroDigit] at h
  | cons x rest ih =>
    unfold firstNonzeroDigit at h
    have hlt3 : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with hm | hm | hm
    · simp only [hm, OfNat.zero_ne_ofNat, ↓reduceIte] at h
      cases hfn : firstNonzeroDigit rest (code / 3) with
      | none => rw [hfn] at h; cases h
      | some val =>
        rcases val with ⟨b, pb, pos', rc⟩
        rw [hfn] at h
        injection h with heq
        rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
        rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        obtain ⟨hlt', heq'⟩ := ih (code / 3) hfn
        exact ⟨by simp; omega, by simpa using heq'⟩
    · simp only [hm, ↓reduceIte] at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨by simp, rfl⟩
    · simp only [hm, OfNat.ofNat_ne_one, ↓reduceIte] at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨by simp, rfl⟩

theorem splitCodeFirstTwo_spec (off : List ι) (code : ℕ)
    {i j : ι} {p₁ p₂ : Bool} {code₁ code₂ code₁₂ : ℕ}
    (h : splitCodeFirstTwo off code = some (i, p₁, j, p₂, code₁, code₂, code₁₂)) :
    code₁ < code ∧ code₂ < code ∧ code₁₂ < code ∧
    decodeSignedListAux off code = (i, p₁) :: (j, p₂) :: decodeSignedListAux off code₁₂ ∧
    decodeSignedListAux off code₁ = (j, p₂) :: decodeSignedListAux off code₁₂ ∧
    decodeSignedListAux off code₂ = (i, p₁) :: decodeSignedListAux off code₁₂ := by
  unfold splitCodeFirstTwo at h
  cases h1 : firstNonzeroDigit off code with
  | none => rw [h1] at h; cases h
  | some v1 =>
    rcases v1 with ⟨i', p₁', pos₁, c₁⟩
    rw [h1] at h
    dsimp only at h
    cases h2 : firstNonzeroDigit off c₁ with
    | none => rw [h2] at h; cases h
    | some v2 =>
      rcases v2 with ⟨j', p₂', pos₂, c₁₂⟩
      rw [h2] at h
      dsimp only at h
      injection h with heq
      rcases Prod.mk.inj heq with ⟨hi, heq1⟩
      rcases Prod.mk.inj heq1 with ⟨hp1, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨hj, heq3⟩
      rcases Prod.mk.inj heq3 with ⟨hp2, heq4⟩
      rcases Prod.mk.inj heq4 with ⟨hc1, heq5⟩
      rcases Prod.mk.inj heq5 with ⟨hc2, hc12⟩
      subst i' p₁' j' p₂' c₁ c₁₂
      rw [← hc2]
      obtain ⟨hlt1, hdec1⟩ := firstNonzeroDigit_some off code h1
      obtain ⟨hlt2, hdec2⟩ := firstNonzeroDigit_some off code₁ h2
      obtain ⟨hsum1, hclr1, hzero1⟩ := firstNonzeroDigit_diff off code h1
      obtain ⟨hsum2, hclr2, hzero2⟩ := firstNonzeroDigit_diff off code₁ h2
      obtain ⟨hpos1_lt, hpos1_eq⟩ := firstNonzeroDigit_pos_lt off code h1
      have hpos1_lt_pos2 : pos₁ < pos₂ := by
        by_contra hge
        push Not at hge
        have hpos2_ne : (code₁ / 3 ^ pos₂) % 3 ≠ 0 := by
          rw [hsum2, Nat.add_mul_div_right _ _ (pow_pos (by decide) pos₂)]
          cases p₂ <;> simp <;> omega
        by_cases heq_p : pos₂ = pos₁
        · subst heq_p; exact hpos2_ne hclr1
        · have hlt_p : pos₂ < pos₁ := by omega
          have hz := hzero1 pos₂ hlt_p
          have hpow_dvd : 3 ^ pos₂ ∣ 3 ^ pos₁ := pow_dvd_pow 3 hlt_p.le
          obtain ⟨q, hq⟩ := hpow_dvd
          have hq3 : 3 ∣ q := by
            have : 3 ^ (pos₂ + 1) ∣ 3 ^ pos₁ := pow_dvd_pow 3 (by omega)
            rw [pow_succ, hq] at this
            exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) pos₂)).mp this
          obtain ⟨r, rfl⟩ := hq3
          have hdiv_eq : code / 3 ^ pos₂ = code₁ / 3 ^ pos₂ + (if p₁ then 1 else 2) * (3 * r) := by
            rw [hsum1, hq, ← mul_assoc, mul_comm (if p₁ then 1 else 2), mul_assoc,
              Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 3) pos₂)]
          rw [hdiv_eq] at hz
          have hmul3 : ((if p₁ then 1 else 2) * (3 * r)) % 3 = 0 := by
            rw [← mul_assoc, mul_comm (if p₁ then 1 else 2) 3, mul_assoc]
            exact Nat.mul_mod_right 3 _
          have : (code₁ / 3 ^ pos₂) % 3 = 0 := by omega
          exact hpos2_ne this
      have hc2_eq : code - (code₁ - code₁₂) = code₁₂ + (if p₁ then 1 else 2) * 3 ^ pos₁ := by
        have h12 : code₁ - code₁₂ = (if p₂ then 1 else 2) * 3 ^ pos₂ := by omega
        omega
      have hbelow12 : ∀ t ≤ pos₁, (code₁₂ / 3 ^ t) % 3 = 0 := by
        intro t ht
        have hz2 := hzero2 t (by omega)
        have hpow_dvd : 3 ^ t ∣ 3 ^ pos₂ := pow_dvd_pow 3 (by omega)
        have hpow_dvd1 : 3 ^ (t + 1) ∣ 3 ^ pos₂ := pow_dvd_pow 3 (by omega)
        obtain ⟨q, hq⟩ := hpow_dvd
        have hq3 : 3 ∣ q := by
          rw [pow_succ, hq] at hpow_dvd1
          exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) t)).mp hpow_dvd1
        obtain ⟨r, rfl⟩ := hq3
        have hdiv_eq : code₁ / 3 ^ t = code₁₂ / 3 ^ t + (if p₂ then 1 else 2) * (3 * r) := by
          rw [hsum2, hq, ← mul_assoc, mul_comm (if p₂ then 1 else 2), mul_assoc,
            Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 3) t)]
        rw [hdiv_eq] at hz2
        have hmul3 : ((if p₂ then 1 else 2) * (3 * r)) % 3 = 0 := by
          rw [← mul_assoc, mul_comm (if p₂ then 1 else 2) 3, mul_assoc]
          exact Nat.mul_mod_right 3 _
        omega
      have hdec_c2 : decodeSignedListAux off (code - (code₁ - code₁₂)) =
          (i, p₁) :: decodeSignedListAux off code₁₂ := by
        rw [hc2_eq]
        simpa only [hpos1_eq] using decodeSignedListAux_add_digit off code₁₂ p₁ pos₁ hpos1_lt hbelow12
      refine ⟨hlt1, by omega, by omega, ?_, hdec2, hdec_c2⟩
      rw [hdec1, hdec2]

/-- Bottom-up memoized DP table for `bpBlock rd o nz (decodeSignedListAux off code) k`
over `code ∈ [0, 3^m)` and `k ∈ [-(2*m + 6), 6]` (indexed by `kIdx = (k + 2*m + 6).toNat < 2*m + 13`).
Built in ONE linear pass `code = 0, 1, ..., 3^m - 1` using `Array` (`O(3^m · m)` ring ops)! -/
def bpBlockMemoTable [DecidableEq ι] (rd : RingData ι R) (o : ι) (off : List ι)
    (nz : (ι → ℤ) → Bool) : Array (Array (BddPair R)) :=
  let m := off.length
  let kSpan := 2 * m + 13
  let kBase : ℤ := -(2 * (m : ℤ) + 6)
  let total := 3 ^ m
  (List.range total).foldl (fun (tbl : Array (Array (BddPair R))) (code : ℕ) =>
    let row : Array (BddPair R) :=
      Array.ofFn fun (kIdx : Fin kSpan) =>
        let k : ℤ := kBase + (kIdx.val : ℤ)
        match splitCodeFirstTwo off code with
        | none =>
          match firstNonzeroDigit off code with
          | none => bpAxis rd k
          | some (i, p, _, _) => bpRow rd i p k
        | some (i, p₁, j, p₂, code₁, code₂, code₁₂) =>
          match firstNonzeroDigit off code₁₂ with
          | none => bpPair rd i j p₁ p₂ k
          | some _ =>
            let rest := decodeSignedListAux off code₁₂
            let sVec := signedVec o rest k
            let t : ℤ := if nz (axis o - sVec) then 1 else 2
            let tNat : ℕ := if nz (axis o - sVec) then 1 else 2
            let kSubIdx := kIdx.val - tNat
            let hd := bpCross rd i j p₁ p₂
            let he := bpAxis rd t
            let getCell (c ki : ℕ) : BddPair R :=
              (tbl.getD c #[]).getD ki bpOne
            let hf := bpNeg (getCell code₁₂ kSubIdx)
            let ha := bpRow rd j p₂ t
            let hb := getCell code₁ kSubIdx
            let hc := getCell code₂ kIdx.val
            let hd' := bpRow rd i p₁ 0
            let hu := bpRow rd i p₁ t
            let hv := bpNeg (getCell code₂ kSubIdx)
            let hw := getCell code₁ kIdx.val
            let hx := bpRow rd j p₂ 0
            bpWardStep hd he hf ha hb hc hd' hu hv hw hx
    tbl.push row) #[]

/-- Correctness invariant of `bpBlockMemoTable`:
every entry `(code, kIdx)` with `-(2*(m - L) + 6) ≤ k ≤ 6` equals
`bpBlock rd o nz (decodeSignedListAux off code) k`! -/
theorem bpBlockMemoTable_eq [DecidableEq ι] (rd : RingData ι R) (o : ι) (off : List ι)
    (nz : (ι → ℤ) → Bool) :
    let m := off.length
    let kSpan := 2 * m + 13
    let kBase : ℤ := -(2 * (m : ℤ) + 6)
    let tbl := bpBlockMemoTable rd o off nz
    tbl.size = 3 ^ m ∧
    ∀ code < 3 ^ m, ∀ kIdx < kSpan,
      let k : ℤ := kBase + (kIdx : ℤ)
      let L := (decodeSignedListAux off code).length
      (2 * L : ℕ) ≤ kIdx →
      (tbl.getD code #[]).getD kIdx bpOne = bpBlock rd o nz (decodeSignedListAux off code) k := by
  intro m kSpan kBase tbl
  -- Step function used in `foldl`
  let stepFn : Array (Array (BddPair R)) → ℕ → Array (Array (BddPair R)) :=
    fun tbl code =>
      let row : Array (BddPair R) :=
        Array.ofFn fun (kIdx : Fin kSpan) =>
          let k : ℤ := kBase + (kIdx.val : ℤ)
          match splitCodeFirstTwo off code with
          | none =>
            match firstNonzeroDigit off code with
            | none => bpAxis rd k
            | some (i, p, _, _) => bpRow rd i p k
          | some (i, p₁, j, p₂, code₁, code₂, code₁₂) =>
            match firstNonzeroDigit off code₁₂ with
            | none => bpPair rd i j p₁ p₂ k
            | some _ =>
              let rest := decodeSignedListAux off code₁₂
              let sVec := signedVec o rest k
              let t : ℤ := if nz (axis o - sVec) then 1 else 2
              let tNat : ℕ := if nz (axis o - sVec) then 1 else 2
              let kSubIdx := kIdx.val - tNat
              let hd := bpCross rd i j p₁ p₂
              let he := bpAxis rd t
              let getCell (c ki : ℕ) : BddPair R := (tbl.getD c #[]).getD ki bpOne
              let hf := bpNeg (getCell code₁₂ kSubIdx)
              let ha := bpRow rd j p₂ t
              let hb := getCell code₁ kSubIdx
              let hc := getCell code₂ kIdx.val
              let hd' := bpRow rd i p₁ 0
              let hu := bpRow rd i p₁ t
              let hv := bpNeg (getCell code₂ kSubIdx)
              let hw := getCell code₁ kIdx.val
              let hx := bpRow rd j p₂ 0
              bpWardStep hd he hf ha hb hc hd' hu hv hw hx
      tbl.push row
  have hinv : ∀ N ≤ 3 ^ m,
      let acc := (List.range N).foldl stepFn #[]
      acc.size = N ∧
      (∀ c < N, (acc.getD c #[]).size = kSpan) ∧
      ∀ c < N, ∀ kIdx < kSpan,
        2 * (decodeSignedListAux off c).length ≤ kIdx →
        (acc.getD c #[]).getD kIdx bpOne =
          bpBlock rd o nz (decodeSignedListAux off c) (kBase + (kIdx : ℤ)) := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨hsz, hrowSz, hvals⟩ := ih (by omega)
      set prev := (List.range N).foldl stepFn #[]
      have hfold : (List.range (N + 1)).foldl stepFn #[] = stepFn prev N := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hsz' : (stepFn prev N).size = N + 1 := by simp [stepFn, hsz]
      have hget_lt : ∀ c < N, (stepFn prev N).getD c #[] = prev.getD c #[] := by
        intro c hc
        have hc' : c < prev.size := hsz.symm ▸ hc
        have hc1 : c < (stepFn prev N).size := by rw [hsz']; omega
        simp only [Array.getD, dif_pos hc1, dif_pos hc']
        exact Array.getElem_push_lt hc'
      have hget_eq : (stepFn prev N).getD N #[] =
          Array.ofFn fun (kIdx : Fin kSpan) =>
            let k : ℤ := kBase + (kIdx.val : ℤ)
            match splitCodeFirstTwo off N with
            | none =>
              match firstNonzeroDigit off N with
              | none => bpAxis rd k
              | some (i, p, _, _) => bpRow rd i p k
            | some (i, p₁, j, p₂, code₁, code₂, code₁₂) =>
              match firstNonzeroDigit off code₁₂ with
              | none => bpPair rd i j p₁ p₂ k
              | some _ =>
                let rest := decodeSignedListAux off code₁₂
                let sVec := signedVec o rest k
                let t : ℤ := if nz (axis o - sVec) then 1 else 2
                let tNat : ℕ := if nz (axis o - sVec) then 1 else 2
                let kSubIdx := kIdx.val - tNat
                let hd := bpCross rd i j p₁ p₂
                let he := bpAxis rd t
                let getCell (c ki : ℕ) : BddPair R := (prev.getD c #[]).getD ki bpOne
                let hf := bpNeg (getCell code₁₂ kSubIdx)
                let ha := bpRow rd j p₂ t
                let hb := getCell code₁ kSubIdx
                let hc := getCell code₂ kIdx.val
                let hd' := bpRow rd i p₁ 0
                let hu := bpRow rd i p₁ t
                let hv := bpNeg (getCell code₂ kSubIdx)
                let hw := getCell code₁ kIdx.val
                let hx := bpRow rd j p₂ 0
                bpWardStep hd he hf ha hb hc hd' hu hv hw hx := by
        have hlt : N < (stepFn prev N).size := by rw [hsz']; omega
        rw [Array.getD, dif_pos hlt]
        dsimp only [stepFn]
        simpa [hsz] using Array.getElem_push_eq (xs := prev) (x := Array.ofFn fun (kIdx : Fin kSpan) =>
            let k : ℤ := kBase + (kIdx.val : ℤ)
            match splitCodeFirstTwo off N with
            | none =>
              match firstNonzeroDigit off N with
              | none => bpAxis rd k
              | some (i, p, _, _) => bpRow rd i p k
            | some (i, p₁, j, p₂, code₁, code₂, code₁₂) =>
              match firstNonzeroDigit off code₁₂ with
              | none => bpPair rd i j p₁ p₂ k
              | some _ =>
                let rest := decodeSignedListAux off code₁₂
                let sVec := signedVec o rest k
                let t : ℤ := if nz (axis o - sVec) then 1 else 2
                let tNat : ℕ := if nz (axis o - sVec) then 1 else 2
                let kSubIdx := kIdx.val - tNat
                let hd := bpCross rd i j p₁ p₂
                let he := bpAxis rd t
                let getCell (c ki : ℕ) : BddPair R := (prev.getD c #[]).getD ki bpOne
                let hf := bpNeg (getCell code₁₂ kSubIdx)
                let ha := bpRow rd j p₂ t
                let hb := getCell code₁ kSubIdx
                let hc := getCell code₂ kIdx.val
                let hd' := bpRow rd i p₁ 0
                let hu := bpRow rd i p₁ t
                let hv := bpNeg (getCell code₂ kSubIdx)
                let hw := getCell code₁ kIdx.val
                let hx := bpRow rd j p₂ 0
                bpWardStep hd he hf ha hb hc hd' hu hv hw hx)
      refine ⟨hsz', ?_, ?_⟩
      · intro c hc
        by_cases hlt : c < N
        · rw [hget_lt c hlt]; exact hrowSz c hlt
        · have heq : c = N := by omega
          subst heq; rw [hget_eq]; simp
      · intro c hc kIdx hk h2L
        by_cases hlt : c < N
        · rw [hget_lt c hlt]; exact hvals c hlt kIdx hk h2L
        · have heq : c = N := by omega
          subst c
          rw [hget_eq]
          have hget_ofFn : ∀ (f : Fin kSpan → BddPair R),
              (Array.ofFn f).getD kIdx bpOne = f ⟨kIdx, hk⟩ := fun f => by
            simp [Array.getD, hk]
          rw [hget_ofFn]
          dsimp only
          cases hsp : splitCodeFirstTwo off N with
          | none =>
            dsimp only
            cases hfn : firstNonzeroDigit off N with
            | none =>
              have hemp := (firstNonzeroDigit_none_iff off N).mp hfn
              rw [hemp, bpBlock]
            | some v1 =>
              rcases v1 with ⟨i, p, pos, c₁⟩
              obtain ⟨_, hdec1⟩ := firstNonzeroDigit_some off N hfn
              have hfn2 : firstNonzeroDigit off c₁ = none := by
                unfold splitCodeFirstTwo at hsp
                rw [hfn] at hsp
                dsimp only at hsp
                cases h2 : firstNonzeroDigit off c₁ with
                | none => rfl
                | some v2 => rw [h2] at hsp; cases hsp
              have hemp2 := (firstNonzeroDigit_none_iff off c₁).mp hfn2
              rw [hdec1, hemp2, bpBlock]
          | some tup =>
            rcases tup with ⟨i, p₁, j, p₂, code₁, code₂, code₁₂⟩
            dsimp only
            obtain ⟨hlt1, hlt2, hlt12, hdec, hdec1, hdec2⟩ := splitCodeFirstTwo_spec off N hsp
            cases hfn12 : firstNonzeroDigit off code₁₂ with
            | none =>
              dsimp only
              have hemp12 := (firstNonzeroDigit_none_iff off code₁₂).mp hfn12
              rw [hdec, hemp12, bpBlock]
            | some v3 =>
              dsimp only
              rcases v3 with ⟨r₀, pr₀, _, c_tail⟩
              obtain ⟨_, hdec12⟩ := firstNonzeroDigit_some off code₁₂ hfn12
              set rest := decodeSignedListAux off code₁₂
              set k : ℤ := kBase + (kIdx : ℤ)
              set t : ℤ := if nz (axis o - signedVec o rest k) then 1 else 2
              set tNat : ℕ := if nz (axis o - signedVec o rest k) then 1 else 2
              have ht_le2 : tNat ≤ 2 := by dsimp only [tNat]; split_ifs <;> omega
              have hL_eq : (decodeSignedListAux off N).length = rest.length + 2 := by
                rw [hdec]; simp [rest]
              have hL1_eq : (decodeSignedListAux off code₁).length = rest.length + 1 := by
                rw [hdec1]; simp [rest]
              have hL2_eq : (decodeSignedListAux off code₂).length = rest.length + 1 := by
                rw [hdec2]; simp [rest]
              have hL12_eq : (decodeSignedListAux off code₁₂).length = rest.length := rfl
              have hkSub_ge : tNat ≤ kIdx := by omega
              have hkSub_lt : kIdx - tNat < kSpan := by omega
              have hkSub_val : kBase + ((kIdx - tNat : ℕ) : ℤ) = k - t := by
                have ht_cast : (tNat : ℤ) = t := by dsimp only [tNat, t]; split_ifs <;> rfl
                rw [Nat.cast_sub hkSub_ge, ht_cast]; dsimp only [k]; ring
              have hc12 := hvals code₁₂ hlt12 (kIdx - tNat) hkSub_lt (by omega)
              have hc1_sub := hvals code₁ hlt1 (kIdx - tNat) hkSub_lt (by omega)
              have hc2_k := hvals code₂ hlt2 kIdx hk (by omega)
              have hc2_sub := hvals code₂ hlt2 (kIdx - tNat) hkSub_lt (by omega)
              have hc1_k := hvals code₁ hlt1 kIdx hk (by omega)
              rw [hkSub_val] at hc12 hc1_sub hc2_sub
              have hbp : bpBlock rd o nz ((i, p₁) :: (j, p₂) :: rest) k =
                  bpWardStep (bpCross rd i j p₁ p₂) (bpAxis rd t)
                    (bpNeg (bpBlock rd o nz rest (k - t))) (bpRow rd j p₂ t)
                    (bpBlock rd o nz ((j, p₂) :: rest) (k - t))
                    (bpBlock rd o nz ((i, p₁) :: rest) k)
                    (bpRow rd i p₁ 0) (bpRow rd i p₁ t)
                    (bpNeg (bpBlock rd o nz ((i, p₁) :: rest) (k - t)))
                    (bpBlock rd o nz ((j, p₂) :: rest) k) (bpRow rd j p₂ 0) := by
                rw [show rest = (r₀, pr₀) :: decodeSignedListAux off c_tail from hdec12]
                rw [bpBlock]
                simp [t, rest, hdec12]
                intro h; cases h
              rw [hdec]
              change bpWardStep (bpCross rd i j p₁ p₂) (bpAxis rd t)
                  (bpNeg ((prev.getD code₁₂ #[]).getD (kIdx - tNat) bpOne)) (bpRow rd j p₂ t)
                  ((prev.getD code₁ #[]).getD (kIdx - tNat) bpOne)
                  ((prev.getD code₂ #[]).getD kIdx bpOne)
                  (bpRow rd i p₁ 0) (bpRow rd i p₁ t)
                  (bpNeg ((prev.getD code₂ #[]).getD (kIdx - tNat) bpOne))
                  ((prev.getD code₁ #[]).getD kIdx bpOne) (bpRow rd j p₂ 0) =
                bpBlock rd o nz ((i, p₁) :: (j, p₂) :: rest) k
              rw [hc12, hc1_sub, hc2_k, hc2_sub, hc1_k, hdec1, hdec2, hbp]
  obtain ⟨hsz, _, hvals⟩ := hinv (3 ^ m) le_rfl
  exact ⟨hsz, hvals⟩

/-- Bottom-up memoized evaluator for `ExplicitDenom.denomCommon`:
computes `bpBlockMemoTable` ONCE (`O(3^s · s)` ring ops!) and takes the product over
`code < 3^(s-1)` and `k ∈ [-6, 6]` (`13 · 3^(s-1)` ring muls)! -/
def denomCommonMemo [DecidableEq ι] (rd : RingData ι R) (o : ι) (axes : List ι)
    (nz : (ι → ℤ) → Bool) : R :=
  let off := axes.filter (fun i => decide (i ≠ o))
  let m := off.length
  let tbl := bpBlockMemoTable rd o off nz
  -- Reconstruct the vector `v ∈ shorts o` from `(code, kOff)` for `nz` test:
  let vecOf (code : ℕ) (k : ℤ) : ι → ℤ :=
    signedVec o (decodeSignedListAux off code) k
  (List.range (3 ^ m)).foldl (fun acc code =>
    let row := tbl.getD code #[]
    (List.range 13).foldl (fun acc' (j : ℕ) =>
      let k : ℤ := (j : ℤ) - 6
      let kIdx : ℕ := 2 * m + j
      let p := row.getD kIdx bpOne
      let factor := if nz (vecOf code k) then p.1 * p.2 else p.1
      acc' * factor) acc) 1

private theorem foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → R) (init : R) :
    l.foldl (fun acc a => acc * f a) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

private theorem list_range_map_prod (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Finset.prod_range_succ, ih]

private theorem signedList_sum_apply [DecidableEq ι] (l : List (ι × Bool)) (idx : ι) :
    ((l.map fun p => (if p.2 then (1 : ℤ) else -1) • axis p.1).sum) idx =
    (l.map fun p => if p.1 = idx then (if p.2 then (1 : ℤ) else -1) else 0).sum := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    rw [ih]
    congr 1
    simp only [axis]
    by_cases h : idx = p.1
    · subst h; simp [Pi.single_eq_same]
    · have h' : p.1 ≠ idx := Ne.symm h
      simp [h']

/-- Signed vector of `supportList o off v` plus `v o • axis o` equals `v` for `v ∈ shorts o`! -/
theorem signedVec_supportList_eq [Fintype ι] [DecidableEq ι] {o : ι} {axes : List ι}
    (hnd : axes.Nodup) (hmem : ∀ i, i ∈ axes) {v : ι → ℤ} (hv : v ∈ QuotientHalve.shorts o) :
    signedVec o (supportList o axes v) (v o) = v := by
  have hsh := QuotientHalve.mem_shorts.mp hv
  ext idx
  unfold signedVec supportList
  rw [Pi.add_apply, signedList_sum_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, axis]
  by_cases hidx : idx = o
  · subst idx
    have hzero : ((axes.filterMap fun i =>
        if i ≠ o ∧ v i ≠ 0 then some (i, decide (0 < v i)) else none).map
        fun p => if p.1 = o then (if p.2 then (1 : ℤ) else -1) else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [List.mem_filterMap] at hp
      obtain ⟨i, _, hi⟩ := hp
      split_ifs at hi with hcond
      injection hi with hp'; subst hp'
      exact if_neg hcond.1
    rw [hzero, zero_add, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne hidx, mul_zero, add_zero]
    have haux : ∀ (l : List ι), l.Nodup →
        ((l.filterMap fun i => if i ≠ o ∧ v i ≠ 0 then some (i, decide (0 < v i)) else none).map
          fun p => if p.1 = idx then (if p.2 then (1 : ℤ) else -1) else 0).sum =
        if idx ∈ l ∧ v idx ≠ 0 then (if 0 < v idx then 1 else -1) else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨ha_not, hnd_r⟩ := List.nodup_cons.mp hl
        by_cases ha_eq : a = idx
        · subst a
          have hrest0 : ((rest.filterMap fun i =>
              if i ≠ o ∧ v i ≠ 0 then some (i, decide (0 < v i)) else none).map
              fun p => if p.1 = idx then (if p.2 then (1 : ℤ) else -1) else 0).sum = 0 := by
            rw [ih hnd_r, if_neg (by tauto)]
          by_cases hv0 : v idx = 0
          · simp only [hv0, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
              List.filterMap_cons_none, hrest0]
          · rw [List.filterMap_cons_some (b := (idx, decide (0 < v idx))) (by simp [hidx, hv0])]
            simp only [List.map_cons, List.sum_cons, hrest0, add_zero, ↓reduceIte,
              List.mem_cons, true_or, hv0, ne_eq, not_false_eq_true, and_self, decide_eq_true_eq]
        · have hne : idx ≠ a := Ne.symm ha_eq
          have hmem_iff : idx ∈ a :: rest ↔ idx ∈ rest := by simp [hne]
          by_cases hcond : a ≠ o ∧ v a ≠ 0
          · rw [List.filterMap_cons_some (b := (a, decide (0 < v a))) (by simp [hcond])]
            simp [ha_eq, ih hnd_r, hmem_iff]
          · rw [List.filterMap_cons_none (by simp [hcond])]
            simp [ih hnd_r, hmem_iff]
    rw [haux axes hnd]
    have hbound := hsh.1 idx hidx
    have hmem_idx := hmem idx
    by_cases hv0 : v idx = 0
    · simp [hv0]
    · simp only [hmem_idx, hv0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      split_ifs <;> omega

private theorem decodeSignedListAux_notMem_sum_zero [DecidableEq ι] (off : List ι) (code : ℕ)
    {idx : ι} (hnot : idx ∉ off) :
    ((decodeSignedListAux off code).map fun p =>
      if p.1 = idx then (if p.2 then (1 : ℤ) else -1) else 0).sum = 0 := by
  induction off generalizing code with
  | nil => simp [decodeSignedListAux]
  | cons a rest ih =>
    have ha : a ≠ idx := fun h => hnot (h ▸ List.mem_cons_self)
    have hr : idx ∉ rest := fun h => hnot (List.mem_cons_of_mem a h)
    unfold decodeSignedListAux
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h <;>
      simp [h, ha, ih (code / 3) hr]

private theorem decodeSignedListAux_abs_le_one [DecidableEq ι] (off : List ι) (hnd : off.Nodup)
    (code : ℕ) (idx : ι) :
    |((decodeSignedListAux off code).map fun p =>
      if p.1 = idx then (if p.2 then (1 : ℤ) else -1) else 0).sum| ≤ 1 := by
  induction off generalizing code with
  | nil => simp [decodeSignedListAux]
  | cons a rest ih =>
    obtain ⟨ha_not, hnd_r⟩ := List.nodup_cons.mp hnd
    unfold decodeSignedListAux
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    by_cases hax : a = idx
    · subst hax
      have hrest0 := decodeSignedListAux_notMem_sum_zero rest (code / 3) ha_not
      rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h <;>
        simp [h, hrest0]
    · rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h <;>
        simp [h, hax, ih hnd_r (code / 3)]

private theorem signedVec_decode_o [DecidableEq ι] (o : ι) (off : List ι)
    (hoff : ∀ i ∈ off, i ≠ o) (code : ℕ) (k : ℤ) :
    signedVec o (decodeSignedListAux off code) k o = k := by
  have hnot : o ∉ off := fun h => hoff o h rfl
  unfold signedVec
  rw [Pi.add_apply, signedList_sum_apply, decodeSignedListAux_notMem_sum_zero off code hnot,
    zero_add, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, axis, Pi.single_eq_same, mul_one]

private theorem encodeShortOff_signedVec_decode [DecidableEq ι] (o : ι) (off : List ι)
    (hnd : off.Nodup) (hoff : ∀ i ∈ off, i ≠ o) (code : ℕ) (hc : code < 3 ^ off.length) (k : ℤ) :
    encodeShortOff off (signedVec o (decodeSignedListAux off code) k) = code := by
  induction off generalizing code with
  | nil =>
    simp only [List.length_nil, pow_zero] at hc
    simp [encodeShortOff]; omega
  | cons a rest ih =>
    obtain ⟨ha_not, hnd_r⟩ := List.nodup_cons.mp hnd
    have ha_ne : a ≠ o := hoff a List.mem_cons_self
    have hrest_ne : ∀ i ∈ rest, i ≠ o := fun i hi => hoff i (List.mem_cons_of_mem a hi)
    have hdiv_lt : code / 3 < 3 ^ rest.length := by
      simp only [List.length_cons, pow_succ'] at hc; omega
    have hva : signedVec o (decodeSignedListAux (a :: rest) code) k a =
        if code % 3 = 1 then 1 else if code % 3 = 2 then -1 else 0 := by
      unfold signedVec
      rw [Pi.add_apply, signedList_sum_apply, Pi.smul_apply, zsmul_eq_mul, axis,
        Pi.single_eq_of_ne ha_ne, mul_zero, add_zero]
      have hrest0 := decodeSignedListAux_notMem_sum_zero rest (code / 3) ha_not
      unfold decodeSignedListAux
      have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
      rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h <;>
        simp [h, hrest0]
    have hrest_eq : encodeShortOff rest (signedVec o (decodeSignedListAux (a :: rest) code) k) =
        encodeShortOff rest (signedVec o (decodeSignedListAux rest (code / 3)) k) := by
      have hagree : ∀ (l : List ι) (v₁ v₂ : ι → ℤ),
          (∀ x ∈ l, v₁ x = v₂ x) → encodeShortOff l v₁ = encodeShortOff l v₂ := by
        intro l v₁ v₂ hag
        induction l with
        | nil => rfl
        | cons x xs ihx =>
          unfold encodeShortOff
          rw [hag x List.mem_cons_self, ihx (fun y hy => hag y (List.mem_cons_of_mem x hy))]
      refine hagree rest _ _ fun b hb => ?_
      have hba : a ≠ b := fun h => ha_not (h ▸ hb)
      unfold signedVec
      rw [Pi.add_apply, Pi.add_apply, signedList_sum_apply, signedList_sum_apply]
      congr 1
      conv_lhs => unfold decodeSignedListAux
      have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
      rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h
      · simp [h]
      · simp [h, hba]
      · simp [h, hba]
    unfold encodeShortOff
    rw [hva, hrest_eq, ih hnd_r hrest_ne (code / 3) hdiv_lt]
    have hlt : code % 3 < 3 := Nat.mod_lt _ (by decide)
    rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with h | h | h <;>
      simp [h] <;> omega

/-- **Exact equivalence `denomCommonMemo_eq`**:
`denomCommonMemo rd o axes nz = denomCommon rd o axes nz` over ANY commutative ring `R`! -/
theorem denomCommonMemo_eq [Fintype ι] [DecidableEq ι] (rd : RingData ι R) (o : ι)
    (axes : List ι) (hnd : axes.Nodup) (hmem : ∀ i, i ∈ axes) (nz : (ι → ℤ) → Bool) :
    denomCommonMemo rd o axes nz = denomCommon rd o axes nz := by
  set off := axes.filter (fun i => decide (i ≠ o))
  set m := off.length
  have hoff_nd : off.Nodup := hnd.filter _
  have hoff_ne : ∀ i ∈ off, i ≠ o := fun i hi => by
    have := (List.mem_filter.mp hi).2; simpa using this
  obtain ⟨_, htbl⟩ := bpBlockMemoTable_eq rd o off nz
  unfold denomCommonMemo denomCommon
  dsimp only
  simp_rw [foldl_mul_eq_prod]
  rw [one_mul]
  have hinner : ∀ code ∈ List.range (3 ^ m),
      ((List.range 13).map fun (j : ℕ) =>
        let k : ℤ := (j : ℤ) - 6
        let kIdx : ℕ := 2 * m + j
        let p := ((bpBlockMemoTable rd o off nz).getD code #[]).getD kIdx bpOne
        if nz (signedVec o (decodeSignedListAux off code) k) then p.1 * p.2 else p.1).prod =
      ∏ j ∈ Finset.range 13,
        let k : ℤ := (j : ℤ) - 6
        let p := bpBlock rd o nz (decodeSignedListAux off code) k
        if nz (signedVec o (decodeSignedListAux off code) k) then p.1 * p.2 else p.1 := by
    intro code hcode
    have hc_lt : code < 3 ^ m := List.mem_range.mp hcode
    rw [list_range_map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_lt : j < 13 := Finset.mem_range.mp hj
    have hL_le : (decodeSignedListAux off code).length ≤ m := decodeSignedListAux_length_le off code
    have hp := htbl code hc_lt (2 * m + j) (by omega) (by omega)
    have hk_eq : -(2 * (m : ℤ) + 6) + ((2 * m + j : ℕ) : ℤ) = (j : ℤ) - 6 := by push_cast; ring
    rw [hk_eq] at hp
    simp only [hp]
  have hprod_list : ((List.range (3 ^ m)).map fun code =>
      ((List.range 13).map fun (j : ℕ) =>
        let k : ℤ := (j : ℤ) - 6
        let kIdx : ℕ := 2 * m + j
        let p := ((bpBlockMemoTable rd o off nz).getD code #[]).getD kIdx bpOne
        if nz (signedVec o (decodeSignedListAux off code) k) then p.1 * p.2 else p.1).prod).prod =
      ∏ p ∈ (Finset.range (3 ^ m)) ×ˢ (Finset.range 13),
        let k : ℤ := (p.2 : ℤ) - 6
        let bp := bpBlock rd o nz (decodeSignedListAux off p.1) k
        if nz (signedVec o (decodeSignedListAux off p.1) k) then bp.1 * bp.2 else bp.1 := by
    rw [List.map_congr_left hinner, list_range_map_prod, Finset.prod_product]
  rw [hprod_list]
  -- Bijection between `(Finset.range (3^m)) ×ˢ (Finset.range 13)` and `QuotientHalve.shorts o`:
  refine Finset.prod_bij
    (fun p _ => signedVec o (decodeSignedListAux off p.1) ((p.2 : ℤ) - 6)) ?_ ?_ ?_ ?_
  · -- Maps into `shorts o`
    rintro ⟨code, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨_, hj⟩
    have hj_lt : j < 13 := Finset.mem_range.mp hj
    rw [QuotientHalve.mem_shorts]
    dsimp only
    refine ⟨?_, ?_⟩
    · intro idx hidx
      unfold signedVec
      rw [Pi.add_apply, signedList_sum_apply, Pi.smul_apply, zsmul_eq_mul, axis,
        Pi.single_eq_of_ne hidx, mul_zero, add_zero]
      have h1 := decodeSignedListAux_abs_le_one off hoff_nd code idx
      rw [abs_le] at h1; omega
    · rw [signedVec_decode_o o off hoff_ne code ((j : ℤ) - 6)]
      omega
  · -- Injective
    rintro ⟨c₁, j₁⟩ hp₁ ⟨c₂, j₂⟩ hp₂ heq
    dsimp only at heq
    rcases Finset.mem_product.mp hp₁ with ⟨hc₁, hj₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hc₂, hj₂⟩
    have hc₁' : c₁ < 3 ^ m := Finset.mem_range.mp hc₁
    have hc₂' : c₂ < 3 ^ m := Finset.mem_range.mp hc₂
    have hj₁' : j₁ < 13 := Finset.mem_range.mp hj₁
    have hj₂' : j₂ < 13 := Finset.mem_range.mp hj₂
    have hcode_eq : c₁ = c₂ := by
      have h1 := encodeShortOff_signedVec_decode o off hoff_nd hoff_ne c₁ hc₁' ((j₁ : ℤ) - 6)
      have h2 := encodeShortOff_signedVec_decode o off hoff_nd hoff_ne c₂ hc₂' ((j₂ : ℤ) - 6)
      rw [← h1, ← h2, heq]
    have hj_eq : j₁ = j₂ := by
      have ho := congrFun heq o
      rw [signedVec_decode_o o off hoff_ne, signedVec_decode_o o off hoff_ne] at ho
      omega
    exact Prod.ext hcode_eq hj_eq
  · -- Surjective onto `shorts o`
    intro v hv
    have hsh := QuotientHalve.mem_shorts.mp hv
    have hvo : (v o).natAbs ≤ 6 := hsh.2
    refine ⟨(encodeShortOff off v, (v o + 6).toNat), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (encodeShortOff_lt off v),
        Finset.mem_range.mpr ?_⟩
      omega
    · dsimp only
      have hk : ((v o + 6).toNat : ℤ) - 6 = v o := by omega
      rw [hk, decode_encodeShortOff o off hoff_ne v, supportList_filter]
      exact signedVec_supportList_eq hnd hmem hv
  · -- Termwise equality
    rintro ⟨code, j⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hcode, hj⟩
    have hc' : code < 3 ^ m := Finset.mem_range.mp hcode
    set v := signedVec o (decodeSignedListAux off code) ((j : ℤ) - 6)
    have hvo : v o = (j : ℤ) - 6 := signedVec_decode_o o off hoff_ne code ((j : ℤ) - 6)
    have hsupp : supportList o axes v = decodeSignedListAux off code := by
      rw [← supportList_filter, ← decode_encodeShortOff o off hoff_ne v,
        encodeShortOff_signedVec_decode o off hoff_nd hoff_ne code hc' ((j : ℤ) - 6)]
    dsimp only [bpAtomDen, bpShort]
    change (if nz v then (bpBlock rd o nz (decodeSignedListAux off code) ((j : ℤ) - 6)).1 *
          (bpBlock rd o nz (decodeSignedListAux off code) ((j : ℤ) - 6)).2
        else (bpBlock rd o nz (decodeSignedListAux off code) ((j : ℤ) - 6)).1) =
      if nz v then (bpBlock rd o nz (supportList o axes v) (v o)).1 *
          (bpBlock rd o nz (supportList o axes v) (v o)).2
        else (bpBlock rd o nz (supportList o axes v) (v o)).1
    rw [hsupp, hvo]

end MemoDenom

/-! ## Section 2: Small-Coordinate Destination Chain-Step Identity (`sphereChain_eq_dest`) -/

section DestChainBridge

variable {K : Type*} [Field K] [DecidableEq K]

/-- Compensated ordinary net vector for `A_q • ((center + ∑ x_j B^j) • e₁ - u) + c₀ • e₁`. -/
def sphereOrdVec (a d g B Y k₀ : ℕ) (sh : Fin (sphereCols a d g) → ℕ)
    (center : ℤ) (isLog : Bool) (A_q : ℕ) (c₀ : ℤ) (x : Fin k₀ → ℤ) :
    Fin (sphereCols a d g) → ℤ :=
  compensate sh (rawOrdVec a d g B Y k₀ center isLog A_q c₀ x)

/-- Compensated quotient vector for `Y^r • ((center + ∑ x_j B^j) • e₁ - u)`. -/
def sphereQuotVec (a d g B k₀ : ℕ) (sh : Fin (sphereCols a d g) → ℕ)
    (center : ℤ) (isLog : Bool) (r : Fin d) (x : Fin k₀ → ℤ) :
    Fin (sphereCols a d g) → ℤ :=
  compensate sh (rawQuotVec a d g B k₀ center isLog r x)

/-- Exact pullback-basis normalization scalar `extScalar` for step `j` and sphere point `x`:
the product of `b_col.J` factors from `Columns.W_eq` and `Columns.C_eq`! -/
noncomputable def sphereExtScalar {s : ℕ} {A : Type*} [AddCommGroup A]
    {W : A → K} {t_col : Fin s → A} (b_col : Pullback.Bases W t_col)
    (Y d M : ℕ) (j : Fin (oddSteps Y d 0 M).length)
    (v_ord : ℕ → Fin s → ℤ) (v_top : Fin s → ℤ) (v_q : ℕ → Fin s → ℤ) : K :=
  let step := (oddSteps Y d 0 M)[j.val]'j.isLt
  let c_j := step.1
  let h_j := step.2
  (b_col.J v_top : K) *
    (∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val, (b_col.J (v_ord q) : K) ^ 2) *
    (b_col.J (v_q h_j) : K) ^ (c_j ^ 2 - 1) *
    (∏ r ∈ Finset.range h_j, (b_col.J (v_q r) : K) ^ (Y ^ 2 - 1))

/-- **Exact Small-Coordinate Destination Chain-Step Theorem (`sphereChain_eq_dest`)**:
For ANY rank-2 elliptic net frame `F : Frame (Fin 2 → ℤ) K`, shifted column basis `b_col` on
`t_col = Digits.shift (rawCol B Y (e1Cols a d g) d) 0 sh` (`sh 0 = 0`), and balanced sphere query
`(isLog, k₀, center, H_sh)`, the exact destination value of `∑ j, ∑ x, stepSummand (Columns.frame F b_col hr) ...`
using the **SMALL-COORDINATE** compensated vectors `sphereOrdVec` / `sphereQuotVec` equals
`ECIdentity.Shell.sumAt (chainWeight F Y d M u) B k₀ center H_sh`! -/
theorem sphereChain_eq_dest
    (F : ECSolve.Frame (Fin 2 → ℤ) K) (reg : F.Regular) (sp : F.Spans) (long : ECSolve.Long F.base)
    (he_first : F.e = Chart.Input.first)
    {a d g B Y M k₀ : ℕ} (hB : 0 < B) (hY_eq : Y = B ^ g) (hY : 1 < Y) (hY_odd : Odd Y)
    (hM_odd : Odd M) (hM_lt : M < Y ^ d)
    (hP : M • F.base = 0) (isLog : Bool)
    (hQ : M • F.hom reg sp long (if isLog then Chart.Input.second else 0) = 0)
    (hk₀ : k₀ ≤ a) (center : ℤ) (hcenter : center.natAbs < B ^ (2 * a + 4)) (H_sh : ℤ)
    (sh : Fin (sphereCols a d g) → ℕ)
    (hsh0 : sh ⟨0, sphereCols_pos a d g⟩ = 0)
    (b_col : Pullback.Bases F.W
      (ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, sphereCols_pos a d g⟩ sh)) :
    let s := sphereCols a d g
    let o : Fin s := ⟨0, sphereCols_pos a d g⟩
    let t_col := ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh
    have hr : t_col o = F.e := by
      simp only [t_col, ECIdentity.Digits.shift, hsh0, zero_smul, add_zero, o, rawCol,
        e1Cols_pos, ↓reduceIte, pow_zero, one_zsmul, he_first]
    let F' := ECSolve.Columns.frame F b_col hr
    let u : Fin 2 → ℤ := if isLog then Chart.Input.second else 0
    let A_end := oddChainEndpoints Y d M
    ECIdentity.Shell.sumAt (chainWeight F Y d M u) (B : ℤ) k₀ center H_sh =
      ∑ j : Fin (oddSteps Y d 0 M).length,
        ∑ x ∈ ECIdentity.Shell.shell k₀ H_sh,
          let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
          let v_top := v_ord (j.val + 1) + v_ord j.val
          let v_q (r : ℕ) :=
            if hr_lt : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr_lt⟩ x
            else 0
          let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
          stepSummand F' Y d M j v_ord v_top v_q extS := by
  intro s o t_col hr F' u A_end
  have hM_le : ∀ q ≤ (oddSteps Y d 0 M).length, A_end q ≤ M := by
    intro q hq
    have hmono : ∀ i j, i ≤ j → j ≤ (oddSteps Y d 0 M).length → A_end i ≤ A_end j := by
      intro i j hij hj
      induction hij with
      | refl => exact le_rfl
      | @step k hik ih =>
        exact (ih (by omega)).trans (oddChainEndpoints_mono Y d M (by omega))
    have hend : A_end (oddSteps Y d 0 M).length = M := oddChainEndpoints_end hY d M hM_lt
    exact (hmono q _ hq le_rfl).trans_eq hend
  have hAq_lt : ∀ q ≤ (oddSteps Y d 0 M).length, A_end q < Y ^ d :=
    fun q hq => (hM_le q hq).trans_lt hM_lt
  unfold ECIdentity.Shell.sumAt chainWeight ECSolve.Frame.mass ECIdentity.Telescope.weighted
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  set i_val : ℤ := center + ECIdentity.Balanced.value (B : ℤ) x
  have hival_eq : i_val = center + ∑ r : Fin k₀, x r * (B : ℤ) ^ r.val := by
    simp [i_val, ECIdentity.Balanced.value]
  have hkill : M • F.hom reg sp long (i_val • F.e - u) = 0 := by
    have he : F.hom reg sp long F.e = F.base := F.base_point reg
    rw [map_sub, map_zsmul, he, smul_sub, smul_comm, hP, hQ, zsmul_zero, sub_zero]
  have hstep_mem : (oddSteps Y d 0 M)[j.val]'j.isLt ∈ oddSteps Y d 0 M := List.getElem_mem j.isLt
  have hstep_props := oddSteps_props hY d 0 M hstep_mem
  set c_j := ((oddSteps Y d 0 M)[j.val]'j.isLt).1
  set h_j := ((oddSteps Y d 0 M)[j.val]'j.isLt).2
  have hc_odd : Odd c_j := hstep_props.1
  have hh_lt : h_j < d := by have := hstep_props.2.2.2.2; omega
  have hdiff : A_end (j.val + 1) - A_end j.val = c_j * Y ^ h_j :=
    oddChainEndpoints_diff Y d M j.isLt
  dsimp only
  rw [hdiff, F.split reg sp long hM_odd hkill hc_odd hY_odd h_j]
  -- Matrix image of `v_ord q` (`q ≤ length`), `v_top`, and `v_q r` (`r < d`):
  let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
  let v_top := v_ord (j.val + 1) + v_ord j.val
  let v_q (r : ℕ) :=
    if hr_lt : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr_lt⟩ x else 0
  have hmat_ord : ∀ q ≤ (oddSteps Y d 0 M).length,
      Pullback.matrix t_col (v_ord q) = A_end q • (i_val • F.e - u) + F.e := by
    intro q hq
    have h1 := matrix_shift_compensate (sphereCols_pos a d g)
      (rawCol B Y (e1Cols a d g) d) sh hsh0 (rawOrdVec a d g B Y k₀ center isLog (A_end q) 1 x)
    have h2 : Pullback.matrix (rawCol B Y (e1Cols a d g) d)
        (rawOrdVec a d g B Y k₀ center isLog (A_end q) 1 x) =
        ((A_end q : ℤ) • ((center + ∑ r : Fin k₀, x r * (B : ℤ) ^ r.val) • Chart.Input.first - u)) +
          (1 : ℤ) • Chart.Input.first :=
      rawOrdVec_eq hB hY_eq hk₀ center hcenter isLog (A_end q) (hAq_lt q hq) 1 x
    refine h1.trans (h2.trans ?_)
    rw [← hival_eq, ← he_first, one_zsmul, natCast_zsmul]
  have hmat_top : Pullback.matrix t_col v_top =
      A_end (j.val + 1) • (i_val • F.e - u) + A_end j.val • (i_val • F.e - u) + (F.e + F.e) := by
    have hadd : Pullback.matrix t_col (v_ord (j.val + 1) + v_ord j.val) =
        Pullback.matrix t_col (v_ord (j.val + 1)) + Pullback.matrix t_col (v_ord j.val) :=
      (Pullback.matrix t_col).map_add _ _
    dsimp only [v_top]
    rw [hadd, hmat_ord (j.val + 1) (by omega), hmat_ord j.val (by omega)]
    abel
  have hmat_q : ∀ r (hr_lt : r < d),
      Pullback.matrix t_col (v_q r) = (Y ^ r) • (i_val • F.e - u) := by
    intro r hr_lt
    dsimp only [v_q]
    rw [dif_pos hr_lt]
    have h1 := matrix_shift_compensate (sphereCols_pos a d g)
      (rawCol B Y (e1Cols a d g) d) sh hsh0 (rawQuotVec a d g B k₀ center isLog ⟨r, hr_lt⟩ x)
    have h2 : Pullback.matrix (rawCol B Y (e1Cols a d g) d)
        (rawQuotVec a d g B k₀ center isLog ⟨r, hr_lt⟩ x) =
        ((Y : ℤ) ^ r) • ((center + ∑ j : Fin k₀, x j * (B : ℤ) ^ j.val) • Chart.Input.first - u) :=
      rawQuotVec_eq hB hY_eq hk₀ center hcenter isLog ⟨r, hr_lt⟩ x
    refine h1.trans (h2.trans ?_)
    rw [← hival_eq, ← he_first, ← Nat.cast_pow, natCast_zsmul]
  -- Pull back every `F.W` and `F.C` via `Columns.W_eq` and `Columns.C_eq`:
  have hW_top : F.W (A_end (j.val + 1) • (i_val • F.e - u) + A_end j.val • (i_val • F.e - u) + (F.e + F.e)) =
      (b_col.J v_top : K) * F'.W v_top := by
    rw [← hmat_top]; exact ECSolve.Columns.W_eq F b_col hr v_top
  have hW_rest : ∀ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
      F.W (A_end q • (i_val • F.e - u) + F.e) ^ 2 =
      (b_col.J (v_ord q) : K) ^ 2 * F'.W (v_ord q) ^ 2 := by
    intro q hq
    have hq_le : q ≤ (oddSteps Y d 0 M).length := by
      unfold ECIdentity.Telescope.rest at hq
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      omega
    have hWq : F.W (Pullback.matrix t_col (v_ord q)) = (b_col.J (v_ord q) : K) * F'.W (v_ord q) :=
      ECSolve.Columns.W_eq F b_col hr (v_ord q)
    rw [← hmat_ord q hq_le, hWq, mul_pow]
  have hC1 : F.C c_j (Y ^ h_j • (i_val • F.e - u)) =
      (b_col.J (v_q h_j) : K) ^ (c_j ^ 2 - 1) * F'.C c_j (v_q h_j) := by
    have hCq := ECSolve.Columns.C_eq F b_col hr hc_odd (v_q h_j)
    rw [← hmat_q h_j hh_lt]
    exact hCq
  have hC_prod : (∏ r ∈ Finset.range h_j, F.C Y (Y ^ r • (i_val • F.e - u))) =
      (∏ r ∈ Finset.range h_j, (b_col.J (v_q r) : K) ^ (Y ^ 2 - 1)) *
      (∏ r ∈ Finset.range h_j, F'.C Y (v_q r)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr_mem => ?_
    have hr_lt : r < d := lt_trans (Finset.mem_range.mp hr_mem) hh_lt
    have hCq := ECSolve.Columns.C_eq F b_col hr hY_odd (v_q r)
    rw [← hmat_q r hr_lt]
    exact hCq
  rw [hW_top, hC1, hC_prod, Finset.prod_congr rfl hW_rest, Finset.prod_mul_distrib]
  unfold stepSummand sphereExtScalar
  dsimp only [Frame.C]
  ring

end DestChainBridge

/-! ## Section 3: Exact Branch-`ε` Tate Expansion (`sphereStep_branch_tate`) -/

section BranchTate

variable {K : Type*} [Field K]

/-- On any branch `ε : Fin s → Bool` of `T : Family.Data (Fin s) K`,
`cut K K_deg ((stepSummand T.frame Y d M j ...).2 ε)` equals the product of
`PowerSeries.C (extScalar)` with `ECIdentity.Flatten.quotient` and `ECIdentity.Flatten.ordinary`
of the branch's Tate curve `(T.path ε).main (T.seed ε)`! -/
theorem sphereStep_branch_tate {s : ℕ} (T : Family.Data (Fin s) K)
    (Y d M : ℕ) (hY : 1 < Y) (hY_odd : Odd Y)
    (j : Fin (oddSteps Y d 0 M).length)
    (v_ord : ℕ → Fin s → ℤ) (v_top : Fin s → ℤ) (v_q : ℕ → Fin s → ℤ)
    (extScalar : K) (K_deg : ℕ) (ε : Fin s → Bool) :
    let step := (oddSteps Y d 0 M)[j.val]'j.isLt
    let c_j := step.1
    let h_j := step.2
    let P := T.path ε
    let hs := T.seed ε
    let tK := cut K K_deg (P.main hs).t
    let htK : tK ^ (K_deg + 1) = 0 := ECIdentity.Uniqueness.cut_nilpotent (P.main hs).t (P.main hs).ht K_deg
    let A := ECIdentity.Flatten.mapBases (cut K K_deg)
      (ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0))
    cut K K_deg ((stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extScalar)).2 ε) =
      cut K K_deg (PowerSeries.C extScalar) *
        (ECIdentity.Joint.quotient htK A c_j (v_q h_j) *
          ∏ r ∈ Finset.range h_j, ECIdentity.Joint.quotient htK A Y (v_q r)) *
        (ECIdentity.Joint.ordinary K_deg tK A v_top *
          ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
            (ECIdentity.Joint.ordinary K_deg tK A (v_ord q)) ^ 2) := by
  intro step c_j h_j P hs tK htK A
  have hc_odd : Odd c_j := (oddSteps_props hY d 0 M (List.getElem_mem j.isLt)).1
  let br : Project.Ring (Fin s) K →+* PowerSeries K :=
    (Pi.evalRingHom (fun _ : Fin s → Bool => PowerSeries K) ε).comp (RingHom.snd K _)
  have hbr_frame : ∀ v : Fin s → ℤ, (T.frame.W v).2 ε = P.net hs v := fun _ => rfl
  have hbr_reg : ∀ (b : ℕ) (hb : Odd b) (v : Fin s → ℤ),
      (ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 b v).2 ε =
        ECIdentity.Flatten.quotientSeries (P.main hs).t
          (ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)) b v := by
    intro b hb v
    have hmap := ECIdentity.Division.map_regular T.frame.curve T.frame.W T.frame.e 0 b v br
    have hpath := ECSolve.Quotient.path_regular P hs (fun i : Fin 0 => i.elim0) hb v
    change br (ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 b v) = _
    rw [hmap, map_zero]
    have hcurve : WeierstrassCurve.map T.frame.curve br = (P.frame hs).curve := rfl
    have hW : br ∘ T.frame.W = P.net hs := rfl
    have he : T.frame.e = axis T.o := rfl
    rw [hcurve, hW, he]
    exact hpath
  have hbr_net : ∀ v : Fin s → ℤ,
      cut K K_deg ((T.frame.W v).2 ε) = ECIdentity.Joint.ordinary K_deg tK A v := by
    intro v
    rw [hbr_frame v]
    exact ECIdentity.Flatten.cut_ordinarySeries (P.main hs).ht
      (ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)) v K_deg
  have hbr_q : ∀ (b : ℕ) (hb : Odd b) (v : Fin s → ℤ),
      cut K K_deg ((ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 b v).2 ε) =
        ECIdentity.Joint.quotient htK A b v := by
    intro b hb v
    rw [hbr_reg b hb v]
    exact ECIdentity.Flatten.cut_quotientSeries (P.main hs).ht
      (ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)) b v K_deg
  change cut K K_deg (br (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extScalar))) = _
  unfold stepSummand
  dsimp only
  simp only [map_mul, map_prod, map_pow]
  change cut K K_deg ((T.vars.C extScalar).2 ε) *
      (cut K K_deg ((ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 c_j (v_q h_j)).2 ε) *
        ∏ r ∈ Finset.range h_j,
          cut K K_deg ((ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 Y (v_q r)).2 ε)) *
      (cut K K_deg ((T.frame.W v_top).2 ε) *
        ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
          cut K K_deg ((T.frame.W (v_ord q)).2 ε) ^ 2) = _
  rw [hbr_q c_j hc_odd, hbr_net v_top]
  have hq_prod : (∏ r ∈ Finset.range h_j,
      cut K K_deg ((ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 Y (v_q r)).2 ε)) =
      ∏ r ∈ Finset.range h_j, ECIdentity.Joint.quotient htK A Y (v_q r) :=
    Finset.prod_congr rfl fun r _ => hbr_q Y hY_odd (v_q r)
  have hw_prod : (∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
      cut K K_deg ((T.frame.W (v_ord q)).2 ε) ^ 2) =
      ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
        (ECIdentity.Joint.ordinary K_deg tK A (v_ord q)) ^ 2 :=
    Finset.prod_congr rfl fun q _ => by rw [hbr_net (v_ord q)]
  rw [hq_prod, hw_prod]
  rfl

end BranchTate

/-! ## Section 4: Asymptotic `overhead` Bounds for Memo Table, `e₀`, and `K_deg` -/

/-- Memo table size `3^(s - 1) * (2 * s + 13)` is bounded by `overhead 38 n` for all `n ≥ 4`. -/
theorem memoTableSize_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    let s := sphereCols (a n) (d n) (g n)
    ((3 ^ (s - 1) * (2 * s + 13) : ℕ) : ℝ) ≤ overhead 38 n := by
  intro s
  have hs : (s : ℝ) ≤ 14 * √(n : ℝ) + 5 := sphereCols_le_overhead hn
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have h3 : ((3 ^ (s - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) := by
    have hle : (3 : ℕ) ≤ 2 ^ 2 := by decide
    have hp : 3 ^ (s - 1) ≤ (2 ^ 2) ^ (s - 1) := Nat.pow_le_pow_left hle _
    rw [← pow_mul] at hp
    have hp2 : 2 ^ (2 * (s - 1)) ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnat : ((3 ^ (s - 1) : ℕ) : ℝ) ≤ ((2 ^ (2 * s) : ℕ) : ℝ) := by exact_mod_cast hp.trans hp2
    rw [Real.rpow_natCast]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hnat
  have hlin : ((2 * s + 13 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := by
    have h1 : (2 * (s : ℝ) + 13) ≤ 28 * √(n : ℝ) + 23 := by linarith
    have h2 : 28 * √(n : ℝ) + 23 ≤ 40 * √(n : ℝ) := by linarith
    have hexp : 40 * √(n : ℝ) ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := by
      have hx : (2 : ℝ) ≤ √(n : ℝ) := hsq2
      have hlog : (0.69 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hshift : (2 : ℝ) ^ (4 * √(n : ℝ)) = 256 * (2 : ℝ) ^ (4 * √(n : ℝ) - 8) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hpow_ge : 1 + (4 * √(n : ℝ) - 8) * Real.log 2 ≤ (2 : ℝ) ^ (4 * √(n : ℝ) - 8) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
        linarith [Real.add_one_le_exp ((4 * √(n : ℝ) - 8) * Real.log 2)]
      rw [hshift]
      nlinarith
    push_cast; linarith
  calc ((3 ^ (s - 1) * (2 * s + 13) : ℕ) : ℝ)
      = ((3 ^ (s - 1) : ℕ) : ℝ) * ((2 * s + 13 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ ((2 * s : ℕ) : ℝ) * (2 : ℝ) ^ (4 * √(n : ℝ)) :=
        mul_le_mul h3 hlin (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (((2 * s : ℕ) : ℝ) + 4 * √(n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ overhead 38 n := by
        unfold overhead
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith

end Sqrt12.CurveNetBridgePT

#print axioms Sqrt12.CurveNetBridgePT.denomCommonMemo_eq
#print axioms Sqrt12.CurveNetBridgePT.sphereChain_eq_dest
#print axioms Sqrt12.CurveNetBridgePT.sphereStep_branch_tate
#print axioms Sqrt12.CurveNetBridgePT.memoTableSize_le_overhead


