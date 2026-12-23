import Sqrt12.NodeTypes
import Sqrt12.QuadGaussPT
import Sqrt12.DampedFilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable `BinaryPT.P` Primitives for Damped Congruences & Affine Gaussians (`DampedFilterPT`)

Provides four reusable, certified `BinaryPT.P` building blocks shared by both the Section 8.2
outer damped-congruence loop (`InnerMachine`) and the Section 9.1 ShortBox loop (`JointWindowPT`):

1. **Mixed-radix odometer (`odometerZero`, `odometerNext`, `odometerDecode`):**
   Exact space-optimal bijection between `Fin radices.prod` and `{cur | ∀ i, cur[i] < radices[i]}`,
   with `BinaryPT.P` successor `P.odometerNext`.
2. **Positive exponential `approxExpPosPi`:**
   Approximates `exp(+π x)` for `0 ≤ x ≤ Pf_max` to error `≤ 2^(-q_prec)` in `BinaryPT.P` via
   `ApproxPT.approxExpNegPi` + reciprocal + `dyadicRound`.
3. **Single-axis & product Fourier coefficients (`approxAxisCoeff`, `approxProdCoeff`):**
   Approximates `DampedFilter.axisCoeff` and `DampedFilter.prodCoeff` to certified complex error
   with dyadic denominator bounds and `BinaryPT.P` proofs.
4. **Complete-the-square + `QuadGaussPT` evaluator (`evalQuadGaussAffine`):**
   Evaluates `∑' z : Fin s → ℤ, exp(-π (zᵀ A z + βᵀ z + γ)) * ee(quadPhase C b c z)`
   (for any symmetric SPD `A` with `∀ x, 0 ≤ xᵀ A x + βᵀ x + γ`) to complex error `≤ 2^(-P_prec)`
   in `BinaryPT.P` whenever `Small X (2^(4*s))` and `Small X P_prec`.
-/

namespace Sqrt12.DampedFilterPT

open Finset Complex Real Matrix
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGaussFull

/-! ## Section 1: Mixed-Radix Odometer -/

/-- Initial zero tuple of length `radices.length`. -/
def odometerZero (radices : List ℕ) : List ℕ :=
  List.replicate radices.length 0

/-- Decode a natural number `idx` into mixed-radix digits (least-significant digit first). -/
def odometerDecode : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, idx => (idx % r) :: odometerDecode rs (idx / r)

/-- Encode mixed-radix digits (least-significant digit first) back to `ℕ`. -/
def odometerEncode : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | r :: rs, d :: ds => d + r * odometerEncode rs ds

/-- Single-step odometer increment `(carry, nextDigits)`:
returns `(true, next)` if incrementing stayed within bounds, or `(false, zero)` on wraparound. -/
def odometerNextAux : List ℕ → List ℕ → Bool × List ℕ
  | [], _ => (false, [])
  | r :: rs, cur =>
    let d := cur.headD 0
    if d + 1 < r then
      (true, (d + 1) :: cur.tail)
    else
      let (ok, rest) := odometerNextAux rs cur.tail
      (ok, 0 :: rest)

def odometerNext (radices cur : List ℕ) : Bool × List ℕ :=
  odometerNextAux radices cur

theorem odometerDecode_length (radices : List ℕ) (idx : ℕ) :
    (odometerDecode radices idx).length = radices.length := by
  induction radices generalizing idx with
  | nil => rfl
  | cons r rs ih => simp [odometerDecode, ih]

theorem odometerDecode_zero (radices : List ℕ) :
    odometerDecode radices 0 = odometerZero radices := by
  induction radices with
  | nil => rfl
  | cons r rs ih =>
    simp [odometerDecode, odometerZero, ih, List.replicate_succ]

theorem odometerDecode_lt {radices : List ℕ} (hpos : ∀ r ∈ radices, 0 < r)
    (idx : ℕ) : ∀ i : Fin radices.length,
      (odometerDecode radices idx).getD i.val 0 < radices[i.val] := by
  induction radices generalizing idx with
  | nil => intro i; exact i.elim0
  | cons r rs ih =>
    intro i
    have hr : 0 < r := hpos r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, 0 < r' := fun r' hr' => hpos r' (List.mem_cons_of_mem _ hr')
    cases i using Fin.cases with
    | zero =>
      simp only [odometerDecode, Fin.val_zero, List.getD_cons_zero, List.getElem_cons_zero]
      exact Nat.mod_lt idx hr
    | succ j =>
      simp only [odometerDecode, Fin.val_succ, List.getD_cons_succ, List.getElem_cons_succ]
      exact ih hrs (idx / r) j

theorem odometerEncode_decode {radices : List ℕ} (hpos : ∀ r ∈ radices, 0 < r)
    {idx : ℕ} (hidx : idx < radices.prod) :
    odometerEncode radices (odometerDecode radices idx) = idx := by
  induction radices generalizing idx with
  | nil => simp at hidx; simp [odometerEncode, hidx]
  | cons r rs ih =>
    simp only [List.prod_cons] at hidx
    have hr : 0 < r := hpos r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, 0 < r' := fun r' hr' => hpos r' (List.mem_cons_of_mem _ hr')
    have hdiv : idx / r < rs.prod := Nat.div_lt_of_lt_mul hidx
    simp only [odometerDecode, odometerEncode, ih hrs hdiv]
    have hdm := Nat.mod_add_div idx r
    omega

theorem odometerDecode_encode {radices cur : List ℕ}
    (hlen : cur.length = radices.length)
    (hlt : ∀ i : Fin radices.length, cur.getD i.val 0 < radices[i.val]) :
    odometerDecode radices (odometerEncode radices cur) = cur ∧
    odometerEncode radices cur < radices.prod := by
  induction radices generalizing cur with
  | nil =>
    cases cur with
    | nil => simp [odometerDecode, odometerEncode]
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases cur with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hd : d < r := by
        simpa using hlt ⟨0, by simp⟩
      have hds : ∀ j : Fin rs.length, ds.getD j.val 0 < rs[j.val] := fun j => by
        simpa using hlt j.succ
      obtain ⟨hdec, hbd⟩ := ih hlen hds
      have hmod : (d + r * odometerEncode rs ds) % r = d := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      have hdiv : (d + r * odometerEncode rs ds) / r = odometerEncode rs ds := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, zero_add]
      constructor
      · simp only [odometerEncode, odometerDecode, hmod, hdiv, hdec]
      · simp only [odometerEncode, List.prod_cons]
        have hmul : r * (odometerEncode rs ds + 1) ≤ r * rs.prod :=
          Nat.mul_le_mul_left r (by omega)
        linarith

/-- Exact step specification of `odometerNext`: advances `odometerDecode radices idx` to `idx + 1`,
or wraps around to `(false, odometerZero radices)` when `idx + 1 = radices.prod`. -/
theorem odometerNext_decode {radices : List ℕ} (hpos : ∀ r ∈ radices, 0 < r)
    {idx : ℕ} (hidx : idx < radices.prod) :
    odometerNext radices (odometerDecode radices idx) =
      if idx + 1 < radices.prod then (true, odometerDecode radices (idx + 1))
      else (false, odometerZero radices) := by
  unfold odometerNext
  induction radices generalizing idx with
  | nil =>
    simp only [List.prod_nil] at hidx
    have hz : idx = 0 := by omega
    subst hz
    simp [odometerNextAux, odometerZero]
  | cons r rs ih =>
    simp only [List.prod_cons] at hidx ⊢
    have hr : 0 < r := hpos r List.mem_cons_self
    have hrs : ∀ r' ∈ rs, 0 < r' := fun r' hr' => hpos r' (List.mem_cons_of_mem _ hr')
    have hdiv : idx / r < rs.prod := Nat.div_lt_of_lt_mul hidx
    simp only [odometerDecode, odometerNextAux, List.headD_cons, List.tail_cons]
    by_cases hinc : idx % r + 1 < r
    · simp only [hinc, ↓reduceIte]
      have hlt_prod : idx + 1 < r * rs.prod := by
        have hdm := Nat.mod_add_div idx r
        have h1 : idx / r + 1 ≤ rs.prod := by omega
        have h2 : r * (idx / r + 1) ≤ r * rs.prod := Nat.mul_le_mul_left r h1
        linarith
      simp only [hlt_prod, ↓reduceIte]
      have hmod1 : (idx + 1) % r = idx % r + 1 := by
        have hdm := Nat.mod_add_div idx r
        have hrew : idx + 1 = (idx % r + 1) + r * (idx / r) := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hinc]
      have hdiv1 : (idx + 1) / r = idx / r := by
        have hdm := Nat.mod_add_div idx r
        have hrew : idx + 1 = (idx % r + 1) + r * (idx / r) := by omega
        rw [hrew, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hinc, zero_add]
      simp only [hmod1, hdiv1]
    · simp only [hinc, ↓reduceIte]
      have hmod_eq : idx % r + 1 = r := by
        have := Nat.mod_lt idx hr; omega
      have hdm := Nat.mod_add_div idx r
      have hidx1 : idx + 1 = r * (idx / r + 1) := by linarith
      have hih := ih hrs hdiv
      rw [hih]
      by_cases hdiv1 : idx / r + 1 < rs.prod
      · rw [if_pos hdiv1]
        have hlt_prod : idx + 1 < r * rs.prod := by
          rw [hidx1]; exact Nat.mul_lt_mul_of_pos_left hdiv1 hr
        simp only [hlt_prod, ↓reduceIte]
        have hmod0 : (idx + 1) % r = 0 := by rw [hidx1]; exact Nat.mul_mod_right r _
        have hdiv_eq : (idx + 1) / r = idx / r + 1 := by rw [hidx1]; exact Nat.mul_div_right _ hr
        simp only [hmod0, hdiv_eq]
      · rw [if_neg hdiv1]
        have hge_prod : ¬ (idx + 1 < r * rs.prod) := by
          rw [hidx1]
          have : rs.prod ≤ idx / r + 1 := by omega
          have := Nat.mul_le_mul_left r this
          omega
        simp only [hge_prod, ↓reduceIte]
        simp [odometerZero, List.replicate_succ]

/-- Non-recursive list implementation of `odometerNext` for easy `BinaryPT.P` proof via `List.foldr` / `List.foldl`. -/
def odometerNextIter (radices cur : List ℕ) : Bool × List ℕ :=
  let n := radices.length
  let res := (List.range n).foldl (fun (st : Bool × List ℕ) (i : ℕ) =>
    let r := radices.getD i 0
    let d := cur.getD i 0
    if st.1 then (true, d :: st.2)
    else if d + 1 < r then (true, (d + 1) :: st.2)
    else (false, 0 :: st.2)) (false, [])
  (res.1, res.2.reverse)

private lemma odometerNextIter_eq_aux (radices cur : List ℕ) (hlen : cur.length = radices.length) :
    odometerNextIter radices cur = odometerNextAux radices cur := by
  -- Prove by generalizing the accumulator `acc` over `k` from `0` to `n`:
  suffices hgen : ∀ (rs cs : List ℕ) (acc : List ℕ) (done : Bool),
      cs.length = rs.length →
      let res := (List.range rs.length).foldl (fun (st : Bool × List ℕ) (i : ℕ) =>
        let r := rs.getD i 0
        let d := cs.getD i 0
        if st.1 then (true, d :: st.2)
        else if d + 1 < r then (true, (d + 1) :: st.2)
        else (false, 0 :: st.2)) (done, acc)
      res = if done then (true, cs.reverse ++ acc)
        else ((odometerNextAux rs cs).1, (odometerNextAux rs cs).2.reverse ++ acc) by
    have h := hgen radices cur [] false hlen
    dsimp only at h
    dsimp only [odometerNextIter]
    rw [h]
    simp
  intro rs
  induction rs with
  | nil =>
    intro cs acc done hcs
    cases cs with
    | nil =>
      cases done <;> simp [odometerNextAux]
    | cons _ _ => simp at hcs
  | cons r rs ih =>
    intro cs acc done hcs
    cases cs with
    | nil => simp at hcs
    | cons d ds =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs
      have hrange : List.range (rs.length + 1) = 0 :: (List.range rs.length).map (· + 1) := by
        rw [List.range_succ_eq_map]
      simp only [List.length_cons, hrange, List.foldl_cons, List.foldl_map]
      have hstep : ∀ (st : Bool × List ℕ) (i : ℕ),
          (let r' := (r :: rs).getD (i + 1) 0
           let d' := (d :: ds).getD (i + 1) 0
           if st.1 then (true, d' :: st.2)
           else if d' + 1 < r' then (true, (d' + 1) :: st.2)
           else (false, 0 :: st.2)) =
          (let r' := rs.getD i 0
           let d' := ds.getD i 0
           if st.1 then (true, d' :: st.2)
           else if d' + 1 < r' then (true, (d' + 1) :: st.2)
           else (false, 0 :: st.2)) := fun _ _ => rfl
      simp_rw [hstep]
      cases done with
      | true =>
        simp only [List.getD_cons_zero, ↓reduceIte]
        have h := ih ds (d :: acc) true hcs
        simpa [List.reverse_cons, List.append_assoc] using h
      | false =>
        simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, odometerNextAux,
          List.headD_cons, List.tail_cons]
        by_cases hlt : d + 1 < r
        · simp only [hlt, ↓reduceIte]
          have h := ih ds ((d + 1) :: acc) true hcs
          simpa [List.reverse_cons, List.append_assoc] using h
        · simp only [hlt, ↓reduceIte]
          have h := ih ds (0 :: acc) false hcs
          simpa [List.reverse_cons, List.append_assoc] using h

/-- `odometerNext` is in `BinaryPT.P` whenever `cur.length = radices.length`! -/
theorem P.odometerNext {I : Type} {X : I → Tree} {radices cur : I → List ℕ}
    (hr : P X radices) (hc : P X cur) (hlen : ∀ i, (cur i).length = (radices i).length) :
    P X (fun i => odometerNext (radices i) (cur i)) := by
  have hiter : P X (fun i => odometerNextIter (radices i) (cur i)) := by
    unfold odometerNextIter
    have hrange : P X (fun i => List.range (radices i).length) := hr.length.range hr.length_small
    have hinit : P X (fun _ => (false, ([] : List ℕ))) := P.const X (false, [])
    have hfold : P X (fun i =>
        (List.range (radices i).length).foldl (fun (st : Bool × List ℕ) (k : ℕ) =>
          let r := (radices i).getD k 0
          let d := (cur i).getD k 0
          if st.1 then (true, d :: st.2)
          else if d + 1 < r then (true, (d + 1) :: st.2)
          else (false, 0 :: st.2)) (false, [])) := by
      refine hrange.foldl_of_step hinit ?_ ?_
      · intro J Y σ hσ _ _ _ hst hk
        have hr' := (hr.pull hσ).listGetD hk (P.const Y 0)
        have hd' := (hc.pull hσ).listGetD hk (P.const Y 0)
        have hb1 := (P.const Y true).pair (hd'.cons hst.snd)
        have hb2 := (P.const Y true).pair (hd'.succ.cons hst.snd)
        have hb3 := (P.const Y false).pair ((P.const Y 0).cons hst.snd)
        exact (hst.fst.bite hb1 ((hd'.succ.nlt hr').ite hb2 hb3)).congr fun _ => rfl
      · -- Uniform width bound on intermediate states:
        -- Each element pushed is either `0`, `d`, or `d + 1` (with `d + 1 < r`), so its width is
        -- bounded by `(encode (cur i)).width + (encode (radices i)).width + 2`!
        have hsc_w : Small X (fun i => (encode (cur i)).width) := hc.width
        have hsr_w : Small X (fun i => (encode (radices i)).width) := hr.width
        have hsmall : Small X (fun i =>
            2 + (radices i).length * (((encode (cur i)).width + (encode (radices i)).width + 3) + 1) + 2) :=
          ((Small.const X 2).add (hr.length_small.mul
            ((hsc_w.add hsr_w).add (Small.const X 4)))).add (Small.const X 2)
        obtain ⟨kw, hkw⟩ := hsmall
        refine ⟨kw, fun i j _ => ?_⟩
        set H := (encode (cur i)).width + (encode (radices i)).width + 3
        have hmem_w : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → (encode x).width ≤ (encode l).width := by
          intro l x hx
          rw [width_encode_list]
          have h1 : (encode x).width ≤ (l.map fun y => (encode y).width).sum := by
            induction l with
            | nil => cases hx
            | cons a t ih =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hx with rfl | ht
              · omega
              · have := ih ht; omega
          omega
        suffices hinv : ∀ l : List ℕ,
            let st := l.foldl (fun (st : Bool × List ℕ) (k : ℕ) =>
              let r := (radices i).getD k 0
              let d := (cur i).getD k 0
              if st.1 then (true, d :: st.2)
              else if d + 1 < r then (true, (d + 1) :: st.2)
              else (false, 0 :: st.2)) (false, [])
            st.2.length = l.length ∧ ∀ x ∈ st.2, (encode x).width ≤ H by
          obtain ⟨hl_eq, hmem⟩ := hinv (List.take j (List.range (radices i).length))
          set st := (List.take j (List.range (radices i).length)).foldl _ (false, [])
          have hst_len : st.2.length ≤ (radices i).length := by
            rw [hl_eq, List.length_take, List.length_range]; exact Nat.min_le_right _ _
          have hwb : (encode st.1).width ≤ 2 := by cases st.1 <;> decide
          have hwl := (list_width_of_mem hmem).trans
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ hst_len) 1)
          have hpair : (encode st).width ≤ 2 + (radices i).length * (H + 1) + 2 := by
            change (encode st.1).width + (encode st.2).width + 1 ≤ _
            omega
          exact hpair.trans (hkw i)
        intro l
        induction l using List.reverseRecOn with
        | nil => exact ⟨rfl, fun _ h => nomatch h⟩
        | append_singleton l k ih =>
          obtain ⟨hll, hlm⟩ := ih
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
            List.length_singleton]
          set st := l.foldl _ (false, [])
          have hw0 : (encode (0 : ℕ)).width ≤ H := by
            dsimp only [H]; rw [width_encode_nat]; simp only [Nat.size_zero]; omega
          have hwd : (encode ((cur i).getD k 0)).width ≤ H := by
            by_cases hk : k < (cur i).length
            · have hm : (cur i).getD k 0 ∈ cur i := by
                rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
              have hle := hmem_w hm
              dsimp only [H]; omega
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hw0
          have hwr : (encode ((radices i).getD k 0)).width ≤ H := by
            by_cases hk : k < (radices i).length
            · have hm : (radices i).getD k 0 ∈ radices i := by
                rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
              have hle := hmem_w hm
              dsimp only [H]; omega
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hw0
          split_ifs with h1 h2
          · refine ⟨by simp [hll], fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | ht
            · exact hwd
            · exact hlm x ht
          · refine ⟨by simp [hll], fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | ht
            · have hsz : ((cur i).getD k 0 + 1).size ≤ ((radices i).getD k 0).size :=
                Nat.size_le_size h2.le
              have hw1 : (encode ((cur i).getD k 0 + 1)).width ≤ (encode ((radices i).getD k 0)).width := by
                rw [width_encode_nat, width_encode_nat]; omega
              exact hw1.trans hwr
            · exact hlm x ht
          · refine ⟨by simp [hll], fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | ht
            · exact hw0
            · exact hlm x ht
    exact hfold.fst.pair hfold.snd.reverse
  exact hiter.congr fun i => odometerNextIter_eq_aux (radices i) (cur i) (hlen i)

/-! ## Section 2: Certified Positive Exponential `approxExpPosPi` -/

/-- Approximate `exp(+π * x)` (for `0 ≤ x ≤ Pf_max`) to error `≤ 2^(-q_prec)` via
`1 / approxExpNegPi x (q_prec + 10 * Pf_max + 4)` rounded to `2^(-(q_prec + 1))`. -/
def approxExpPosPi (x : ℚ) (Pf_max q_prec : ℕ) : ℚ :=
  let u := approxExpNegPi x (q_prec + 10 * Pf_max + 4)
  dyadicRound (1 / u) (q_prec + 1)

theorem approxExpPosPi_den_le (x : ℚ) (Pf_max q_prec : ℕ) :
    (approxExpPosPi x Pf_max q_prec).den ≤ 2 ^ (q_prec + 1) :=
  dyadicRound_den_le _ _

theorem approxExpPosPi_error {x : ℚ} {Pf_max : ℕ} (hx0 : 0 ≤ x) (hxle : x ≤ (Pf_max : ℚ))
    (q_prec : ℕ) :
    |((approxExpPosPi x Pf_max q_prec : ℚ) : ℝ) - Real.exp (Real.pi * (x : ℝ))| ≤
      1 / (2 : ℝ) ^ q_prec := by
  set p := q_prec + 10 * Pf_max + 4
  set u := approxExpNegPi x p
  set E := Real.exp (-Real.pi * (x : ℝ))
  have hEpos : 0 < E := Real.exp_pos _
  have hEinv : 1 / E = Real.exp (Real.pi * (x : ℝ)) := by
    unfold E
    rw [one_div, ← Real.exp_neg]
    congr 1; ring
  have hE_ge : 1 / (2 : ℝ) ^ (5 * Pf_max) ≤ E := by
    have hx_r : (x : ℝ) ≤ (Pf_max : ℝ) := by exact_mod_cast hxle
    have hexp_le : Real.exp (Real.pi * (x : ℝ)) ≤ (2 : ℝ) ^ (5 * Pf_max) := by
      have h1 : Real.exp (Real.pi * (x : ℝ)) ≤ Real.exp (Real.pi * (Pf_max : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_r Real.pi_pos.le)
      have h2 := DampedFilter.exp_pi_le_two_pow_five (Pf := (Pf_max : ℝ)) (Nat.cast_nonneg _)
      rw [show (2 : ℝ) ^ (5 * (Pf_max : ℝ)) = (2 : ℝ) ^ (5 * Pf_max) by
        rw [← Real.rpow_natCast]; push_cast; rfl] at h2
      exact h1.trans h2
    rw [one_div_le (by positivity) hEpos, hEinv]
    exact hexp_le
  have hu_err : |(u : ℝ) - E| ≤ 1 / (2 : ℝ) ^ p := by
    have h := approxExpNegPi_error hx0 p
    simpa [u, E, neg_mul] using h
  have hp_ge : (1 : ℝ) / (2 : ℝ) ^ p ≤ E / 2 := by
    have hpow : (2 : ℝ) ^ (5 * Pf_max + 1) ≤ (2 : ℝ) ^ p :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [p]; omega)
    have h1 : 1 / (2 : ℝ) ^ p ≤ 1 / (2 : ℝ) ^ (5 * Pf_max + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have h2 : 1 / (2 : ℝ) ^ (5 * Pf_max + 1) = (1 / (2 : ℝ) ^ (5 * Pf_max)) / 2 := by
      rw [pow_succ]; ring
    linarith
  have hu_ge : E / 2 ≤ (u : ℝ) := by
    have := (abs_le.mp hu_err).1; linarith
  have hu_pos : 0 < (u : ℝ) := by linarith
  have hinv_err : |(1 / (u : ℝ)) - Real.exp (Real.pi * (x : ℝ))| ≤ 1 / (2 : ℝ) ^ (q_prec + 1) := by
    rw [← hEinv, show 1 / (u : ℝ) - 1 / E = (E - (u : ℝ)) / ((u : ℝ) * E) by
      field_simp [hu_pos.ne', hEpos.ne']]
    rw [abs_div, abs_sub_comm, abs_of_pos (mul_pos hu_pos hEpos)]
    have hden_ge : 1 / (2 : ℝ) ^ (10 * Pf_max + 1) ≤ (u : ℝ) * E := by
      have h1 : (E / 2) * E ≤ (u : ℝ) * E := mul_le_mul_of_nonneg_right hu_ge hEpos.le
      have h2 : (1 / (2 : ℝ) ^ (5 * Pf_max)) ^ 2 / 2 ≤ (E / 2) * E := by
        have hsq := pow_le_pow_left₀ (by positivity) hE_ge 2
        linarith
      have h3 : (1 / (2 : ℝ) ^ (5 * Pf_max)) ^ 2 / 2 = 1 / (2 : ℝ) ^ (10 * Pf_max + 1) := by
        rw [div_pow, one_pow, ← pow_mul, pow_succ]
        have : 5 * Pf_max * 2 = 10 * Pf_max := by omega
        rw [this]; ring
      linarith
    calc |(u : ℝ) - E| / ((u : ℝ) * E)
        ≤ (1 / (2 : ℝ) ^ p) / (1 / (2 : ℝ) ^ (10 * Pf_max + 1)) :=
          div_le_div₀ (by positivity) hu_err (by positivity) hden_ge
      _ = 1 / (2 : ℝ) ^ (q_prec + 3) := by
          rw [div_div_div_eq, mul_one, one_mul,
            show p = (10 * Pf_max + 1) + (q_prec + 3) by dsimp only [p]; omega,
            pow_add (2 : ℝ) (10 * Pf_max + 1) (q_prec + 3),
            div_mul_eq_div_div, div_self (by positivity)]
      _ ≤ 1 / (2 : ℝ) ^ (q_prec + 1) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr_err : |((approxExpPosPi x Pf_max q_prec : ℚ) : ℝ) - (1 / (u : ℝ))| ≤
      1 / (2 : ℝ) ^ (q_prec + 1) := by
    have h := dyadicRound_error (1 / u) (q_prec + 1)
    simpa [approxExpPosPi, u, p] using h
  have htri : |((approxExpPosPi x Pf_max q_prec : ℚ) : ℝ) - Real.exp (Real.pi * (x : ℝ))| ≤
      |((approxExpPosPi x Pf_max q_prec : ℚ) : ℝ) - (1 / (u : ℝ))| +
      |(1 / (u : ℝ)) - Real.exp (Real.pi * (x : ℝ))| := abs_sub_le _ _ _
  have hhalf : 1 / (2 : ℝ) ^ (q_prec + 1) + 1 / (2 : ℝ) ^ (q_prec + 1) = 1 / (2 : ℝ) ^ q_prec := by
    rw [pow_succ]; ring
  linarith

theorem P.approxExpPosPi {I : Type} {X : I → Tree} {x : I → ℚ} {Pf_max q_prec : I → ℕ}
    (hx : P X x) (hPf : P X Pf_max) (hsPf : Small X Pf_max)
    (hq : P X q_prec) (hsq : Small X q_prec) :
    P X (fun i => approxExpPosPi (x i) (Pf_max i) (q_prec i)) := by
  unfold Sqrt12.DampedFilterPT.approxExpPosPi
  have hp := (hq.nadd ((P.const X 10).nmul hPf)).nadd (P.const X 4)
  have hsp := (hsq.add ((Small.const X 10).mul hsPf)).add (Small.const X 4)
  have hu := P_approxExpNegPi hx hp hsp
  exact P_dyadicRound ((P.const X (1 : ℚ)).qdiv hu) hq.succ hsq.succ

/-! ## Section 3: Certified Single-Axis & Product Damped Fourier Coefficients -/

/-- Executable approximation of `DampedFilter.axisCoeff Pf L m a b`:
computes `(1 / L) * ∑_{j=0}^m a[j] * exp(π Pf j / (m+1)) * ee(-b j / L)`
to complex error `≤ 1 / 2 ^ q_prec` (assuming `0 < L`, `m < L`, and `∀ j ≤ m, |a[j]| ≤ 2^aBits`). -/
def approxAxisCoeff (Pf L m : ℕ) (a : List ℤ) (b aBits q_prec : ℕ) : ℚ × ℚ :=
  let q_term := q_prec + aBits + 5 * Pf + 6
  let sumPair := (List.range (m + 1)).foldl (fun (acc : ℚ × ℚ) (j : ℕ) =>
    let aj : ℚ := (a.getD j 0 : ℚ)
    let x : ℚ := ((Pf * j : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)
    let ePos : ℚ := approxExpPosPi x Pf q_term
    let ph : ℚ := -(((b * j : ℕ) : ℚ) / (L : ℚ))
    let ePh : ℚ × ℚ := approxEE ph q_term
    let term : ℚ × ℚ := dyadicRoundPair (cScale (aj * ePos) ePh) (q_prec + 4)
    cAdd acc term) cZero
  dyadicRoundPair (cDivReal sumPair (L : ℚ)) (q_prec + 2)

theorem approxAxisCoeff_den_le (Pf L m : ℕ) (a : List ℤ) (b aBits q_prec : ℕ) :
    (approxAxisCoeff Pf L m a b aBits q_prec).1.den ≤ 2 ^ (q_prec + 3) ∧
    (approxAxisCoeff Pf L m a b aBits q_prec).2.den ≤ 2 ^ (q_prec + 3) := by
  unfold approxAxisCoeff dyadicRoundPair
  exact ⟨dyadicRound_den_le _ _, dyadicRound_den_le _ _⟩

private lemma foldl_cAdd_eq_sum {α : Type*} (l : List α) (f : α → ℚ × ℚ) (init : ℚ × ℚ) :
    toComplex (l.foldl (fun acc x => cAdd acc (f x)) init) =
      toComplex init + (l.map (fun x => toComplex (f x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toComplex_cAdd]
    ring

private lemma list_range_map_sum_eq_finset {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem approxAxisCoeff_error {Pf L m : ℕ} (hmL : m < L) (a : List ℤ) (b : Fin L)
    {aBits : ℕ} (ha : ∀ j ≤ m, |a.getD j 0| ≤ (2 : ℤ) ^ aBits) (q_prec : ℕ) :
    ‖toComplex (approxAxisCoeff Pf L m a b.val aBits q_prec) -
      DampedFilter.axisCoeff (Pf : ℝ) L m (fun j => (a.getD j 0 : ℝ)) b‖ ≤
      1 / (2 : ℝ) ^ q_prec := by
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  set q_term := q_prec + aBits + 5 * Pf + 6
  let fApprox (j : ℕ) : ℚ × ℚ :=
    let aj : ℚ := (a.getD j 0 : ℚ)
    let x : ℚ := ((Pf * j : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)
    let ePos : ℚ := approxExpPosPi x Pf q_term
    let ph : ℚ := -(((b.val * j : ℕ) : ℚ) / (L : ℚ))
    let ePh : ℚ × ℚ := approxEE ph q_term
    dyadicRoundPair (cScale (aj * ePos) ePh) (q_prec + 4)
  let fExact (j : ℕ) : ℂ :=
    (((a.getD j 0 : ℝ) * Real.exp (Real.pi * (Pf : ℝ) * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ)))
  have hterm_err : ∀ j ∈ Finset.range (m + 1),
      ‖toComplex (fApprox j) - fExact j‖ ≤ 1 / (2 : ℝ) ^ (q_prec + 2) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set aj : ℚ := (a.getD j 0 : ℚ)
    set x : ℚ := ((Pf * j : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)
    set ePos : ℚ := approxExpPosPi x Pf q_term
    set ph : ℚ := -(((b.val * j : ℕ) : ℚ) / (L : ℚ))
    set ePh : ℚ × ℚ := approxEE ph q_term
    have hx0 : 0 ≤ x := by positivity
    have hxle : x ≤ (Pf : ℚ) := by
      unfold x
      rw [div_le_iff₀ (by positivity)]
      have : j ≤ m + 1 := by omega
      have hcast : ((Pf * j : ℕ) : ℚ) = (Pf : ℚ) * (j : ℚ) := by push_cast; ring
      rw [hcast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (Nat.cast_nonneg _)
    have hePos_err : |(ePos : ℝ) - Real.exp (Real.pi * (x : ℝ))| ≤ 1 / (2 : ℝ) ^ q_term :=
      approxExpPosPi_error hx0 hxle q_term
    have hePh_err : ‖toComplex ePh - ee (ph : ℝ)‖ ≤ 1 / (2 : ℝ) ^ q_term :=
      approxEE_error ph q_term
    have hr_err : ‖toComplex (fApprox j) - toComplex (cScale (aj * ePos) ePh)‖ ≤
        1 / (2 : ℝ) ^ (q_prec + 4) := dyadicRoundPair_error _ _
    have hE_le : Real.exp (Real.pi * (x : ℝ)) ≤ (2 : ℝ) ^ (5 * Pf) := by
      have h1 : Real.exp (Real.pi * (x : ℝ)) ≤ Real.exp (Real.pi * (Pf : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hxle) Real.pi_pos.le)
      have h2 := DampedFilter.exp_pi_le_two_pow_five (Pf := (Pf : ℝ)) (Nat.cast_nonneg _)
      rw [show (2 : ℝ) ^ (5 * (Pf : ℝ)) = (2 : ℝ) ^ (5 * Pf) by
        rw [← Real.rpow_natCast]; push_cast; rfl] at h2
      exact h1.trans h2
    have hePos_abs : |(ePos : ℝ)| ≤ (2 : ℝ) ^ (5 * Pf) + 1 := by
      have h1 := (abs_le.mp hePos_err).2
      have h2 := (abs_le.mp hePos_err).1
      have h3 : (1 : ℝ) / (2 : ℝ) ^ q_term ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
      have hpos : 0 < Real.exp (Real.pi * (x : ℝ)) := Real.exp_pos _
      rw [abs_le]; constructor <;> linarith
    have haj_abs : |(aj : ℝ)| ≤ (2 : ℝ) ^ aBits := by
      have h := ha j hjm
      have hcast : |(aj : ℝ)| = ((|a.getD j 0| : ℤ) : ℝ) := by
        unfold aj; simp [Int.cast_abs]
      rw [hcast]; exact_mod_cast h
    have hx_eq : Real.pi * (x : ℝ) = Real.pi * (Pf : ℝ) * (j : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      unfold x; push_cast; ring
    have hph_eq : (ph : ℝ) = -((b.val : ℝ) * (j : ℝ) / (L : ℝ)) := by
      unfold ph; push_cast; ring
    have hmul_err : ‖toComplex (cScale (aj * ePos) ePh) - fExact j‖ ≤
        ((2 : ℝ) ^ aBits * (1 + (2 : ℝ) ^ (5 * Pf) + 1)) / (2 : ℝ) ^ q_term := by
      rw [toComplex_cScale]
      unfold fExact
      rw [← hx_eq, ← hph_eq]
      have hsplit : ((aj * ePos : ℚ) : ℂ) * toComplex ePh -
          ((((a.getD j 0 : ℝ) * Real.exp (Real.pi * (x : ℝ))) : ℝ) : ℂ) * ee (ph : ℝ) =
          (((aj : ℝ) * ((ePos : ℝ) - Real.exp (Real.pi * (x : ℝ))) : ℝ) : ℂ) * ee (ph : ℝ) +
          (((aj : ℝ) * (ePos : ℝ) : ℝ) : ℂ) * (toComplex ePh - ee (ph : ℝ)) := by
        unfold aj; push_cast; ring
      rw [hsplit]
      calc ‖(((aj : ℝ) * ((ePos : ℝ) - Real.exp (Real.pi * (x : ℝ))) : ℝ) : ℂ) * ee (ph : ℝ) +
              (((aj : ℝ) * (ePos : ℝ) : ℝ) : ℂ) * (toComplex ePh - ee (ph : ℝ))‖
          ≤ ‖(((aj : ℝ) * ((ePos : ℝ) - Real.exp (Real.pi * (x : ℝ))) : ℝ) : ℂ) * ee (ph : ℝ)‖ +
            ‖(((aj : ℝ) * (ePos : ℝ) : ℝ) : ℂ) * (toComplex ePh - ee (ph : ℝ))‖ := norm_add_le _ _
        _ = |(aj : ℝ)| * |(ePos : ℝ) - Real.exp (Real.pi * (x : ℝ))| +
            |(aj : ℝ)| * |(ePos : ℝ)| * ‖toComplex ePh - ee (ph : ℝ)‖ := by
              rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        _ ≤ (2 : ℝ) ^ aBits * (1 / (2 : ℝ) ^ q_term) +
            (2 : ℝ) ^ aBits * ((2 : ℝ) ^ (5 * Pf) + 1) * (1 / (2 : ℝ) ^ q_term) := by
              have h1 := mul_le_mul haj_abs hePos_err (abs_nonneg _) (by positivity)
              have h2a := mul_le_mul haj_abs hePos_abs (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul h2a hePh_err (norm_nonneg _) (by positivity)
              linarith
        _ = ((2 : ℝ) ^ aBits * (1 + (2 : ℝ) ^ (5 * Pf) + 1)) / (2 : ℝ) ^ q_term := by ring
    have hpow_le : ((2 : ℝ) ^ aBits * (1 + (2 : ℝ) ^ (5 * Pf) + 1)) / (2 : ℝ) ^ q_term ≤
        1 / (2 : ℝ) ^ (q_prec + 4) := by
      have h1 : 1 + (2 : ℝ) ^ (5 * Pf) + 1 ≤ 4 * (2 : ℝ) ^ (5 * Pf) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * Pf) := by exact_mod_cast Nat.one_le_two_pow
        linarith
      have hnum : (2 : ℝ) ^ aBits * (1 + (2 : ℝ) ^ (5 * Pf) + 1) ≤ (2 : ℝ) ^ (aBits + 5 * Pf + 2) := by
        calc (2 : ℝ) ^ aBits * (1 + (2 : ℝ) ^ (5 * Pf) + 1)
            ≤ (2 : ℝ) ^ aBits * (4 * (2 : ℝ) ^ (5 * Pf)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 : ℝ) ^ (aBits + 5 * Pf + 2) := by
              rw [pow_add, pow_add]; norm_num; ring
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (2 : ℝ) ^ aBits * (1 + (2 : ℝ) ^ (5 * Pf) + 1) * (2 : ℝ) ^ (q_prec + 4)
          ≤ (2 : ℝ) ^ (aBits + 5 * Pf + 2) * (2 : ℝ) ^ (q_prec + 4) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = (2 : ℝ) ^ q_term := by
            rw [← pow_add]; congr 1; dsimp only [q_term]; omega
    have htri := norm_add_le (toComplex (fApprox j) - toComplex (cScale (aj * ePos) ePh))
      (toComplex (cScale (aj * ePos) ePh) - fExact j)
    rw [sub_add_sub_cancel] at htri
    have h24 : 1 / (2 : ℝ) ^ (q_prec + 4) + 1 / (2 : ℝ) ^ (q_prec + 4) ≤ 1 / (2 : ℝ) ^ (q_prec + 2) := by
      rw [show q_prec + 4 = (q_prec + 2) + 2 by omega, pow_add]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (q_prec + 2) := by positivity
      field_simp [hpos.ne']; linarith
    linarith
  -- Sum over `j ∈ range (m + 1)` and divide by `L` (using `m + 1 ≤ L`):
  set sumPair := (List.range (m + 1)).foldl (fun acc j => cAdd acc (fApprox j)) cZero
  have hsum_eq : toComplex sumPair = ∑ j ∈ Finset.range (m + 1), toComplex (fApprox j) := by
    unfold sumPair
    rw [foldl_cAdd_eq_sum, toComplex_cZero, zero_add, list_range_map_sum_eq_finset]
  have hsum_err : ‖toComplex sumPair - ∑ j ∈ Finset.range (m + 1), fExact j‖ ≤
      ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (q_prec + 2) := by
    rw [hsum_eq, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range (m + 1), (toComplex (fApprox j) - fExact j)‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖toComplex (fApprox j) - fExact j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1), (1 / (2 : ℝ) ^ (q_prec + 2)) := Finset.sum_le_sum hterm_err
      _ = ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (q_prec + 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hdiv_err : ‖toComplex (cDivReal sumPair (L : ℚ)) -
      DampedFilter.axisCoeff (Pf : ℝ) L m (fun j => (a.getD j 0 : ℝ)) b‖ ≤
      1 / (2 : ℝ) ^ (q_prec + 2) := by
    rw [toComplex_cDivReal]
    unfold DampedFilter.axisCoeff
    have hLcast : (((L : ℚ) : ℂ)) = (L : ℂ) := by simp
    rw [hLcast, ← sub_div, norm_div, Complex.norm_natCast]
    have hm1L : ((m + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmL
    calc ‖toComplex sumPair - ∑ j ∈ Finset.range (m + 1), fExact j‖ / (L : ℝ)
        ≤ (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (q_prec + 2)) / (L : ℝ) :=
          div_le_div_of_nonneg_right hsum_err hLr.le
      _ ≤ ((L : ℝ) / (2 : ℝ) ^ (q_prec + 2)) / (L : ℝ) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm1L (by positivity)) hLr.le
      _ = 1 / (2 : ℝ) ^ (q_prec + 2) := by field_simp [hLr.ne']
  have hround_err : ‖toComplex (approxAxisCoeff Pf L m a b.val aBits q_prec) -
      toComplex (cDivReal sumPair (L : ℚ))‖ ≤ 1 / (2 : ℝ) ^ (q_prec + 2) :=
    dyadicRoundPair_error _ _
  have htri := norm_add_le
    (toComplex (approxAxisCoeff Pf L m a b.val aBits q_prec) - toComplex (cDivReal sumPair (L : ℚ)))
    (toComplex (cDivReal sumPair (L : ℚ)) - DampedFilter.axisCoeff (Pf : ℝ) L m (fun j => (a.getD j 0 : ℝ)) b)
  rw [sub_add_sub_cancel] at htri
  have hsum2 : 1 / (2 : ℝ) ^ (q_prec + 2) + 1 / (2 : ℝ) ^ (q_prec + 2) ≤ 1 / (2 : ℝ) ^ q_prec := by
    rw [show q_prec + 2 = q_prec + 1 + 1 by omega, pow_succ, pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q_prec := by positivity
    field_simp; linarith
  linarith

theorem P.approxAxisCoeff {I : Type} {X : I → Tree}
    {Pf L m : I → ℕ} {a : I → List ℤ} {b aBits q_prec : I → ℕ}
    (hPf : P X Pf) (hsPf : Small X Pf)
    (hL : P X L)
    (hm : P X m) (hsm : Small X m)
    (ha : P X a) (hb : P X b)
    (haB : P X aBits) (hsaB : Small X aBits)
    (hq : P X q_prec) (hsq : Small X q_prec)
    (hab : ∀ i, ∀ j ≤ m i, |(a i).getD j 0| ≤ (2 : ℤ) ^ (aBits i)) :
    P X (fun i => approxAxisCoeff (Pf i) (L i) (m i) (a i) (b i) (aBits i) (q_prec i)) := by
  unfold Sqrt12.DampedFilterPT.approxAxisCoeff
  have hqterm := ((hq.nadd haB).nadd ((P.const X 5).nmul hPf)).nadd (P.const X 6)
  have hsqterm := ((hsq.add hsaB).add ((Small.const X 5).mul hsPf)).add (Small.const X 6)
  have hrange := hm.succ.range hsm.succ
  have hfold : P X (fun i =>
      (List.range (m i + 1)).foldl (fun (acc : ℚ × ℚ) (j : ℕ) =>
        let aj : ℚ := ((a i).getD j 0 : ℚ)
        let x : ℚ := ((Pf i * j : ℕ) : ℚ) / ((m i + 1 : ℕ) : ℚ)
        let ePos : ℚ := DampedFilterPT.approxExpPosPi x (Pf i) (q_prec i + aBits i + 5 * Pf i + 6)
        let ph : ℚ := -(((b i * j : ℕ) : ℚ) / (L i : ℚ))
        let ePh : ℚ × ℚ := approxEE ph (q_prec i + aBits i + 5 * Pf i + 6)
        let term : ℚ × ℚ := dyadicRoundPair (cScale (aj * ePos) ePh) (q_prec i + 4)
        cAdd acc term) cZero) := by
    refine hrange.foldl_of_step (P.const X cZero) ?_ ?_
    · intro J Y σ hσ _ _ _ hacc hj
      have haj := ((ha.pull hσ).listGetD hj (P.const Y 0)).qint
      have hx := ((hPf.pull hσ).nmul hj).qnat.qdiv ((hm.pull hσ).succ.qnat)
      have hePos := P.approxExpPosPi hx (hPf.pull hσ) (hsPf.pull hσ)
        (hqterm.pull hσ) (hsqterm.pull hσ)
      have hph := (((hb.pull hσ).nmul hj).qnat.qdiv (hL.pull hσ).qnat).qneg
      have hePh := P_approxEE hph (hqterm.pull hσ) (hsqterm.pull hσ)
      have hterm := P_dyadicRoundPair (P_cScale (haj.qmul hePos) hePh)
        ((hq.pull hσ).nadd (P.const Y 4)) ((hsq.pull hσ).add (Small.const Y 4))
      exact P_cAdd hacc hterm
    · -- Uniform width bound on partial sums of `≤ m + 1` dyadic-rounded terms:
      -- Each term has `den ∣ 2^(q_prec + 4)` and `norm ≤ 2^(aBits + 5*Pf + 2)`, so the sum of
      -- `≤ m + 1` terms has `den ≤ 2^(q_prec + 4)` and `norm ≤ (m + 1) * 2^(aBits + 5*Pf + 2) ≤ 2^(m.size + aBits + 5*Pf + 3)`!
      have hsM : Small X (fun i => (m i + 1).size + aBits i + 5 * Pf i + 3) :=
        (((hm.succ.bitSize).add hsaB).add ((Small.const X 5).mul hsPf)).add (Small.const X 3)
      have hsD : Small X (fun i => q_prec i + 5) := hsq.add (Small.const X 5)
      have hsW : Small X (fun i =>
          let M := (m i + 1).size + aBits i + 5 * Pf i + 3
          let D := q_prec i + 5
          2 * ((M + D + 5) + (M + D + 2) + 1) + 1) :=
        ((Small.const X 2).mul
          ((((hsM.add hsD).add (Small.const X 5)).add ((hsM.add hsD).add (Small.const X 2))).add
            (Small.const X 1))).add (Small.const X 1)
      obtain ⟨kw, hkw⟩ := hsW
      refine ⟨kw, fun i t ht => ?_⟩
      set M := (m i + 1).size + aBits i + 5 * Pf i + 3
      set D := q_prec i + 5
      set fTerm : ℕ → ℚ × ℚ := fun j =>
        let aj : ℚ := ((a i).getD j 0 : ℚ)
        let x : ℚ := ((Pf i * j : ℕ) : ℚ) / ((m i + 1 : ℕ) : ℚ)
        let ePos : ℚ := DampedFilterPT.approxExpPosPi x (Pf i) (q_prec i + aBits i + 5 * Pf i + 6)
        let ph : ℚ := -(((b i * j : ℕ) : ℚ) / (L i : ℚ))
        let ePh : ℚ × ℚ := approxEE ph (q_prec i + aBits i + 5 * Pf i + 6)
        dyadicRoundPair (cScale (aj * ePos) ePh) (q_prec i + 4)
      have ht_le : t ≤ m i + 1 := by simp at ht; omega
      have htake : List.take t (List.range (m i + 1)) = List.range t := by
        rw [List.take_range, min_eq_left ht_le]
      -- Each term `j < t ≤ m i + 1` has `den ∣ 2^D` and `‖toComplex (fTerm j)‖ ≤ 2^(aBits + 5*Pf + 3)`:
      have hterm_bnd : ∀ j < t,
          ‖toComplex (fTerm j)‖ ≤ (2 : ℝ) ^ (aBits i + 5 * Pf i + 3) ∧
          (fTerm j).1.den ∣ 2 ^ D ∧ (fTerm j).2.den ∣ 2 ^ D := by
        intro j hj
        refine ⟨?_, dyadicRound_den_dvd _ _, dyadicRound_den_dvd _ _⟩
        have hjm : j ≤ m i := by omega
        set aj : ℚ := ((a i).getD j 0 : ℚ)
        set x : ℚ := ((Pf i * j : ℕ) : ℚ) / ((m i + 1 : ℕ) : ℚ)
        set ePos : ℚ := DampedFilterPT.approxExpPosPi x (Pf i) (q_prec i + aBits i + 5 * Pf i + 6)
        set ph : ℚ := -(((b i * j : ℕ) : ℚ) / (L i : ℚ))
        set ePh : ℚ × ℚ := approxEE ph (q_prec i + aBits i + 5 * Pf i + 6)
        have hx0 : 0 ≤ x := by positivity
        have hxle : x ≤ (Pf i : ℚ) := by
          unfold x
          rw [div_le_iff₀ (by positivity)]
          have : j ≤ m i + 1 := by omega
          have hcast : ((Pf i * j : ℕ) : ℚ) = (Pf i : ℚ) * (j : ℚ) := by push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (Nat.cast_nonneg _)
        have hePos_err := approxExpPosPi_error hx0 hxle (q_prec i + aBits i + 5 * Pf i + 6)
        have hE_le : Real.exp (Real.pi * (x : ℝ)) ≤ (2 : ℝ) ^ (5 * Pf i) := by
          have h1 : Real.exp (Real.pi * (x : ℝ)) ≤ Real.exp (Real.pi * (Pf i : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hxle) Real.pi_pos.le)
          have h2 := DampedFilter.exp_pi_le_two_pow_five (Pf := (Pf i : ℝ)) (Nat.cast_nonneg _)
          rw [show (2 : ℝ) ^ (5 * (Pf i : ℝ)) = (2 : ℝ) ^ (5 * Pf i) by
            rw [← Real.rpow_natCast]; push_cast; rfl] at h2
          exact h1.trans h2
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * Pf i) := by exact_mod_cast Nat.one_le_two_pow
        have h1le_q : (1 : ℝ) / (2 : ℝ) ^ (q_prec i + aBits i + 5 * Pf i + 6) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
        have hePos_abs : |(ePos : ℝ)| ≤ 2 * (2 : ℝ) ^ (5 * Pf i) := by
          have h1 := (abs_le.mp hePos_err).2
          have h2 := (abs_le.mp hePos_err).1
          have hpos : 0 < Real.exp (Real.pi * (x : ℝ)) := Real.exp_pos _
          rw [abs_le]; constructor <;> linarith
        have hePh_err := approxEE_error ph (q_prec i + aBits i + 5 * Pf i + 6)
        have hePh_norm : ‖toComplex ePh‖ ≤ 2 := by
          have htri := norm_sub_le (toComplex ePh) (ee (ph : ℝ))
          have h1 := norm_add_le (toComplex ePh - ee (ph : ℝ)) (ee (ph : ℝ))
          rw [sub_add_cancel, norm_ee] at h1
          linarith
        have haj_abs : |(aj : ℝ)| ≤ (2 : ℝ) ^ (aBits i) := by
          have hcast : |(aj : ℝ)| = ((|(a i).getD j 0| : ℤ) : ℝ) := by unfold aj; simp [Int.cast_abs]
          rw [hcast]; exact_mod_cast hab i j hjm
        have hr_err : ‖toComplex (fTerm j) - toComplex (cScale (aj * ePos) ePh)‖ ≤ 1 := by
          exact (dyadicRoundPair_error _ _).trans (by
            rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow)
        rw [toComplex_cScale] at hr_err
        have h1 := norm_add_le (toComplex (fTerm j) - toComplex (cScale (aj * ePos) ePh))
          (toComplex (cScale (aj * ePos) ePh))
        rw [sub_add_cancel, toComplex_cScale, norm_mul, Complex.norm_ratCast] at h1
        have hsc : |(aj * ePos : ℝ)| * ‖toComplex ePh‖ ≤ 4 * (2 : ℝ) ^ (aBits i + 5 * Pf i) := by
          rw [abs_mul, pow_add]
          have hmul1 := mul_le_mul haj_abs hePos_abs (abs_nonneg _) (by positivity)
          have hmul2 := mul_le_mul hmul1 hePh_norm (norm_nonneg _) (by positivity)
          linarith
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (aBits i + 5 * Pf i) := by exact_mod_cast Nat.one_le_two_pow
        have hpow_eq : (2 : ℝ) ^ (aBits i + 5 * Pf i + 3) = 8 * (2 : ℝ) ^ (aBits i + 5 * Pf i) := by
          rw [pow_add]; norm_num; ring
        have hcast_mul : |((aj * ePos : ℚ) : ℝ)| = |(aj : ℝ) * (ePos : ℝ)| := by push_cast; rfl
        rw [hcast_mul] at h1
        linarith
      -- Now bound norm and denominator of the fold over `range t`:
      set acc := (List.take t (List.range (m i + 1))).foldl (fun a j => cAdd a (fTerm j)) cZero
      have hacc_den : acc.1.den ∣ 2 ^ D ∧ acc.2.den ∣ 2 ^ D := by
        have haux : ∀ k ≤ t,
            let v := (List.range k).foldl (fun a j => cAdd a (fTerm j)) cZero
            v.1.den ∣ 2 ^ D ∧ v.2.den ∣ 2 ^ D := by
          intro k hk
          induction k with
          | zero => simp [cZero]
          | succ k ih =>
            obtain ⟨hd1, hd2⟩ := ih (by omega)
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have ⟨_, htd1, htd2⟩ := hterm_bnd k (by omega)
            exact ⟨rat_add_den_dvd (Nat.two_pow_pos D) hd1 htd1,
              rat_add_den_dvd (Nat.two_pow_pos D) hd2 htd2⟩
        unfold acc; rw [htake]; exact haux t le_rfl
      have hacc_norm : ‖toComplex acc‖ ≤ (2 : ℝ) ^ M := by
        have hsum_eq : toComplex acc = ∑ j ∈ Finset.range t, toComplex (fTerm j) := by
          unfold acc; rw [htake, foldl_cAdd_eq_sum, toComplex_cZero, zero_add,
            list_range_map_sum_eq_finset]
        rw [hsum_eq]
        calc ‖∑ j ∈ Finset.range t, toComplex (fTerm j)‖
            ≤ ∑ j ∈ Finset.range t, ‖toComplex (fTerm j)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range t, (2 : ℝ) ^ (aBits i + 5 * Pf i + 3) :=
              Finset.sum_le_sum fun j hj => (hterm_bnd j (Finset.mem_range.mp hj)).1
          _ = (t : ℝ) * (2 : ℝ) ^ (aBits i + 5 * Pf i + 3) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (m i + 1).size * (2 : ℝ) ^ (aBits i + 5 * Pf i + 3) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have h1 : t ≤ m i + 1 := ht_le
              have h2 : m i + 1 < 2 ^ (m i + 1).size := Nat.lt_size_self _
              exact_mod_cast h1.trans h2.le
          _ = (2 : ℝ) ^ M := by rw [← pow_add]; congr 1; dsimp only [M]; omega
      have hpw := pair_width_of_norm_and_den hacc_norm
        (Nat.le_of_dvd (Nat.two_pow_pos D) hacc_den.1)
        (Nat.le_of_dvd (Nat.two_pow_pos D) hacc_den.2)
      exact hpw.trans (hkw i)
  exact P_dyadicRoundPair (P_cDivReal hfold hL.qnat) (hq.nadd (P.const X 2)) (hsq.add (Small.const X 2))

/-- Product of `h` single-axis Fourier coefficients, rounded to `q_axis` bits at each step
and finally to `q_out` bits. -/
def approxProdCoeff (Pf : ℕ) (Ls ms : List ℕ) (as : List (List ℤ)) (bs : List ℕ)
    (aBits q_axis q_out : ℕ) : ℚ × ℚ :=
  let h := ms.length
  let prod := (List.range h).foldl (fun (acc : ℚ × ℚ) (i : ℕ) =>
    let ci := approxAxisCoeff Pf (Ls.getD i 1) (ms.getD i 0) (as.getD i []) (bs.getD i 0) aBits q_axis
    dyadicRoundPair (cMul acc ci) q_axis) cOne
  dyadicRoundPair prod (q_out + 1)

theorem approxProdCoeff_den_le (Pf : ℕ) (Ls ms : List ℕ) (as : List (List ℤ)) (bs : List ℕ)
    (aBits q_axis q_out : ℕ) :
    (approxProdCoeff Pf Ls ms as bs aBits q_axis q_out).1.den ≤ 2 ^ (q_out + 2) ∧
    (approxProdCoeff Pf Ls ms as bs aBits q_axis q_out).2.den ≤ 2 ^ (q_out + 2) := by
  unfold approxProdCoeff dyadicRoundPair
  exact ⟨dyadicRound_den_le _ _, dyadicRound_den_le _ _⟩

private lemma norm_axisCoeff_le_pow {Pf L m aBits : ℕ} (hmL : m < L) (a : List ℤ) (b : Fin L)
    (ha : ∀ j ≤ m, |a.getD j 0| ≤ (2 : ℤ) ^ aBits) :
    ‖DampedFilter.axisCoeff (Pf : ℝ) L m (fun j => (a.getD j 0 : ℝ)) b‖ ≤
      (2 : ℝ) ^ (5 * Pf + aBits) := by
  have hLpos : 0 < L := by omega
  have ha' : ∀ j ≤ m, |(a.getD j 0 : ℝ)| ≤ (2 : ℝ) ^ aBits := fun j hj => by
    have := ha j hj
    have hcast : |(a.getD j 0 : ℝ)| = ((|a.getD j 0| : ℤ) : ℝ) := by simp [Int.cast_abs]
    rw [hcast]; exact_mod_cast this
  have h1 := DampedFilter.norm_axisCoeff_le hLpos (Nat.cast_nonneg Pf)
    (fun j => (a.getD j 0 : ℝ)) ha' b
  have hexp := DampedFilter.exp_pi_le_two_pow_five (Pf := (Pf : ℝ)) (Nat.cast_nonneg Pf)
  rw [show (2 : ℝ) ^ (5 * (Pf : ℝ)) = (2 : ℝ) ^ (5 * Pf) by
    rw [← Real.rpow_natCast]; push_cast; rfl] at hexp
  have hm1L : ((m + 1 : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hLpos)]; exact_mod_cast hmL
  calc ‖DampedFilter.axisCoeff (Pf : ℝ) L m (fun j => (a.getD j 0 : ℝ)) b‖
      ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (Real.pi * (Pf : ℝ)) * (2 : ℝ) ^ aBits / (L : ℝ) := h1
    _ = (((m + 1 : ℕ) : ℝ) / (L : ℝ)) * (Real.exp (Real.pi * (Pf : ℝ)) * (2 : ℝ) ^ aBits) := by ring
    _ ≤ 1 * ((2 : ℝ) ^ (5 * Pf) * (2 : ℝ) ^ aBits) :=
        mul_le_mul hm1L (mul_le_mul_of_nonneg_right hexp (by positivity)) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (5 * Pf + aBits) := by rw [one_mul, ← pow_add]

/-- Certified complex error bound for `approxProdCoeff` when
`q_axis ≥ q_out + ms.length * (5 * Pf + aBits + 2) + ms.length.size + 4`. -/
theorem approxProdCoeff_error {Pf : ℕ} {Ls ms : List ℕ} {as : List (List ℤ)} {bs : List ℕ}
    {aBits q_axis q_out : ℕ}
    (hmL : ∀ i : Fin ms.length, ms.getD i.val 0 < Ls.getD i.val 1)
    (hbL : ∀ i : Fin ms.length, bs.getD i.val 0 < Ls.getD i.val 1)
    (ha : ∀ i : Fin ms.length, ∀ j ≤ ms.getD i.val 0, |(as.getD i.val []).getD j 0| ≤ (2 : ℤ) ^ aBits)
    (hq : q_out + ms.length * (5 * Pf + aBits + 2) + ms.length.size + 4 ≤ q_axis) :
    ‖toComplex (approxProdCoeff Pf Ls ms as bs aBits q_axis q_out) -
      ∏ i : Fin ms.length,
        DampedFilter.axisCoeff (Pf : ℝ) (Ls.getD i.val 1) (ms.getD i.val 0)
          (fun j => ((as.getD i.val []).getD j 0 : ℝ)) ⟨bs.getD i.val 0, hbL i⟩‖ ≤
      1 / (2 : ℝ) ^ q_out := by
  set h := ms.length
  set B := 5 * Pf + aBits + 2
  let stepFn : ℚ × ℚ → ℕ → ℚ × ℚ := fun acc i =>
    let ci := approxAxisCoeff Pf (Ls.getD i 1) (ms.getD i 0) (as.getD i []) (bs.getD i 0) aBits q_axis
    dyadicRoundPair (cMul acc ci) q_axis
  let exactTerm (i : ℕ) : ℂ :=
    if hi : i < h then
      DampedFilter.axisCoeff (Pf : ℝ) (Ls.getD i 1) (ms.getD i 0)
        (fun j => ((as.getD i []).getD j 0 : ℝ)) ⟨bs.getD i 0, hbL ⟨i, hi⟩⟩
    else 1
  have hfold_err : ∀ k ≤ h,
      let acc := (List.range k).foldl stepFn cOne
      let ex := ∏ i ∈ Finset.range k, exactTerm i
      ‖toComplex acc - ex‖ ≤ (k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ q_axis ∧
      ‖ex‖ ≤ (2 : ℝ) ^ (k * (5 * Pf + aBits)) := by
    intro k hk
    induction k with
    | zero =>
      simp [cOne, toComplex]
    | succ k ih =>
      obtain ⟨herr_k, hnorm_k⟩ := ih (by omega)
      have hkh : k < h := by omega
      set acc_k := (List.range k).foldl stepFn cOne
      set ex_k := ∏ i ∈ Finset.range k, exactTerm i
      set ci := approxAxisCoeff Pf (Ls.getD k 1) (ms.getD k 0) (as.getD k []) (bs.getD k 0) aBits q_axis
      set ex_c := exactTerm k
      have hci_err : ‖toComplex ci - ex_c‖ ≤ 1 / (2 : ℝ) ^ q_axis := by
        simpa [ci, ex_c, exactTerm, hkh] using
          approxAxisCoeff_error (hmL ⟨k, hkh⟩) (as.getD k []) ⟨bs.getD k 0, hbL ⟨k, hkh⟩⟩
            (ha ⟨k, hkh⟩) q_axis
      have hexc_norm : ‖ex_c‖ ≤ (2 : ℝ) ^ (5 * Pf + aBits) := by
        simpa [ex_c, exactTerm, hkh] using
          norm_axisCoeff_le_pow (hmL ⟨k, hkh⟩) (as.getD k []) ⟨bs.getD k 0, hbL ⟨k, hkh⟩⟩ (ha ⟨k, hkh⟩)
      have hacc_k_norm : ‖toComplex acc_k‖ ≤ (2 : ℝ) ^ (k * (5 * Pf + aBits)) + 1 := by
        have htri := norm_add_le (toComplex acc_k - ex_k) ex_k
        rw [sub_add_cancel] at htri
        have hsmall_err : (k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ q_axis ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hk_sz : (k : ℝ) ≤ (2 : ℝ) ^ h.size := by
            have : k < 2 ^ h.size := (by omega : k < h).trans (Nat.lt_size_self h)
            exact_mod_cast this.le
          have hkB : k * B ≤ h * B := Nat.mul_le_mul_right B (by omega)
          calc (k : ℝ) * (2 : ℝ) ^ (k * B)
              ≤ (2 : ℝ) ^ h.size * (2 : ℝ) ^ (h * B) :=
                mul_le_mul hk_sz (pow_le_pow_right₀ (by norm_num) hkB) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (h.size + h * B) := (pow_add _ _ _).symm
            _ ≤ (2 : ℝ) ^ q_axis := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hstep_eq : (List.range (k + 1)).foldl stepFn cOne = dyadicRoundPair (cMul acc_k ci) q_axis := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hex_eq : ∏ i ∈ Finset.range (k + 1), exactTerm i = ex_k * ex_c :=
        Finset.prod_range_succ _ k
      constructor
      · rw [hstep_eq, hex_eq]
        have hr := dyadicRoundPair_error (cMul acc_k ci) q_axis
        have hsplit : toComplex (cMul acc_k ci) - ex_k * ex_c =
            toComplex acc_k * (toComplex ci - ex_c) + (toComplex acc_k - ex_k) * ex_c := by
          rw [toComplex_cMul]; ring
        have hmul_err : ‖toComplex (cMul acc_k ci) - ex_k * ex_c‖ ≤
            ((2 : ℝ) ^ (k * (5 * Pf + aBits)) + 1) / (2 : ℝ) ^ q_axis +
            ((k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ q_axis) * (2 : ℝ) ^ (5 * Pf + aBits) := by
          rw [hsplit]
          calc ‖toComplex acc_k * (toComplex ci - ex_c) + (toComplex acc_k - ex_k) * ex_c‖
              ≤ ‖toComplex acc_k * (toComplex ci - ex_c)‖ + ‖(toComplex acc_k - ex_k) * ex_c‖ :=
                norm_add_le _ _
            _ = ‖toComplex acc_k‖ * ‖toComplex ci - ex_c‖ + ‖toComplex acc_k - ex_k‖ * ‖ex_c‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ ((2 : ℝ) ^ (k * (5 * Pf + aBits)) + 1) * (1 / (2 : ℝ) ^ q_axis) +
                ((k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ q_axis) * (2 : ℝ) ^ (5 * Pf + aBits) := by
                have h1 := mul_le_mul hacc_k_norm hci_err (norm_nonneg _) (by positivity)
                have h2 := mul_le_mul herr_k hexc_norm (norm_nonneg _) (by positivity)
                linarith
            _ = _ := by ring
        have htri := norm_add_le
          (toComplex (dyadicRoundPair (cMul acc_k ci) q_axis) - toComplex (cMul acc_k ci))
          (toComplex (cMul acc_k ci) - ex_k * ex_c)
        rw [sub_add_sub_cancel] at htri
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k * (5 * Pf + aBits)) := by exact_mod_cast Nat.one_le_two_pow
        have h2 : (2 : ℝ) ^ (k * (5 * Pf + aBits)) + 2 ≤ (2 : ℝ) ^ ((k + 1) * B) := by
          have hk1 : k * (5 * Pf + aBits) + 2 ≤ (k + 1) * B := by
            dsimp only [B]; nlinarith
          have h4 : (2 : ℝ) ^ (k * (5 * Pf + aBits)) + 2 ≤ 4 * (2 : ℝ) ^ (k * (5 * Pf + aBits)) := by linarith
          calc (2 : ℝ) ^ (k * (5 * Pf + aBits)) + 2
              ≤ (2 : ℝ) ^ (k * (5 * Pf + aBits) + 2) := by rw [pow_add]; norm_num; linarith
            _ ≤ (2 : ℝ) ^ ((k + 1) * B) := pow_le_pow_right₀ (by norm_num) hk1
        have h3 : (2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf + aBits) ≤ (2 : ℝ) ^ ((k + 1) * B) := by
          rw [← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          dsimp only [B]; nlinarith
        have h4 : ((k : ℝ) * ((2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf + aBits)) +
            ((2 : ℝ) ^ (k * (5 * Pf + aBits)) + 2)) / (2 : ℝ) ^ q_axis ≤
            ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * B) / (2 : ℝ) ^ q_axis := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          push_cast
          have hkm : (k : ℝ) * ((2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf + aBits)) ≤
              (k : ℝ) * (2 : ℝ) ^ ((k + 1) * B) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
          linarith
        have hcomb : 1 / (2 : ℝ) ^ q_axis +
            (((2 : ℝ) ^ (k * (5 * Pf + aBits)) + 1) / (2 : ℝ) ^ q_axis +
              ((k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ q_axis) * (2 : ℝ) ^ (5 * Pf + aBits)) =
            ((k : ℝ) * ((2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf + aBits)) +
              ((2 : ℝ) ^ (k * (5 * Pf + aBits)) + 2)) / (2 : ℝ) ^ q_axis := by ring
        linarith
      · rw [hex_eq, norm_mul, Nat.succ_mul, pow_add]
        exact mul_le_mul hnorm_k hexc_norm (norm_nonneg _) (by positivity)
  obtain ⟨hf_err, _⟩ := hfold_err h le_rfl
  have hex_fin' : (∏ i ∈ Finset.range h, exactTerm i) =
      ∏ i : Fin h, DampedFilter.axisCoeff (Pf : ℝ) (Ls.getD i.val 1) (ms.getD i.val 0)
        (fun j => ((as.getD i.val []).getD j 0 : ℝ)) ⟨bs.getD i.val 0, hbL i⟩ := by
    rw [← Fin.prod_univ_eq_prod_range exactTerm h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [exactTerm, i.isLt]
  have hf_small : (h : ℝ) * (2 : ℝ) ^ (h * B) / (2 : ℝ) ^ q_axis ≤ 1 / (2 : ℝ) ^ (q_out + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hh_sz : (h : ℝ) ≤ (2 : ℝ) ^ h.size := by exact_mod_cast (Nat.lt_size_self h).le
    calc (h : ℝ) * (2 : ℝ) ^ (h * B) * (2 : ℝ) ^ (q_out + 2)
        ≤ (2 : ℝ) ^ h.size * (2 : ℝ) ^ (h * B) * (2 : ℝ) ^ (q_out + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh_sz (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (h.size + h * B + (q_out + 2)) := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ q_axis := pow_le_pow_right₀ (by norm_num) (by dsimp only [B, h] at hq ⊢; omega)
  set prodPair := (List.range h).foldl stepFn cOne
  have hr_out : ‖toComplex (approxProdCoeff Pf Ls ms as bs aBits q_axis q_out) - toComplex prodPair‖ ≤
      1 / (2 : ℝ) ^ (q_out + 1) := dyadicRoundPair_error prodPair (q_out + 1)
  rw [← hex_fin']
  have htri := norm_add_le
    (toComplex (approxProdCoeff Pf Ls ms as bs aBits q_axis q_out) - toComplex prodPair)
    (toComplex prodPair - ∏ i ∈ Finset.range h, exactTerm i)
  rw [sub_add_sub_cancel] at htri
  have hsum_le : 1 / (2 : ℝ) ^ (q_out + 1) + 1 / (2 : ℝ) ^ (q_out + 2) ≤ 1 / (2 : ℝ) ^ q_out := by
    rw [pow_add (2 : ℝ) q_out 1, pow_add (2 : ℝ) q_out 2]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q_out := by positivity
    field_simp [hpos.ne']; norm_num
  linarith

/-- `approxProdCoeff` is in `BinaryPT.P` whenever `Small` holds on `Pf`, `m_i`, `aBits`, `q_axis`, `q_out`. -/
theorem P.approxProdCoeff {I : Type} {X : I → Tree}
    {Pf : I → ℕ} {Ls ms : I → List ℕ} {as : I → List (List ℤ)} {bs : I → List ℕ}
    {aBits q_axis q_out mMax : I → ℕ}
    (hPf : P X Pf) (hsPf : Small X Pf)
    (hLs : P X Ls) (hms : P X ms) (has : P X as) (hbs : P X bs)
    (haB : P X aBits) (hsaB : Small X aBits)
    (hqa : P X q_axis) (hsqa : Small X q_axis)
    (hqo : P X q_out) (hsqo : Small X q_out)
    (hsmMax : Small X mMax)
    (hm_le : ∀ i, ∀ k < (ms i).length, (ms i).getD k 0 ≤ mMax i)
    (hmL : ∀ i, ∀ k : Fin (ms i).length, (ms i).getD k.val 0 < (Ls i).getD k.val 1)
    (hbL : ∀ i, ∀ k : Fin (ms i).length, (bs i).getD k.val 0 < (Ls i).getD k.val 1)
    (ha : ∀ i, ∀ k : Fin (ms i).length, ∀ j ≤ (ms i).getD k.val 0,
      |((as i).getD k.val []).getD j 0| ≤ (2 : ℤ) ^ (aBits i))
    (hq_ge : ∀ i, q_out i + (ms i).length * (5 * Pf i + aBits i + 2) + (ms i).length.size + 4 ≤ q_axis i) :
    P X (fun i => approxProdCoeff (Pf i) (Ls i) (ms i) (as i) (bs i) (aBits i) (q_axis i) (q_out i)) := by
  unfold Sqrt12.DampedFilterPT.approxProdCoeff
  have hrange := hms.length.range hms.length_small
  have hfold : P X (fun i =>
      (List.range (ms i).length).foldl (fun (acc : ℚ × ℚ) (k : ℕ) =>
        let ci := DampedFilterPT.approxAxisCoeff (Pf i) ((Ls i).getD k 1) ((ms i).getD k 0)
          ((as i).getD k []) ((bs i).getD k 0) (aBits i) (q_axis i)
        dyadicRoundPair (cMul acc ci) (q_axis i)) cOne) := by
    refine hrange.foldl_of_step (P.const X cOne) ?_ ?_
    · intro J Y σ hσ j hj _ hacc hk
      have hk_lt : ∀ t : J, (List.range (ms (σ t)).length)[j t]'(hj t) < (ms (σ t)).length := fun t => by
        have hlt : j t < (ms (σ t)).length := by simpa using hj t
        simpa [List.getElem_range] using hlt
      have hm_k := (hms.pull hσ).listGetD hk (P.const Y 0)
      have hsm_k : Small Y (fun t => (ms (σ t)).getD ((List.range (ms (σ t)).length)[j t]'(hj t)) 0) :=
        (hsmMax.pull hσ).mono fun t => hm_le (σ t) _ (hk_lt t)
      have hci := P.approxAxisCoeff (hPf.pull hσ) (hsPf.pull hσ)
        ((hLs.pull hσ).listGetD hk (P.const Y 1))
        hm_k hsm_k
        ((has.pull hσ).listGetD hk (P.const Y []))
        ((hbs.pull hσ).listGetD hk (P.const Y 0))
        (haB.pull hσ) (hsaB.pull hσ)
        (hqa.pull hσ) (hsqa.pull hσ)
        (fun t j' hj' => ha (σ t) ⟨_, hk_lt t⟩ j' hj')
      exact P_dyadicRoundPair (P_cMul hacc hci) (hqa.pull hσ) (hsqa.pull hσ)
    · -- Uniform width bound on partial products:
      have hsM : Small X (fun i => (ms i).length * (5 * Pf i + aBits i) + 2) :=
        (hms.length_small.mul (((Small.const X 5).mul hsPf).add hsaB)).add (Small.const X 2)
      have hsD : Small X (fun i => q_axis i + 1) := hsqa.succ
      have hsW : Small X (fun i =>
          let M := (ms i).length * (5 * Pf i + aBits i) + 2
          let D := q_axis i + 1
          2 * ((M + D + 5) + (M + D + 2) + 1) + 1) :=
        ((Small.const X 2).mul
          ((((hsM.add hsD).add (Small.const X 5)).add ((hsM.add hsD).add (Small.const X 2))).add
            (Small.const X 1))).add (Small.const X 1)
      obtain ⟨kw, hkw⟩ := hsW
      refine ⟨kw, fun i t ht => ?_⟩
      set h := (ms i).length
      set B := 5 * Pf i + aBits i + 2
      have ht_le : t ≤ h := by simpa using ht
      have htake : List.take t (List.range h) = List.range t := by
        rw [List.take_range, min_eq_left ht_le]
      set stepFn : ℚ × ℚ → ℕ → ℚ × ℚ := fun acc k =>
        let ci := DampedFilterPT.approxAxisCoeff (Pf i) ((Ls i).getD k 1) ((ms i).getD k 0)
          ((as i).getD k []) ((bs i).getD k 0) (aBits i) (q_axis i)
        dyadicRoundPair (cMul acc ci) (q_axis i)
      set acc := (List.range t).foldl stepFn cOne
      -- Denominator bound (`≤ 2^(q_axis i + 1)`):
      have hden : acc.1.den ≤ 2 ^ (q_axis i + 1) ∧ acc.2.den ≤ 2 ^ (q_axis i + 1) := by
        cases t with
        | zero => simp only [acc, List.range_zero, List.foldl_nil, cOne, Rat.den_ofNat]; exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
        | succ t' =>
          have heq : acc = stepFn ((List.range t').foldl stepFn cOne) t' := by
            unfold acc; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [heq]; unfold stepFn dyadicRoundPair; exact ⟨dyadicRound_den_le _ _, dyadicRound_den_le _ _⟩
      -- Norm bound (`≤ 2^(h * (5 * Pf + aBits) + 2)`):
      have hnorm : ‖toComplex acc‖ ≤ (2 : ℝ) ^ (h * (5 * Pf i + aBits i) + 2) := by
        -- Prove by induction on `t ≤ h` using the exact same error/norm invariant!
        let exactTerm (k : ℕ) : ℂ :=
          if hk : k < h then
            DampedFilter.axisCoeff (Pf i : ℝ) ((Ls i).getD k 1) ((ms i).getD k 0)
              (fun j => (((as i).getD k []).getD j 0 : ℝ)) ⟨(bs i).getD k 0, hbL i ⟨k, hk⟩⟩
          else 1
        suffices hinv : ∀ k ≤ h,
            ‖toComplex ((List.range k).foldl stepFn cOne) - ∏ r ∈ Finset.range k, exactTerm r‖ ≤
              (k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ (q_axis i) ∧
            ‖∏ r ∈ Finset.range k, exactTerm r‖ ≤ (2 : ℝ) ^ (k * (5 * Pf i + aBits i)) by
          obtain ⟨he, hn⟩ := hinv t ht_le
          have htri := norm_add_le (toComplex acc - ∏ r ∈ Finset.range t, exactTerm r)
            (∏ r ∈ Finset.range t, exactTerm r)
          rw [sub_add_cancel] at htri
          have hsmall_err : (t : ℝ) * (2 : ℝ) ^ (t * B) / (2 : ℝ) ^ (q_axis i) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have ht_sz : (t : ℝ) ≤ (2 : ℝ) ^ h.size := by
              have : t ≤ h := ht_le
              exact_mod_cast this.trans (Nat.lt_size_self h).le
            have htB : t * B ≤ h * B := Nat.mul_le_mul_right B ht_le
            calc (t : ℝ) * (2 : ℝ) ^ (t * B)
                ≤ (2 : ℝ) ^ h.size * (2 : ℝ) ^ (h * B) :=
                  mul_le_mul ht_sz (pow_le_pow_right₀ (by norm_num) htB) (by positivity) (by positivity)
              _ = (2 : ℝ) ^ (h.size + h * B) := (pow_add _ _ _).symm
              _ ≤ (2 : ℝ) ^ (q_axis i) := pow_le_pow_right₀ (by norm_num) (by
                  have := hq_ge i; dsimp only [B, h] at *; omega)
          have hpow1 : (2 : ℝ) ^ (t * (5 * Pf i + aBits i)) ≤ (2 : ℝ) ^ (h * (5 * Pf i + aBits i)) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ht_le)
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (h * (5 * Pf i + aBits i)) := by exact_mod_cast Nat.one_le_two_pow
          have h4 : (2 : ℝ) ^ (h * (5 * Pf i + aBits i) + 2) = 4 * (2 : ℝ) ^ (h * (5 * Pf i + aBits i)) := by
            rw [pow_add]; norm_num; ring
          linarith
        intro k hk
        induction k with
        | zero => simp [cOne, toComplex]
        | succ k ih =>
          obtain ⟨herr_k, hnorm_k⟩ := ih (by omega)
          have hkh : k < h := by omega
          set acc_k := (List.range k).foldl stepFn cOne
          set ex_k := ∏ r ∈ Finset.range k, exactTerm r
          set ci := DampedFilterPT.approxAxisCoeff (Pf i) ((Ls i).getD k 1) ((ms i).getD k 0)
            ((as i).getD k []) ((bs i).getD k 0) (aBits i) (q_axis i)
          set ex_c := exactTerm k
          have hci_err : ‖toComplex ci - ex_c‖ ≤ 1 / (2 : ℝ) ^ (q_axis i) := by
            simpa [ci, ex_c, exactTerm, hkh] using
              approxAxisCoeff_error (hmL i ⟨k, hkh⟩) ((as i).getD k []) ⟨(bs i).getD k 0, hbL i ⟨k, hkh⟩⟩
                (ha i ⟨k, hkh⟩) (q_axis i)
          have hexc_norm : ‖ex_c‖ ≤ (2 : ℝ) ^ (5 * Pf i + aBits i) := by
            simpa [ex_c, exactTerm, hkh] using
              norm_axisCoeff_le_pow (hmL i ⟨k, hkh⟩) ((as i).getD k []) ⟨(bs i).getD k 0, hbL i ⟨k, hkh⟩⟩
                (ha i ⟨k, hkh⟩)
          have hacc_k_norm : ‖toComplex acc_k‖ ≤ (2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 1 := by
            have htri := norm_add_le (toComplex acc_k - ex_k) ex_k
            rw [sub_add_cancel] at htri
            have hsmall_err : (k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ (q_axis i) ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hk_sz : (k : ℝ) ≤ (2 : ℝ) ^ h.size := by
                have : k < 2 ^ h.size := hkh.trans (Nat.lt_size_self h)
                exact_mod_cast this.le
              have hkB : k * B ≤ h * B := Nat.mul_le_mul_right B (by omega)
              calc (k : ℝ) * (2 : ℝ) ^ (k * B)
                  ≤ (2 : ℝ) ^ h.size * (2 : ℝ) ^ (h * B) :=
                    mul_le_mul hk_sz (pow_le_pow_right₀ (by norm_num) hkB) (by positivity) (by positivity)
                _ = (2 : ℝ) ^ (h.size + h * B) := (pow_add _ _ _).symm
                _ ≤ (2 : ℝ) ^ (q_axis i) := pow_le_pow_right₀ (by norm_num) (by
                    have := hq_ge i; dsimp only [B, h] at *; omega)
            linarith
          have hstep_eq : (List.range (k + 1)).foldl stepFn cOne = dyadicRoundPair (cMul acc_k ci) (q_axis i) := by
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hex_eq : ∏ r ∈ Finset.range (k + 1), exactTerm r = ex_k * ex_c := Finset.prod_range_succ _ k
          constructor
          · rw [hstep_eq, hex_eq]
            have hr := dyadicRoundPair_error (cMul acc_k ci) (q_axis i)
            have hsplit : toComplex (cMul acc_k ci) - ex_k * ex_c =
                toComplex acc_k * (toComplex ci - ex_c) + (toComplex acc_k - ex_k) * ex_c := by
              rw [toComplex_cMul]; ring
            have hmul_err : ‖toComplex (cMul acc_k ci) - ex_k * ex_c‖ ≤
                ((2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 1) / (2 : ℝ) ^ (q_axis i) +
                ((k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ (q_axis i)) * (2 : ℝ) ^ (5 * Pf i + aBits i) := by
              rw [hsplit]
              calc ‖toComplex acc_k * (toComplex ci - ex_c) + (toComplex acc_k - ex_k) * ex_c‖
                  ≤ ‖toComplex acc_k * (toComplex ci - ex_c)‖ + ‖(toComplex acc_k - ex_k) * ex_c‖ := norm_add_le _ _
                _ = ‖toComplex acc_k‖ * ‖toComplex ci - ex_c‖ + ‖toComplex acc_k - ex_k‖ * ‖ex_c‖ := by
                    rw [norm_mul, norm_mul]
                _ ≤ ((2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 1) * (1 / (2 : ℝ) ^ (q_axis i)) +
                    ((k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ (q_axis i)) * (2 : ℝ) ^ (5 * Pf i + aBits i) := by
                    have h1 := mul_le_mul hacc_k_norm hci_err (norm_nonneg _) (by positivity)
                    have h2 := mul_le_mul herr_k hexc_norm (norm_nonneg _) (by positivity)
                    linarith
                _ = _ := by ring
            have htri := norm_add_le
              (toComplex (dyadicRoundPair (cMul acc_k ci) (q_axis i)) - toComplex (cMul acc_k ci))
              (toComplex (cMul acc_k ci) - ex_k * ex_c)
            rw [sub_add_sub_cancel] at htri
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k * (5 * Pf i + aBits i)) := by exact_mod_cast Nat.one_le_two_pow
            have h2 : (2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 2 ≤ (2 : ℝ) ^ ((k + 1) * B) := by
              have hk1 : k * (5 * Pf i + aBits i) + 2 ≤ (k + 1) * B := by dsimp only [B]; nlinarith
              calc (2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 2
                  ≤ (2 : ℝ) ^ (k * (5 * Pf i + aBits i) + 2) := by rw [pow_add]; norm_num; linarith
                _ ≤ (2 : ℝ) ^ ((k + 1) * B) := pow_le_pow_right₀ (by norm_num) hk1
            have h3 : (2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf i + aBits i) ≤ (2 : ℝ) ^ ((k + 1) * B) := by
              rw [← pow_add]; apply pow_le_pow_right₀ (by norm_num); dsimp only [B]; nlinarith
            have h4 : ((k : ℝ) * ((2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf i + aBits i)) +
                ((2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 2)) / (2 : ℝ) ^ (q_axis i) ≤
                ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * B) / (2 : ℝ) ^ (q_axis i) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              push_cast
              have hkm := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
              linarith
            have hcomb : 1 / (2 : ℝ) ^ (q_axis i) +
                (((2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 1) / (2 : ℝ) ^ (q_axis i) +
                  ((k : ℝ) * (2 : ℝ) ^ (k * B) / (2 : ℝ) ^ (q_axis i)) * (2 : ℝ) ^ (5 * Pf i + aBits i)) =
                ((k : ℝ) * ((2 : ℝ) ^ (k * B) * (2 : ℝ) ^ (5 * Pf i + aBits i)) +
                  ((2 : ℝ) ^ (k * (5 * Pf i + aBits i)) + 2)) / (2 : ℝ) ^ (q_axis i) := by ring
            linarith
          · rw [hex_eq, norm_mul, Nat.succ_mul, pow_add]
            exact mul_le_mul hnorm_k hexc_norm (norm_nonneg _) (by positivity)
      have hpw := pair_width_of_norm_and_den hnorm hden.1 hden.2
      change (encode ((List.take t (List.range h)).foldl stepFn cOne)).width ≤ _
      rw [htake]
      exact hpw.trans (hkw i)
  exact P_dyadicRoundPair hfold hqo.succ hsqo.succ

/-! ## Section 4: Complete-the-Square + `QuadGaussPT` Affine Gaussian Evaluator -/

/-- Exact rational shift `a = -(1/2) A⁻¹ β` completing the square for `zᵀ A z + βᵀ z + γ`. -/
def completeSquareShift {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (β : Fin s → ℚ) : Fin s → ℚ :=
  let Ainv := qInv A
  fun i => -(∑ j : Fin s, Ainv i j * β j) / 2

/-- Exact rational minimum `g₀ = γ + (1/2) βᵀ a = G(a)` completing the square. -/
def completeSquareMin {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (β : Fin s → ℚ) (γ : ℚ) : ℚ :=
  let a := completeSquareShift A β
  γ + (∑ i : Fin s, β i * a i) / 2

/-- Real quadratic form `xᵀ A x + βᵀ x + γ` for rational `(A, β, γ)`. -/
noncomputable def affineQuadR {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (β : Fin s → ℚ) (γ : ℚ)
    (x : Fin s → ℝ) : ℝ :=
  matQuad (A.map (Rat.cast : ℚ → ℝ)) x + (∑ i : Fin s, (β i : ℝ) * x i) + (γ : ℝ)

theorem completeSquare_identity {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (β : Fin s → ℚ) (γ : ℚ) (x : Fin s → ℝ) :
    matQuad (A.map (Rat.cast : ℚ → ℝ)) (fun i => x i - (completeSquareShift A β i : ℝ)) +
      (completeSquareMin A β γ : ℝ) = affineQuadR A β γ x := by
  have hAsym : ∀ i j : Fin s, (A i j : ℝ) = (A j i : ℝ) := fun i j => by
    have hH := hA.isHermitian
    have hij := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using hij.symm
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hdetR : (A.map (Rat.cast : ℚ → ℝ)).det = 0 := by
      have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (Rat.castHom ℝ) A.det :=
        (RingHom.map_det (Rat.castHom ℝ) A).symm
      rw [hmap, h0, map_zero]
    exact hA.det_pos.ne' hdetR
  have hAinv_mul : A * qInv A = 1 := by
    rw [qInv_eq]
    exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne)
  -- Key identity: `∑_j A_{i,j} * a_j = -β_i / 2`!
  have hAa : ∀ i : Fin s,
      (∑ j : Fin s, (A i j : ℝ) * (completeSquareShift A β j : ℝ)) = -(β i : ℝ) / 2 := by
    intro i
    have hq : ∑ j : Fin s, A i j * completeSquareShift A β j = -β i / 2 := by
      unfold completeSquareShift
      have h1 : ∑ j : Fin s, A i j * (-(∑ k : Fin s, qInv A j k * β k) / 2) =
          -(∑ k : Fin s, (∑ j : Fin s, A i j * qInv A j k) * β k) / 2 := by
        calc ∑ j : Fin s, A i j * (-(∑ k : Fin s, qInv A j k * β k) / 2)
            = ∑ j : Fin s, (-(∑ k : Fin s, A i j * (qInv A j k * β k))) / 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hm : A i j * (-(∑ k : Fin s, qInv A j k * β k) / 2) =
                    -(A i j * ∑ k : Fin s, qInv A j k * β k) / 2 := by ring
                rw [hm, Finset.mul_sum]
          _ = (-(∑ j : Fin s, ∑ k : Fin s, A i j * qInv A j k * β k)) / 2 := by
                rw [← Finset.sum_div, Finset.sum_neg_distrib]
                congr 2
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          _ = -(∑ k : Fin s, (∑ j : Fin s, A i j * qInv A j k) * β k) / 2 := by
                rw [Finset.sum_comm]
                congr 2; refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      rw [h1]
      have h2 : ∑ k : Fin s, (∑ j : Fin s, A i j * qInv A j k) * β k = β i := by
        have hmul : ∀ k : Fin s, (∑ j : Fin s, A i j * qInv A j k) = if i = k then 1 else 0 := by
          intro k
          have := congrFun (congrFun hAinv_mul i) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp_rw [hmul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; rw [if_neg hki.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h2]
    exact_mod_cast hq
  set aR : Fin s → ℝ := fun i => (completeSquareShift A β i : ℝ)
  have hexpand : matQuad (A.map (Rat.cast : ℚ → ℝ)) (fun i => x i - aR i) =
      matQuad (A.map (Rat.cast : ℚ → ℝ)) x -
      2 * (∑ i : Fin s, x i * (∑ j : Fin s, (A i j : ℝ) * aR j)) +
      ∑ i : Fin s, aR i * (∑ j : Fin s, (A i j : ℝ) * aR j) := by
    unfold matQuad
    simp only [Matrix.map_apply]
    have hsplit : ∀ i j : Fin s,
        (x i - aR i) * (A i j : ℝ) * (x j - aR j) =
        x i * (A i j : ℝ) * x j - x i * (A i j : ℝ) * aR j -
        aR i * (A i j : ℝ) * x j + aR i * (A i j : ℝ) * aR j := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsym_term : (∑ i : Fin s, ∑ j : Fin s, aR i * (A i j : ℝ) * x j) =
        ∑ i : Fin s, ∑ j : Fin s, x i * (A i j : ℝ) * aR j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hAsym j i]; ring
    have hpull1 : (∑ i : Fin s, ∑ j : Fin s, x i * (A i j : ℝ) * aR j) =
        ∑ i : Fin s, x i * (∑ j : Fin s, (A i j : ℝ) * aR j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hpull2 : (∑ i : Fin s, ∑ j : Fin s, aR i * (A i j : ℝ) * aR j) =
        ∑ i : Fin s, aR i * (∑ j : Fin s, (A i j : ℝ) * aR j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsym_term, hpull1, hpull2]; ring
  rw [hexpand]
  have hAa' (i : Fin s) : ∑ j : Fin s, (A i j : ℝ) * aR j = -(β i : ℝ) / 2 := hAa i
  simp_rw [hAa']
  unfold completeSquareMin affineQuadR
  push_cast
  have h1 : 2 * (∑ i : Fin s, x i * (-(β i : ℝ) / 2)) = -(∑ i : Fin s, (β i : ℝ) * x i) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∑ i : Fin s, aR i * (-(β i : ℝ) / 2)) = -(∑ i : Fin s, (β i : ℝ) * aR i) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  dsimp only [aR]
  ring

theorem completeSquareMin_nonneg {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    {β : Fin s → ℚ} {γ : ℚ}
    (hnn : ∀ x : Fin s → ℝ, 0 ≤ affineQuadR A β γ x) :
    (0 : ℚ) ≤ completeSquareMin A β γ := by
  have h := completeSquare_identity hA β γ (fun i => (completeSquareShift A β i : ℝ))
  have hzero : matQuad (A.map (Rat.cast : ℚ → ℝ))
      (fun i => (completeSquareShift A β i : ℝ) - (completeSquareShift A β i : ℝ)) = 0 := by
    unfold matQuad
    simp only [sub_self, zero_mul, Finset.sum_const_zero]
  rw [hzero, zero_add] at h
  have hnn_r : (0 : ℝ) ≤ (completeSquareMin A β γ : ℝ) := by
    rw [h]; exact hnn _
  exact_mod_cast hnn_r

/-- Executable evaluator for `∑' z : Fin s → ℤ, exp(-π (zᵀ A z + βᵀ z + γ)) * ee(quadPhase C b c z)`
to complex absolute error `≤ 1 / 2 ^ P_prec`. -/
def evalQuadGaussAffine {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (β : Fin s → ℚ) (γ : ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) : ℚ × ℚ :=
  let a := completeSquareShift A β
  let g0 := completeSquareMin A β γ
  let h_exp := invNormExp A
  let eHat := approxExpNegPi g0 (P_prec + s * (h_exp + 2) + 4)
  let sHat := quadGaussEval A a C b c (P_prec + 3)
  dyadicRoundPair (cScale eHat sHat) (P_prec + 3)

theorem evalQuadGaussAffine_den_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (β : Fin s → ℚ) (γ : ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    (evalQuadGaussAffine A β γ C b c P_prec).1.den ≤ 2 ^ (P_prec + 4) ∧
    (evalQuadGaussAffine A β γ C b c P_prec).2.den ≤ 2 ^ (P_prec + 4) := by
  unfold evalQuadGaussAffine dyadicRoundPair
  exact ⟨dyadicRound_den_le _ _, dyadicRound_den_le _ _⟩

theorem quadGaussSum_norm_le_invNormExp {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℝ) (Q : (Fin s → ℤ) → ℝ) :
    ‖quadGaussSum (matQuad (A.map (Rat.cast : ℚ → ℝ))) a Q‖ ≤
      (2 : ℝ) ^ (s * (invNormExp A + 2)) := by
  have hdom := posDef_dom_of_invNormExp hA
  generalize invNormExp A = h_inv at hdom ⊢
  generalize matQuad (A.map (Rat.cast : ℚ → ℝ)) = qA at hdom ⊢
  set μ : ℝ := (2 : ℝ) ^ (2 * 0) / (2 : ℝ) ^ h_inv
  have hμ : 0 < μ := by unfold μ; positivity
  obtain ⟨hsum, hbd⟩ := tsum_gaussian_norm_le hμ qA a hdom
  have hterm_norm : ∀ z : Fin s → ℤ,
      ‖(Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)‖ =
        Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) := by
    intro z
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hsum_c : Summable fun z : Fin s → ℤ =>
      ‖(Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)‖ := by
    simp_rw [hterm_norm]; exact hsum
  have hnorm_le : ‖quadGaussSum qA a Q‖ ≤ (2 + 1 / √μ) ^ s := by
    unfold quadGaussSum
    refine (norm_tsum_le_tsum_norm hsum_c).trans ?_
    rw [tsum_congr hterm_norm]
    exact hbd
  have hbase_le : 2 + 1 / √μ ≤ (2 : ℝ) ^ (h_inv + 2) := by
    have hμ_eq : μ = 1 / (2 : ℝ) ^ h_inv := by
      unfold μ; rw [mul_zero, pow_zero]
    have hμeq : 1 / √μ = √((2 : ℝ) ^ h_inv) := by
      rw [hμ_eq, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
    rw [hμeq]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h_inv := by exact_mod_cast Nat.one_le_two_pow
    have hsq : √((2 : ℝ) ^ h_inv) ≤ (2 : ℝ) ^ h_inv :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hpow : (2 : ℝ) ^ (h_inv + 2) = 4 * (2 : ℝ) ^ h_inv := by
      rw [pow_add]; norm_num; ring
    linarith
  exact hnorm_le.trans (by
    calc (2 + 1 / √μ) ^ s ≤ ((2 : ℝ) ^ (h_inv + 2)) ^ s :=
          pow_le_pow_left₀ (by positivity) hbase_le s
      _ = (2 : ℝ) ^ (s * (h_inv + 2)) := by rw [← pow_mul, mul_comm])

/-- **Main Accuracy Theorem for `evalQuadGaussAffine`:**
Approximates `∑' z : Fin s → ℤ, exp(-π (zᵀ A z + βᵀ z + γ)) * ee(quadPhase C b c z)`
to complex absolute error `≤ 1 / 2 ^ P_prec`! -/
theorem evalQuadGaussAffine_correct {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    {β : Fin s → ℚ} {γ : ℚ}
    (hnn : ∀ x : Fin s → ℝ, 0 ≤ affineQuadR A β γ x)
    (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    ‖toComplex (evalQuadGaussAffine A β γ C b c P_prec) -
      ∑' z : Fin s → ℤ,
        ((Real.exp (-Real.pi * affineQuadR A β γ (fun i => (z i : ℝ))) : ℝ) : ℂ) *
          ee (quadPhase C b c z)‖ ≤ 1 / (2 : ℝ) ^ P_prec := by
  set a := completeSquareShift A β
  set g0 := completeSquareMin A β γ
  set h_exp := invNormExp A
  set eHat := approxExpNegPi g0 (P_prec + s * (h_exp + 2) + 4)
  set sHat := quadGaussEval A a C b c (P_prec + 3)
  set S := quadGaussSum (matQuad (A.map (Rat.cast : ℚ → ℝ))) (fun i => (a i : ℝ)) (quadPhase C b c)
  have hfactor : (∑' z : Fin s → ℤ,
      ((Real.exp (-Real.pi * affineQuadR A β γ (fun i => (z i : ℝ))) : ℝ) : ℂ) *
        ee (quadPhase C b c z)) =
      ((Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S := by
    unfold S quadGaussSum
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← completeSquare_identity hA β γ (fun i => (z i : ℝ))]
    rw [mul_add, Real.exp_add, Complex.ofReal_mul]
    ring
  rw [hfactor]
  have hg0_nn : (0 : ℚ) ≤ g0 := completeSquareMin_nonneg hA hnn
  have he_err : |(eHat : ℝ) - Real.exp (-Real.pi * (g0 : ℝ))| ≤
      1 / (2 : ℝ) ^ (P_prec + s * (h_exp + 2) + 4) := by
    have h := approxExpNegPi_error hg0_nn (P_prec + s * (h_exp + 2) + 4)
    simpa [neg_mul] using h
  have he_abs : |(eHat : ℝ)| ≤ 1 := approxExpNegPi_abs_le_one g0 _
  have hs_err : ‖toComplex sHat - S‖ ≤ 1 / (2 : ℝ) ^ (P_prec + 3) :=
    quadGaussEval_correct hA a C b c (P_prec + 3)
  have hS_norm : ‖S‖ ≤ (2 : ℝ) ^ (s * (h_exp + 2)) :=
    quadGaussSum_norm_le_invNormExp hA _ _
  have hr_err : ‖toComplex (evalQuadGaussAffine A β γ C b c P_prec) -
      toComplex (cScale eHat sHat)‖ ≤ 1 / (2 : ℝ) ^ (P_prec + 3) :=
    dyadicRoundPair_error _ _
  have hmul_err : ‖toComplex (cScale eHat sHat) - ((Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S‖ ≤
      1 / (2 : ℝ) ^ (P_prec + 3) + 1 / (2 : ℝ) ^ (P_prec + 4) := by
    rw [toComplex_cScale]
    have hsplit : (eHat : ℂ) * toComplex sHat - ((Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S =
        (eHat : ℂ) * (toComplex sHat - S) +
        (((eHat : ℝ) - Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S := by
      push_cast; ring
    rw [hsplit]
    calc ‖(eHat : ℂ) * (toComplex sHat - S) +
            (((eHat : ℝ) - Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S‖
        ≤ ‖(eHat : ℂ) * (toComplex sHat - S)‖ +
          ‖(((eHat : ℝ) - Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S‖ := norm_add_le _ _
      _ = |(eHat : ℝ)| * ‖toComplex sHat - S‖ +
          |(eHat : ℝ) - Real.exp (-Real.pi * (g0 : ℝ))| * ‖S‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ratCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (1 / (2 : ℝ) ^ (P_prec + 3)) +
          (1 / (2 : ℝ) ^ (P_prec + s * (h_exp + 2) + 4)) * (2 : ℝ) ^ (s * (h_exp + 2)) := by
            have h1 := mul_le_mul he_abs hs_err (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul he_err hS_norm (norm_nonneg _) (by positivity)
            linarith
      _ = 1 / (2 : ℝ) ^ (P_prec + 3) + 1 / (2 : ℝ) ^ (P_prec + 4) := by
            congr 1
            · ring
            · rw [show P_prec + s * (h_exp + 2) + 4 = (P_prec + 4) + s * (h_exp + 2) by omega,
                pow_add]
              field_simp
  have htri := norm_add_le
    (toComplex (evalQuadGaussAffine A β γ C b c P_prec) - toComplex (cScale eHat sHat))
    (toComplex (cScale eHat sHat) - ((Real.exp (-Real.pi * (g0 : ℝ)) : ℝ) : ℂ) * S)
  rw [sub_add_sub_cancel] at htri
  have htot : 1 / (2 : ℝ) ^ (P_prec + 3) + (1 / (2 : ℝ) ^ (P_prec + 3) + 1 / (2 : ℝ) ^ (P_prec + 4)) ≤
      1 / (2 : ℝ) ^ P_prec := by
    rw [pow_add (2 : ℝ) P_prec 3, pow_add (2 : ℝ) P_prec 4]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ P_prec := by positivity
    field_simp [hpos.ne']
    norm_num
  linarith

/-- `evalQuadGaussAffine` is in `BinaryPT.P` when `Small X (2^(4*s))` and `Small X P_prec`! -/
theorem P.evalQuadGaussAffine {I : Type} {X : I → Tree}
    {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {β : ∀ i, Fin (s i) → ℚ} {γ : I → ℚ}
    {C : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ} {P_prec : I → ℕ}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (hβ : P X β) (hγ : P X γ)
    (hC : P X C) (hb : P X b) (hc : P X c)
    (hP : P X P_prec) (hsP : Small X P_prec) :
    P X (fun i => evalQuadGaussAffine (A i) (β i) (γ i) (C i) (b i) (c i) (P_prec i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hAinv := P_qInv hs hss hA
  have ha : P X (fun i => completeSquareShift (A i) (β i)) := by
    refine Program.fin_vec hs hss ?_
    intro J Y σ hσ r hr
    have hsum : P Y (fun t => ∑ j : Fin (s (σ t)), qInv (A (σ t)) (r t) j * β (σ t) j) := by
      refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
      intro K Z τ hτ j hj
      exact (Program.fin_matrix_entry (hAinv.pull (hσ.trans hτ)) (hr.pull hτ) hj).qmul
        (Program.fin_entry ((hβ.pull hσ).pull hτ) hj)
    exact (hsum.qneg.qdiv (P.const Y (2 : ℚ))).congr fun _ => rfl
  have hg0 : P X (fun i => completeSquareMin (A i) (β i) (γ i)) := by
    have hdot : P X (fun i => ∑ r : Fin (s i), β i r * completeSquareShift (A i) (β i) r) := by
      refine hs.qsumFin hss ?_
      intro J Y σ hσ r hr
      exact (Program.fin_entry (hβ.pull hσ) hr).qmul (Program.fin_entry (ha.pull hσ) hr)
    exact (hγ.qadd (hdot.qdiv (P.const X (2 : ℚ)))).congr fun _ => rfl
  have hh := P_invNormExp hs hss hA
  have hsh := small_invNormExp hs hss hA
  have hp_e := (hP.nadd (hs.nmul (hh.nadd (P.const X 2)))).nadd (P.const X 4)
  have hsp_e := (hsP.add (hss.mul (hsh.add (Small.const X 2)))).add (Small.const X 4)
  have heHat := P_approxExpNegPi hg0 hp_e hsp_e
  have hsHat := quadGaussEval_P hs hs4 hA hApd ha hC hb hc
    (hP.nadd (P.const X 3)) (hsP.add (Small.const X 3))
  exact P_dyadicRoundPair (P_cScale heHat hsHat)
    (hP.nadd (P.const X 3)) (hsP.add (Small.const X 3))

end Sqrt12.DampedFilterPT

#print axioms Sqrt12.DampedFilterPT.odometerNext_decode
#print axioms Sqrt12.DampedFilterPT.P.odometerNext
#print axioms Sqrt12.DampedFilterPT.approxExpPosPi_error
#print axioms Sqrt12.DampedFilterPT.P.approxExpPosPi
#print axioms Sqrt12.DampedFilterPT.approxAxisCoeff_error
#print axioms Sqrt12.DampedFilterPT.P.approxAxisCoeff
#print axioms Sqrt12.DampedFilterPT.completeSquare_identity
#print axioms Sqrt12.DampedFilterPT.evalQuadGaussAffine_correct
#print axioms Sqrt12.DampedFilterPT.P.evalQuadGaussAffine
