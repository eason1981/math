import ECSolve.TraceReadDenseCost
import Mathlib.LinearAlgebra.Lagrange

/-!
# Dense Lagrange interpolation with a field and list operation count

All lists of polynomial coefficients start with the constant coefficient.
A basis row is formed by successive multiplication by linear factors.
Only selected nodes access the supplied evaluation routine, once per
node.  The counter follows the convention of TraceRead.Dense.
-/

namespace ECSolve.Expand.Dense

open Finset Polynomial ECSolve.TraceRead ECSolve.TraceRead.Dense

variable {L : Type*} [Field L]

/-- Horner evaluation of a dense coefficient list. -/
def horner (x : L) : List L → Run L
  | [] => ⟨0, 2⟩
  | a :: p =>
    let r := horner x p
    ⟨a + x * r.val, r.cost + 7⟩

theorem horner_val (x : L) (p : List L) : (horner x p).val = (decode p).eval x := by
  induction p with
  | nil => simp [horner]
  | cons a p ih => simp [horner, decode_cons, ih]

theorem horner_cost (x : L) (p : List L) : (horner x p).cost = 7*p.length + 2 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [horner, ih, List.length_cons]
    omega

/-- An update by the normalized factor (X-y)/(x-y). -/
def update (x y : L) (p : List L) : Run (List L) :=
  let a := scale (-y) p
  let b := add (0 :: p) a.val
  let c := scale (x-y)⁻¹ b.val
  ⟨c.val, a.cost + b.cost + c.cost + 12⟩

theorem update_val (x y : L) (p : List L) :
    decode (update x y p).val = Lagrange.basisDivisor x y * decode p := by
  simp only [update, decode_scale, decode_add, decode_cons, map_zero, map_neg,
    Lagrange.basisDivisor]
  ring

theorem update_len (x y : L) (p : List L) : (update x y p).val.length = p.length + 1 := by
  simp only [update, length_scale, length_add, List.length_cons]
  omega

theorem update_cost (x y : L) (p : List L) : (update x y p).cost ≤ 26*p.length + 32 := by
  have hb := cost_add (0 :: p) (scale (-y) p).val
  simp only [update, cost_scale, length_add, length_scale, List.length_cons] at hb ⊢
  omega

variable [DecidableEq L]

def row (x : L) : List L → Run (List L)
  | [] => ⟨[1], 3⟩
  | y :: ys =>
    let r := row x ys
    if y = x then ⟨r.val, r.cost + 5⟩ else
      let a := update x y r.val
      ⟨a.val, r.cost + a.cost + 7⟩

theorem row_val (x : L) {xs : List L} (hn : xs.Nodup) :
    decode (row x xs).val = Lagrange.basis xs.toFinset id x := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hn
    rw [row, List.toFinset_cons]
    by_cases he : y = x
    · subst y
      simpa only [if_pos rfl, ite_true, Lagrange.basis, erase_insert_eq_erase] using ih ht
    · simp only [if_neg he, update_val, ih ht, Lagrange.basis, erase_insert_of_ne he]
      rw [prod_insert (by simp [hy])]
      rfl

theorem row_len (x : L) (xs : List L) : (row x xs).val.length ≤ xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [row, List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    · rw [update_len]
      omega

theorem row_cost (x : L) (xs : List L) : (row x xs).cost ≤ 32*(xs.length+1)^2 := by
  induction xs with
  | nil => exact (by decide : 3 ≤ 32*(0+1)^2)
  | cons y ys ih =>
    have hl := row_len x ys
    have hu := update_cost x y (row x ys).val
    simp only [row, List.length_cons]
    split <;> linarith only [ih, hl, hu, Nat.zero_le ys.length]

/-- The nodes defining the basis are fixed. The second list is the
remaining set of nodes whose contributions are accumulated. -/
def accumulate (xs : List L) (f : L → Run L) : List L → Run (List L)
  | [] => ⟨[], 2⟩
  | y :: ys =>
    let a := f y
    let b := row y xs
    let t := scale a.val b.val
    let r := accumulate xs f ys
    let u := add t.val r.val
    ⟨u.val, a.cost + b.cost + t.cost + r.cost + u.cost + 12⟩

theorem accumulate_val {xs : List L} (hn : xs.Nodup) (f : L → Run L)
    {ys : List L} (hm : ys.Nodup) :
    decode (accumulate xs f ys).val =
      ∑ y ∈ ys.toFinset, C (f y).val * Lagrange.basis xs.toFinset id y := by
  induction ys with
  | nil => simp [accumulate]
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hm
    simp only [accumulate, decode_add, decode_scale, row_val _ hn, ih ht, List.toFinset_cons,
      sum_insert (by simpa using hy : y ∉ ys.toFinset)]

theorem accumulate_len (xs : List L) (f : L → Run L) (ys : List L) :
    (accumulate xs f ys).val.length ≤ xs.length + 1 := by
  induction ys with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [accumulate, length_add, length_scale]
    exact max_le (row_len y xs) ih

theorem accumulate_cost (xs : List L) (f : L → Run L) (ys : List L) {N : ℕ}
    (hf : ∀ y ∈ ys, (f y).cost ≤ N) :
    (accumulate xs f ys).cost ≤ 2 + ys.length * (N + 75 * (xs.length+1)^2) := by
  induction ys with
  | nil => simp [accumulate]
  | cons y ys ih =>
    have h₁ := hf y (List.mem_cons_self ..)
    have h₂ := row_cost y xs
    have h₃ := row_len y xs
    have h₄ := cost_add (scale (f y).val (row y xs).val).val (accumulate xs f ys).val
    have h₅ := accumulate_len xs f ys
    have h₆ := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    simp only [accumulate, List.length_cons, cost_scale, length_scale] at h₄ ⊢
    linarith only [h₁, h₂, h₃, h₄, h₅, h₆, Nat.zero_le xs.length, Nat.zero_le (xs.length^2)]

/-- Sum the rows and retain at most the requested number of coefficients. -/
def lagrange (n : ℕ) (xs : List L) (f : L → Run L) : Run (List L) :=
  let a := accumulate xs f xs
  let b := keep a.val n
  ⟨b.val, a.cost + b.cost + 5⟩

theorem lagrange_len (n : ℕ) (xs : List L) (f : L → Run L) :
    (lagrange n xs f).val.length ≤ n :=
  length_keep _ _

theorem lagrange_cost (n : ℕ) (xs : List L) (f : L → Run L) {N : ℕ}
    (hf : ∀ x ∈ xs, (f x).cost ≤ N) :
    (lagrange n xs f).cost ≤ xs.length * (N + 75 * (xs.length+1)^2) + 5*n + 10 := by
  have h := accumulate_cost xs f xs hf
  have h' := cost_keep (accumulate xs f xs).val n
  simp only [lagrange]
  omega

theorem lagrange_coeff {n : ℕ} {xs : List L} (hn : xs.Nodup)
    (f : L → Run L) (i : ℕ) (hi : i < n) :
    (decode (lagrange n xs f).val).coeff i =
      (Lagrange.interpolate xs.toFinset id (fun x => (f x).val)).coeff i := by
  rw [lagrange, coeff_keep _ _ _ hi, accumulate_val hn f hn]
  rfl

end ECSolve.Expand.Dense
