import ECIdentity.Telescope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Integer radix boxes, odd increments and carry-free convolution

All equalities involving digit expansions in this file hold for actual
integer subscripts, before applying a map into an elliptic curve group.
The parameter range for a prefix is U < B^d. Any M < B^d is handled
by the word `digits B d M h` and `number_digits h`. The odd radix is
needed for `cut_increment` and `factor_sizes` only.

The final theorem `prefix_affine` assumes the abstract net law and
quotient identities of `ECIdentity.Telescope`. This file does not
construct a net on an elliptic curve, prove the geometric rescaling
formula, or estimate the cost of computing the resulting sums.
-/
namespace ECIdentity.Digits

open Finset

variable {B d M U : ℕ}

abbrev Word (B d : ℕ) := Fin d → Fin B

def number (w : Word B d) : ℕ := (finFunctionFinEquiv w : ℕ)

def digits (B d U : ℕ) (h : U < B^d) : Word B d := finFunctionFinEquiv.symm ⟨U, h⟩

theorem number_sum (w : Word B d) : number w = ∑ i : Fin d, (w i).val * B^i.val :=
  finFunctionFinEquiv_apply w

theorem number_lt (w : Word B d) : number w < B^d := (finFunctionFinEquiv w).isLt

theorem number_digits (h : U < B^d) : number (digits B d U h) = U := by
  rw [number, digits, Equiv.apply_symm_apply]

theorem digits_number (w : Word B d) (h : number w < B^d) :
    digits B d (number w) h = w := finFunctionFinEquiv.symm_apply_apply w

theorem number_injective : Function.Injective (number (B:=B) (d:=d)) := by
  intro x y h
  exact finFunctionFinEquiv.injective (Fin.ext h)

/-- The box where h is the largest index at which the word differs from u.
The lower digits are free, the h-th digit lies in an initial interval and
every higher digit is fixed. -/
def box (u : Word B d) (h : Fin d) : Finset (Word B d) :=
  Fintype.piFinset fun i => if i < h then univ else if i = h then Iio (u h) else {u i}

theorem mem_box {x u : Word B d} {h : Fin d} :
    x ∈ box u h ↔ x h < u h ∧ ∀ i, h < i → x i = u i := by
  rw [box, Fintype.mem_piFinset]
  constructor
  · intro hx
    refine ⟨by simpa using hx h, ?_⟩
    intro i hi
    simpa [if_neg (not_lt.mpr hi.le), hi.ne'] using hx i
  · rintro ⟨hl,hu⟩ i
    rcases lt_trichotomy i h with hh | hh | hh
    · simp [hh]
    · subst i
      simpa using hl
    · simp [not_lt.mpr hh.le, hh.ne', hu i hh]

theorem lower_lt (x : Word B d) (h : Fin d) :
    (∑ k : Fin d with k < h, (x k).val * B^k.val) < B^h.val := by
  let y : Word B h.val := fun i => x (Fin.castLE h.isLt.le i)
  have hsum : number y = ∑ k : Fin d with k < h, (x k).val * B^k.val := by
    rw [number_sum]
    refine sum_bij (fun i _ => Fin.castLE h.isLt.le i) ?_ ?_ ?_ ?_
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
    · intro i _ j _ heq
      exact Fin.ext (congrArg (fun k : Fin d => k.val) heq)
    · intro i hi
      exact ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, rfl⟩
    · intro i _
      rfl
  rw [← hsum]
  exact number_lt y

theorem split_number (x : Word B d) (h : Fin d) :
    number x =
      (∑ k : Fin d with k < h, (x k).val * B^k.val) +
      ((x h).val * B^h.val +
        ∑ k ∈ (univ.filter fun k : Fin d => ¬k<h).erase h, (x k).val * B^k.val) := by
  rw [number_sum, add_sum_erase (univ.filter fun k : Fin d => ¬k<h)
      (fun k => (x k).val * B^k.val) (show h ∈ _ by simp), sum_filter_add_sum_filter_not]

theorem box_lt {x u : Word B d} {h : Fin d} (hx : x ∈ box u h) :
    number x < number u := by
  obtain ⟨hh,hu⟩ := mem_box.mp hx
  have hupper :
      ∑ k ∈ (univ.filter fun k : Fin d => ¬k<h).erase h, (x k).val * B^k.val =
      ∑ k ∈ (univ.filter fun k : Fin d => ¬k<h).erase h, (u k).val * B^k.val := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hne,hge⟩ := mem_erase.mp hi
    rw [hu i (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hge).2) hne.symm)]
  have hm := Nat.mul_le_mul_right (B^h.val) (show (x h).val+1 ≤ (u h).val from hh)
  rw [Nat.succ_mul] at hm
  rw [split_number x h, split_number u h, hupper]
  have hl := lower_lt x h
  omega

theorem lt_iff_box {x u : Word B d} :
    number x < number u ↔ ∃ h, x ∈ box u h := by
  constructor
  · intro hlt
    let t := univ.filter fun k => x k ≠ u k
    have hne : x ≠ u := fun h => (by subst u; exact (lt_irrefl _) hlt)
    have ht : t.Nonempty := by
      obtain ⟨k,hk⟩ : ∃ k, x k ≠ u k := by
        by_contra! h
        exact hne (funext h)
      exact ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    let h := t.max' ht
    have hh := (mem_filter.mp (show h ∈ t from max'_mem t ht)).2
    have hu (i : Fin d) (hi : h < i) : x i = u i := by
      by_contra hdiff
      exact hi.not_ge (le_max' t i (mem_filter.mpr ⟨mem_univ _, hdiff⟩))
    rcases lt_or_gt_of_ne hh with hsmall | hbig
    · exact ⟨h, mem_box.mpr ⟨hsmall,hu⟩⟩
    · have hb : u ∈ box x h := mem_box.mpr ⟨hbig, fun i hi => (hu i hi).symm⟩
      exact (hlt.not_ge (box_lt hb).le).elim
  · rintro ⟨_,hx⟩
    exact box_lt hx

theorem boxes_disjoint (u : Word B d) :
    (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (box u) := by
  intro h _ k _ hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hh,hu⟩ := mem_box.mp hx
  obtain ⟨hk,hv⟩ := mem_box.mp hy
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact hk.ne (hu k h')
  · exact hh.ne (hv h h')

theorem prefix_bijection (h : U < B^d) :
    Set.BijOn (number (B:=B) (d:=d)) (univ.biUnion (box (digits B d U h))) (range U) := by
  let u := digits B d U h
  have hu : number u = U := number_digits h
  have hmem (x : Word B d) :
      x ∈ univ.biUnion (box u) ↔ number x < U := by
    rw [← hu, lt_iff_box]
    simp
  refine ⟨?_, number_injective.injOn, ?_⟩
  · intro x hx
    exact mem_range.mpr ((hmem x).mp hx)
  · intro x hx
    have hlt := mem_range.mp hx
    let w := digits B d x (hlt.trans h)
    have hw : number w = x := number_digits _
    exact ⟨w, (hmem w).mpr (by rw [hw]; exact hlt), hw⟩

/-- Exact weighted prefix decomposition into d (possibly empty) product boxes. -/
theorem prefix_sum {R : Type*} [AddCommMonoid R] (h : U < B^d) (F : ℕ → R) :
    ∑ i ∈ range U, F i = ∑ k : Fin d, ∑ x ∈ box (digits B d U h) k, F (number x) := by
  rw [← sum_biUnion (boxes_disjoint (digits B d U h))]
  symm
  obtain ⟨hm,hi,hs⟩ := prefix_bijection h
  refine sum_bij (fun x _ => number x) ?_ ?_ ?_ ?_
  · exact fun _ hx => hm hx
  · exact fun _ hx _ hy e => hi hx hy e
  · intro y hy
    obtain ⟨x,hx,e⟩ := hs hy
    exact ⟨x,hx,e⟩
  · exact fun _ _ => rfl

theorem interval_sum {R : Type*} [AddCommGroup R] {L : ℕ}
    (hl : L ≤ U) (hu : U < B^d) (F : ℕ → R) :
    (∑ i ∈ Ico L U, F i) =
      (∑ k : Fin d, ∑ x ∈ box (digits B d U hu) k, F (number x)) -
      (∑ k : Fin d, ∑ x ∈ box (digits B d L (hl.trans_lt hu)) k, F (number x)) := by
  rw [sum_Ico_eq_sub F hl, prefix_sum hu, prefix_sum (hl.trans_lt hu)]

/-! ## Odd increments and endpoint bounds -/

/-- The first entry is a digit, the second its exponent. -/
abbrev Piece := ℕ × ℕ

def weight (B : ℕ) (t : Piece) : ℕ := t.1 * B^t.2

def parts (c h : ℕ) : List Piece :=
  if c = 0 then [] else if c % 2 = 1 then [(c,h)] else [(c-1,h),(1,h)]

theorem parts_length (c h : ℕ) : (parts c h).length ≤ 2 := by
  unfold parts; split_ifs <;> simp

theorem parts_sum (B c h : ℕ) : ((parts c h).map (weight B)).sum = c * B^h := by
  unfold parts
  split_ifs with hz hd
  · simp [hz]
  · simp [weight]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, weight]
    rw [← add_mul, Nat.sub_add_cancel (by omega)]

theorem parts_mem {h c : ℕ} {t : Piece} (ht : t ∈ parts c h) :
    0 < t.1 ∧ Odd t.1 ∧ t.1 ≤ c ∧ t.2 = h := by
  unfold parts at ht
  split_ifs at ht with hz hd
  · simp at ht
  · simp at ht
    subst t
    simp [Nat.odd_iff]
    omega
  · simp at ht
    rcases ht with rfl | rfl <;> simp [Nat.odd_iff] <;> omega

/-- Process the ordinary digits starting at the least significant. -/
def schedule : {d : ℕ} → Word B d → List Piece
  | 0, _ => []
  | d+1, w => schedule (fun k : Fin d => w k.castSucc) ++
      parts (w (Fin.last d)).val d

theorem schedule_length (w : Word B d) : (schedule w).length ≤ 2*d := by
  induction d with
  | zero => simp [schedule]
  | succ d ih =>
    rw [schedule, List.length_append]
    have h1 := ih (fun k : Fin d => w k.castSucc)
    have h2 := parts_length (w (Fin.last d)).val d
    omega

theorem schedule_sum (w : Word B d) :
    ((schedule w).map (weight B)).sum = number w := by
  induction d with
  | zero => simp [schedule, number_sum]
  | succ d ih =>
    rw [schedule, List.map_append, List.sum_append, parts_sum, ih, number_sum,
      number_sum, Fin.sum_univ_castSucc]
    rfl

theorem schedule_mem {w : Word B d} {t : Piece} (ht : t ∈ schedule w) :
    0 < t.1 ∧ Odd t.1 ∧ t.1 < B ∧ t.2 < d := by
  induction d with
  | zero => simp [schedule] at ht
  | succ d ih =>
    rw [schedule, List.mem_append] at ht
    rcases ht with h | h
    · obtain ⟨h1,h2,h3,h4⟩ := ih h
      exact ⟨h1,h2,h3,by omega⟩
    · obtain ⟨h1,h2,h3,h4⟩ := parts_mem h
      exact ⟨h1,h2,h3.trans_lt (w (Fin.last d)).isLt,by omega⟩

def cut (B : ℕ) (a : List Piece) (i : ℕ) : ℕ :=
  ((a.take i).map (weight B)).sum

theorem cut_zero (B : ℕ) (a : List Piece) : cut B a 0 = 0 := by
  simp [cut]

theorem cut_end (w : Word B d) :
    cut B (schedule w) (schedule w).length = number w := by
  rw [cut, List.take_of_length_le le_rfl, schedule_sum]

theorem cut_le (w : Word B d) (i : ℕ) : cut B (schedule w) i ≤ number w := by
  have h := List.take_append_drop i (schedule w)
  conv_rhs => rw [← schedule_sum w, ← h]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem cut_succ {a : List Piece} {i : ℕ} (hi : i < a.length) :
    cut B a (i+1) = cut B a i + weight B a[i] := by
  rw [cut, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  rfl

theorem cut_increment (hB : Odd B) {w : Word B d} {i : ℕ}
    (hi : i < (schedule w).length) :
    let t := (schedule w)[i]
    0 < t.1 ∧ t.1 < B ∧ Odd t.1 ∧ t.2 < d ∧
      cut B (schedule w) i < cut B (schedule w) (i+1) ∧
      cut B (schedule w) (i+1) - cut B (schedule w) i = t.1 * B^t.2 ∧
      Odd (cut B (schedule w) (i+1) - cut B (schedule w) i) := by
  let t := (schedule w)[i]
  obtain ⟨h0,h1,h2,h3⟩ := schedule_mem (List.getElem_mem hi)
  have hp : 0 < B := by omega
  have ht : 0 < weight B t := Nat.mul_pos h0 (pow_pos hp _)
  dsimp only
  rw [cut_succ hi, Nat.add_sub_cancel_left]
  exact ⟨h0,h2,h1,h3,Nat.lt_add_of_pos_right ht,rfl,h1.mul hB.pow⟩

theorem ordinary_count (w : Word B d) {i : ℕ}
    (hi : i < (schedule w).length) :
    1 + 2 * (Telescope.rest (schedule w).length i).card ≤ 4*d-1 := by
  generalize he : (schedule w).length = t at *
  have ht := schedule_length w
  rw [he] at ht
  have hi1 : i ∈ range (t+1) := mem_range.mpr (by omega)
  have hi2 : i+1 ∈ (range (t+1)).erase i :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [Telescope.rest, card_erase_of_mem hi2, card_erase_of_mem hi1, card_range]
  omega

theorem quotient_count (w : Word B d) {i : ℕ}
    (hi : i < (schedule w).length) : 1 + (schedule w)[i].2 ≤ d := by
  have ht := (schedule_mem (List.getElem_mem hi)).2.2.2
  omega

/-! ## Combining the prefix decomposition with the regular determinant -/

def piece (w : Word B d) (j : ℕ) : Piece :=
  if h : j < (schedule w).length then (schedule w)[j] else (1,0)

theorem piece_eq {w : Word B d} {j : ℕ} (hj : j < (schedule w).length) :
    piece w j = (schedule w)[j] := dif_pos hj

theorem piece_bound {w : Word B d} {j : ℕ} (hj : j < (schedule w).length) :
    0 < (piece w j).1 ∧ Odd (piece w j).1 ∧ (piece w j).1 < B ∧ (piece w j).2 < d := by
  rw [piece_eq hj]
  exact schedule_mem (List.getElem_mem hj)

def endpoint (w : Word B d) := cut B (schedule w)

theorem endpoint_succ {w : Word B d} {j : ℕ} (hj : j < (schedule w).length) :
    endpoint w (j+1) = endpoint w j + weight B (piece w j) := by
  rw [piece_eq hj, endpoint, cut_succ hj]

theorem endpoint_telescope {R : Type*} [CommRing R] (w : Word B d) :
    ∑ j ∈ range (schedule w).length,
      ((endpoint w (j+1) - endpoint w j : ℕ) : R) = (number w : R) := by
  have h : ∀ j < (schedule w).length, endpoint w j ≤ endpoint w (j+1) := by
    intro j hj
    rw [endpoint_succ hj]
    exact Nat.le_add_right _ _
  calc
    _ = ∑ j ∈ range (schedule w).length, ((endpoint w (j+1) : R) - endpoint w j) :=
      sum_congr rfl fun j hj => Nat.cast_sub (h j (mem_range.mp hj))
    _ = _ := by
      rw [sum_range_sub (fun i => (endpoint w i : R))]
      rw [endpoint, cut_end, cut_zero, Nat.cast_zero, sub_zero]

section Gate

variable {A R S : Type*} [AddCommGroup A] [CommRing R] [IsDomain R] [CommRing S]
    {W : A → R} {e : A} {C : ℕ → A → R}

/-- This is the full contribution of one edge after its increment
has been factored into a chain of small multiples. -/
def shortTerm (w : Word B d) (F : A → S) (C' : ℕ → A → S) (e V : A) (j : ℕ) : S :=
  let b := piece w j
  (C' b.1 (B^b.2 • V) * ∏ k ∈ range b.2, C' B (B^k • V)) *
    F (endpoint w (j+1) • V + endpoint w j • V + (e+e)) *
    ∏ h ∈ Telescope.rest (schedule w).length j, F (endpoint w h • V + e)^2

theorem endpoint_identity (hw : Telescope.NetLaw W e)
    (hW : ∀ V, V ≠ 0 → W V ≠ 0)
    (hC : ∀ b u, W (b • u) = W u * C b u)
    (hzero : ∀ b, C b 0 = (b:R))
    (σ : R →+* S) (w : Word B d) (V : A) :
    Telescope.weighted (σ ∘ W) e V (endpoint w) (fun b => σ (C b V)) (schedule w).length =
      σ (C (number w) V) * σ (W (number w • V + (e+e))) *
        ∏ j ∈ range (schedule w).length, σ (W (endpoint w j • V + e))^2 := by
  by_cases hV : V = 0
  · subst V
    simp only [Telescope.weighted, nsmul_zero, zero_add, Function.comp_apply, hw.one,
      hzero, map_one, map_natCast, one_pow, prod_const_one, mul_one]
    rw [← sum_mul, endpoint_telescope]
  · have ha (j : ℕ) (hj : j < (schedule w).length) :
        endpoint w j ≤ endpoint w (j+1) := by
      rw [endpoint_succ hj]
      exact Nat.le_add_right _ _
    have h := Telescope.specialized_identity hw (hW V hV)
      (a:=endpoint w) (cut_zero _ _) (schedule w).length ha
      (C:=fun b => C b V) (fun b => hC b V) σ
    have he : endpoint w (schedule w).length = number w := cut_end w
    rw [he] at h
    exact h

theorem short_identity (hw : Telescope.NetLaw W e)
    (hW : ∀ V, V ≠ 0 → W V ≠ 0)
    (hC : ∀ b u, W (b • u) = W u * C b u)
    (hzero : ∀ b, C b 0 = (b:R))
    (σ : R →+* S) (w : Word B d) (V : A) :
    σ (C (number w) V) * σ (W (number w • V + (e+e))) *
      (∏ j ∈ range (schedule w).length, σ (W (endpoint w j • V + e))^2) =
      ∑ j ∈ range (schedule w).length,
        shortTerm w (σ ∘ W) (fun b u => σ (C b u)) e V j := by
  rw [← endpoint_identity hw hW hC hzero, Telescope.weighted]
  refine sum_congr rfl fun j hj => ?_
  have hh : endpoint w (j+1)-endpoint w j = weight B (piece w j) := by
    rw [endpoint_succ (mem_range.mp hj), Nat.add_sub_cancel_left]
  rw [hh]
  unfold shortTerm weight
  dsimp only
  by_cases hV : V = 0
  · subst V
    simp only [nsmul_zero, hzero, map_natCast, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
      prod_const, card_range]
  · rw [Telescope.radix_quotient (hW V hV) hC σ]

/-- The specialization of the entire endpoint sum is a sum of at most
2d² product-box sums. No pointwise cancellation is used after applying σ. -/
theorem prefix_gate_boxes (hw : Telescope.NetLaw W e)
    (hW : ∀ V, V ≠ 0 → W V ≠ 0)
    (hC : ∀ b u, W (b • u) = W u * C b u)
    (hzero : ∀ b, C b 0 = (b:R))
    (σ : R →+* S) (w : Word B d) (V : ℕ → A) (hU : U < B^d) :
    ∑ i ∈ range U, σ (C (number w) (V i)) * σ (W (number w • V i + (e+e))) *
      (∏ j ∈ range (schedule w).length, σ (W (endpoint w j • V i + e))^2) =
      ∑ h : Fin d, ∑ j ∈ range (schedule w).length, ∑ x ∈ box (digits B d U hU) h,
        shortTerm w (σ ∘ W) (fun b u => σ (C b u)) e (V (number x)) j := by
  rw [prefix_sum hU]
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => short_identity hw hW hC hzero σ w _

end Gate

theorem box_count (w : Word B d) :
    (Fintype.card (Fin d)) * (range (schedule w).length).card ≤ 2*d^2 := by
  rw [Fintype.card_fin, card_range]
  exact (Nat.mul_le_mul_left _ (schedule_length w)).trans_eq (by ring)

/-! ## Carry-free convolution on the two sets of ordinary integer columns -/

def expand (B : ℕ) (a : Fin d → ℕ) := ∑ i : Fin d, a i * B^i.val

def convolution (a : Fin d → ℕ) (z : Word B d) (k : Fin (2*d-1)) : ℕ :=
  ∑ i : Fin d, ∑ j : Fin d, if i.val + j.val = k.val then a i * (z j).val else 0

theorem convolution_linear (a : Fin d → ℕ) (z : Word B d) (k : Fin (2*d-1)) :
    convolution a z k =
      ∑ j : Fin d, (∑ i : Fin d, if i.val + j.val = k.val then a i else 0) * (z j).val := by
  rw [convolution, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

theorem convolution_bound (a : Fin d → ℕ) (ha : ∀ i, a i ≤ 2*B)
    (z : Word B d) (k : Fin (2*d-1)) :
    convolution a z k ≤ 2*d*B^2 := by
  have hi (i : Fin d) :
      (∑ j : Fin d, if i.val + j.val = k.val then a i * (z j).val else 0) ≤ 2*B^2 := by
    by_cases hex : ∃ j : Fin d, i.val + j.val = k.val
    · obtain ⟨j,hj⟩ := hex
      rw [sum_eq_single_of_mem j (mem_univ _), if_pos hj]
      · exact (Nat.mul_le_mul (ha i) (z j).isLt.le).trans_eq (by ring)
      · intro j' _ hne
        exact if_neg fun he => hne (Fin.ext (by omega))
    · exact (sum_eq_zero fun j _ => if_neg (fun hj => hex ⟨j,hj⟩)).le.trans
        (Nat.zero_le _)
  calc
    _ ≤ ∑ _ : Fin d, 2*B^2 := sum_le_sum fun i _ => hi i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem convolution_exact (a : Fin d → ℕ) (z : Word B d) :
    expand B (convolution a z) = expand B a * number z := by
  have term (i j : Fin d) :
      (∑ k : Fin (2*d-1),
        (if i.val + j.val = k.val then a i * (z j).val else 0) * B^k.val) =
        a i * B^i.val * ((z j).val * B^j.val) := by
    let l : Fin (2*d-1) := ⟨i.val+j.val,by omega⟩
    rw [sum_eq_single_of_mem l (mem_univ _), if_pos (by rfl)]
    · dsimp only [l]
      rw [pow_add]
      ring
    · intro k _ hne
      rw [if_neg (fun h => hne (Fin.ext h.symm)), zero_mul]
  rw [expand, expand, number_sum]
  simp_rw [convolution, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j _ => term i j

/-- A coordinate is integer affine in the digits, with coefficients
independent of the word (and of the prefix box containing the word). -/
def IntAffine (f : Word B d → ℤ) : Prop :=
  ∃ c : ℤ, ∃ a : Fin d → ℤ, ∀ z, f z = c + ∑ i : Fin d, a i * (z i).val

theorem IntAffine.const (c : ℤ) : IntAffine (fun _ : Word B d => c) :=
  ⟨c, fun _ => 0, by simp⟩

theorem IntAffine.add {f g : Word B d → ℤ} (hf : IntAffine f) (hg : IntAffine g) :
    IntAffine (fun z => f z + g z) := by
  obtain ⟨c,a,ha⟩ := hf
  obtain ⟨e,b,hb⟩ := hg
  refine ⟨c+e, fun j => a j + b j, fun z => ?_⟩
  simp_rw [ha, hb, add_mul, sum_add_distrib]
  ring

theorem IntAffine.mul_right {f : Word B d → ℤ} (hf : IntAffine f) (v : ℤ) :
    IntAffine (fun z => f z * v) := by
  obtain ⟨c,a,ha⟩ := hf
  refine ⟨c*v, fun j => a j * v, fun z => ?_⟩
  dsimp only
  rw [ha, add_mul, sum_mul]
  exact congrArg (c*v + ·) (sum_congr rfl fun i _ => by ring)

theorem IntAffine.sum {ι : Type*} [Fintype ι] {f : ι → Word B d → ℤ}
    (hf : ∀ i, IntAffine (f i)) :
    IntAffine (fun z => ∑ i, f i z) := by
  choose c a ha using hf
  refine ⟨∑ i, c i, fun j => ∑ i, a i j, fun z => ?_⟩
  simp_rw [ha, sum_add_distrib, sum_mul]
  rw [sum_comm (f:=fun i j => a i j * ((z j).val:ℤ))]

theorem convolution_affine (a : Fin d → ℕ) (k : Fin (2*d-1)) :
    IntAffine (fun z : Word B d => (convolution a z k : ℤ)) := by
  refine ⟨0, fun j => ((∑ i : Fin d, if i.val + j.val = k.val then a i else 0 : ℕ) : ℤ),
    fun z => ?_⟩
  dsimp only
  rw [convolution_linear, zero_add, Nat.cast_sum]
  exact sum_congr rfl fun j _ => Nat.cast_mul _ _

abbrev Col (d : ℕ) := Fin (2*d-1) ⊕ Fin d

theorem column_count : Fintype.card (Col d) = 3*d-1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

def first (hd : 0 < d) : Col d := Sum.inl ⟨0,by omega⟩

def raw (a : Fin d → ℕ) (z : Word B d) : Col d → ℤ :=
  Sum.elim (fun k => (convolution a z k : ℤ)) (fun i => -(a i : ℤ))

def pulse {ι : Type*} [DecidableEq ι] (r : ι) (v : ℤ) (i : ι) :=
  if i = r then v else 0

def coords (hd : 0 < d) (a : Fin d → ℕ) (u : ℕ) (z : Word B d) (i : Col d) :=
  raw a z i + pulse (first hd) (u:ℤ) i

theorem coords_affine (hd : 0 < d) (a : Fin d → ℕ) (u : ℕ) (i : Col d) :
    IntAffine (fun z : Word B d => coords hd a u z i) := by
  apply IntAffine.add _ (IntAffine.const _)
  cases i with
  | inl k => exact convolution_affine a k
  | inr k => exact IntAffine.const _

theorem raw_bound (hd : 0 < d) {a : Fin d → ℕ} (ha : ∀ i, a i ≤ 2*B)
    (z : Word B d) (i : Col d) : |raw a z i| ≤ ((2*d*B^2 : ℕ) : ℤ) := by
  cases i with
  | inl k =>
    change |(convolution a z k : ℤ)| ≤ _
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact Int.ofNat_le.mpr (convolution_bound a ha z k)
  | inr k =>
    change |-(a k : ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    apply Int.ofNat_le.mpr
    refine (ha k).trans ?_
    calc
      _ ≤ 2*B^2 := Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 2 ≠ 0) B)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem abs_pulse {ι : Type*} [DecidableEq ι] (r i : ι) (v : ℤ) :
    |pulse r v i| = pulse r |v| i := by
  simp [pulse, apply_ite abs]

theorem coords_bound (hd : 0 < d) {a : Fin d → ℕ} (ha : ∀ i, a i ≤ 2*B)
    {u : ℕ} (hu : u ≤ 2) (z : Word B d) (i : Col d) :
    |coords hd a u z i| ≤ ((2*d*B^2+2 : ℕ) : ℤ) := by
  rw [coords, Nat.cast_add]
  apply (abs_add_le _ _).trans
  refine add_le_add (raw_bound hd ha z i) ?_
  rw [abs_pulse, abs_of_nonneg (Int.natCast_nonneg _)]
  unfold pulse
  split
  · exact Int.ofNat_le.mpr hu
  · exact Int.natCast_nonneg _

section Index

variable {A ι : Type*} [AddCommGroup A] [Fintype ι]

def combine (T : ι → A) (v : ι → ℤ) : A := ∑ i, v i • T i

theorem combine_pulse [DecidableEq ι] (T : ι → A) (v : ι → ℤ) (r : ι) (u : ℤ) :
    combine T (fun i => v i + pulse r u i) = combine T v + u • T r := by
  simp only [combine, add_zsmul, sum_add_distrib]
  rw [sum_eq_single_of_mem r (f:=fun i => pulse r u i • T i) (mem_univ _)]
  · simp [pulse]
  · intro i _ hi
    simp [pulse, hi]

def columns (B d : ℕ) (e₁ e₂ : A) : Col d → A :=
  Sum.elim (fun k => B^k.val • e₁) (fun j => B^j.val • e₂)

theorem columns_first (hd : 0 < d) (e₁ e₂ : A) :
    columns B d e₁ e₂ (first hd) = e₁ := by
  simp [columns, first]

theorem combine_raw (a : Fin d → ℕ) (z : Word B d) (e₁ e₂ : A) :
    combine (columns B d e₁ e₂) (raw a z) =
      expand B a • (number z • e₁ - e₂) := by
  rw [combine, Fintype.sum_sum_type]
  simp only [columns, raw, Sum.elim_inl, Sum.elim_inr, neg_zsmul, natCast_zsmul,
    sum_neg_distrib, ← mul_nsmul', sum_nsmul_assoc]
  change expand B (convolution a z) • e₁ + -(expand B a • e₂) = _
  rw [convolution_exact, mul_nsmul', nsmul_sub, sub_eq_add_neg]

/-- Taking e₁=(1,0), e₂=(0,1) proves the identity in the integer
lattice itself. Taking e₂=0 gives its scalar version. -/
theorem combine_coords (hd : 0 < d) (a : Fin d → ℕ) (u : ℕ)
    (z : Word B d) (e₁ e₂ : A) :
    combine (columns B d e₁ e₂) (coords hd a u z) =
      expand B a • (number z • e₁ - e₂) + u • e₁ := by
  unfold coords
  rw [combine_pulse, columns_first, combine_raw, natCast_zsmul]

end Index

/-- The three types of indexing functions in one summand. A witness a
for a multiplier need not be a canonical radix word. -/
def Admissible (w : Word B d) (m u : ℕ) : Prop :=
  (∃ j, m = endpoint w j ∧ u = 1) ∨
  (∃ j, m = endpoint w (j+1) + endpoint w j ∧ u = 2) ∨
  (∃ j < d, m = B^j ∧ u = 0)

def endDigits (w : Word B d) (j : ℕ) : Word B d :=
  digits B d (endpoint w j) (show endpoint w j < B ^ d from (cut_le w j).trans_lt (number_lt w))

theorem endDigits_expand (w : Word B d) (j : ℕ) :
    expand B (fun i => (endDigits w j i).val) = endpoint w j := by
  rw [expand, ← number_sum, endDigits, number_digits]

theorem admissible_digits {w : Word B d} {m u : ℕ} (h : Admissible w m u) :
    u ≤ 2 ∧ ∃ a : Fin d → ℕ, (∀ i, a i ≤ 2*B) ∧ expand B a = m := by
  rcases h with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩
  · refine ⟨by decide, fun i => (endDigits w j i).val, fun i => ?_, endDigits_expand _ _⟩
    have := (endDigits w j i).isLt
    dsimp only
    omega
  · refine ⟨by decide, fun i => (endDigits w (j+1) i).val + (endDigits w j i).val,
        fun i => ?_, ?_⟩
    · have := (endDigits w j i).isLt
      have := (endDigits w (j+1) i).isLt
      dsimp only
      omega
    · simp only [expand, add_mul, sum_add_distrib]
      exact congrArg₂ (· + ·) (endDigits_expand w (j+1)) (endDigits_expand w j)
  · let k : Fin d := ⟨j,hj⟩
    refine ⟨by decide, fun i => if i = k then 1 else 0, fun i => ?_, ?_⟩
    · have := (w i).isLt
      dsimp only
      split <;> omega
    · rw [expand, sum_eq_single_of_mem k (mem_univ _)]
      · simp [k]
      · intro i _ hi
        simp [hi]

theorem quotient_admissible {w : Word B d} {j : ℕ} (hj : j < (schedule w).length) :
    Admissible w (B^(piece w j).2) 0 ∧
    ∀ k ∈ range (piece w j).2, Admissible w (B^k) 0 := by
  have hp := (piece_bound hj).2.2.2
  exact ⟨Or.inr (Or.inr ⟨_,hp,rfl,rfl⟩),
    fun k hk => Or.inr (Or.inr ⟨_,(mem_range.mp hk).trans hp,rfl,rfl⟩)⟩

/-! ## Choosing shifts while retaining the distinguished column -/

section Separation

variable {ι A : Type*} [AddCommGroup A]

def shift (T : ι → A) (r : ι) (h : ι → ℕ) (i : ι) := T i + h i • T r

def Separated (s : Finset ι) (T : ι → A) : Prop :=
  (∀ i ∈ s, T i ≠ 0) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → T i ≠ T j ∧ T i ≠ - T j)

/-- One extension of a family of columns. For each old column both
signs are excluded, and the identity is excluded independently. -/
theorem choose_one (P u : A) (hp : 12*d+6 < addOrderOf P)
    (s : Finset ι) (Y : ι → A) (hs : s.card ≤ 3*d-2) :
    ∃ h ≤ 6*d+2, u + h • P ≠ 0 ∧
      ∀ i ∈ s, u + h • P ≠ Y i ∧ u + h • P ≠ -Y i := by
  classical
  let bad := insert (0:A) (s.image Y ∪ s.image (fun i => -Y i))
  let c (h : ℕ) := u + h • P
  have hb : bad.card ≤ 1+2*s.card := by
    apply (card_insert_le _ _).trans
    have h₁ := card_union_le (s.image Y) (s.image (fun i => -Y i))
    have h₂ : (s.image Y).card ≤ s.card := card_image_le
    have h₃ : (s.image (fun i => -Y i)).card ≤ s.card := card_image_le
    omega
  have hi : Set.InjOn c (range (6*d+3)) := by
    intro i hi j hj h
    have hi' : i < 6*d+3 := mem_range.mp hi
    have hj' : j < 6*d+3 := mem_range.mp hj
    exact nsmul_injOn_Iio_addOrderOf (x:=P)
      (show i < addOrderOf P by omega) (show j < addOrderOf P by omega)
      (add_left_cancel h)
  have hc : bad.card < ((range (6*d+3)).image c).card := by
    rw [card_image_of_injOn hi, card_range]
    omega
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨h,hh,rfl⟩ := mem_image.mp hx
  refine ⟨h, Nat.le_of_lt_succ (mem_range.mp hh), ?_, fun i hsi => ⟨?_,?_⟩⟩
  · exact fun he => hn (mem_insert.mpr (Or.inl he))
  · exact fun he => hn (mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl
      (mem_image.mpr ⟨i,hsi,he.symm⟩)))))
  · exact fun he => hn (mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr
      (mem_image.mpr ⟨i,hsi,he.symm⟩)))))

theorem Separated.extend [DecidableEq ι] {s : Finset ι} {Y Y' : ι → A}
    {i : ι} (h : Separated s Y) (he : ∀ j ∈ s, Y' j = Y j)
    (hn : Y' i ≠ 0) (ha : ∀ j ∈ s, Y' i ≠ Y j ∧ Y' i ≠ -Y j) :
    Separated (insert i s) Y' := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hm
    · exact hn
    · rw [he j hm]
      exact h.1 j hm
  · intro j hj k hk hjk
    rcases mem_insert.mp hj with rfl | hm
    · have hk' := (mem_insert.mp hk).resolve_left hjk.symm
      rw [he k hk']
      exact ha k hk'
    · rcases mem_insert.mp hk with rfl | hk'
      · rw [he j hm]
        exact ⟨(ha j hm).1.symm, fun heq =>
          (ha j hm).2 (neg_eq_iff_eq_neg.mp heq.symm)⟩
      · rw [he j hm, he k hk']
        exact h.2 j hm k hk' hjk

/-- Simultaneous existence of bounded shifts. The first column stays
fixed throughout the induction, independently of the order of insertion. -/
theorem choose_all [Fintype ι] (T : ι → A) (r : ι)
    (hp : 12*d+6 < addOrderOf (T r)) (hc : Fintype.card ι ≤ 3*d-1) :
    ∃ h : ι → ℕ, h r = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧ Separated univ (shift T r h) := by
  classical
  have hp' : T r ≠ 0 := by
    intro hh
    rw [hh, addOrderOf_zero] at hp
    omega
  have aux (s : Finset ι) (hr : r ∉ s) :
      ∃ h : ι → ℕ, h r = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
        Separated (insert r s) (shift T r h) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, rfl, fun _ => Nat.zero_le _, ?_⟩
      simp [Separated, shift, hp']
    | @insert i s hi ih =>
      have hri : r ≠ i := fun he => hr (mem_insert.mpr (Or.inl he))
      have hrs : r ∉ s := fun he => hr (mem_insert.mpr (Or.inr he))
      obtain ⟨h,hr0,hbound,hold⟩ := ih hrs
      have hnot : i ∉ insert r s := by simp [hi, hri.symm]
      have hs : (insert r s).card ≤ 3*d-2 := by
        have hle := card_le_univ (insert i (insert r s))
        rw [card_insert_of_notMem hnot] at hle
        omega
      obtain ⟨k,hk,hn,ha⟩ := choose_one (T r) (T i) hp _ (shift T r h) hs
      let h' := Function.update h i k
      refine ⟨h', by simp [h', hri, hr0], fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · simpa [h', hj] using hk
        · simpa [h', hj] using hbound j
      · rw [insert_comm]
        refine hold.extend ?_ ?_ ?_
        · intro j hj
          have hji : j ≠ i := fun he => hnot (he ▸ hj)
          simp [shift, h', hji]
        · simpa [shift, h'] using hn
        · simpa [shift, h'] using ha
  have h := aux (univ.erase r) (notMem_erase r _)
  rwa [insert_erase (mem_univ _)] at h

end Separation

/-! ## Exact compensation and a uniform coordinate envelope -/

section Compensation

variable {ι A : Type*} [AddCommGroup A] [Fintype ι]

def correction (h : ι → ℕ) (v : ι → ℤ) := ∑ i, v i * (h i : ℤ)

theorem combine_shift (T : ι → A) (r : ι) (h : ι → ℕ) (v : ι → ℤ) :
    combine (shift T r h) v = combine T v + correction h v • T r := by
  simp only [combine, shift, zsmul_add, sum_add_distrib, correction, sum_smul,
    mul_zsmul, natCast_zsmul]

variable [DecidableEq ι]

def adjust (r : ι) (h : ι → ℕ) (v : ι → ℤ) (i : ι) :=
  v i + pulse r (-correction h v) i

theorem adjust_exact (T : ι → A) {r : ι} {h : ι → ℕ} (hr : h r = 0) (v : ι → ℤ) :
    combine (shift T r h) (adjust r h v) = combine T v := by
  have he : shift T r h r = T r := by simp [shift, hr]
  unfold adjust
  rw [combine_pulse, he, combine_shift, neg_zsmul, add_neg_cancel_right]

theorem adjust_affine (r : ι) (h : ι → ℕ) {v : Word B d → ι → ℤ}
    (hv : ∀ i, IntAffine fun z => v z i) (i : ι) :
    IntAffine fun z => adjust r h (v z) i := by
  have hc : IntAffine (fun z => correction h (v z)) :=
    IntAffine.sum (f:=fun j z => v z j * (h j : ℤ)) (fun j => (hv j).mul_right _)
  unfold adjust pulse
  by_cases he : i = r
  · simp only [if_pos he]
    simpa only [mul_neg_one] using (hv i).add (hc.mul_right (-1))
  · simp only [if_neg he, add_zero]
    exact hv i

omit [DecidableEq ι] in
theorem correction_bound {L K : ℕ} {v : ι → ℤ} {h : ι → ℕ}
    (hv : ∀ i, |v i| ≤ (L:ℤ)) (hh : ∀ i, h i ≤ K) :
    |correction h v| ≤ ((Fintype.card ι * (L*K) : ℕ) : ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs : ∀ i ∈ (univ : Finset ι), |v i * (h i:ℤ)| ≤ ((L*K:ℕ):ℤ) := by
    intro i _
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (h i)), Nat.cast_mul]
    exact mul_le_mul (hv i) (Int.ofNat_le.mpr (hh i)) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _)
  simpa only [card_univ, nsmul_eq_mul, Nat.cast_mul] using sum_le_card_nsmul _ _ _ hs

def envelope (B d : ℕ) (r i : ι) :=
  let L := 2*d*B^2+2
  L + if i = r then Fintype.card ι * (L*(6*d+2)) else 0

theorem adjust_bound {r : ι} {v : ι → ℤ} {h : ι → ℕ}
    (hv : ∀ i, |v i| ≤ ((2*d*B^2+2 : ℕ):ℤ)) (hh : ∀ i, h i ≤ 6*d+2) (i : ι) :
    |adjust r h v i| ≤ (envelope B d r i : ℤ) := by
  simp only [adjust, envelope, Nat.cast_add (2*d*B^2+2)]
  refine (abs_add_le _ _).trans (add_le_add (hv i) ?_)
  rw [abs_pulse, abs_neg, pulse]
  split
  · exact correction_bound hv hh
  · exact (Nat.cast_zero (R:=ℤ)).symm.le

/-- The bound is on the sum of fixed component limits, hence it holds
uniformly for all digit boxes and for all indices in the product. -/
theorem envelope_sum (r : ι) (hB : 0 < B) (hc : Fintype.card ι ≤ 3*d-1) :
    (∑ i, envelope B d r i) ≤ 100*(d+1)^3*B^2 := by
  simp only [envelope, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    sum_ite_eq', mem_univ, if_true]
  have h₁ : Fintype.card ι ≤ 3*(d+1) := by omega
  have h₂ : 2*d*B^2+2 ≤ 2*(d+1)*B^2 := by
    have hp : 1 ≤ B^2 := pow_pos hB 2
    nlinarith
  calc
    _ = Fintype.card ι * (2*d*B^2+2) * (6*d+3) := by ring
    _ ≤ 3*(d+1) * (2*(d+1)*B^2) * (6*(d+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (by omega)
    _ = 36*(d+1)^3*B^2 := by ring
    _ ≤ 100*(d+1)^3*B^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem norm_bound {r : ι} {v : ι → ℤ} (hB : 0 < B) (hc : Fintype.card ι ≤ 3*d-1)
    (hv : ∀ i, |v i| ≤ (envelope B d r i : ℤ)) :
    (∑ i, |v i|) ≤ ((100*(d+1)^3*B^2 : ℕ) : ℤ) := by
  have h : (∑ i, (envelope B d r i : ℤ)) ≤ ((100*(d+1)^3*B^2 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum]
    exact Int.ofNat_le.mpr (envelope_sum r hB hc)
  exact (sum_le_sum fun i _ => hv i).trans h

end Compensation

section System

variable {A : Type*} [AddCommGroup A]

theorem killed_multiple {P : A} (hP : M • P = 0) (j : ℕ) : M • (j • P) = 0 := by
  rw [← mul_nsmul', mul_nsmul, hP, nsmul_zero]

theorem columns_killed {P Q : A} (hP : M • P = 0) (hQ : M • Q = 0)
    (r : Col d) (h : Col d → ℕ) (i : Col d) :
    M • shift (columns B d P Q) r h i = 0 := by
  have hk : ∀ j, M • columns B d P Q j = 0 := by
    rintro (j|j)
    · exact killed_multiple hP _
    · exact killed_multiple hQ _
  rw [shift, nsmul_add, hk, killed_multiple (hk r), add_zero]

theorem odd_not_self_neg {P : A} (h₀ : P ≠ 0) (hM : Odd M) (hP : M • P = 0) :
    P ≠ -P := by
  intro he
  have h₂ : (2:ℕ) • P = 0 := by rw [two_nsmul, ← eq_neg_iff_add_eq_zero]; exact he
  obtain ⟨k,rfl⟩ := hM
  rw [add_nsmul, mul_nsmul, h₂, nsmul_zero, one_nsmul, zero_add] at hP
  exact h₀ hP

/-- The very same coefficients represent the index in the lattice and
after evaluation in any additive abelian group. -/
theorem compensated_index (e₁ e₂ : A) (hd : 0 < d) (a : Fin d → ℕ) (u : ℕ)
    (z : Word B d) {h : Col d → ℕ} (hr : h (first hd) = 0) :
    combine (shift (columns B d e₁ e₂) (first hd) h)
      (adjust (first hd) h (coords hd a u z)) =
      expand B a • (number z • e₁ - e₂) + u • e₁ := by
  rw [adjust_exact _ hr, combine_coords]

def Represents (hd : 0 < d) (h : Col d → ℕ) (m u : ℕ)
    (v : Word B d → Col d → ℤ) : Prop :=
  (∀ i, IntAffine fun z => v z i) ∧
    (∀ z i, |v z i| ≤ (envelope B d (first hd) i : ℤ)) ∧
    (∀ z, (∑ i, |v z i|) ≤ ((100*(d+1)^3*B^2 : ℕ) : ℤ)) ∧
    ∀ z, combine (shift (columns B d ((1,0) : ℤ × ℤ) (0,1)) (first hd) h) (v z) =
      ((m:ℤ) * number z + u, -(m:ℤ))

/-- Simultaneous representation in the unreduced integer lattice.
All three admissible index forms use a common set of shifted columns
and the same coordinate envelope. -/
theorem lattice_indices (hd : 0 < d) {w : Word B d} {m u : ℕ}
    (hm : Admissible w m u) {h : Col d → ℕ} (hr : h (first hd) = 0)
    (hh : ∀ i, h i ≤ 6*d+2) :
    ∃ v : Word B d → Col d → ℤ, Represents hd h m u v := by
  obtain ⟨hu, a, ha, he⟩ := admissible_digits hm
  let v := fun z : Word B d => adjust (first hd) h (coords hd a u z)
  have hb (z : Word B d) (i : Col d) : |v z i| ≤ (envelope B d (first hd) i : ℤ) :=
    adjust_bound (coords_bound hd ha hu z) hh i
  have hB : 0 < B := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  refine ⟨v, adjust_affine _ _ (coords_affine _ _ _), hb,
    fun z => norm_bound hB column_count.le (hb z), ?_⟩
  intro z
  unfold v
  rw [compensated_index _ _ _ _ _ z hr, he]
  ext <;> simp

/-- Shift selection only uses point values to avoid collisions.
All representations in the conclusion are identities in ℤ². -/
theorem digit_system (hd : 0 < d) (w : Word B d) (P Q : A)
    (hp : 12*d+6 < addOrderOf P) :
    ∃ h : Col d → ℕ, h (first hd) = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
      Separated univ (shift (columns B d P Q) (first hd) h) ∧
      (∑ i, envelope B d (first hd) i) ≤ 100*(d+1)^3*B^2 ∧
      ∀ m u, Admissible w m u →
        ∃ v : Word B d → Col d → ℤ, Represents hd h m u v := by
  have hp' : 12*d+6 < addOrderOf (columns B d P Q (first hd)) := by
    rw [columns_first]
    exact hp
  have hB := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  obtain ⟨h,hr,hh,hs⟩ := choose_all _ _ hp' column_count.le
  exact ⟨h,hr,hh,hs,envelope_sum _ hB column_count.le,
    fun _ _ hm => lattice_indices hd hm hr hh⟩

end System

/-! ## Reindexing all factors in the finite weighted prefix -/

section Reindex

variable {A S : Type*} [AddCommGroup A] [CommRing S]

def evaluate (P Q : A) : ℤ × ℤ →+ A where
  toFun x := x.1 • P + x.2 • Q
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel

theorem evaluate_columns (P Q : A) (i : Col d) :
    evaluate P Q (columns B d ((1,0) : ℤ × ℤ) (0,1) i) = columns B d P Q i := by
  cases i <;> simp only [columns, Sum.elim_inl, Sum.elim_inr, map_nsmul] <;> simp [evaluate]

theorem evaluate_shift (P Q : A) (r : Col d) (h : Col d → ℕ) (v : Col d → ℤ) :
    evaluate P Q (combine (shift (columns B d ((1,0) : ℤ × ℤ) (0,1)) r h) v) =
      combine (shift (columns B d P Q) r h) v := by
  simp only [combine, map_sum, map_zsmul, shift, map_add, map_nsmul, evaluate_columns]

theorem Represents.apply {hd : 0 < d} {h : Col d → ℕ} {m u : ℕ}
    {v : Word B d → Col d → ℤ} (hv : Represents hd h m u v) (P Q : A) (z : Word B d) :
    combine (shift (columns B d P Q) (first hd) h) (v z) =
      m • (number z • P - Q) + u • P := by
  rw [← evaluate_shift, hv.2.2.2]
  have he : ((m:ℤ)*number z + u, -(m:ℤ)) =
      m • (number z • ((1,0):ℤ × ℤ) - (0,1)) + u • ((1,0):ℤ × ℤ) := by
    ext <;> simp
  rw [he, map_add, map_nsmul, map_nsmul, map_sub, map_nsmul]
  simp [evaluate]

/-- The arguments of F and C are now vectors of integer affine forms.
A square is counted twice when bounding the number of ordinary factors. -/
def affineTerm (w : Word B d) (F : (Col d → ℤ) → S) (C : ℕ → (Col d → ℤ) → S)
    (v : ℕ → ℕ → Word B d → Col d → ℤ) (z : Word B d) (j : ℕ) : S :=
  let b := piece w j
  (C b.1 (v (B^b.2) 0 z) * ∏ k ∈ range b.2, C B (v (B^k) 0 z)) *
    F (v (endpoint w (j+1) + endpoint w j) 2 z) *
    ∏ i ∈ Telescope.rest (schedule w).length j, F (v (endpoint w i) 1 z)^2

theorem affineTerm_eq {w : Word B d} {hd : 0 < d} {h : Col d → ℕ}
    {v : ℕ → ℕ → Word B d → Col d → ℤ}
    (hv : ∀ m u, Admissible w m u → Represents hd h m u (v m u))
    (e₁ e₂ : A) (F : A → S) (C : ℕ → A → S)
    (z : Word B d) {j : ℕ} (hj : j < (schedule w).length) :
    let T := combine (shift (columns B d e₁ e₂) (first hd) h)
    affineTerm w (F ∘ T) (fun b => C b ∘ T) v z j =
      shortTerm w F C e₁ (number z • e₁ - e₂) j := by
  obtain ⟨h₁,h₂⟩ := quotient_admissible hj
  have mid : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have side (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  simp only [affineTerm, shortTerm, Function.comp_apply]
  rw [(hv _ _ h₁).apply, zero_smul, add_zero, (hv _ _ mid).apply, add_nsmul, two_nsmul]
  congr 2
  · exact congrArg (_ * ·) (prod_congr rfl fun k hk => by
      rw [(hv _ _ (h₂ k hk)).apply, zero_smul, add_zero])
  · funext i
    rw [(hv _ _ (side i)).apply, one_nsmul]

end Reindex

theorem factor_sizes (hB : Odd B) {w : Word B d} {j : ℕ}
    (hj : j < (schedule w).length) :
    let b := piece w j
    (1 ≤ b.1 ∧ b.1 < B ∧ Odd b.1) ∧ (1 ≤ B ∧ Odd B) ∧
      1 + 2 * (Telescope.rest (schedule w).length j).card ≤ 4*d-1 ∧
      1 + (range b.2).card ≤ d := by
  obtain ⟨h₀,h₁,h₂,_⟩ := piece_bound hj
  refine ⟨⟨h₀,h₂,h₁⟩, ⟨by omega,hB⟩, ordinary_count w hj, ?_⟩
  rw [piece_eq hj, card_range]
  exact quotient_count _ hj

/-- A common set of separated point columns and affine coefficient
vectors evaluates every specialized prefix. The maps supplied to
`affineTerm` here are the actual precompositions by the column map.
The geometric identification of these maps with a rescaled net and
the bit complexity of evaluating them are outside this lemma. -/
theorem prefix_affine {G A R S : Type*} [AddCommGroup G] [AddCommGroup A]
    [CommRing R] [IsDomain R] [CommRing S] {W : A → R} {e₁ : A} {C : ℕ → A → R}
    (hd : 0 < d) (w : Word B d) (P Q : G) (hp : 12*d+6 < addOrderOf P)
    (e₂ : A) (hw : Telescope.NetLaw W e₁)
    (hW : ∀ V, V ≠ 0 → W V ≠ 0)
    (hC : ∀ b u, W (b • u) = W u * C b u)
    (hzero : ∀ b, C b 0 = (b:R))
    (σ : R →+* S) :
    ∃ h : Col d → ℕ, h (first hd) = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
      Separated univ (shift (columns B d P Q) (first hd) h) ∧
      (∑ i, envelope B d (first hd) i) ≤ 100*(d+1)^3*B^2 ∧
      ∃ v : ℕ → ℕ → Word B d → Col d → ℤ,
        (∀ m u, Admissible w m u → Represents hd h m u (v m u)) ∧
        let T := combine (shift (columns B d e₁ e₂) (first hd) h)
        let V := fun i : ℕ => i • e₁ - e₂
        ∀ U (hU : U < B^d),
          ∑ i ∈ range U, σ (C (number w) (V i)) *
            σ (W (number w • V i + (e₁+e₁))) *
            (∏ j ∈ range (schedule w).length, σ (W (endpoint w j • V i + e₁))^2) =
            ∑ l : Fin d, ∑ j ∈ range (schedule w).length,
              ∑ z ∈ box (digits B d U hU) l,
                affineTerm w ((σ ∘ W) ∘ T) (fun b => (σ ∘ C b) ∘ T) v z j := by
  obtain ⟨h,hr,hh,hs,hb,hrepr⟩ := digit_system hd w P Q hp
  have hv (m u : ℕ) : ∃ v : Word B d → Col d → ℤ,
      Admissible w m u → Represents hd h m u v := by
    by_cases ha : Admissible w m u
    · obtain ⟨v,hv⟩ := hrepr m u ha
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose v hv using hv
  refine ⟨h,hr,hh,hs,hb,v,hv,?_⟩
  intro T V U hU
  rw [prefix_gate_boxes hw hW hC hzero σ w V hU]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun j hj =>
    sum_congr rfl fun z _ => ?_
  exact (affineTerm_eq hv e₁ e₂ (σ ∘ W) (fun b => σ ∘ C b) z (mem_range.mp hj)).symm

/-! ## The reduced rank-one column list -/

def scalarFirst (hd : 0 < d) : Fin (2*d-1) := ⟨0, by omega⟩

def scalarColumns {A : Type*} [AddCommGroup A] (B d : ℕ) (P : A) (i : Fin (2*d-1)) :=
  B^i.val • P

theorem scalar_combine {A : Type*} [AddCommGroup A] (P : A) (hd : 0 < d)
    (a : Fin d → ℕ) (u : ℕ) (z : Word B d) :
    combine (scalarColumns B d P) (fun i => coords hd a u z (Sum.inl i)) =
      expand B a • (number z • P) + u • P := by
  have h := combine_coords hd a u z P (0:A)
  rw [combine, Fintype.sum_sum_type] at h
  have h₀ : (∑ i : Fin d, coords hd a u z (Sum.inr i) • columns B d P (0:A) (Sum.inr i)) =
      0 := by simp [columns]
  rw [h₀, add_zero, sub_zero] at h
  exact h

/-- For a scalar index the second list of d columns can be omitted
before selecting shifts, with the same bounds. -/
theorem scalar_system {G : Type*} [AddCommGroup G] (hd : 0 < d)
    (w : Word B d) (P : G) (hp : 12*d+6 < addOrderOf P) :
    ∃ h : Fin (2*d-1) → ℕ, h (scalarFirst hd) = 0 ∧ (∀ i, h i ≤ 6*d+2) ∧
      Separated univ (shift (scalarColumns B d P) (scalarFirst hd) h) ∧
      (∑ i, envelope B d (scalarFirst hd) i) ≤ 100*(d+1)^3*B^2 ∧
      ∀ m u, Admissible w m u →
        ∃ v : Word B d → Fin (2*d-1) → ℤ, (∀ i, IntAffine fun z => v z i) ∧
          (∀ z i, |v z i| ≤ (envelope B d (scalarFirst hd) i : ℤ)) ∧
          (∀ z, (∑ i, |v z i|) ≤ ((100*(d+1)^3*B^2 : ℕ) : ℤ)) ∧
          ∀ z, combine (shift (scalarColumns B d (1:ℤ)) (scalarFirst hd) h) (v z) =
            (m:ℤ) * number z + u := by
  have hc : Fintype.card (Fin (2*d-1)) ≤ 3*d-1 := by rw [Fintype.card_fin]; omega
  have hp' : 12*d+6 < addOrderOf (scalarColumns B d P (scalarFirst hd)) := by
    simpa [scalarColumns, scalarFirst] using hp
  have hB := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  obtain ⟨h,hr,hh,hs⟩ := choose_all _ _ hp' hc
  refine ⟨h,hr,hh,hs,envelope_sum _ hB hc,?_⟩
  intro m u hm
  obtain ⟨hu,a,ha,he⟩ := admissible_digits hm
  let v (z : Word B d) := adjust (scalarFirst hd) h (fun i => coords hd a u z (Sum.inl i))
  have hb (z : Word B d) (i : Fin (2*d-1)) :
      |v z i| ≤ (envelope B d (scalarFirst hd) i : ℤ) :=
    adjust_bound (fun j => coords_bound hd ha hu z (Sum.inl j)) hh i
  refine ⟨v, adjust_affine _ _ (fun i => coords_affine hd a u (Sum.inl i)), hb,
    fun z => norm_bound hB hc (hb z), ?_⟩
  intro z
  unfold v
  rw [adjust_exact _ hr, scalar_combine, he]
  simp


#print axioms number_sum
#print axioms number_digits
#print axioms mem_box
#print axioms lt_iff_box
#print axioms boxes_disjoint
#print axioms prefix_bijection
#print axioms prefix_sum
#print axioms interval_sum
#print axioms schedule_length
#print axioms schedule_sum
#print axioms schedule_mem
#print axioms cut_end
#print axioms cut_increment
#print axioms ordinary_count
#print axioms quotient_count
#print axioms endpoint_telescope
#print axioms endpoint_identity
#print axioms short_identity
#print axioms prefix_gate_boxes
#print axioms box_count
#print axioms convolution_exact
#print axioms convolution_linear
#print axioms convolution_bound
#print axioms convolution_affine
#print axioms column_count
#print axioms coords_affine
#print axioms coords_bound
#print axioms combine_coords
#print axioms admissible_digits
#print axioms quotient_admissible
#print axioms choose_one
#print axioms choose_all
#print axioms adjust_exact
#print axioms adjust_affine
#print axioms adjust_bound
#print axioms envelope_sum
#print axioms norm_bound
#print axioms columns_killed
#print axioms odd_not_self_neg
#print axioms compensated_index
#print axioms lattice_indices
#print axioms digit_system
#print axioms Represents.apply
#print axioms affineTerm_eq
#print axioms factor_sizes
#print axioms prefix_affine
#print axioms scalar_system

end ECIdentity.Digits

