import ECSolve.ExpandPDomain
import ECSolve.ColumnsBitsOrder

/-!
# Binary evaluation of the external quadratic factors

The compensated columns are read through their affine programs.
Each external component requires only the schedule, its two endpoint
indices, the short radix chain and sums over the explicit columns.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits Finset

attribute [local instance] Pullback.colOrder

local instance {d : ℕ} (i j : Col d) : Decidable (Edge.precedes i j) :=
  (Pullback.colOrder d).toDecidableLT i j

variable {I : Type} {X : I → Tree} {d : I → ℕ}
    {p q : ∀ i, Col (d i)} {x : ∀ i, Col (d i) → ℤ}

theorem col_lt (hd : P X d) (hp : P X p) (hq : P X q) :
    P X (fun i => @decide (Edge.precedes (p i) (q i)) ((Pullback.colOrder _).toDecidableLT _ _)) :=
  ((Columns.Bits.slot hd hp).nlt (Columns.Bits.slot hd hq)).congr fun i =>
    decide_eq_decide.mpr (Columns.precedes_iff (p i) (q i)).symm

theorem scaleA (hd : P X d) (hs : Small X d) (hx : PF X x) (hp : P X p) :
    P X (fun i => Scales.A (x i) (p i)) := by
  have ha := hx.apply hp
  exact ((P.const X (2:ℤ)).imul (ha.ipow (P.const X 2) (Small.const X 2))).isub
    (ha.imul (Columns.Bits.sumCol hd hs hx))

theorem scaleB (hd : P X d) (hx : PF X x) (hp : P X p) (hq : P X q) :
    P X (fun i => Scales.B (x i) (p i) (q i)) :=
  (col_lt hd hp hq).ite ((hx.apply hp).imul (hx.apply hq)) (P.const X (0:ℤ))

theorem scaleD (hd : P X d) (hs : Small X d) (hx : PF X x) :
    P X (fun i => Scales.D (x i)) := by
  unfold Scales.D
  apply P.iadd
  · apply Columns.Bits.sumCol hd hs
    intro J Y σ s a ha
    exact scaleA (hd.pull s) (hs.pull s) (hx.pull s) ha
  · apply Columns.Bits.sumCol hd hs
    intro J Y σ s a ha
    apply Columns.Bits.sumCol (hd.pull s) (hs.pull s)
    intro U Z τ t b hb
    exact scaleB (hd.pull (s.trans t)) (hx.pull (s.trans t)) (ha.pull t) hb

theorem component {l : ∀ i, Edge.Label (d i)} (hd : P X d) (hs : Small X d)
    (hx : PF X x) (hl : P X l) :
    P X (fun i => Pullback.exponent (x i) (l i)) := by
  apply hl.sumCases
  · intro J Y σ s a he ha
    exact (scaleA (hd.pull s) (hs.pull s) (hx.pull s) ha).congr fun j => by rw [he j]; rfl
  · intro J Y σ s a he ha
    exact (scaleB (hd.pull s) (hx.pull s) ha.fst ha.snd).congr fun j => by rw [he j]; rfl

theorem rest_sum {n j : ℕ} (hj : j < n) (f : ℕ → ℤ) :
    (∑ i, f (restOrder hj i).val) = ∑ i ∈ Telescope.rest n j, f i :=
  ((restOrder hj).sum_comp (fun i => f i.val)).trans (sum_coe_sort _ _)

variable {B K : I → ℕ} {w u : ∀ i, Word (B i) (d i)}
    {v : ∀ i, Pullback.Forms (B i) (d i)} {r : ∀ i, Request (w i)}
    {z : ∀ i, Word (B i) (d i)}

namespace Entry

variable (a : Entry X K w u v r)
include a

theorem rest_program {f : I → ℕ → ℤ} (hf : PF X f) :
    P X (fun i => ∑ j ∈ Telescope.rest (schedule (w i)).length (r i).2.1.val, f i j) := by
  have ht := a.toInput.schedule
  have hh : P X (fun i => ∑ j, f i (restOrder (r i).2.1.isLt j).val) := by
    apply Columns.Bits.sumFinInt (ht.length.nsub (P.const X 1)) (ht.length_small.sub _)
    intro J Y σ s j hj
    exact hf s (a.rest.read s hj).subtypeVal
  exact hh.congr fun _ => rest_sum _ _

theorem external {l : ∀ i, Edge.Label (d i)} (hz : PF X z) (hl : P X l) :
    P X (fun i => Pullback.total (w i) (v i) (z i) (r i).2.1.val (l i)) := by
  have hlim : Small X (fun i => (Digits.piece (w i) (r i).2.1.val).2) :=
    a.sd.mono fun i => (piece_bound (r i).2.1.isLt).2.2.2.le
  simp only [Pullback.total, Pi.add_apply, Finset.sum_apply, nsmul_eq_mul]
  apply P.iadd
  · apply P.iadd
    · apply P.iadd
      · apply P.imul ((a.piece.fst.npow_const 2).nsub (P.const X 1)).intCast
        exact component a.pd a.sd (a.toInput.access (a.pB.npow a.piece.snd hlim)
          (P.const X 0) hz) hl
      · apply Scalar.sum_range_bits a.piece.snd hlim Scalar.list_isum
        intro J Y σ s n hn hlt
        have hsm := (hlim.pull s).mono (fun j => (hlt j).le)
        have b := a.pull s
        apply P.imul ((b.pB.npow_const 2).nsub (P.const Y 1)).intCast
        exact component b.pd b.sd (b.toInput.access (z := fun j => z (σ j)) (b.pB.npow hn hsm)
          (P.const Y 0) (hz.pull s)) (hl.pull s)
    · have h := (a.toInput.endpoint a.step.finVal.succ).nadd (a.toInput.endpoint a.step.finVal)
      exact component a.pd a.sd (a.toInput.access h (P.const X 2) hz) hl
  · apply a.rest_program
    intro J Y σ s n hn
    have b := a.pull s
    apply P.imul (P.const Y (2:ℕ)).intCast
    exact component b.pd b.sd (b.toInput.access (z := fun j => z (σ j)) (b.toInput.endpoint hn)
      (P.const Y 1) (hz.pull s)) (hl.pull s)

theorem ext_index (hz : PF X z) :
    PF X (fun i j => extIndex (w i) (r i).2.1 (v i) j (z i)) := by
  intro J Y σ s j hj
  exact (a.pull s).external (hz.pull s) ((labels a.pd).read s hj)

end Entry
end ECSolve.Expand.Bits
