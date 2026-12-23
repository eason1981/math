import ECSolve.RationalHeight

/-!
# Rational height from the Ward identity

Each shifted relation uses at most eleven other values. We give every
operand the same budget. This permits a geometric majorant that does
not depend on any coordinate in a long radix box.
-/

noncomputable section
namespace ECSolve.Height

variable {ι K R A : Type*} [Field K] [CommRing R] [AddCommGroup A]
    {V : Vars ι K R} {σ : R →+* K} {F : Frame A R}

def cap (n : ℕ) : ℕ := 16^(n+1)

theorem cap_mono {m n : ℕ} (h : m ≤ n) : cap m ≤ cap n :=
  Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)

theorem cap_zero {n : ℕ} : 16 ≤ cap n := cap_mono (Nat.zero_le n)

theorem cap_step {m n : ℕ} (h : m < n) : 16 * cap m ≤ cap n := by
  rw [cap, ← Nat.pow_succ']
  exact cap_mono h

abbrev Cost (V : Vars ι K R) (σ : R →+* K) (F : Frame A R) (n : ℕ) (v : A) :=
  Bdd V σ (cap n) (F.W v)

theorem flip {n : ℕ} {v : A} (h : Cost V σ F n v) : Cost V σ F n (-v) := by
  unfold Cost
  rw [F.odd]
  exact h.neg

theorem pair_step {p q : A} {m n : ℕ} (h : m < n)
    (hden : σ (F.W (p-q)) ≠ 0) (hd : Cost V σ F m (p-q))
    (hp : Cost V σ F m p) (hp₁ : Cost V σ F m (p+F.e))
    (hp₂ : Cost V σ F m (p-F.e)) (hq : Cost V σ F m q)
    (hq₁ : Cost V σ F m (q+F.e)) (hq₂ : Cost V σ F m (q-F.e)) :
    Cost V σ F n (p+q) := by
  have ht := (((hq₁.mul hq₂).neg).mul (hp.pow 2)).sub (((hp₁.mul hp₂).neg).mul (hq.pow 2))
  have he := F.polar p q
  rw [Frame.X, Frame.X] at he
  rw [← he] at ht
  exact (hd.by_pivot hden ht).mono (by have := cap_step h; omega)

theorem ward_step {p q r s : A} {m n : ℕ} (h : m < n)
    (h₁ : σ (F.W (p-q)) ≠ 0) (h₂ : σ (F.W (r+s)) ≠ 0) (h₃ : σ (F.W r) ≠ 0)
    (hd : Cost V σ F m (p-q)) (he : Cost V σ F m (r+s)) (hf : Cost V σ F m r)
    (a : Cost V σ F m (q+r+s)) (b : Cost V σ F m (q-r))
    (c : Cost V σ F m (p+s)) (d : Cost V σ F m p)
    (u : Cost V σ F m (r+p+s)) (v : Cost V σ F m (r-p))
    (w : Cost V σ F m (q+s)) (x : Cost V σ F m q) :
    Cost V σ F n (p+q+s) := by
  have ht := ((((a.mul b).mul c).mul d).add (((u.mul v).mul w).mul x)).neg
  have hi : F.W (p+q+s) * F.W (p-q) * F.W (r+s) * F.W r =
      -(F.W (q+r+s) * F.W (q-r) * F.W (p+s) * F.W p +
        F.W (r+p+s) * F.W (r-p) * F.W (q+s) * F.W q) := by
    linear_combination F.law p q r s
  rw [← hi] at ht
  exact (hd.by_pivot h₁ (he.by_pivot h₂ (hf.by_pivot h₃ ht))).mono
    (by have := cap_step h; omega)

structure Anchor (V : Vars ι K R) (σ : R →+* K) (F : Frame A R) : Prop where
  a : Poly V 1 F.a
  r : Poly V 1 F.r
  s : Poly V 1 F.s
  ha : σ F.a ≠ 0

structure Row (V : Vars ι K R) (σ : R →+* K) (F : Frame A R) (v : A) : Prop where
  low : ∀ k : ℤ, k.natAbs ≤ 2 → Bdd V σ 16 (F.W (v+k • F.e))
  nz : ∀ k : ℤ, k.natAbs ≤ 1 → σ (F.W (v+k • F.e)) ≠ 0

theorem Row.neg {v : A} (hv : Row V σ F v) : Row V σ F (-v) := by
  constructor
  · intro k hk
    rw [show -v+k • F.e = -(v+(-k) • F.e) by rw [neg_zsmul];abel,F.odd]
    exact (hv.low _ (by rw [Int.natAbs_neg];exact hk)).neg
  intro k hk
  rw [show -v+k • F.e = -(v+(-k) • F.e) by rw [neg_zsmul];abel,F.odd,map_neg]
  exact neg_ne_zero.mpr (hv.nz _ (by rw [Int.natAbs_neg];exact hk))

namespace Anchor
variable (H : Anchor V σ F)

include H in
theorem small {k : ℤ} (h0 : 0 ≤ k) (h4 : k ≤ 4) :
    Bdd V σ 16 (F.W (k • F.e)) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · rw [zero_zsmul,F.origin];exact Bdd.zero
  · rw [one_zsmul,F.one];exact Bdd.one
  · rw [show (2:ℤ) • F.e = F.e+F.e by abel,F.two]
    exact Bdd.poly (H.a.mono (by decide))
  · rw [show (3:ℤ) • F.e = F.e+F.e+F.e by abel,F.three]
    exact Bdd.poly ((H.s.mul (H.a.pow 2)).mono (by decide))
  rw [show (4:ℤ) • F.e = F.e+F.e+F.e+F.e by abel,F.four]
  exact Bdd.poly (((H.a.pow 4).mul ((H.r.mul H.s).sub (H.a.mono (by decide)))).mono (by decide))

include H in
theorem axis_pos (k : ℤ) (hk : 0 ≤ k) : Cost V σ F k.natAbs (k • F.e) := by
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h4 : k ≤ 4
    · exact (H.small hk h4).mono cap_zero
    let i := k/2+1
    let j := k-i
    have ht : i+j=k := by unfold j; omega
    have hd : i-j=1 ∨ i-j=2 := by unfold j i;omega
    have step (l : ℤ) (hl : 0 ≤ l) (he : l < k) : Cost V σ F (n-1) (l • F.e) :=
      (ih l.natAbs (by omega) l hl rfl).mono (cap_mono (by omega))
    have hp : σ (F.W ((i-j) • F.e)) ≠ 0 := by
      rcases hd with e|e
      · rw [e,one_zsmul,F.one,map_one];exact one_ne_zero
      rw [e,show (2:ℤ) • F.e = F.e+F.e by abel,F.two];exact H.ha
    rw [← ht,add_zsmul]
    rw [sub_zsmul,← sub_eq_add_neg] at hp
    apply pair_step (m := n-1) (by omega) hp
    · rw [sub_eq_add_neg,← sub_zsmul];exact step _ (by omega) (by omega)
    · exact step _ (by unfold i;omega) (by unfold i;omega)
    · rw [show i • F.e+F.e = (i+1) • F.e by rw [add_zsmul F.e i 1,one_zsmul]]
      exact step _ (by unfold i;omega) (by unfold i;omega)
    · rw [show i • F.e-F.e = (i-1) • F.e by rw [sub_zsmul,one_zsmul,sub_eq_add_neg]]
      exact step _ (by unfold i;omega) (by unfold i;omega)
    · exact step _ (by unfold j i;omega) (by unfold j i;omega)
    · rw [show j • F.e+F.e = (j+1) • F.e by rw [add_zsmul,one_zsmul]]
      exact step _ (by unfold j i;omega) (by unfold j i;omega)
    · rw [show j • F.e-F.e = (j-1) • F.e by rw [sub_zsmul F.e j 1,one_zsmul,sub_eq_add_neg]]
      exact step _ (by unfold j i;omega) (by unfold j i;omega)

include H in
theorem axis (k : ℤ) : Cost V σ F k.natAbs (k • F.e) := by
  by_cases hk : 0 ≤ k
  · exact H.axis_pos k hk
  simpa only [neg_zsmul,Int.natAbs_neg,neg_neg] using flip (H.axis_pos (-k) (by omega))

end Anchor
end ECSolve.Height
