import ECSolve.ScalarPhaseCost
import ECSolve.ScalarPProgram

/-!
# Absorbing all phase costs into the padded polynomial budget

For x, e ≥ 1 one has (ceil log₂ x)^e ≤ e^e (2x + 1).
Consequently a large polynomial bound on a numerical loop limit
suffices even if its binary length occurs to a dimension-dependent
power. The result holds on arbitrary input trees, including the
larger trees presented to subcomputations.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT

theorem power_le (m e : ℕ) : m^e ≤ e^e * 2^m := by
  by_cases he : e = 0
  · simp [he]
    exact Nat.pow_pos (by decide)
  have hp := Nat.pos_of_ne_zero he
  have hx : m ≤ e * 2^(m/e) := by
    have hr := Nat.mod_lt m hp
    have ht := Nat.div_add_mod m e
    have hq := Nat.mul_le_mul_left e (Nat.lt_two_pow_self (n := m/e))
    rw [Nat.mul_succ] at hq
    omega
  calc
    _ ≤ (e * 2^(m/e))^e := Nat.pow_le_pow_left hx _
    _ = e^e * 2^(m/e * e) := by rw [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))

theorem rounding_power (x : ℕ) : 2 ^ Nat.clog 2 x ≤ 2*x + 1 := by
  by_cases hx : 1 < x
  · have h := Nat.pow_pred_clog_lt_self 2 hx
    cases he : Nat.clog 2 x with
    | zero => simp
    | succ n =>
      rw [he, Nat.pred_succ] at h
      rw [pow_succ]
      omega
  rw [Nat.clog_of_right_le_one (le_of_not_gt hx), pow_zero]
  omega

theorem log_power_le (x e : ℕ) : Nat.clog 2 x ^ e ≤ e^e * (2*x+1) :=
  (power_le _ _).trans (Nat.mul_le_mul_left _ (rounding_power x))

variable {I : Type} {X : I → Tree} {e f g d L N : I → ℕ}

def PowerSmall (X : I → Tree) (e f : I → ℕ) : Prop :=
  Small X (fun i => f i ^ e i)

namespace PowerSmall

theorem mono (hf : PowerSmall X e f) (h : ∀ i, g i ≤ f i) : PowerSmall X e g :=
  Small.mono hf fun i => Nat.pow_le_pow_left (h i) _

theorem const (h : PowerSmall X e e) (n : ℕ) : PowerSmall X e (fun _ => n) :=
  (Small.mul h (Small.const X (2^n))).mono fun _ => power_le _ _

theorem log (h : PowerSmall X e e) (hf : Small X f) :
    PowerSmall X e (fun i => Nat.clog 2 (f i)) :=
  (Small.mul h (((Small.const X 2).mul hf).succ)).mono fun _ => log_power_le _ _

theorem mul (hf : PowerSmall X e f) (hg : PowerSmall X e g) :
    PowerSmall X e (fun i => f i * g i) :=
  (Small.mul hf hg).congr fun _ => (mul_pow _ _ _).symm

theorem add (hf : PowerSmall X e f) (hg : PowerSmall X e g) (he : PowerSmall X e e) :
    PowerSmall X e (fun i => f i + g i) := by
  have hm : PowerSmall X e (fun i => max (f i) (g i)) := by
    refine (Small.max hf hg).mono fun i => ?_
    dsimp only
    rcases le_total (f i) (g i) with h|h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine ((he.const 2).mul hm).mono fun i => ?_
  have := le_max_left (f i) (g i)
  have := le_max_right (f i) (g i)
  omega

theorem precision (h : PowerSmall X (fun i => d i+1) (fun i => d i+1))
    (hN : Small X N) (hL : Small X L) :
    PowerSmall X (fun i => d i + 1) (fun i => rootBits (N i) (L i) (d i)) := by
  have hd := h.mono (g := d) fun _ => Nat.le_succ _
  have hm := (h.const 2).mul (h.log hN)
  have hl := h.log ((Small.const X 2).mul hL)
  exact ((((h.const 10).add hm h).add (hd.mul hl) h).add hm h).add (h.const 4) h

end PowerSmall

theorem phaseCost_small (hs : Small X (fun i => (d i+1)^(d i+1))) (hn : Small X N)
    (hl : Small X L) :
    Small X (fun i => phaseCost (d i) (L i) (2*N i) (rootBits (N i) (L i) (d i))) := by
  have h : PowerSmall X (fun i => d i+1) (fun i => d i+1) := hs
  have hd := h.mono (g := d) fun _ => Nat.le_succ _
  have hL := h.log (hl.add (Small.const X 2))
  have hM := h.log (((Small.const X 2).mul hn).add (Small.const X 2))
  exact (((hd.add hL h).add hM h).add (h.precision hn hl) h).add (h.const 2) h

theorem supplied {run : Solver} (hr : PolynomialSolver run)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hn : Small X N) (hl : Small X L) :
    Supplied X d L N run :=
  hr (D := d) (L := L) (M := fun i => 2*N i)
    (T := fun i => rootBits (N i) (L i) (d i)) (phaseCost_small hs hn hl)

end ECSolve.Scalar
