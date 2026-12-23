import ECSolve.TraceCRTExpand
import ECIdentity.Rate

/-!
# Leading constants for the binary-stack time bound

The length S of the generated padding has log S asymptotic to
sqrt(log q * log log q). The cost of writing it contributes the constant
one. The main computation has the exponent supplied by the binary-stack
compiler. A polynomial in the original input length contributes zero.
-/

namespace ECSolve.TraceCRT.BinaryPT

open Real Filter ECIdentity.Rate

theorem bitSpan_eq (q : ℕ) : bitSpan q = bits q := rfl

theorem ceilSqrt_real (x : ℕ) :
    √(x : ℝ) ≤ (ceilSqrt x : ℝ) ∧ (ceilSqrt x : ℝ) ≤ √(x : ℝ) + 1 := by
  have hu : (x : ℝ) ≤ (ceilSqrt x : ℝ)^2 := by exact_mod_cast le_ceilSqrt_sq x
  have hl : (x.sqrt : ℝ)^2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  have h : (ceilSqrt x : ℝ) ≤ (x.sqrt : ℝ) + 1 := by exact_mod_cast ceilSqrt_le_succ x
  refine ⟨(sqrt_le_iff.mpr ⟨by positivity, hu⟩), h.trans ?_⟩
  exact add_le_add_left ((le_sqrt (by positivity) (by positivity)).mpr hl) _

theorem scalePower_bounds (n : ℕ) :
    √((n : ℝ) * Nat.clog 2 n) ≤ (scalePower n : ℝ) ∧
      (scalePower n : ℝ) ≤ √((n : ℝ) * Nat.clog 2 n) + 1 := by
  simpa only [scalePower, Nat.cast_mul] using ceilSqrt_real (n * Nat.clog 2 n)

theorem scale_le_power (n : ℕ) : scale n ≤ (scalePower n : ℝ) :=
  (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (log₂_le_clog n) (Nat.cast_nonneg n))).trans
    (scalePower_bounds n).1

theorem scalePower_ratio :
    Tendsto (fun n => (scalePower n : ℝ) / scale n) atTop (nhds 1) := by
  have hlow : Tendsto (fun n : ℕ => √((n : ℝ) * Nat.clog 2 n) / scale n)
      atTop (nhds 1) := by
    have h := clog_ratio.sqrt
    rw [sqrt_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [scale, ← sqrt_div (by positivity)]
    congr 1
    rw [mul_div_mul_left _ _ hn']
  have hhigh := hlow.add (scale_atTop.const_div_atTop 1)
  rw [add_zero] at hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (scalePower_bounds n).1 (sqrt_nonneg _)
  · apply Eventually.of_forall
    intro n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (scalePower_bounds n).2 (sqrt_nonneg _)

/-- A convenient calculus of positive integer upper bounds. The variable n
is the bit parameter, before substitution n = 3 + ceil(log₂ q). -/
structure ScaleRate (F : ℕ → ℕ) (c : ℝ) : Prop where
  pos : ∀ n, 1 < n → 0 < F n
  lim : Tendsto (fun n => logb 2 (F n) / scale n) atTop (nhds c)

namespace ScaleRate

variable {F G : ℕ → ℕ} {c d : ℝ}

theorem const (a : ℕ) (ha : 0 < a) : ScaleRate (fun _ => a) 0 :=
  ⟨fun _ _ => ha, scale_atTop.const_div_atTop _⟩

theorem linear : ScaleRate (fun n => n) 0 :=
  ⟨fun _ hn => Nat.zero_lt_of_lt hn, log₂_over_scale⟩

theorem add (hf : ScaleRate F c) (hg : ScaleRate G d) :
    ScaleRate (fun n => F n + G n) (max c d) := by
  refine ⟨fun n hn => Nat.add_pos_left (hf.pos n hn) _, ?_⟩
  simp only [Nat.cast_add]
  apply sum_ratio (F := fun n => F n) (G := fun n => G n) _ hf.lim hg.lim
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact ⟨Nat.cast_pos.mpr (hf.pos n hn), Nat.cast_pos.mpr (hg.pos n hn)⟩

theorem mul (hf : ScaleRate F c) (hg : ScaleRate G d) :
    ScaleRate (fun n => F n * G n) (c+d) := by
  refine ⟨fun n hn => Nat.mul_pos (hf.pos n hn) (hg.pos n hn), ?_⟩
  apply (hf.lim.add hg.lim).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hF := hf.pos n hn
  have hG := hg.pos n hn
  rw [← add_div, Nat.cast_mul, logb_mul (by positivity) (by positivity)]

theorem pow (hf : ScaleRate F c) (a : ℕ) :
    ScaleRate (fun n => F n ^ a) (a * c) := by
  refine ⟨fun n hn => Nat.pow_pos (hf.pos n hn), ?_⟩
  apply (hf.lim.const_mul (a : ℝ)).congr'
  exact Eventually.of_forall fun n => by simp only [Nat.cast_pow, logb_pow, mul_div_assoc]

theorem exponential : ScaleRate (fun n => 2 ^ scalePower n) 1 := by
  refine ⟨fun _ _ => Nat.pow_pos (by decide), ?_⟩
  simpa only [Nat.cast_pow, Nat.cast_ofNat, logb_pow, log₂_two, mul_one] using
    scalePower_ratio

theorem field (hf : ScaleRate F c) :
    Tendsto (fun q => log (F (bitSpan q)) / lScale q) atTop (nhds c) :=
  log_field_ratio (F := fun n => F n) hf.lim

theorem upper (hf : ScaleRate F c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, (F (bitSpan q) : ℝ) ≤ exp ((c + ε) * lScale q) :=
  transfer (F := fun n => F n) (time := fun q => F (bitSpan q)) hf.lim
    (Eventually.of_forall fun _ => le_rfl) hε

end ScaleRate

theorem scaleBudget_ratio :
    Tendsto (fun q => log (scaleBudget q) / lScale q) atTop (nhds 1) :=
  ScaleRate.exponential.field

/-- Uniform bound when the raw input has width at most n^p. -/
def scaledTime (p a k n : ℕ) := runCost (n ^ p) (2 ^ scalePower n) a k

theorem scaledTime_rate (p a k : ℕ) : ScaleRate (scaledTime p a k) (max 1 (k : ℝ)) := by
  show ScaleRate (fun n => runCost (n ^ p) (2 ^ scalePower n) a k) (max 1 (k : ℝ))
  have hw := ScaleRate.linear.pow p
  have hpre := (hw.add (ScaleRate.const 2 (by decide))).pow a
  have hexp := (ScaleRate.const 12 (by decide)).mul ScaleRate.exponential
  have hmain := ((hw.add ScaleRate.exponential).add (ScaleRate.const 5 (by decide))).pow k
  have h := (hpre.add hexp).add hmain
  simpa only [runCost, mul_zero, mul_one, max_self, zero_add,
    max_eq_right zero_le_one, max_eq_left zero_le_one] using h

theorem scaledTime_ratio (p a k : ℕ) :
    Tendsto (fun q => log (scaledTime p a k (bitSpan q)) / lScale q)
      atTop (nhds (max 1 (k : ℝ))) :=
  (scaledTime_rate p a k).field

theorem scaledTime_upper (p a k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop,
      (scaledTime p a k (bitSpan q) : ℝ) ≤ exp ((max 1 (k : ℝ) + ε) * lScale q) :=
  (scaledTime_rate p a k).upper hε

open StackVM

variable {I : Type} {X : I → Tree} {q : I → ℕ} {p : ℕ}
  {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- The same machine works for every index and receives no padding as input.
The integer k records the exponent for the main program. The two polynomial
degrees p and a affect only the lower-order terms of the logarithmic bound. -/
theorem P.scaled_steps (hv : P (BinaryPT.scaled X q) v) (hq : P X q)
    (hw : ∀ i, (X i).width ≤ BinaryPT.bitSpan (q i) ^ p) :
    ∃ m : Machine, ∃ a k : ℕ,
      (∀ i, m.step^[scaledTime p a k (BinaryPT.bitSpan (q i))] (some m.start, io (X i).bits []) =
        (none, io (encode (v i)).bits [])) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop,
        (scaledTime p a k (BinaryPT.bitSpan u) : ℝ) ≤ exp ((max 1 (k : ℝ) + ε) * lScale u)) := by
  obtain ⟨m, a, k, hm⟩ := hv.scaled_machine hq
  refine ⟨m, a, k, fun i => ?_, fun _ hε => scaledTime_upper p a k hε⟩
  have hle : runCost (X i).width (BinaryPT.scaleBudget (q i)) a k ≤
      scaledTime p a k (BinaryPT.bitSpan (q i)) := by
    unfold scaledTime runCost BinaryPT.scaleBudget
    gcongr <;> exact hw i
  simpa only [List.append_nil] using ((hm i [] []).mono hle).iterate

#print axioms scaleBudget_ratio
#print axioms scaledTime_ratio
#print axioms P.scaled_steps

end ECSolve.TraceCRT.BinaryPT
