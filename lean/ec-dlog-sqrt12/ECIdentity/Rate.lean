import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Real

/-!
# Rounded parameters and the bit-time bound

The only computational input in this file is a bound on the number of
operations. The independent natural constants a, b, c control the linear
exponent of 2, the polynomial in nB, and the dimension-dependent power of n.
The conversion to a square-root exponent is a conclusion. All logarithms
with an explicit base use base two, while log alone is natural.

The asymptotic results treat the leading constants of the stated upper
bounds. They require separate bounds on the cost of each algorithmic
stage. In particular, the polynomial-space model takes the limiting
exponent of K and three vanishing errors as inputs. The optimization
proofs refer only to these cost functions on positive parameters.

Checked with Lean 4.30.0-rc2 using
`lean -DwarningAsError=true formal/ECIdentity/Rate.lean`.
The 105 public theorem audits below use only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace ECIdentity.Rate

noncomputable section

variable {n q N T a b c p : ℕ}

/-- Input size with its additive Hasse margin. -/
def bits (q : ℕ) := 3 + Nat.clog 2 q

def raw (n : ℕ) : ℝ := √((n : ℝ) / Nat.clog 2 n)

def dim (n : ℕ) := ⌈raw n⌉₊

def width (n : ℕ) := ⌈(n : ℝ) / dim n⌉₊

def radix (n : ℕ) := 2 ^ width n + 1

def scale (n : ℕ) : ℝ := √((n : ℝ) * logb 2 n)

def lScale (q : ℕ) : ℝ := √(log q * log (log q))

theorem clog_eq (n : ℕ) : Nat.clog 2 n = ⌈logb 2 n⌉₊ := by
  simpa only [Nat.cast_ofNat] using (natCeil_logb_natCast 2 n).symm

theorem bits_eq (q : ℕ) : bits q = 3 + ⌈logb 2 q⌉₊ := by rw [bits, clog_eq]

theorem bits_gt_one (q : ℕ) : 1 < bits q := by unfold bits; omega

theorem dim_eq (n : ℕ) : dim n = ⌈√((n : ℝ) / ⌈logb 2 n⌉₊)⌉₊ := by
  rw [dim, raw, clog_eq]

theorem radix_eq (n : ℕ) : radix n = 2 ^ ⌈(n : ℝ) / dim n⌉₊ + 1 := rfl

theorem log₂_two : logb 2 2 = 1 := by
  rw [← log_div_log, div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem log₂_ge_one (hn : 1 < n) : 1 ≤ logb 2 n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [log₂_two] using logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) h

theorem log₂_le_clog (n : ℕ) : logb 2 n ≤ (Nat.clog 2 n : ℝ) := by
  rw [clog_eq]
  exact Nat.le_ceil _

theorem clog_le_twice (hn : 1 < n) : (Nat.clog 2 n : ℝ) ≤ 2 * logb 2 n := by
  have h := log₂_ge_one hn
  rw [clog_eq]
  have := Nat.ceil_lt_add_one (zero_le_one.trans h)
  linarith

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem log₂_le_self (n : ℕ) : logb 2 n ≤ (n : ℝ) :=
  (log₂_le_clog n).trans (by exact_mod_cast clog_le_self n)

theorem log₂_le_scale (hn : 1 < n) : logb 2 n ≤ scale n := by
  have hlog := zero_le_one.trans (log₂_ge_one hn)
  apply (le_sqrt hlog (mul_nonneg (by positivity) hlog)).mpr
  rw [sq]
  exact mul_le_mul_of_nonneg_right (log₂_le_self n) hlog

theorem scale_ge_one (hn : 1 < n) : 1 ≤ scale n :=
  (log₂_ge_one hn).trans (log₂_le_scale hn)

theorem raw_ge_one (hn : 1 < n) : 1 ≤ raw n := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  rw [raw, one_le_sqrt, one_le_div (by positivity)]
  exact_mod_cast clog_le_self n

theorem raw_square (hn : 1 < n) : raw n ^ 2 * (Nat.clog 2 n : ℝ) = n := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  rw [raw, sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem dim_pos (hn : 1 < n) : 0 < dim n :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le (raw_ge_one hn))

theorem width_pos (hn : 1 < n) : 0 < width n := by
  have hd := dim_pos hn
  exact Nat.ceil_pos.mpr (by positivity : 0 < (n : ℝ) / dim n)

theorem radix_odd (hn : 1 < n) : Odd (radix n) :=
  ((show Even (2 : ℕ) from ⟨1, rfl⟩).pow_of_ne_zero (width_pos hn).ne').add_odd odd_one

theorem width_covers (hn : 1 < n) : n ≤ width n * dim n := by
  have hd := dim_pos hn
  have h : (n : ℝ) ≤ (width n : ℝ) * dim n :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < dim n)).mp (Nat.le_ceil _)
  exact_mod_cast h

theorem radix_covers (hn : 1 < n) : 2 ^ n < radix n ^ dim n := by
  calc
    _ ≤ 2 ^ (width n * dim n) := Nat.pow_le_pow_right (by decide) (width_covers hn)
    _ = (2 ^ width n) ^ dim n := pow_mul _ _ _
    _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (dim_pos hn).ne'

/-- Numerical use of the Hasse upper bound. No point counting result
is assumed other than the displayed inequality for N. -/
theorem hasse_margin (hq : 1 < q) (hN : (N : ℝ) ≤ q + 1 + 2 * √(q : ℝ)) :
    N + 1 < 2 ^ bits q := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hs : √(q : ℝ) ≤ q := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have h : (N : ℝ) + 1 < 8 * q := by linarith
  have h' : N + 1 < 8 * q := by exact_mod_cast h
  rw [bits, pow_add]
  exact h'.trans_le (Nat.mul_le_mul_left (2 ^ 3) (Nat.le_pow_clog (by decide : 1 < 2) q))

theorem hasse_capacity (hq : 1 < q) (hN : (N : ℝ) ≤ q + 1 + 2 * √(q : ℝ)) :
    N + 1 < radix (bits q) ^ dim (bits q) :=
  (hasse_margin hq hN).trans (radix_covers (bits_gt_one q))

/-- Bounds on the two terms that need to be balanced. -/
theorem raw_times_log₂ (hn : 1 < n) : raw n * logb 2 n ≤ scale n := by
  have hlog := zero_le_one.trans (log₂_ge_one hn)
  have hr := zero_le_one.trans (raw_ge_one hn)
  apply (le_sqrt (mul_nonneg hr hlog) (mul_nonneg (by positivity) hlog)).mpr
  rw [mul_pow, sq (logb 2 n), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hlog
  exact (mul_le_mul_of_nonneg_left (log₂_le_clog n) (sq_nonneg _)).trans_eq (raw_square hn)

theorem dim_times_log₂ (hn : 1 < n) : (dim n : ℝ) * logb 2 n ≤ 2 * scale n := by
  have hr := raw_ge_one hn
  have hlog := log₂_ge_one hn
  have hd : (dim n : ℝ) < raw n + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  calc
    _ ≤ (raw n + 1) * logb 2 n :=
      mul_le_mul_of_nonneg_right hd.le (zero_le_one.trans hlog)
    _ ≤ _ := by linarith [raw_times_log₂ hn, log₂_le_scale hn]

theorem dim_le_scale (hn : 1 < n) : (dim n : ℝ) ≤ 2 * scale n :=
  (le_mul_of_one_le_right (by positivity) (log₂_ge_one hn)).trans (dim_times_log₂ hn)

theorem dim_le_self (hn : 1 < n) : dim n ≤ n := by
  have hlog := log₂_ge_one hn
  have hcl := hlog.trans (log₂_le_clog n)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  apply Nat.ceil_le.mpr
  apply sqrt_le_iff.mpr
  exact ⟨by positivity, (div_le_self (by positivity) hcl).trans (by nlinarith)⟩

theorem quotient_le_scale (hn : 1 < n) : (n : ℝ) / dim n ≤ 2 * scale n := by
  have hd := dim_pos hn
  have hr := zero_le_one.trans (raw_ge_one hn)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < dim n)).mpr
  calc
    (n : ℝ) = raw n * (Nat.clog 2 n : ℝ) * raw n := by
      rw [← raw_square hn]
      ring
    _ ≤ raw n * (2 * logb 2 n) * dim n :=
      mul_le_mul (mul_le_mul_of_nonneg_left (clog_le_twice hn) hr) (Nat.le_ceil _)
        hr (mul_nonneg hr (mul_nonneg (by norm_num) (zero_le_one.trans (log₂_ge_one hn))))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [raw_times_log₂ hn]

theorem width_le_scale (hn : 1 < n) : (width n : ℝ) ≤ 2 * scale n + 1 := by
  have hw : (width n : ℝ) < (n : ℝ) / dim n + 1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / dim n)
  linarith [quotient_le_scale hn]

theorem radix_log₂ (n : ℕ) : logb 2 (radix n) ≤ (width n : ℝ) + 1 := by
  have hr : radix n ≤ 2 ^ (width n + 1) := by
    rw [radix, pow_succ]
    have : 0 < 2 ^ width n := by positivity
    omega
  have hr' : (radix n : ℝ) ≤ 2 ^ (width n + 1) := by exact_mod_cast hr
  have hpos : 0 < (radix n : ℝ) := by unfold radix; positivity
  apply (logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hr').trans
  rw [logb_pow, log₂_two, mul_one, Nat.cast_add, Nat.cast_one]

theorem radix_le_scale (hn : 1 < n) : logb 2 (radix n) ≤ 4 * scale n := by
  linarith [radix_log₂ n, width_le_scale hn, scale_ge_one hn]

/-- The three factors in the unoptimized bit bound. -/
def budget (n a b c : ℕ) : ℕ :=
  2 ^ (a * dim n) * (n * radix n) ^ b * n ^ (c * dim n)

/-- Uniform coefficient independent of n and q. -/
def factor (a b c : ℕ) : ℝ := 2 * a + 5 * b + 2 * c

theorem factor_nonneg (a b c : ℕ) : 0 ≤ factor a b c := by unfold factor; positivity

theorem budget_pos (hn : 1 < n) (a b c : ℕ) : 0 < budget n a b c := by
  unfold budget radix
  positivity

theorem log₂_budget (hn : 1 < n) (a b c : ℕ) :
    logb 2 (budget n a b c) = (a : ℝ) * dim n + b * (logb 2 n + logb 2 (radix n)) +
      c * ((dim n : ℝ) * logb 2 n) := by
  have hrad : (0 : ℝ) < radix n := by unfold radix; positivity
  unfold budget
  push_cast
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, logb_pow, logb_mul (by positivity) (by positivity), log₂_two]
  push_cast
  ring

theorem budget_rate (hn : 1 < n) (a b c : ℕ) :
    logb 2 (budget n a b c) ≤ factor a b c * scale n := by
  rw [log₂_budget hn]
  calc
    _ ≤ (a : ℝ) * (2 * scale n) + b * (5 * scale n) + c * (2 * scale n) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (dim_le_scale hn) (by positivity))
        (mul_le_mul_of_nonneg_left (by linarith [log₂_le_scale hn, radix_le_scale hn])
          (by positivity))) (mul_le_mul_of_nonneg_left (dim_times_log₂ hn) (by positivity))
    _ = _ := by unfold factor; ring

theorem log₂_rate (hn : 1 < n) (hT : 0 < T) (hcost : T ≤ budget n a b c) :
    logb 2 T ≤ factor a b c * √((n : ℝ) * logb 2 n) :=
  (logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < T)
    (show (T : ℝ) ≤ budget n a b c by exact_mod_cast hcost)).trans (budget_rate hn a b c)

theorem field_log₂_rate (hT : 0 < T) (hcost : T ≤ budget (bits q) a b c) :
    logb 2 T ≤ (2 * (a : ℝ) + 5 * b + 2 * c) * √((bits q : ℝ) * logb 2 (bits q)) :=
  log₂_rate (bits_gt_one q) hT hcost

section ChangeOfBase

theorem log_two_lower : (1 : ℝ) / 2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  linarith

theorem log_two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem logq_ge (hq : 16 ≤ q) : 4 * log 2 ≤ log q := by
  have hq' : (2 : ℝ) ^ 4 ≤ q := by norm_num; exact_mod_cast hq
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by norm_num) hq'

theorem logq_ge_two (hq : 16 ≤ q) : 2 ≤ log q := by
  linarith [logq_ge hq, log_two_lower]

theorem loglog_ge (hq : 16 ≤ q) : log 2 ≤ log (log q) :=
  log_le_log (by norm_num) (logq_ge_two hq)

theorem bits_bounds (hq : 1 < q) :
    log q ≤ (bits q : ℝ) * log 2 ∧
      (bits q : ℝ) * log 2 ≤ log q + 4 * log 2 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb := log₂_ge_one hq
  have ht : (⌈logb 2 q⌉₊ : ℝ) < logb 2 q + 1 :=
    Nat.ceil_lt_add_one (zero_le_one.trans hb)
  have he : logb 2 q * log 2 = log q := by rw [← log_div_log, div_mul_cancel₀ _ hl.ne']
  rw [bits_eq, Nat.cast_add, Nat.cast_ofNat, add_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (Nat.le_ceil (logb 2 q)) hl.le]
  · linarith [mul_le_mul_of_nonneg_right ht.le hl.le]

theorem bits_times_log_two (hq : 16 ≤ q) : (bits q : ℝ) * log 2 ≤ 2 * log q := by
  linarith [logq_ge hq, (bits_bounds (q := q) (by omega)).2]

theorem log_bits_bounds (hq : 16 ≤ q) :
    log (log q) ≤ log (bits q) ∧ log (bits q) ≤ log (log q) + 2 * log 2 := by
  have hl : 0 < log q := by linarith [logq_ge_two hq]
  have hb : (0 : ℝ) < bits q := by unfold bits; positivity
  constructor
  · apply log_le_log hl
    exact (bits_bounds (q := q) (by omega)).1.trans (mul_le_of_le_one_right hb.le log_two_upper)
  · have hb' : (bits q : ℝ) ≤ log q * 2 ^ 2 := by
      linarith [bits_times_log_two hq, mul_le_mul_of_nonneg_left log_two_lower hb.le]
    apply (log_le_log hb hb').trans
    rw [log_mul hl.ne' (by norm_num), log_pow, Nat.cast_ofNat]

theorem scale_square (hn : 1 < n) :
    (log 2 * scale n) ^ 2 = ((n : ℝ) * log 2) * log n := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hl := zero_le_one.trans (log₂_ge_one hn)
  rw [mul_pow, scale, sq_sqrt (mul_nonneg (by positivity) hl), ← log_div_log]
  field_simp

/-- An explicit conversion valid all the way down to q = 16. -/
theorem field_scale (hq : 16 ≤ q) :
    log 2 * scale (bits q) ≤ 3 * lScale q := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hq' : 0 < log q := by linarith [logq_ge_two hq]
  have hll := hl.trans_le (loglog_ge hq)
  have hb : 0 ≤ log (bits q) := hll.le.trans (log_bits_bounds hq).1
  have hscale := zero_le_one.trans (scale_ge_one (bits_gt_one q))
  unfold lScale
  apply (sq_le_sq₀ (mul_nonneg hl.le hscale) (by positivity)).mp
  rw [scale_square (bits_gt_one q), mul_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ (2 * log q) * (3 * log (log q)) :=
      mul_le_mul (bits_times_log_two hq) (by linarith [(log_bits_bounds hq).2, loglog_ge hq])
        hb (by positivity)
    _ ≤ _ := by nlinarith [mul_pos hq' hll]

theorem field_log_rate (hq : 16 ≤ q) (hT : 0 < T)
    (hcost : T ≤ budget (bits q) a b c) :
    log T ≤ 3 * factor a b c * lScale q := by
  have h := log₂_rate (bits_gt_one q) hT hcost
  rw [← log_div_log, div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))] at h
  apply h.trans
  calc
    _ = factor a b c * (log 2 * scale (bits q)) := by unfold scale; ring
    _ ≤ factor a b c * (3 * lScale q) :=
      mul_le_mul_of_nonneg_left (field_scale hq) (factor_nonneg _ _ _)
    _ = _ := by ring

/-- The finite-field size q and the unoptimized budget are the only
size-dependent data in this implication. -/
theorem field_exp_rate (hq : 16 ≤ q) (hcost : T ≤ budget (bits q) a b c) :
    (T : ℝ) ≤ exp (3 * factor a b c * √(log q * log (log q))) := by
  rcases Nat.eq_zero_or_pos T with h | h
  · rw [h, Nat.cast_zero]
    exact (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity : (0 : ℝ) < T)).mp (field_log_rate hq h hcost)

end ChangeOfBase

section Composition

variable {setup calls work r : ℕ}

/-- Polynomial initial work, a linear number of prefixes, and at most
quadratically many calls in the dimension per prefix. The factor n^r
also allows a polynomial overhead in the number of calls. -/
theorem compose (hn : 1 < n) (hsetup : setup ≤ n ^ p)
    (hcalls : calls ≤ n ^ r * n * dim n ^ 2) (hwork : work ≤ budget n a b c)
    (hcost : T ≤ setup + calls * work) :
    T ≤ 2 * n ^ (p + r + 3) * budget n a b c := by
  have hn' : 0 < n := by omega
  have hp : setup ≤ n ^ (p + r + 3) * budget n a b c :=
    (hsetup.trans (Nat.pow_le_pow_right hn' (by omega : p ≤ p + r + 3))).trans
      (Nat.le_mul_of_pos_right _ (budget_pos hn a b c))
  have hc : calls ≤ n ^ (p + r + 3) := by
    calc
      _ ≤ n ^ r * n * dim n ^ 2 := hcalls
      _ ≤ n ^ r * n * n ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dim_le_self hn) 2)
      _ = n ^ (r + 3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right hn' (by omega)
  rw [mul_assoc, two_mul]
  exact hcost.trans (Nat.add_le_add hp (Nat.mul_le_mul hc hwork))

theorem composed_rate (hn : 1 < n) (hT : 0 < T) (hsetup : setup ≤ n ^ p)
    (hcalls : calls ≤ n ^ r * n * dim n ^ 2) (hwork : work ≤ budget n a b c)
    (hcost : T ≤ setup + calls * work) :
    logb 2 T ≤ (factor a b c + p + r + 4) * scale n := by
  have hc := compose hn hsetup hcalls hwork hcost
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < T)
    (show (T : ℝ) ≤ ((2 * n ^ (p + r + 3) * budget n a b c : ℕ) : ℝ) by exact_mod_cast hc)
  have hb := budget_pos hn a b c
  push_cast at hlog
  rw [logb_mul (by positivity) (by positivity), logb_mul (by norm_num) (by positivity),
    log₂_two, logb_pow] at hlog
  have hscale := mul_le_mul_of_nonneg_left (log₂_le_scale hn)
    (by positivity : (0 : ℝ) ≤ ((p + r + 3 : ℕ) : ℝ))
  push_cast at hlog hscale
  linarith [budget_rate hn a b c, scale_ge_one hn]

/-- The field size can remain in a separate polynomial prefactor when
the search range is specified by the known order N. -/
theorem known_order_rate (hn : 1 < n) (hT : 0 < T)
    (hcost : T ≤ n ^ p * budget (bits N) a b c) :
    logb 2 T ≤ (p : ℝ) * logb 2 n + factor a b c * scale (bits N) := by
  have hb := budget_pos (bits_gt_one N) a b c
  have hlog := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < T)
    (show (T : ℝ) ≤ ((n ^ p * budget (bits N) a b c : ℕ) : ℝ) by exact_mod_cast hcost)
  push_cast at hlog
  rw [logb_mul (by positivity) (by positivity), logb_pow] at hlog
  exact hlog.trans (add_le_add le_rfl (budget_rate (bits_gt_one N) a b c))

end Composition

section Asymptotics

open Filter
open scoped Asymptotics

/-- Standard big-O form, with a fixed triple of exponents for every q. -/
theorem rate_isBigO {time : ℕ → ℕ}
    (hcost : ∀ᶠ q in atTop, 0 < time q ∧ time q ≤ budget (bits q) a b c) :
    (fun q => log (time q)) =O[atTop] lScale := by
  refine Asymptotics.IsBigO.of_bound (3 * factor a b c) ?_
  filter_upwards [eventually_ge_atTop 16, hcost] with q hq hc
  have hp : (1 : ℝ) ≤ time q := by exact_mod_cast hc.1
  rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hp), Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ lScale q from sqrt_nonneg _)]
  exact field_log_rate hq hc.1 hc.2

private theorem bounded_shift {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hfg : ∀ᶠ n in atTop, g n ≤ f n ∧ f n ≤ g n + c) :
    Tendsto (fun n => f n / g n) atTop (nhds 1) := by
  have hupper : Tendsto (fun n => 1 + c / g n) atTop (nhds 1) := by
    simpa only [add_zero] using (hg.const_div_atTop c).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hg.eventually (eventually_gt_atTop 0), hfg] with n hn h
    exact (one_le_div hn).mpr h.1
  · filter_upwards [hg.eventually (eventually_gt_atTop 0), hfg] with n hn h
    apply (div_le_div_of_nonneg_right h.2 hn.le).trans
    rw [add_div, div_self hn.ne']

theorem bits_ratio :
    Tendsto (fun q : ℕ => ((bits q : ℝ) * log 2) / log q) atTop (nhds 1) := by
  apply bounded_shift (c := 4 * log 2) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1] with q hq
  exact bits_bounds hq

theorem log_bits_ratio :
    Tendsto (fun q : ℕ => log (bits q) / log (log q)) atTop (nhds 1) := by
  apply bounded_shift (c := 2 * log 2)
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 16] with q hq
  exact log_bits_bounds hq

/-- Changing bases preserves the asymptotic leading constant exactly. -/
theorem scale_ratio :
    Tendsto (fun q => log 2 * scale (bits q) / lScale q) atTop (nhds 1) := by
  have h := (bits_ratio.mul log_bits_ratio).sqrt
  rw [one_mul, sqrt_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 16] with q hq
  have hpos : 0 ≤ log 2 * scale (bits q) := mul_nonneg
    (log_nonneg (by norm_num)) (sqrt_nonneg _)
  rw [div_mul_div_comm, ← scale_square (bits_gt_one q), sqrt_div (sq_nonneg _), sqrt_sq hpos]
  rfl

end Asymptotics

section Limits

open Filter

theorem bits_atTop : Tendsto bits atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_gt_atTop (2 ^ k)] with q hq
  have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hq
  unfold bits
  omega

theorem log₂_atTop : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
  (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem scale_atTop : Tendsto scale atTop atTop := by
  apply tendsto_atTop_mono' atTop _ log₂_atTop
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact log₂_le_scale hn

theorem clog_ratio :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ) / logb 2 n) atTop (nhds 1) := by
  apply bounded_shift (c := 1) log₂_atTop
  filter_upwards [eventually_gt_atTop 1] with n hn
  refine ⟨log₂_le_clog n, ?_⟩
  rw [clog_eq]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans (log₂_ge_one hn))).le

theorem scale_sq (hn : 1 < n) : scale n ^ 2 = (n : ℝ) * logb 2 n :=
  sq_sqrt (mul_nonneg (by positivity) (zero_le_one.trans (log₂_ge_one hn)))

theorem log₂_over_scale :
    Tendsto (fun n : ℕ => logb 2 n / scale n) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => logb 2 n / (n : ℝ)) atTop (nhds 0) :=
    (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h' := h.sqrt
  rw [sqrt_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := zero_lt_one.trans_le (log₂_ge_one hn)
  have hx := zero_lt_one.trans_le (scale_ge_one hn)
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity), div_pow, scale_sq hn]
  field_simp

theorem raw_ratio :
    Tendsto (fun n : ℕ => raw n * logb 2 n / scale n) atTop (nhds 1) := by
  have h := (clog_ratio.inv₀ one_ne_zero).sqrt
  rw [inv_one, sqrt_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := zero_lt_one.trans_le (log₂_ge_one hn)
  have hx := zero_lt_one.trans_le (scale_ge_one hn)
  have hr := zero_lt_one.trans_le (raw_ge_one hn)
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity), div_pow, mul_pow, scale_sq hn, raw, sq_sqrt (by positivity)]
  field_simp

/-- This condition covers both ceiling to integers and ceiling to even
integers. The constant two is independent of the scale parameter t. -/
structure Tuning (d : ℕ → ℕ) (t : ℝ) : Prop where
  positive : 0 < t
  lower : ∀ n, 1 < n → t * raw n ≤ d n
  upper : ∀ n, 1 < n → (d n : ℝ) ≤ t * raw n + 2

variable {d : ℕ → ℕ} {t : ℝ}

theorem ceiling_tuning (ht : 0 < t) : Tuning (fun n => ⌈t * raw n⌉₊) t := by
  refine ⟨ht, fun _ _ => Nat.le_ceil _, ?_⟩
  intro n hn
  have hr := zero_lt_one.trans_le (raw_ge_one hn)
  exact (Nat.ceil_lt_add_one (mul_pos ht hr).le).le.trans (by linarith)

theorem even_tuning (ht : 0 < t) : Tuning (fun n => 2 * ⌈t * raw n / 2⌉₊) t := by
  refine ⟨ht, ?_, ?_⟩
  · intro n _
    push_cast
    linarith [Nat.le_ceil (t * raw n / 2)]
  · intro n hn
    have hr := zero_lt_one.trans_le (raw_ge_one hn)
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ t * raw n / 2)]

theorem dim_tuning : Tuning dim 1 := by
  show Tuning (fun n => ⌈raw n⌉₊) 1
  simpa only [one_mul] using (ceiling_tuning (by norm_num : (0 : ℝ) < 1))

theorem Tuning.dim_pos (hd : Tuning d t) (hn : 1 < n) : 0 < d n := by
  have h := (mul_pos hd.positive (zero_lt_one.trans_le (raw_ge_one hn))).trans_le (hd.lower n hn)
  exact_mod_cast h

theorem Tuning.dim_ratio (hd : Tuning d t) :
    Tendsto (fun n : ℕ => (d n : ℝ) * logb 2 n / scale n) atTop (nhds t) := by
  have hlo := raw_ratio.const_mul t
  rw [mul_one] at hlo
  have hhi := hlo.add (log₂_over_scale.const_mul 2)
  rw [mul_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hd.lower n hn) (zero_le_one.trans (log₂_ge_one hn)))
      (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_assoc, ← add_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hd.upper n hn) (zero_le_one.trans (log₂_ge_one hn)))
      (sqrt_nonneg _)

theorem Tuning.dim_over_scale (hd : Tuning d t) :
    Tendsto (fun n : ℕ => (d n : ℝ) / scale n) atTop (nhds 0) := by
  apply (hd.dim_ratio.div_atTop log₂_atTop).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := zero_lt_one.trans_le (log₂_ge_one hn)
  have hx := zero_lt_one.trans_le (scale_ge_one hn)
  field_simp

theorem Tuning.quotient_ratio (hd : Tuning d t) :
    Tendsto (fun n : ℕ => (n : ℝ) / d n / scale n) atTop (nhds t⁻¹) := by
  apply (hd.dim_ratio.inv₀ hd.positive.ne').congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := zero_lt_one.trans_le (log₂_ge_one hn)
  have hx := zero_lt_one.trans_le (scale_ge_one hn)
  have hdn := hd.dim_pos hn
  field_simp
  nlinarith [scale_sq hn]

/-- One rounded odd base, with an arbitrary positive number of digits. -/
def oddBase (n r : ℕ) := 2 ^ ⌈(n : ℝ) / r⌉₊ + 1

theorem oddBase_bounds (n r : ℕ) :
    (n : ℝ) / r ≤ logb 2 (oddBase n r) ∧ logb 2 (oddBase n r) ≤ (n : ℝ) / r + 2 := by
  let k := ⌈(n : ℝ) / r⌉₊
  have hp : (0 : ℝ) < oddBase n r := by unfold oddBase; positivity
  have hpow : (2 : ℝ) ^ k ≤ oddBase n r := by
    exact_mod_cast (show 2 ^ k ≤ oddBase n r from Nat.le_succ _)
  have hpow' : (oddBase n r : ℝ) ≤ 2 ^ (k + 1) := by
    have h : oddBase n r ≤ 2 ^ (k + 1) := by
      change 2 ^ k + 1 ≤ _
      rw [pow_succ]
      have : 0 < 2 ^ k := by positivity
      omega
    exact_mod_cast h
  constructor
  · have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [logb_pow, log₂_two, mul_one] at h
    exact (Nat.le_ceil _).trans h
  · have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hpow'
    rw [logb_pow, log₂_two, mul_one, Nat.cast_add, Nat.cast_one] at h
    have hk : (k : ℝ) < (n : ℝ) / r + 1 :=
      Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / r)
    linarith

/-- The smaller digit length in the grouped construction. -/
def smallDim (n : ℕ) := ⌈√(n : ℝ)⌉₊

def groupedBase (n r : ℕ) :=
  oddBase n (smallDim n) ^ ⌈(smallDim n : ℝ) / r⌉₊

theorem groupedBase_bounds {r : ℕ} (hn : 1 < n) (hr : 0 < r) :
    (n : ℝ) / r ≤ logb 2 (groupedBase n r) ∧
      logb 2 (groupedBase n r) ≤ (n : ℝ) / r + 3 * √(n : ℝ) + 4 := by
  let A := (smallDim n : ℝ)
  have ha : √(n : ℝ) ≤ A := Nat.le_ceil _
  have ha' : A < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have hap : 0 < A := (sqrt_pos_of_pos (by positivity)).trans_le ha
  have hratio : (n : ℝ) / A ≤ √(n : ℝ) := by
    apply (div_le_iff₀ hap).mpr
    calc
      (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (sqrt_nonneg _)
  have hAr : A / r ≤ A := div_le_self hap.le (by exact_mod_cast hr)
  have hprod : A / r * ((n : ℝ) / A) = (n : ℝ) / r := by field_simp
  obtain ⟨hlo, hhi⟩ := oddBase_bounds n (smallDim n)
  rw [groupedBase, Nat.cast_pow, logb_pow]
  constructor
  · calc
      (n : ℝ) / r = A / r * ((n : ℝ) / A) := hprod.symm
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) hlo (by positivity) (by positivity)
  · calc
      _ ≤ (A / r + 1) * ((n : ℝ) / A + 2) :=
        mul_le_mul (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / r)).le
          hhi ((show 0 ≤ (n : ℝ) / A by positivity).trans hlo) (by positivity)
      _ = (n : ℝ) / r + (n : ℝ) / A + 2 * (A / r) + 2 := by
        rw [← hprod]
        ring
      _ ≤ _ := by linarith

theorem sqrt_over_scale :
    Tendsto (fun n : ℕ => √(n : ℝ) / scale n) atTop (nhds 0) := by
  apply ((tendsto_sqrt_atTop.comp log₂_atTop).const_div_atTop 1).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  change 1 / √(logb 2 n) = _
  rw [scale, sqrt_mul (by positivity), div_mul_eq_div_div,
    div_self (by positivity : √(n : ℝ) ≠ 0)]

theorem Tuning.base_ratio (hd : Tuning d t) {B : ℕ → ℕ}
    (hB : ∀ n : ℕ, 1 < n → (n : ℝ) / d n ≤ logb 2 (B n) ∧
      logb 2 (B n) ≤ (n : ℝ) / d n + 3 * √(n : ℝ) + 4) :
    Tendsto (fun n => logb 2 (B n) / scale n) atTop (nhds t⁻¹) := by
  have hhi := (hd.quotient_ratio.add (sqrt_over_scale.const_mul 3)).add
    (scale_atTop.const_div_atTop 4)
  rw [mul_zero, add_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd.quotient_ratio hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (hB n hn).1 (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (hB n hn).2 (sqrt_nonneg _)

theorem Tuning.oddBase_ratio (hd : Tuning d t) :
    Tendsto (fun n => logb 2 (oddBase n (d n)) / scale n) atTop (nhds t⁻¹) := by
  apply hd.base_ratio (B := fun n => oddBase n (d n))
  intro n _
  have h := oddBase_bounds n (d n)
  exact ⟨h.1, h.2.trans (by linarith [sqrt_nonneg (n : ℝ)])⟩

theorem Tuning.groupedBase_ratio (hd : Tuning d t) :
    Tendsto (fun n => logb 2 (groupedBase n (d n)) / scale n) atTop (nhds t⁻¹) :=
  hd.base_ratio (B := fun n => groupedBase n (d n))
    (fun _ hn => groupedBase_bounds hn (hd.dim_pos hn))

theorem radix_ratio : Tendsto (fun n => logb 2 (radix n) / scale n) atTop (nhds 1) := by
  have h := dim_tuning.oddBase_ratio
  rw [inv_one] at h
  exact h

/-- Sharp normalized growth of the *budget*. A time bounded by the
budget need not have the same limit. -/
theorem budget_ratio (a b c : ℕ) :
    Tendsto (fun n => logb 2 (budget n a b c) / scale n) atTop (nhds ((b : ℝ) + c)) := by
  have h := ((dim_tuning.dim_over_scale.const_mul (a : ℝ)).add
      ((log₂_over_scale.add radix_ratio).const_mul (b : ℝ))).add
        (dim_tuning.dim_ratio.const_mul (c : ℝ))
  rw [mul_zero, zero_add, mul_one, zero_add, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [log₂_budget hn]
  ring

theorem log_field_ratio {F : ℕ → ℝ} {k : ℝ}
    (hlim : Tendsto (fun n => logb 2 (F n) / scale n) atTop (nhds k)) :
    Tendsto (fun q => log (F (bits q)) / lScale q) atTop (nhds k) := by
  have h := (hlim.comp bits_atTop).mul scale_ratio
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 16] with q hq
  have hx := zero_lt_one.trans_le (scale_ge_one (bits_gt_one q))
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hq' : 0 < log q := by linarith [logq_ge_two hq]
  have hll := hl.trans_le (loglog_ge hq)
  have hy : 0 < lScale q := sqrt_pos_of_pos (mul_pos hq' hll)
  simp only [Function.comp_apply, ← log_div_log]
  field_simp

theorem budget_field_ratio (a b c : ℕ) :
    Tendsto (fun q => log (budget (bits q) a b c) / lScale q)
      atTop (nhds ((b : ℝ) + c)) :=
  log_field_ratio (F := fun n => budget n a b c) (budget_ratio a b c)

/-- Converts an asymptotic budget estimate into a bound on any smaller
running time. The time itself need not have a normalized limit. -/
theorem transfer {F : ℕ → ℝ} {time : ℕ → ℕ} {k ε : ℝ}
    (hlim : Tendsto (fun n => logb 2 (F n) / scale n) atTop (nhds k))
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ F (bits q)) (hε : 0 < ε) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((k + ε) * lScale q) := by
  have h := (log_field_ratio hlim).eventually_le_const (lt_add_of_pos_right k hε)
  filter_upwards [eventually_ge_atTop 16, hcost, h] with q hq hc hl
  rcases Nat.eq_zero_or_pos (time q) with ht | ht
  · rw [ht, Nat.cast_zero]
    exact (exp_pos _).le
  have hq' : 0 < log q := by linarith [logq_ge_two hq]
  have hll := (log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (loglog_ge hq)
  have hy : 0 < lScale q := sqrt_pos_of_pos (mul_pos hq' hll)
  exact hc.trans ((log_le_iff_le_exp ((show (0 : ℝ) < time q by positivity).trans_le hc)).mp
    ((div_le_iff₀ hy).mp hl))

end Limits

section Aggregation

open Filter

/-- One bit pays for adding two positive costs. -/
theorem log₂_sum {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (logb 2 x) (logb 2 y) ≤ logb 2 (x + y) ∧
      logb 2 (x + y) ≤ max (logb 2 x) (logb 2 y) + 1 := by
  have h₂ : (1 : ℝ) < 2 := by norm_num
  constructor
  · exact max_le (logb_le_logb_of_le h₂ hx (le_add_of_nonneg_right hy.le))
      (logb_le_logb_of_le h₂ hy (le_add_of_nonneg_left hx.le))
  · rcases le_total x y with h | h
    · have hh := logb_le_logb_of_le h₂ (add_pos hx hy) (by linarith : x + y ≤ 2 * y)
      rw [logb_mul (by norm_num) hy.ne', log₂_two] at hh
      linarith [le_max_right (logb 2 x) (logb 2 y)]
    · have hh := logb_le_logb_of_le h₂ (add_pos hx hy) (by linarith : x + y ≤ 2 * x)
      rw [logb_mul (by norm_num) hx.ne', log₂_two] at hh
      linarith [le_max_left (logb 2 x) (logb 2 y)]

theorem sum_ratio {F G : ℕ → ℝ} {k j : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < F n ∧ 0 < G n)
    (hF : Tendsto (fun n => logb 2 (F n) / scale n) atTop (nhds k))
    (hG : Tendsto (fun n => logb 2 (G n) / scale n) atTop (nhds j)) :
    Tendsto (fun n => logb 2 (F n + G n) / scale n) atTop (nhds (max k j)) := by
  have hlo := hF.max hG
  have hhi := hlo.add (scale_atTop.const_div_atTop 1)
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hpos] with n hn
    rw [max_div_div_right (by exact sqrt_nonneg _ : 0 ≤ scale n)]
    exact div_le_div_of_nonneg_right (log₂_sum hn.1 hn.2).1 (sqrt_nonneg _)
  · filter_upwards [hpos] with n hn
    rw [max_div_div_right (by exact sqrt_nonneg _ : 0 ≤ scale n), ← add_div]
    exact div_le_div_of_nonneg_right (log₂_sum hn.1 hn.2).2 (sqrt_nonneg _)

def profile (P Q R t : ℝ) : ℝ := max (P / t + Q * t) (R / t)

def twoCosts (B d n : ℕ) (P Q R : ℝ) : ℝ :=
  (B : ℝ) ^ P * (n : ℝ) ^ (Q * d) + (B : ℝ) ^ R

private theorem log₂_rpow {x : ℝ} (hx : 0 < x) (P : ℝ) :
    logb 2 (x ^ P) = P * logb 2 x := by
  rw [← log_div_log, log_rpow hx, ← log_div_log, mul_div_assoc]

/-- Real exponent functions allow separate vanishing errors in all three
exponents. B may be either of the two rounded bases above. -/
theorem twoCosts_ratio {B d : ℕ → ℕ} {P Q R t : ℝ} {u v w : ℕ → ℝ}
    (hd : Tuning d t) (hpos : ∀ᶠ n in atTop, 0 < B n)
    (hB : Tendsto (fun n => logb 2 (B n) / scale n) atTop (nhds t⁻¹))
    (hu : Tendsto u atTop (nhds P)) (hv : Tendsto v atTop (nhds Q))
    (hw : Tendsto w atTop (nhds R)) :
    Tendsto (fun n => logb 2 (twoCosts (B n) (d n) n (u n) (v n) (w n)) / scale n)
      atTop (nhds (profile P Q R t)) := by
  unfold profile twoCosts
  apply sum_ratio (F := fun n => (B n : ℝ) ^ u n * (n : ℝ) ^ (v n * d n))
    (G := fun n => (B n : ℝ) ^ w n)
  · filter_upwards [hpos, eventually_gt_atTop 1] with n hBn hn
    constructor <;> positivity
  · rw [div_eq_mul_inv]
    apply ((hu.mul hB).add (hv.mul hd.dim_ratio)).congr'
    filter_upwards [hpos, eventually_gt_atTop 1] with n hBn hn
    rw [logb_mul (by positivity) (by positivity), log₂_rpow (by positivity),
      log₂_rpow (by positivity)]
    ring
  · rw [div_eq_mul_inv]
    apply (hw.mul hB).congr'
    filter_upwards [hpos] with n hBn
    rw [log₂_rpow (by positivity), mul_div_assoc]

end Aggregation

section Constants

/-- Optimality refers to the displayed cost expression on positive
parameters. It is not a lower bound on any algorithm. -/
structure Optimal (F : ℝ → ℝ) (t k : ℝ) : Prop where
  positive : 0 < t
  value : F t = k
  minimal : ∀ s : ℝ, 0 < s → k ≤ F s

theorem balance {P Q t k : ℝ} (ht : 0 < t) (hQ : 0 ≤ Q) (hp : P = Q * t ^ 2)
    (hk : 0 ≤ k) (hk₂ : k ^ 2 = 4 * P * Q) :
    Optimal (fun s => P / s + Q * s) t k := by
  have he : k = 2 * Q * t := by
    apply (sq_eq_sq₀ hk (by positivity)).mp
    rw [hk₂, hp]
    ring
  refine ⟨ht, ?_, ?_⟩
  · rw [he, hp]
    field_simp
    ring
  · intro s hs
    rw [he, hp, ← sub_le_iff_le_add, le_div_iff₀ hs]
    nlinarith [mul_nonneg hQ (sq_nonneg (s - t))]

theorem profile_optimal {P Q R t k : ℝ} (ht : 0 < t) (hQ : 0 ≤ Q)
    (hp : P = Q * t ^ 2) (hr : R ≤ 2 * P) (hk : 0 ≤ k) (hk₂ : k ^ 2 = 4 * P * Q) :
    Optimal (profile P Q R) t k := by
  obtain ⟨_, hv, hlo⟩ := balance ht hQ hp hk hk₂
  have hdom : R / t ≤ P / t + Q * t := by
    rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    nlinarith
  exact ⟨ht, (max_eq_left hdom).trans hv, fun s hs => (hlo s hs).trans (le_max_left _ _)⟩

/-- Dense tables with continuous central integration. -/
theorem dense_constant : Optimal (profile 32 3 58) (√(32 / 3)) (8 * √6) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by norm_num) (by positivity)
  · rw [mul_pow, sq_sqrt (by norm_num)]
    norm_num
  · rw [sq_sqrt (by norm_num)]
    norm_num

/-- Shell method. -/
theorem shell_constant : Optimal (profile 12 (3 / 4) 18) 4 6 :=
  profile_optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Direct interpolation over the input field. -/
theorem direct_constant : Optimal (profile 10 (3 / 4) 16) (√(40 / 3)) (√30) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by norm_num) (by positivity)
  all_goals rw [sq_sqrt (by norm_num)]; norm_num

/-- Shared shell weights and their variant with smaller memory. The
second branch can reach equality when R = 12. -/
theorem shared_constant {R : ℝ} (hR : R ≤ 12) :
    Optimal (profile 6 (3 / 4) R) (√8) (3 * √2) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by linarith) (by positivity)
  · rw [mul_pow, sq_sqrt (by norm_num)]
    norm_num
  · rw [sq_sqrt (by norm_num)]
    norm_num

theorem residue_constant : Optimal (profile 6 (3 / 4) 10) (√8) (3 * √2) :=
  shared_constant (by norm_num)

theorem space_constant : Optimal (profile 6 (3 / 4) 12) (√8) (3 * √2) :=
  shared_constant le_rfl

theorem box_constant : Optimal (profile 27 3 43) 3 18 :=
  profile_optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Coefficients of the two costs when the ratio u is variable. -/
def joint (P Q R S t u : ℝ) : ℝ :=
  profile (12 + P * u) ((1 + 2 * Q / u) / 2) (R + S * u) t

structure JointOptimal (F : ℝ → ℝ → ℝ) (t u k : ℝ) : Prop where
  first_pos : 0 < t
  second_pos : 0 < u
  value : F t u = k
  minimal : ∀ s v : ℝ, 0 < s → 0 < v → k ≤ F s v

theorem joint_split (P Q : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    (12 + P * u) / t + (1 + 2 * Q / u) / 2 * t =
      (12 / t + 1 / 2 * t) + (Q / (u / t) + P * (u / t)) := by
  field_simp
  ring

/-- The two independent variables in the active cost are t and u/t.
The secondary branch is checked separately at the proposed optimum. -/
theorem joint_optimal {P Q R S t u k : ℝ} (ht : 0 < t) (hu : 0 < u) (hP : 0 < P)
    (ht₂ : t ^ 2 = 24) (hu₂ : P * u ^ 2 = 24 * Q)
    (haux : R + S * u ≤ 2 * (12 + P * u)) (hk : 0 ≤ k) (hk₂ : k ^ 2 = 4 * P * Q) :
    JointOptimal (joint P Q R S) t u (√24 + k) := by
  have h₁ := balance (P := 12) (Q := 1 / 2) (k := √24) ht (by norm_num)
    (by rw [ht₂]; norm_num) (by positivity) (by rw [sq_sqrt (by norm_num)]; norm_num)
  have h₂ := balance (P := Q) (Q := P) (k := k) (div_pos hu ht) hP.le
    (by rw [div_pow, ht₂]; linarith) hk (by rw [hk₂]; ring)
  have he : 12 + P * u = (1 + 2 * Q / u) / 2 * t ^ 2 := by
    rw [ht₂]
    field_simp
    nlinarith
  have hdom : (R + S * u) / t ≤ (12 + P * u) / t + (1 + 2 * Q / u) / 2 * t := by
    rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    nlinarith
  refine ⟨ht, hu, ?_, ?_⟩
  · rw [joint, profile, max_eq_left hdom, joint_split P Q ht hu]
    exact congrArg₂ (· + ·) h₁.value h₂.value
  · intro s v hs hv
    apply le_trans _ (le_max_left _ _)
    rw [joint_split P Q hs hv]
    exact add_le_add (h₁.minimal s hs) (h₂.minimal (v / s) (div_pos hv hs))

/-- The coefficient pair 7, 3 gives the earlier polynomial-space model. -/
theorem polynomial_split_constant :
    JointOptimal (joint 7 3 14 13) (√24) (√(72 / 7)) (√24 + √84) := by
  refine joint_optimal (by positivity) (by positivity) (by norm_num)
    (sq_sqrt (by norm_num)) ?_ ?_ (by positivity) ?_
  · rw [sq_sqrt (by norm_num)]
    norm_num
  · linarith [sqrt_nonneg (72 / 7)]
  · rw [sq_sqrt (by norm_num)]
    norm_num

/-- The unsplit model uses 12 + 10u, (1 + 4/u)/2, and 14 + 14u. -/
theorem polynomial_unsplit_constant :
    JointOptimal (joint 10 2 14 14) (√24) (√(24 / 5)) (√24 + √80) := by
  refine joint_optimal (by positivity) (by positivity) (by norm_num)
    (sq_sqrt (by norm_num)) ?_ ?_ (by positivity) ?_
  · rw [sq_sqrt (by norm_num)]
    norm_num
  · linarith [sqrt_nonneg (24 / 5)]
  · rw [sq_sqrt (by norm_num)]
    norm_num

end Constants

section PolynomialSpace

open Filter

variable {A : ℕ → ℕ} {t u : ℝ} {κ ε η θ : ℕ → ℝ}

/-- The comparator B in the polynomial-space estimates has no extra one. -/
def binaryBase (n a : ℕ) := 2 ^ ⌈(n : ℝ) / a⌉₊

def blocks (a : ℕ) (u : ℝ) := ⌈(a : ℝ) / u⌉₊

theorem Tuning.binaryBase_ratio (hA : Tuning A t) :
    Tendsto (fun n => logb 2 (binaryBase n (A n)) / scale n) atTop (nhds t⁻¹) := by
  apply hA.base_ratio (B := fun n => binaryBase n (A n))
  intro n _
  rw [binaryBase, Nat.cast_pow, Nat.cast_ofNat, logb_pow, log₂_two, mul_one]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / A n)).le.trans
    (by linarith [sqrt_nonneg (n : ℝ)])⟩

theorem Tuning.reciprocal (hA : Tuning A t) :
    Tendsto (fun n => 1 / (A n : ℝ)) atTop (nhds 0) := by
  have h := log₂_over_scale.div hA.dim_ratio hA.positive.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hAn := hA.dim_pos hn
  have hl := zero_lt_one.trans_le (log₂_ge_one hn)
  have hx := zero_lt_one.trans_le (scale_ge_one hn)
  rw [Pi.div_apply]
  field_simp

theorem Tuning.blocks_ratio (hA : Tuning A t) (hu : 0 < u) :
    Tendsto (fun n => (blocks (A n) u : ℝ) / A n) atTop (nhds (1 / u)) := by
  have hhi := hA.reciprocal.const_add (1 / u)
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hAn := hA.dim_pos hn
    have he : 1 / u = (A n : ℝ) / u / A n := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hAn := hA.dim_pos hn
    have he : 1 / u = (A n : ℝ) / u / A n := by field_simp
    rw [he, ← add_div]
    exact div_le_div_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A n : ℝ) / u)).le (by positivity)

/-- Write K = B^κ. The additional exponents ε, η and θ charge the two
independent factors B^o(1) and the additive o(a) in the power of n. -/
def polyBudget (n a : ℕ) (u κ ε η θ : ℝ) : ℝ :=
  let d := blocks a u
  let B : ℝ := binaryBase n a
  let K := B ^ κ
  K ^ 5 * B ^ 2 * B ^ ε * (n : ℝ) ^ (((a : ℝ) + 4 * d) / 2 + η * a) + K ^ 7 * B ^ θ

theorem polyBudget_eq (n : ℕ) {a : ℕ} (ha : 0 < a) (u κ ε η θ : ℝ) :
    polyBudget n a u κ ε η θ = twoCosts (binaryBase n a) a n
      (κ * 5 + 2 + ε) ((1 + 4 * ((blocks a u : ℝ) / a)) / 2 + η) (κ * 7 + θ) := by
  have hb : (0 : ℝ) < binaryBase n a := by unfold binaryBase; positivity
  have hpow : ((1 + 4 * ((blocks a u : ℝ) / a)) / 2 + η) * a =
      ((a : ℝ) + 4 * blocks a u) / 2 + η * a := by
    field_simp
  unfold polyBudget twoCosts
  dsimp only
  rw [hpow, Real.rpow_add hb (κ * 5 + 2), Real.rpow_add hb (κ * 5),
    Real.rpow_add hb (κ * 7), Real.rpow_mul hb.le κ 5, Real.rpow_mul hb.le κ 7]
  norm_num

theorem polyBudget_ratio (hA : Tuning A t) (hu : 0 < u)
    (hκ : Tendsto κ atTop (nhds (2 + 2 * u)))
    (hε : Tendsto ε atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hθ : Tendsto θ atTop (nhds 0)) :
    Tendsto (fun n => logb 2 (polyBudget n (A n) u (κ n) (ε n) (η n) (θ n)) / scale n)
      atTop (nhds (joint 10 2 14 14 t u)) := by
  have h₁ := (((hκ.mul_const 5).add_const 2).add hε)
  have h₂ := ((((hA.blocks_ratio hu).const_mul 4).const_add 1).div_const 2).add hη
  have h₃ := (hκ.mul_const 7).add hθ
  rw [show (2 + 2 * u) * 5 + 2 + 0 = 12 + 10 * u by ring] at h₁
  rw [show (1 + 4 * (1 / u)) / 2 + 0 = (1 + 2 * 2 / u) / 2 by ring] at h₂
  rw [show (2 + 2 * u) * 7 + 0 = 14 + 14 * u by ring] at h₃
  have hpos : ∀ᶠ n in atTop, 0 < binaryBase n (A n) :=
    Eventually.of_forall fun n => by unfold binaryBase; positivity
  have h := twoCosts_ratio hA hpos hA.binaryBase_ratio h₁ h₂ h₃
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [polyBudget_eq n (hA.dim_pos hn)]

/-- The optimized polynomial-space coefficient, with both integer
dimensions rounded and independent errors tending to zero. -/
theorem polynomial_ratio (hκ : Tendsto κ atTop (nhds (2 + 2 * √(24 / 5))))
    (hε : Tendsto ε atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hθ : Tendsto θ atTop (nhds 0)) :
    Tendsto (fun n => logb 2
      (polyBudget n ⌈√24 * raw n⌉₊ (√(24 / 5)) (κ n) (ε n) (η n) (θ n)) / scale n)
      atTop (nhds (√24 + √80)) := by
  rw [← polynomial_unsplit_constant.value]
  exact polyBudget_ratio (ceiling_tuning (by positivity)) (by positivity) hκ hε hη hθ

end PolynomialSpace

section FieldModels

open Filter

variable {time : ℕ → ℕ} {δ : ℝ}

/-- The leading term of the basic upper bound is b+c after conversion
to natural logarithms. -/
theorem budget_l_bound (hcost : ∀ᶠ q in atTop, time q ≤ budget (bits q) a b c)
    (hδ : 0 < δ) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp (((b : ℝ) + c + δ) * lScale q) := by
  apply transfer (F := fun n => budget n a b c) (budget_ratio a b c) _ hδ
  filter_upwards [hcost] with q hq
  exact_mod_cast hq

/-- For the two shared-shell variants, the independent second cost
can have limiting power ten or twelve. -/
theorem shared_l_bound {R : ℝ} {d : ℕ → ℕ} {P Q W : ℕ → ℝ}
    (hd : Tuning d (√8)) (hR : R ≤ 12)
    (hP : Tendsto P atTop (nhds 6)) (hQ : Tendsto Q atTop (nhds (3 / 4)))
    (hW : Tendsto W atTop (nhds R))
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤
      twoCosts (groupedBase (bits q) (d (bits q))) (d (bits q)) (bits q)
        (P (bits q)) (Q (bits q)) (W (bits q))) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((3 * √2 + δ) * lScale q) := by
  have hpos : ∀ᶠ n in atTop, 0 < groupedBase n (d n) :=
    Eventually.of_forall fun n => by unfold groupedBase oddBase; positivity
  have h := twoCosts_ratio hd hpos hd.groupedBase_ratio hP hQ hW
  rw [(shared_constant hR).value] at h
  exact transfer h hcost hδ

/-- The optimized polynomial-space model after substitution of the field
size. The premises specify the exponents of the two costs separately. -/
theorem polynomial_l_bound {κ ε η θ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (nhds (2 + 2 * √(24 / 5))))
    (hε : Tendsto ε atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hθ : Tendsto θ atTop (nhds 0))
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤
      polyBudget (bits q) ⌈√24 * raw (bits q)⌉₊ (√(24 / 5))
        (κ (bits q)) (ε (bits q)) (η (bits q)) (θ (bits q))) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((√24 + √80 + δ) * lScale q) :=
  transfer (polynomial_ratio hκ hε hη hθ) hcost hδ

end FieldModels

#print axioms clog_eq
#print axioms bits_eq
#print axioms bits_gt_one
#print axioms dim_eq
#print axioms radix_eq
#print axioms log₂_two
#print axioms log₂_ge_one
#print axioms log₂_le_clog
#print axioms clog_le_twice
#print axioms clog_le_self
#print axioms log₂_le_self
#print axioms log₂_le_scale
#print axioms scale_ge_one
#print axioms raw_ge_one
#print axioms raw_square
#print axioms dim_pos
#print axioms width_pos
#print axioms radix_odd
#print axioms width_covers
#print axioms radix_covers
#print axioms hasse_margin
#print axioms hasse_capacity
#print axioms raw_times_log₂
#print axioms dim_times_log₂
#print axioms dim_le_scale
#print axioms dim_le_self
#print axioms quotient_le_scale
#print axioms width_le_scale
#print axioms radix_log₂
#print axioms radix_le_scale
#print axioms factor_nonneg
#print axioms budget_pos
#print axioms log₂_budget
#print axioms budget_rate
#print axioms log₂_rate
#print axioms field_log₂_rate
#print axioms log_two_lower
#print axioms log_two_upper
#print axioms logq_ge
#print axioms logq_ge_two
#print axioms loglog_ge
#print axioms bits_bounds
#print axioms bits_times_log_two
#print axioms log_bits_bounds
#print axioms scale_square
#print axioms field_scale
#print axioms field_log_rate
#print axioms field_exp_rate
#print axioms compose
#print axioms composed_rate
#print axioms known_order_rate
#print axioms rate_isBigO
#print axioms bits_ratio
#print axioms log_bits_ratio
#print axioms scale_ratio
#print axioms bits_atTop
#print axioms log₂_atTop
#print axioms scale_atTop
#print axioms clog_ratio
#print axioms scale_sq
#print axioms log₂_over_scale
#print axioms raw_ratio
#print axioms ceiling_tuning
#print axioms even_tuning
#print axioms dim_tuning
#print axioms Tuning.dim_pos
#print axioms Tuning.dim_ratio
#print axioms Tuning.dim_over_scale
#print axioms Tuning.quotient_ratio
#print axioms oddBase_bounds
#print axioms groupedBase_bounds
#print axioms sqrt_over_scale
#print axioms Tuning.base_ratio
#print axioms Tuning.oddBase_ratio
#print axioms Tuning.groupedBase_ratio
#print axioms radix_ratio
#print axioms budget_ratio
#print axioms log_field_ratio
#print axioms budget_field_ratio
#print axioms transfer
#print axioms log₂_sum
#print axioms sum_ratio
#print axioms twoCosts_ratio
#print axioms balance
#print axioms profile_optimal
#print axioms dense_constant
#print axioms shell_constant
#print axioms direct_constant
#print axioms shared_constant
#print axioms residue_constant
#print axioms space_constant
#print axioms box_constant
#print axioms joint_split
#print axioms joint_optimal
#print axioms polynomial_split_constant
#print axioms polynomial_unsplit_constant
#print axioms Tuning.binaryBase_ratio
#print axioms Tuning.reciprocal
#print axioms Tuning.blocks_ratio
#print axioms polyBudget_eq
#print axioms polyBudget_ratio
#print axioms polynomial_ratio
#print axioms budget_l_bound
#print axioms shared_l_bound
#print axioms polynomial_l_bound

end

end ECIdentity.Rate
