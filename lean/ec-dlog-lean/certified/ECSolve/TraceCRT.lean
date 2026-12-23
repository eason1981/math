import ECIdentity.PrimeSupply
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic

/-!
# Deterministic recovery of a bounded integer from small prime residues

The inputs to the algorithm are the binary field size q and a routine for the
residue of the desired integer. The field itself appears only in correctness
statements. The test q % ℓ ≠ 0 discards the characteristic without factoring q.
The program stops asking for residues as soon as the accumulated modulus
exceeds 2(q + 1). Each merge tests at most ℓ possible digits.
-/

namespace ECSolve.TraceCRT

open Finset ECIdentity.PrimeSupply

/-- Inclusive bound on the prime moduli. -/
def endpoint (q : ℕ) : ℕ := 16 * (q.size + 6) * (1 + (q.size + 6).size)

/-- Upper bound for the (nonnegative) quantity to be recovered. -/
def bound (q : ℕ) : ℕ := 2 * (q + 1)

/-- Reject divisors 2 through k + 1. -/
def trials (ℓ : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => trials ℓ k && decide (ℓ % (k+2) ≠ 0)

def usable (q ℓ : ℕ) : Bool :=
  decide (2 < ℓ) && decide (q % ℓ ≠ 0) && trials ℓ (ℓ - 2)

theorem trials_iff (ℓ k : ℕ) :
    trials ℓ k = true ↔ ∀ d, 2 ≤ d → d < k+2 → ¬ d ∣ ℓ := by
  induction k with
  | zero => simp only [trials, true_iff]; intros; omega
  | succ k ih =>
    rw [trials, Bool.and_eq_true, ih, decide_eq_true_eq, Ne, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hall, hlast⟩ d hd hlt
      rcases lt_or_eq_of_le (show d ≤ k + 2 by omega) with h | rfl
      · exact hall d hd h
      · exact hlast
    · intro h
      exact ⟨fun d hd hlt => h d hd (by omega), h _ (by omega) (by omega)⟩

theorem usable_iff {q ℓ : ℕ} :
    usable q ℓ = true ↔ ℓ.Prime ∧ 2 < ℓ ∧ ¬ ℓ ∣ q := by
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq, Ne, ← Nat.dvd_iff_mod_eq_zero,
    trials_iff, Nat.prime_def_lt']
  constructor
  · rintro ⟨⟨hl, hn⟩, h⟩
    exact ⟨⟨by omega, fun d hd hlt => h d hd (by omega)⟩, hl, hn⟩
  · rintro ⟨⟨_, h⟩, hl, hn⟩
    exact ⟨⟨hl, hn⟩, fun d hd hlt => h d hd (by omega)⟩

/-- A mathematical description of the primes below k. -/
def moduli (q k : ℕ) := (range k).filter (fun ℓ => usable q ℓ = true)

theorem mem_moduli {q k ℓ : ℕ} :
    ℓ ∈ moduli q k ↔ ℓ < k ∧ ℓ.Prime ∧ 2 < ℓ ∧ ¬ ℓ ∣ q := by
  rw [moduli, mem_filter, mem_range, usable_iff]

def modulus (q k : ℕ) : ℕ := ∏ ℓ ∈ moduli q k, ℓ

theorem modulus_zero (q : ℕ) : modulus q 0 = 1 := by simp [modulus, moduli]

theorem modulus_succ (q k : ℕ) :
    modulus q (k+1) = modulus q k * (if usable q k then k else 1) := by
  simp only [modulus, moduli, prod_filter, prod_range_succ]

theorem modulus_coprime {q k : ℕ} (hp : k.Prime) : (modulus q k).Coprime k := by
  apply Nat.coprime_prod_left_iff.mpr
  intro ℓ h
  obtain ⟨hlt, hl, _⟩ := mem_moduli.mp h
  exact (Nat.coprime_primes hl hp).mpr hlt.ne

theorem endpoint_le (q : ℕ) : endpoint q ≤ 16 * (q.size + 6) * (q.size + 7) := by
  apply Nat.mul_le_mul_left
  have h : (q.size + 6).size ≤ q.size + 6 := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem enough_moduli {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a) :
    q.size + 2 ≤ (moduli q (endpoint q + 1)).card := by
  apply (candidates_card 2 (q.size + 2) {p}).trans
  apply card_le_card
  intro ℓ hℓ
  obtain ⟨hprime, hlarge, hbad, hlim⟩ := candidates_good hℓ
  rw [mem_singleton] at hbad
  refine mem_moduli.mpr ⟨?_, hprime, hlarge, ?_⟩
  · rw [card_singleton, show 2 + 1 + 1 + (q.size + 2) = q.size + 6 by omega] at hlim
    apply Nat.lt_succ_of_le
    exact hlim.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.clog_le_of_le_pow (Nat.lt_size_self _).le) _))
  · rw [hq]
    exact fun hd => hbad ((Nat.prime_dvd_prime_iff_eq hprime hp).mp
      (hprime.dvd_of_dvd_pow hd))

/-- The product bound uses only that q is a prime power. -/
theorem modulus_large {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a) :
    bound q < modulus q (endpoint q + 1) := by
  calc
    _ < 2 ^ (q.size + 2) := by
      unfold bound
      rw [pow_add]
      have h := Nat.lt_size_self q
      omega
    _ ≤ 2 ^ (moduli q (endpoint q + 1)).card :=
      Nat.pow_le_pow_right (by decide) (enough_moduli hp hq)
    _ = ∏ _ℓ ∈ moduli q (endpoint q + 1), 2 := by rw [prod_const]
    _ ≤ _ := prod_le_prod
      fun _ h => (mem_moduli.mp h).2.2.1.le

/-- Given x modulo m, try the lifts x + m*i with i < k, retaining the last
match (zero if none). In a valid merge with k = ℓ there is exactly one. -/
def liftDigit (m x ℓ v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let prev := liftDigit m x ℓ v k
    let z := x + m*k
    if z % ℓ = v then z else prev

theorem lift_lt {m x ℓ j : ℕ} (hx : x < m) (hj : j < ℓ) : x + m*j < m*ℓ := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left m (show j+1 ≤ ℓ from hj))
  rw [Nat.mul_succ]
  omega

theorem liftDigit_eq {m ℓ : ℕ} (hm : 0 < m) (hl : 0 < ℓ) (hc : m.Coprime ℓ) (n : ℕ) :
    liftDigit m (n % m) ℓ (n % ℓ) ℓ = n % (m * ℓ) := by
  let y := n % (m*ℓ)
  have hy : y < m * ℓ := Nat.mod_lt _ (Nat.mul_pos hm hl)
  have hyl : y % ℓ = n % ℓ := Nat.mod_mod_of_dvd n (dvd_mul_left _ _)
  have hyd : n % m + m * (y / m) = y := by
    have : y % m = n % m := Nat.mod_mod_of_dvd n (dvd_mul_right _ _)
    rw [← this, Nat.mod_add_div]
  suffices ∀ k ≤ ℓ, y / m < k → liftDigit m (n % m) ℓ (n % ℓ) k = y from
    this ℓ le_rfl ((Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm]))
  intro k
  induction k with
  | zero => exact fun _ hy => (Nat.not_lt_zero _ hy).elim
  | succ k ih =>
    intro hk hyk
    rw [liftDigit]
    split
    next he =>
      have heq : n % m + m*k ≡ n [MOD m*ℓ] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
          ⟨by simp [Nat.ModEq], he⟩
      exact (Nat.mod_eq_of_lt (lift_lt (Nat.mod_lt n hm) hk)).symm.trans heq
    next he =>
      apply ih (by omega)
      have hne : y / m ≠ k := by
        rintro rfl
        exact he (by rw [hyd, hyl])
      omega

/-- Each state is (accumulated modulus, reconstructed residue). -/
def scan (q : ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k+1 =>
    let s := scan q f k
    if decide (s.1 ≤ bound q) && usable q k then
      (s.1 * k, liftDigit s.1 s.2 k (f k) k)
    else s

def recover (q : ℕ) (f : ℕ → ℕ) : ℕ := (scan q f (endpoint q + 1)).2

/-- A formula for the actual state, allowing the scan to cease merging early. -/
theorem scan_spec {q n : ℕ} (f : ℕ → ℕ)
    (hf : ∀ ℓ ≤ endpoint q, usable q ℓ = true → f ℓ = n % ℓ)
    (k : ℕ) (hk : k ≤ endpoint q + 1) :
    let s := scan q f k
    0 < s.1 ∧ s.2 = n % s.1 ∧ (s.1 ≤ bound q → s.1 = modulus q k) := by
  induction k with
  | zero => simp [scan, modulus_zero, Nat.mod_one]
  | succ k ih =>
    obtain ⟨hm, hx, hmod⟩ := ih (by omega)
    rw [scan]
    dsimp only
    split
    next h =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hprime := (usable_iff.mp h.2).1
      have hco : (scan q f k).1.Coprime k := by
        rw [hmod h.1]
        exact modulus_coprime hprime
      refine ⟨Nat.mul_pos hm hprime.pos, ?_, fun _ => ?_⟩
      · rw [hx, hf k (by omega) h.2, liftDigit_eq hm hprime.pos hco]
      · rw [modulus_succ, if_pos h.2, hmod h.1]
    next h =>
      refine ⟨hm, hx, fun hsmall => ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [modulus_succ, if_neg (fun hu => h ⟨hsmall, hu⟩), mul_one, hmod hsmall]

theorem recover_prime_power {q p a n : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (hn : n ≤ bound q) (f : ℕ → ℕ)
    (hf : ∀ ℓ ≤ endpoint q, usable q ℓ = true → f ℓ = n % ℓ) :
    recover q f = n := by
  obtain ⟨_, hx, hmod⟩ := scan_spec f hf (endpoint q + 1) le_rfl
  rw [recover, hx]
  apply Nat.mod_eq_of_lt
  apply hn.trans_lt
  by_contra! h
  exact (modulus_large hp hq).not_ge ((hmod h) ▸ h)

variable {K : Type*} [Field K] [Fintype K]

theorem field_usable_iff {ℓ : ℕ} :
    usable (Fintype.card K) ℓ = true ↔ ℓ.Prime ∧ 2 < ℓ ∧ (ℓ : K) ≠ 0 := by
  obtain ⟨a, hp, hq⟩ := FiniteField.card K (ringChar K)
  rw [usable_iff, hq, Ne, ringChar.spec]
  refine and_congr_right fun hℓ => and_congr_right fun _ => not_congr ?_
  rw [Nat.prime_dvd_prime_iff_eq hp hℓ]
  constructor
  · exact fun h => ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h)).symm
  · intro h
    rw [h]
    exact dvd_pow_self _ a.ne_zero

/-- Only the primes inside the proven range may be queried. -/
theorem recover_eq_bounded {n : ℕ} (hn : n ≤ 2 * (Fintype.card K + 1)) (f : ℕ → ℕ)
    (hf : ∀ ℓ : ℕ, ℓ ≤ endpoint (Fintype.card K) →
      ℓ.Prime → 2 < ℓ → (ℓ : K) ≠ 0 → f ℓ = n % ℓ) :
    recover (Fintype.card K) f = n := by
  obtain ⟨_, hp, hq⟩ := FiniteField.card K (ringChar K)
  apply recover_prime_power hp hq hn
  intro ℓ hle h
  obtain ⟨hl, ho, hc⟩ := field_usable_iff.mp h
  exact hf ℓ hle hl ho hc

theorem recover_eq {n : ℕ} (hn : n ≤ 2 * (Fintype.card K + 1)) (f : ℕ → ℕ)
    (hf : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → (ℓ : K) ≠ 0 → f ℓ = n % ℓ) :
    recover (Fintype.card K) f = n :=
  recover_eq_bounded hn f (fun ℓ _ => hf ℓ)

/-- Convert local traces to residues of q + 1 minus the trace. -/
def recoverTrace (q : ℕ) (t : ∀ ℓ, ZMod ℓ) : ℕ :=
  recover q (fun ℓ => (((q+1 : ℕ) : ZMod ℓ) - t ℓ).val)

theorem recoverTrace_eq {n : ℕ} (hn : n ≤ 2 * (Fintype.card K + 1)) (t : ∀ ℓ, ZMod ℓ)
    (ht : ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → (ℓ : K) ≠ 0 →
      t ℓ = ((Fintype.card K + 1 : ℕ) : ZMod ℓ) - (n : ZMod ℓ)) :
    recoverTrace (Fintype.card K) t = n := by
  apply recover_eq hn
  intro ℓ hp ho hc
  rw [ht ℓ hp ho hc, sub_sub_cancel, ZMod.val_natCast]

#print axioms modulus_large
#print axioms liftDigit_eq
#print axioms recover_eq
#print axioms recoverTrace_eq

end ECSolve.TraceCRT
