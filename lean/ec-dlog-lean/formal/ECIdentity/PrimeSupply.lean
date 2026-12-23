import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit range of auxiliary primes

An elementary central-binomial argument suffices. It permits exclusion
of any finite set, in particular the target characteristic and the
primes that make the selected integer data singular. These exclusions
are counted by cardinality, not by the largest number excluded.
-/

namespace ECIdentity.PrimeSupply

open Finset

def primes (x : ℕ) := (range (x+1)).filter Nat.Prime

theorem mem_primes {p x : ℕ} : p ∈ primes x ↔ p ≤ x ∧ p.Prime := by
  simp [primes]

theorem central_lower (m : ℕ) : 2^m ≤ m.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
      rw [Nat.succ_mul_centralBinom_succ, pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul (by omega) ih

theorem central_upper {m : ℕ} (hm : 0 < m) :
    m.centralBinom ≤ (2*m)^(primes (2*m)).card := by
  have h : ∏ p ∈ primes (2*m), p ^ m.centralBinom.factorization p = m.centralBinom := by
    rw [primes, prod_filter_of_ne, Nat.prod_pow_factorization_centralBinom]
    intro p _ hp
    by_contra hnp
    exact hp (by rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom hnp, pow_zero])
  conv_lhs => rw [← h]
  rw [← prod_const]
  refine prod_le_prod fun p _ => ?_
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact Nat.pow_factorization_choose_le (by omega)

/-- The number 16 L (1 + ceil(log₂ L)) is an inclusive endpoint. -/
def limit (L : ℕ) := 16*L*(1+Nat.clog 2 L)

theorem enough (L : ℕ) : L ≤ (primes (limit L)).card := by
  by_cases hl : L = 0
  · rw [hl]; exact Nat.zero_le _
  let v := 1 + Nat.clog 2 L
  let m := 8*v*L
  have hv : 0 < v := by unfold v; omega
  have hm : 0 < m := by unfold m; positivity
  have hL : L ≤ 2^v :=
    (Nat.le_pow_clog (by decide : 1 < 2) L).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  have he : limit L = 2*m := by unfold limit m v; ring
  have hlim : 2*m ≤ 2^(8*v) := by
    calc
      _ = 2^4 * v * L := by unfold m; ring
      _ ≤ 2^4 * 2^v * 2^v :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hL
      _ = 2^(4+v+v) := by rw [← pow_add, ← pow_add]
      _ ≤ 2^(8*v) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [he]
  have hp : 2^(8*v*L) ≤ 2^(8*v*(primes (2*m)).card) := by
    rw [pow_mul 2 (8*v) (primes (2*m)).card]
    exact (central_lower m).trans ((central_upper hm).trans (Nat.pow_le_pow_left hlim _))
  exact Nat.le_of_mul_le_mul_left
    (le_of_not_gt (fun h => (Nat.pow_lt_pow_of_lt (by decide : 1 < 2) h).not_ge hp))
    (by positivity)

/-- A deterministic scan of the finite range supplies at least r good primes. -/
def candidates (H r : ℕ) (bad : Finset ℕ) :=
  primes (limit (H+1+bad.card+r)) \ (range (H+1) ∪ bad)

theorem candidates_card (H r : ℕ) (bad : Finset ℕ) :
    r ≤ (candidates H r bad).card := by
  apply le_trans _ (le_card_sdiff _ _)
  have hc := card_union_le (range (H+1)) bad
  rw [card_range] at hc
  have hp := enough (H+1+bad.card+r)
  omega

theorem candidates_good {H r p : ℕ} {bad : Finset ℕ} (hp : p ∈ candidates H r bad) :
    p.Prime ∧ H < p ∧ p ∉ bad ∧ p ≤ limit (H+1+bad.card+r) := by
  rw [candidates, mem_sdiff, mem_primes, mem_union,mem_range] at hp
  exact ⟨hp.1.2,by omega,fun h => hp.2 (Or.inr h),hp.1.1⟩

theorem supply (H r : ℕ) (bad : Finset ℕ) :
    ∃ s : Finset ℕ, s.card = r ∧
      ∀ p ∈ s, p.Prime ∧ H < p ∧ p ∉ bad ∧ p ≤ limit (H+1+bad.card+r) := by
  obtain ⟨s,hsub,hcard⟩ := exists_subset_card_eq (candidates_card H r bad)
  exact ⟨s,hcard,fun _ h => candidates_good (hsub h)⟩

end ECIdentity.PrimeSupply

#print axioms ECIdentity.PrimeSupply.mem_primes
#print axioms ECIdentity.PrimeSupply.central_lower
#print axioms ECIdentity.PrimeSupply.central_upper
#print axioms ECIdentity.PrimeSupply.enough
#print axioms ECIdentity.PrimeSupply.candidates_card
#print axioms ECIdentity.PrimeSupply.candidates_good
#print axioms ECIdentity.PrimeSupply.supply

