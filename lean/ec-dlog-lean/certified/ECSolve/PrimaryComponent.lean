import ECSolve.PrimaryMiller
import ECSolve.PrimaryPower

/-!
# The characteristic primary component

The supplied projection reads the zeroth coefficient in the prime-field
basis. No test of field membership is necessary, since each digit is
checked by scalar multiplication. A separate parity branch covers
characteristic two.
-/

namespace ECSolve.Primary

open ECIdentity.Search WeierstrassCurve Affine

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} {P Q : W.Point}
  {p a : ℕ} {read : K → ℕ}

def ReadsConstants (p : ℕ) (read : K → ℕ) : Prop := ∀ d < p, read (d:K) = d

def digit (p : ℕ) (read : K → ℕ) (P Q : W.Point) : ℕ :=
  if p = 2 then parityDigit P Q else read (coordinate p Q / coordinate p P)

def solve (p a : ℕ) (read : K → ℕ) (P Q : W.Point) : ℕ × Option ℕ :=
  solvePower p a P Q (digit p read)

variable [CharP K p]

theorem digit_rule (hp : p.Prime) (hΔ : W.Δ ≠ 0) (hr : ReadsConstants p read) :
    DigitRule p (digit (W := W) p read) := by
  by_cases h : p = 2
  · subst p
    have hd : digit (W := W) 2 read = parityDigit := by
      funext P Q; simp [digit]
    rw [hd]; exact parity_rule (G := W.Point)
  letI : NeZero (2:K) := ⟨by
    have h2 : ¬ p ∣ 2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    simpa using mt (CharP.cast_eq_zero_iff K p 2).mp h2⟩
  intro R ho d hd
  have hk : p • R = 0 := by rw [← ho,addOrderOf_nsmul_eq_zero]
  rw [digit,if_neg h,coordinate_ratio hp hΔ hk (base_nonzero hp.one_lt ho),hr d hd]

theorem solve_correct (hp : p.Prime) (hΔ : W.Δ ≠ 0) (hr : ReadsConstants p read)
    (hP : p^a • P = 0) (Q : W.Point) :
    let ans := solve p a read P Q
    ans.1 = addOrderOf P ∧ Valid P Q ans.2 ∧
      ∃ b ≤ a, ans.1 = p^b ∧ PowerReply P Q p b ans.2 :=
  solvePower_correct hp hP Q (digit_rule hp hΔ hr)

end ECSolve.Primary
