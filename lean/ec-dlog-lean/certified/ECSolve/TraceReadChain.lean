import ECSolve.TraceReadPointCost

/-!
# The short addition chain on a point of prime order

We only need positive scalars below the prime. The first addition uses
a tangent. Later steps use a secant with distinct abscissas.
-/

namespace ECSolve.TraceRead

section Group

variable {G : Type*} [AddCommGroup G] {P : G} {ℓ : ℕ}

theorem small_nonzero (ho : addOrderOf P = ℓ) {n : ℕ} (hn : 0 < n) (hb : n < ℓ) :
    n • P ≠ 0 := by
  rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, ho]
  exact Nat.not_dvd_of_pos_of_lt hn hb

theorem not_two (ho : addOrderOf P = ℓ) (hℓ : 2 < ℓ) : P + P ≠ 0 := by
  rw [← two_nsmul]
  exact small_nonzero ho (by decide) hℓ

theorem mod_smul (ho : addOrderOf P = ℓ) (n : ℕ) : (n % ℓ) • P = n • P := by
  rw [nsmul_eq_nsmul_iff_modEq, ho]
  exact Nat.mod_mod n ℓ

end Group

namespace XY

variable {K : Type*} [Field K] [DecidableEq K] {S : Surface K}

/-- `advance A i` has value `(i+1) • A` when the latter is a positive
multiple strictly below the order. -/
def advance (A : XY S) : ℕ → Run (XY S)
  | 0 => ⟨A, A.cost + 3⟩
  | 1 =>
    let t := A.load.double
    ⟨t, A.cost + t.cost + 8⟩
  | i+2 =>
    let t := advance A (i+1)
    let v := t.val.load.chord A.load
    ⟨v, t.cost + v.cost + 12⟩

def times (A : XY S) (n : ℕ) : Run (XY S) :=
  let t := advance A (n - 1)
  ⟨t.val, t.cost + 2⟩

theorem cost_advance (A : XY S) (i : ℕ) :
    (advance A i).cost ≤ A.cost + 3 + i * (1048576 * S.fee + 12) := by
  induction i with
  | zero => simp [advance]
  | succ i ih =>
    cases i with
    | zero =>
      have := cost_double_load A
      simp only [advance]
      omega
    | succ i =>
      have := cost_chord_load (advance A (i+1)).val A
      rw [advance, Nat.succ_mul (i+1)]
      simp only
      omega

theorem cost_times (A : XY S) (n : ℕ) :
    (times A n).cost ≤ A.cost + 5 + n * (1048576 * S.fee + 12) := by
  have ht := cost_advance A (n-1)
  have hu := Nat.mul_le_mul_right (1048576 * S.fee + 12) (Nat.sub_le n 1)
  simp only [times]
  omega

variable {L : Type*} [Field L] [Algebra K L] [DecidableEq L] {P : Sample S L}
  {Q : (S.curve L).Point} {A : XY S} {ℓ : ℕ}

theorem Reps.advance (ha : Reps P true A Q) (ho : addOrderOf Q = ℓ)
    (i : ℕ) (hi : i+1 < ℓ) : Reps P true (A.advance i).val ((i+1) • Q) := by
  induction i with
  | zero => simpa only [XY.advance, zero_add, one_smul] using ha
  | succ i ih =>
    cases i with
    | zero =>
      rw [XY.advance, show 0+1+1 = (2 : ℕ) by decide, two_nsmul]
      exact ha.load.double (not_two ho hi)
    | succ i =>
      have hne : (i+2) • Q + Q ≠ 0 := by
        rw [← succ_nsmul]
        exact small_nonzero ho (by omega) hi
      have hd : (i+2) • Q ≠ Q := by
        intro he
        have hcancel : (i+1) • Q = 0 := add_right_cancel (by
          rw [zero_add, ← succ_nsmul]
          exact he)
        exact small_nonzero ho (by omega) (by omega) hcancel
      rw [XY.advance, succ_nsmul]
      exact (ih (by omega)).load.chord ha.load hne (fun _ => hd)

theorem Reps.times (ha : Reps P true A Q) (ho : addOrderOf Q = ℓ)
    {n : ℕ} (hn : 0 < n) (hb : n < ℓ) : Reps P true (A.times n).val (n • Q) := by
  have he := ha.advance ho (n-1) (by omega)
  rwa [Nat.sub_add_cancel hn] at he

end XY
end ECSolve.TraceRead
