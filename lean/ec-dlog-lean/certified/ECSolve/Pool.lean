import ECSolve.PrimaryInput
import ECIdentity.Digits

/-!
# Small lists of distinct elements of an explicit finite field

Enumerate just the requested part of the power basis box.  The length
of the list, and not the order of the field, is the parameter needed
by the bit program.
-/

namespace ECSolve.Primary.Presentation

open ECSolve.TraceCRT BinaryPT BinaryCircle ECIdentity.Digits

variable (B : Presentation)

/-- Read the base-p digits of a natural number as a field element. -/
def atIndex (n : ℕ) : B.K :=
  VectorField.ofFn B.modulus.cs (fun i : Fin B.degree => ((n / B.p^i.val : ℕ) : ZMod B.p))

theorem index_digit (n : ℕ) (hn : n < B.q) (i : Fin B.degree) :
    ((B.atIndex n).coeffs i).val = (digits B.p B.degree n hn i).val := by
  rw [atIndex,VectorField.coeffs_ofFn,ZMod.val_natCast]
  rfl

theorem index_injective {i j : ℕ} (hi : i < B.q) (hj : j < B.q)
    (h : B.atIndex i = B.atIndex j) : i = j := by
  have he : digits B.p B.degree i hi = digits B.p B.degree j hj := by
    funext v
    apply Fin.ext
    rw [← B.index_digit i hi v, ← B.index_digit j hj v, h]
  simpa only [number_digits hi, number_digits hj] using congrArg number he

def pool (n : ℕ) : List B.K := (List.range n).map B.atIndex

theorem pool_length (n : ℕ) : (B.pool n).length = n := by simp [pool]

theorem pool_distinct {n : ℕ} (hn : n ≤ B.q) : (B.pool n).Nodup := by
  apply List.nodup_range.map_on
  intro i hi j hj
  exact B.index_injective (lt_of_lt_of_le (List.mem_range.mp hi) hn)
    (lt_of_lt_of_le (List.mem_range.mp hj) hn)

variable {I : Type} {X : I → Tree} {F : I → Presentation} {n : I → ℕ}

theorem index_program (h : P X F) (hn : P X n) :
    P X (fun i => (F i).atIndex (n i)) := by
  have hs := InputBits.degree_small h
  unfold atIndex
  apply P.vectorOfFn (InputBits.degree h) hs
  intro J Y σ hσ j hj
  have ht := (InputBits.prime h).pull hσ
  exact ht.znatCast ((hn.pull hσ).ndiv
    (ht.npow hj.finVal ((hs.pull hσ).mono (fun i => (j i).isLt.le))))

theorem pool_program (h : P X F) (hn : P X n) (hs : Small X n) :
    P X (fun i => (F i).pool (n i)) := by
  unfold pool
  apply hn.tabulate hs
  intro J Y σ hσ j _ hj
  exact index_program (h.pull hσ) hj

end ECSolve.Primary.Presentation
