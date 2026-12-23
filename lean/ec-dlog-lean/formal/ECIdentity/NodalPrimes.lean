import ECIdentity.NodalDet
import ECIdentity.PrimeSupply
import ECIdentity.Reassembly
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bounded nodal seeds and explicit good-prime tests

Take distinct prime integers λᵢ. In characteristic zero the associated
multiplicative parameters and all choices of their inverses are independent.
After reduction only the one- and two-coordinate unit tests are needed.
A single quadratic threshold on the auxiliary prime ensures those tests.
No independence of three or more coordinates in a finite field is asserted.
-/

noncomputable section

namespace ECIdentity.NodalPrimes

open Finset NodalDet

structure Seeds (ι : Type*) [Fintype ι] where
  seed : ι → ℕ
  prime : ∀ i, (seed i).Prime
  inj : Function.Injective seed
  bounded : ∀ i, seed i ≤ PrimeSupply.limit (Fintype.card ι)

theorem available (ι : Type*) [Fintype ι] : Nonempty (Seeds ι) := by
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (PrimeSupply.enough (Fintype.card ι))
  let e := Fintype.equivOfCardEq (α := ι) (β := ↥u) (by rw [Fintype.card_coe,hc])
  exact ⟨⟨fun i => (e i).val,fun i => (PrimeSupply.mem_primes.mp (hu (e i).property)).2,
    fun _ _ he => e.injective (Subtype.ext he),
    fun i => (PrimeSupply.mem_primes.mp (hu (e i).property)).1⟩⟩

variable {ι : Type*} [Fintype ι] {ℓ : ℕ}

def top (ι : Type*) [Fintype ι] := PrimeSupply.limit (Fintype.card ι)
def floorBound (ι : Type*) [Fintype ι] := 3 + top ι ^ 2

theorem cast_inj {u v : ℕ} (hu : u < ℓ) (hv : v < ℓ)
    (h : (u : ZMod ℓ) = (v : ZMod ℓ)) : u = v := by
  rw [← ZMod.val_natCast_of_lt hu, h, ZMod.val_natCast_of_lt hv]

theorem cast_nonzero {u : ℕ} (hu : u < ℓ) (hp : 0 < u) :
    (u : ZMod ℓ) ≠ 0 := by
  intro h
  exact hp.ne' (cast_inj hu (show 0 < ℓ by omega) (by simpa using h))

namespace Seeds

variable (s : Seeds ι)

def xi (i : ι) : ℕ := s.seed i * (s.seed i - 1)

theorem positive (i : ι) : 0 < s.xi i :=
  Nat.mul_pos (s.prime i).pos (Nat.sub_pos_of_lt (s.prime i).one_lt)

theorem size (i : ι) : s.xi i ≤ top ι ^ 2 := by
  rw [xi, sq]
  exact Nat.mul_le_mul (s.bounded i) ((Nat.sub_le _ _).trans (s.bounded i))

theorem xi_injective : Function.Injective s.xi := by
  intro i j h
  apply prime_abscissas (K := ℚ) s.seed s.prime s.inj
  have he := congrArg (fun n : ℕ => (n : ℚ)) h
  simpa only [xi, Nat.cast_mul, Nat.cast_sub (s.prime i).one_le,
    Nat.cast_sub (s.prime j).one_le, Nat.cast_one] using he

theorem independent {K : Type*} [Field K] [CharZero K] (ε : ι → Bool) (v : ι → ℤ)
    (h : ∏ i, branchParameter (s.seed i : K) (ε i) ^ v i = 1) : v = 0 :=
  prime_branches_independent s.seed s.prime s.inj ε v h

theorem seed_lt (hℓ : floorBound ι < ℓ) (i : ι) : s.seed i < ℓ := by
  have hB : s.seed i ≤ top ι := s.bounded i
  have h : top ι ≤ 3 + top ι ^ 2 := by nlinarith
  exact (hB.trans h).trans_lt hℓ

theorem xi_lt (hℓ : floorBound ι < ℓ) (i : ι) : s.xi i < ℓ :=
  (s.size i).trans_lt (lt_of_le_of_lt (Nat.le_add_left _ 3) hℓ)

theorem seed_regular (hℓ : floorBound ι < ℓ) (i : ι) :
    (s.seed i : ZMod ℓ) ≠ 0 ∧ (s.seed i : ZMod ℓ) ≠ 1 ∧
      2*(s.seed i : ZMod ℓ)-1 ≠ 0 := by
  have h2 := (s.prime i).one_lt
  have hu := s.seed_lt hℓ i
  have hv : 2 * s.seed i - 1 < ℓ := by
    have hB : s.seed i ≤ top ι := s.bounded i
    unfold floorBound at hℓ
    have hB' : 2*s.seed i ≤ 1+top ι ^ 2 := by nlinarith
    omega
  refine ⟨cast_nonzero hu (s.prime i).pos,fun he => ?_,?_⟩
  · exact h2.ne' (cast_inj hu (show 1 < ℓ by omega) (by simpa using he))
  · have hh := cast_nonzero hv (show 0 < 2*s.seed i-1 by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hh
    exact hh

theorem xiMod (i : ι) : (s.xi i : ZMod ℓ) =
    (s.seed i : ZMod ℓ)*((s.seed i : ZMod ℓ)-1) := by
  rw [xi, Nat.cast_mul, Nat.cast_sub (s.prime i).one_le, Nat.cast_one]

theorem different (hℓ : floorBound ι < ℓ) :
    Function.Injective (fun i => (s.seed i : ZMod ℓ)*((s.seed i : ZMod ℓ)-1)) := by
  intro i j he
  exact s.xi_injective (cast_inj (s.xi_lt hℓ i) (s.xi_lt hℓ j)
    (by rw [xiMod,xiMod]; exact he))

theorem nonzero (hℓ : floorBound ι < ℓ) (i : ι) :
    (s.seed i : ZMod ℓ)*((s.seed i : ZMod ℓ)-1) ≠ 0 := by
  rw [← s.xiMod]
  exact cast_nonzero (s.xi_lt hℓ i) (s.positive i)

def centers (i : ι) : ℤ := (s.seed i : ℤ)*((s.seed i : ℤ)-1)

theorem centers_nat (i : ι) : s.centers i = (s.xi i : ℤ) := by
  rw [centers,xi,Nat.cast_mul,Nat.cast_sub (s.prime i).one_le,Nat.cast_one]

theorem centers_cast (i : ι) :
    (s.centers i : ZMod ℓ) = (s.seed i : ZMod ℓ)*((s.seed i : ZMod ℓ)-1) := by
  simp only [centers,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one]

theorem good (hℓ : floorBound ι < ℓ) :
    (∀ i, (s.centers i : ZMod ℓ) ≠ 0) ∧
    (∀ i, 2*(s.seed i : ZMod ℓ)-1 ≠ 0) ∧
    Function.Injective (fun i => (s.centers i : ZMod ℓ)) := by
  simp only [centers_cast]
  exact ⟨s.nonzero hℓ,fun i => (s.seed_regular hℓ i).2.2,s.different hℓ⟩

theorem bounded_centers {F : Type*} [Field F] (Y : Reassembly.Encoding F) (i : ι) :
    (s.centers i).natAbs + Y.m*Y.p ≤ 1 + top ι^2 + Y.m*Y.p := by
  rw [centers_nat, Int.natAbs_natCast]
  exact Nat.add_le_add_right ((s.size i).trans (Nat.le_add_left _ 1)) _

section Parameters

variable [Fact ℓ.Prime]

/-- Both parameters at every node avoid zero and both exceptional signs. -/
theorem signs (hℓ : floorBound ι < ℓ) (i : ι) (e : Bool) :
    let u := branchParameter (s.seed i : ZMod ℓ) e
    u ≠ 0 ∧ u ≠ 1 ∧ 1+u ≠ 0 ∧ nodalX u = (s.centers i : ZMod ℓ) := by
  intro u
  obtain ⟨h₀,h₁,h₂⟩ := s.seed_regular hℓ i
  obtain ⟨hne,he,_⟩ := branch_coordinates _ h₀ h₁ e
  have hd := sub_ne_zero.mpr h₁
  refine ⟨?_,hne,?_,he.trans (s.centers_cast i).symm⟩
  · cases e
    · exact div_ne_zero h₀ hd
    · exact div_ne_zero hd h₀
  · intro hz
    apply h₂
    cases e with
    | false =>
      have h : (1 + (s.seed i:ZMod ℓ)/((s.seed i:ZMod ℓ)-1)) = 0 := hz
      have e := congrArg (· * ((s.seed i : ZMod ℓ)-1)) h
      rw [add_mul,div_mul_cancel₀ _ hd,one_mul,zero_mul] at e
      linear_combination e
    | true =>
      have h : (1 + ((s.seed i:ZMod ℓ)-1)/(s.seed i:ZMod ℓ)) = 0 := hz
      have e := congrArg (· * (s.seed i : ZMod ℓ)) h
      rw [add_mul,div_mul_cancel₀ _ h₀,one_mul,zero_mul] at e
      linear_combination e

/-- Two distinct labels cannot specialize to an equal or an inverse pair.
There is deliberately no test on longer multiplicative relations. -/
theorem pair (hℓ : floorBound ι < ℓ) {i j : ι} (hij : i ≠ j) (e f : Bool) :
    let u := branchParameter (s.seed i : ZMod ℓ) e
    let v := branchParameter (s.seed j : ZMod ℓ) f
    u ≠ v ∧ 1-u*v ≠ 0 := by
  intro u v
  obtain ⟨_,hu,_,hx⟩ := s.signs hℓ i e
  obtain ⟨_,hv,_,hy⟩ := s.signs hℓ j f
  have h : nodalX v - nodalX u ≠ 0 := by
    rw [hy,hx]
    exact sub_ne_zero.mpr ((s.good hℓ).2.2.ne (Ne.symm hij))
  refine ⟨fun he => h (sub_eq_zero.mpr (congrArg nodalX he.symm)),?_⟩
  intro he
  rw [nodalX_difference u v hu hv, he, mul_zero, zero_div] at h
  exact h rfl

end Parameters

end Seeds
end ECIdentity.NodalPrimes

#print axioms ECIdentity.NodalPrimes.available
#print axioms ECIdentity.NodalPrimes.cast_inj
#print axioms ECIdentity.NodalPrimes.cast_nonzero
#print axioms ECIdentity.NodalPrimes.Seeds.positive
#print axioms ECIdentity.NodalPrimes.Seeds.size
#print axioms ECIdentity.NodalPrimes.Seeds.xi_injective
#print axioms ECIdentity.NodalPrimes.Seeds.independent
#print axioms ECIdentity.NodalPrimes.Seeds.seed_lt
#print axioms ECIdentity.NodalPrimes.Seeds.xi_lt
#print axioms ECIdentity.NodalPrimes.Seeds.seed_regular
#print axioms ECIdentity.NodalPrimes.Seeds.xiMod
#print axioms ECIdentity.NodalPrimes.Seeds.different
#print axioms ECIdentity.NodalPrimes.Seeds.nonzero
#print axioms ECIdentity.NodalPrimes.Seeds.centers_nat
#print axioms ECIdentity.NodalPrimes.Seeds.centers_cast
#print axioms ECIdentity.NodalPrimes.Seeds.good
#print axioms ECIdentity.NodalPrimes.Seeds.bounded_centers
#print axioms ECIdentity.NodalPrimes.Seeds.signs
#print axioms ECIdentity.NodalPrimes.Seeds.pair

