import Sqrt12.JointWindowPT
import Sqrt12.NodeEval
import ECIdentity.Fourier
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, Number-Theoretic, & Analytical Core of the Inner Machine (`InnerMath`)

Provides all certified `BinaryPT.P` building blocks and exactness proofs used by
`Sqrt12/InnerMachine.lean`:

1. **Section 1 (`AuxPrimeArith`):**
   - `isPrimeB`, `auxPrimes`: deterministic trial-division prime supply up to `inp.primeSearchLimit`,
     proving every `ℓ ∈ auxPrimes inp` is an odd prime `> max inp.degBound 2` with
     `2 * inp.coeffBound < (auxPrimes inp).prod`, in `BinaryPT.P`.
   - `powMod`, `findPrimRoot`, `dlogMod`, `evalPolyMod`: primitive root and discrete log mod `ℓ`
     in `BinaryPT.P` (since `ℓ ≤ inp.primeSearchLimit ≤ inp.padLen` is `Small`).
   - `lagrangePolyMod`, `crtMerge`: exact Lagrange interpolation mod `ℓ` and incremental Garner CRT
     merge in `BinaryPT.P`.
2. **Section 2 (`InnerFourierDamp`):**
   - `innerFreqRadices`, `innerReducedWeights`: damped-filter parameters with table weights
     reduced mod `ℓ` into `[0, ℓ - 1]`.
   - `innerGaussA/Beta/Gamma` & `innerPhaseMat/Lin/Const`: base Gaussian and quadratic phase
     combining `(-1)^(signZ z)` (via `g^((ℓ-1)/2) = -1`), base discrete logs, and damped-filter
     Fourier frequencies.
   - `approxFourierWeight`: `BinaryPT.P` approximation of `ECIdentity.Fourier.weight`.
   - `innerEvalAtX_exact`: proves that rounding the approximate Fourier-averaged damped-filter
     Gaussian sum recovers `((nodeTargetPoly inp).eval (x : ℤ) : ZMod ℓ)` identically!
-/

namespace Sqrt12.InnerMath

open Finset Complex Real Matrix Polynomial
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.Fourier
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGauss Sqrt12.QuadraticGaussFull
open Sqrt12.NodeTypes Sqrt12.NodeEval Sqrt12.DampedFilterPT Sqrt12.JointWindowPT

/-! ## Section 1: Auxiliary Prime Supply, Primitive Root, DLog, Lagrange, & CRT -/

section AuxPrimeArith

/-- Deterministic primality test by trial division (for `Small` `n`). -/
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2 ∨ n % d ≠ 0)

theorem isPrimeB_eq_true_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun m hm2 hmlt hdvd => ?_⟩
    have h := hall m hmlt
    rcases h with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, hndvd⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr fun hmod => hndvd d (by omega) hd (Nat.dvd_of_mod_eq_zero hmod)

/-- Deterministic list of odd auxiliary primes `ℓ ∈ (max degBound 2, primeSearchLimit]`. -/
def auxPrimes (inp : NodeInput) : List ℕ :=
  let H := max inp.degBound 2
  (List.range (inp.primeSearchLimit + 1)).filter fun ℓ => decide (H < ℓ) && isPrimeB ℓ

theorem mem_auxPrimes_iff (inp : NodeInput) (ℓ : ℕ) :
    ℓ ∈ auxPrimes inp ↔ max inp.degBound 2 < ℓ ∧ ℓ ≤ inp.primeSearchLimit ∧ ℓ.Prime := by
  unfold auxPrimes
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    isPrimeB_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩

theorem auxPrimes_nodup (inp : NodeInput) : (auxPrimes inp).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem auxPrimes_prod_gt (inp : NodeInput) :
    2 * inp.coeffBound < (auxPrimes inp).prod := by
  set H := max inp.degBound 2
  set r := (2 * inp.coeffBound).size + 1
  have hgt := NodeEval.auxPrimes_product_gt H inp.coeffBound ∅
  dsimp only at hgt
  have hsub : ECIdentity.PrimeSupply.candidates H r ∅ ⊆ (auxPrimes inp).toFinset := by
    intro p hp
    have hmem := NodeEval.mem_candidates_gt hp
    rw [List.mem_toFinset, mem_auxPrimes_iff]
    refine ⟨hmem.1, ?_, hmem.2.1⟩
    simp only [ECIdentity.PrimeSupply.candidates, Finset.mem_sdiff,
      ECIdentity.PrimeSupply.mem_primes] at hp
    have hlim := inp.primeSupply_limit_le
    dsimp only at hlim
    have : p ≤ ECIdentity.PrimeSupply.limit (H + 1 + 0 + r) := hp.1.1
    exact this.trans hlim
  have hprod_le : (∏ p ∈ ECIdentity.PrimeSupply.candidates H r ∅, p) ≤ (auxPrimes inp).prod := by
    have hto : (∏ p ∈ (auxPrimes inp).toFinset, p) = (auxPrimes inp).prod := by
      simpa using List.prod_toFinset id (auxPrimes_nodup inp)
    rw [← hto]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
      rw [List.mem_toFinset, mem_auxPrimes_iff] at hp
      exact hp.2.2.one_lt.le
  exact hgt.trans_le hprod_le

theorem auxPrimes_nonempty (inp : NodeInput) : 0 < (auxPrimes inp).length := by
  by_contra h0
  have hnil : auxPrimes inp = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hgt := auxPrimes_prod_gt inp
  rw [hnil, List.prod_nil] at hgt
  have : 1 ≤ inp.coeffBound := by
    unfold NodeInput.coeffBound
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)) (pow_pos (by omega) _)
  omega

/-- Modular exponentiation `a ^ k % ℓ` by `k` steps (for `Small` `k`). -/
def powMod (ℓ a k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc _ => (acc * a) % ℓ) (1 % ℓ)

theorem powMod_eq (ℓ a k : ℕ) : powMod ℓ a k = (a ^ k) % ℓ := by
  unfold powMod
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      pow_succ, Nat.mod_mul_mod]

theorem powMod_cast_zmod (ℓ a k : ℕ) : ((powMod ℓ a k : ℕ) : ZMod ℓ) = ((a : ZMod ℓ) ^ k) := by
  rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow]

/-- Check if `g` is a primitive root modulo prime `ℓ`. -/
def isPrimRootB (ℓ g : ℕ) : Bool :=
  decide (1 ≤ g ∧ g < ℓ) &&
    (List.range (ℓ - 1)).all fun k => decide (k = 0 ∨ powMod ℓ g k ≠ 1)

/-- Smallest primitive root modulo prime `ℓ`. -/
def findPrimRoot (ℓ : ℕ) : ℕ :=
  ((List.range ℓ).filter (isPrimRootB ℓ)).headD 1

theorem isPrimRootB_spec {ℓ g : ℕ} (hℓ : ℓ.Prime) :
    isPrimRootB ℓ g = true ↔ 1 ≤ g ∧ g < ℓ ∧ IsPrimitiveRoot (g : ZMod ℓ) (ℓ - 1) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  unfold isPrimRootB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hg1, hglt⟩, hall⟩
    refine ⟨hg1, hglt, ?_⟩
    have hne : (g : ZMod ℓ) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff g ℓ).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hpow1 : (g : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hpow1, fun k hk => ?_⟩
    have hord_dvd : orderOf (g : ZMod ℓ) ∣ ℓ - 1 := orderOf_dvd_of_pow_eq_one hpow1
    have hord_pos : 0 < orderOf (g : ZMod ℓ) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ - 1, by omega, hpow1⟩)
    have hord_eq : orderOf (g : ZMod ℓ) = ℓ - 1 := by
      by_contra hne_ord
      have hlt : orderOf (g : ZMod ℓ) < ℓ - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne_ord
      have h1 := hall (orderOf (g : ZMod ℓ)) hlt
      rcases h1 with h0 | hpm
      · omega
      · apply hpm
        have hcast : ((powMod ℓ g (orderOf (g : ZMod ℓ)) : ℕ) : ZMod ℓ) = (1 : ZMod ℓ) := by
          rw [powMod_cast_zmod, pow_orderOf_eq_one]
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_one] at hval
        rw [powMod_eq] at hval ⊢
        rwa [Nat.mod_mod] at hval
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hk
  · rintro ⟨hg1, hglt, hpr⟩
    refine ⟨⟨hg1, hglt⟩, fun k hk => ?_⟩
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · refine Or.inr fun hpm => ?_
      have h1 : (g : ZMod ℓ) ^ k = 1 := by
        rw [← powMod_cast_zmod, hpm, Nat.cast_one]
      have hdvd := hpr.dvd_of_pow_eq_one k h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega

theorem findPrimRoot_spec {ℓ : ℕ} (hℓ : ℓ.Prime) :
    1 ≤ findPrimRoot ℓ ∧ findPrimRoot ℓ < ℓ ∧ IsPrimitiveRoot ((findPrimRoot ℓ : ℕ) : ZMod ℓ) (ℓ - 1) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hord : orderOf (u : (ZMod ℓ)ˣ) = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hpr_u : IsPrimitiveRoot ((u : ZMod ℓ)) (ℓ - 1) := by
    rw [← hord, IsPrimitiveRoot.iff_orderOf]
    exact orderOf_units (y := u)
  have hu_pos : 1 ≤ (u : ZMod ℓ).val := by
    have hne : (u : ZMod ℓ) ≠ 0 := u.ne_zero
    by_contra h0
    have hz : (u : ZMod ℓ).val = 0 := by omega
    exact hne (by rw [← ZMod.natCast_zmod_val (u : ZMod ℓ), hz, Nat.cast_zero])
  have hu_lt : (u : ZMod ℓ).val < ℓ := ZMod.val_lt _
  have hu_mem : (u : ZMod ℓ).val ∈ (List.range ℓ).filter (isPrimRootB ℓ) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hu_lt, (isPrimRootB_spec hℓ).mpr ⟨hu_pos, hu_lt, ?_⟩⟩
    rwa [ZMod.natCast_zmod_val]
  have hne_list : (List.range ℓ).filter (isPrimRootB ℓ) ≠ [] :=
    List.ne_nil_of_mem hu_mem
  have hhead : findPrimRoot ℓ ∈ (List.range ℓ).filter (isPrimRootB ℓ) := by
    unfold findPrimRoot
    cases h : (List.range ℓ).filter (isPrimRootB ℓ) with
    | nil => exact (hne_list h).elim
    | cons a tl => simp
  rw [List.mem_filter, List.mem_range] at hhead
  exact (isPrimRootB_spec hℓ).mp hhead.2

/-- For odd prime `ℓ` and primitive root `g`, `g ^ ((ℓ - 1) / 2) = -1` in `ZMod ℓ`. -/
theorem primRoot_half_eq_neg_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : 2 < ℓ) {g : ZMod ℓ}
    (hg : IsPrimitiveRoot g (ℓ - 1)) :
    g ^ ((ℓ - 1) / 2) = -1 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have heven : 2 ∣ ℓ - 1 := by
    rcases hℓ.eq_two_or_odd with rfl | h1
    · omega
    · omega
  have hsq : (g ^ ((ℓ - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel heven, hg.pow_eq_one]
  have hne1 : g ^ ((ℓ - 1) / 2) ≠ 1 := by
    intro h1
    have hdvd := hg.dvd_of_pow_eq_one _ h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfac : (g ^ ((ℓ - 1) / 2) - 1) * (g ^ ((ℓ - 1) / 2) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact (hne1 (sub_eq_zero.mp h)).elim
  · exact eq_neg_of_add_eq_zero_left h

/-- Discrete log modulo prime `ℓ` base `g`: finds `α < ℓ - 1` with `g ^ α ≡ v (mod ℓ)`. -/
def dlogMod (ℓ g v : ℕ) : ℕ :=
  ((List.range (ℓ - 1)).filter fun α => decide (powMod ℓ g α = v % ℓ)).headD 0

theorem dlogMod_spec {ℓ g v : ℕ} (hℓ : ℓ.Prime)
    (hg : IsPrimitiveRoot ((g : ℕ) : ZMod ℓ) (ℓ - 1))
    (hv : (v : ZMod ℓ) ≠ 0) :
    dlogMod ℓ g v < ℓ - 1 ∧ ((g : ZMod ℓ) ^ dlogMod ℓ g v) = (v : ZMod ℓ) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  -- `g` generates `(ZMod ℓ)ˣ` because `orderOf g = ℓ - 1 = card (ZMod ℓ)ˣ`
  have hg_ne : (g : ZMod ℓ) ≠ 0 := hg.ne_zero (by omega)
  let ug : (ZMod ℓ)ˣ := Units.mk0 (g : ZMod ℓ) hg_ne
  let uv : (ZMod ℓ)ˣ := Units.mk0 (v : ZMod ℓ) hv
  have hex : ∃ α < ℓ - 1, ((g : ZMod ℓ) ^ α) = (v : ZMod ℓ) := by
    have hinj : Function.Injective (fun α : Fin (ℓ - 1) => (g : ZMod ℓ) ^ α.val) := by
      intro a b hEq
      exact Fin.ext (hg.pow_inj a.isLt b.isLt hEq)
    have himg : (Finset.univ.image (fun α : Fin (ℓ - 1) => Units.mk0 ((g : ZMod ℓ) ^ α.val) (pow_ne_zero _ hg_ne))) =
        (Finset.univ : Finset (ZMod ℓ)ˣ) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ (fun a b h => hinj (congrArg Units.val h)),
        Finset.card_fin, ZMod.card_units]
    have hmem : uv ∈ Finset.univ.image (fun α : Fin (ℓ - 1) => Units.mk0 ((g : ZMod ℓ) ^ α.val) (pow_ne_zero _ hg_ne)) := by
      rw [himg]; exact Finset.mem_univ _
    obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hmem
    exact ⟨α.val, α.isLt, congrArg Units.val hα⟩
  obtain ⟨α₀, hα₀_lt, hα₀_eq⟩ := hex
  have hmem0 : α₀ ∈ (List.range (ℓ - 1)).filter (fun α => decide (powMod ℓ g α = v % ℓ)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨hα₀_lt, ?_⟩
    have hval := congrArg ZMod.val hα₀_eq
    rw [← powMod_cast_zmod, ZMod.val_natCast, ZMod.val_natCast, powMod_eq, Nat.mod_mod] at hval
    rw [powMod_eq]; exact hval
  have hne_list : (List.range (ℓ - 1)).filter (fun α => decide (powMod ℓ g α = v % ℓ)) ≠ [] :=
    List.ne_nil_of_mem hmem0
  have hhead : dlogMod ℓ g v ∈ (List.range (ℓ - 1)).filter (fun α => decide (powMod ℓ g α = v % ℓ)) := by
    unfold dlogMod
    cases h : (List.range (ℓ - 1)).filter (fun α => decide (powMod ℓ g α = v % ℓ)) with
    | nil => exact (hne_list h).elim
    | cons a tl => simp
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhead
  refine ⟨hhead.1, ?_⟩
  rw [← powMod_cast_zmod, hhead.2, ZMod.natCast_mod]

/-- Evaluate a polynomial `cs : List ℕ` at `x : ℕ` modulo `ℓ` via Horner's rule. -/
def evalPolyMod (ℓ : ℕ) (cs : List ℕ) (x : ℕ) : ℕ :=
  cs.reverse.foldl (fun acc c => (acc * x + c) % ℓ) 0

theorem evalPolyMod_cast_zmod (ℓ : ℕ) (cs : List ℕ) (x : ℕ) :
    ((evalPolyMod ℓ cs x : ℕ) : ZMod ℓ) =
      ((BaseTermData.mk cs ⟨0, [], [], []⟩).toPolyZ.map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ) := by
  have hhorner : ∀ l : List ℕ,
      ((l.foldl (fun acc c => (acc * x + c) % ℓ) 0 : ℕ) : ZMod ℓ) =
      ∑ k ∈ Finset.range l.length, ((l.reverse.getD k 0 : ℕ) : ZMod ℓ) * (x : ZMod ℓ) ^ k := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l c ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul, ih, List.length_append, List.length_singleton,
        Finset.sum_range_succ', List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.getD_cons_zero, pow_zero, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [List.getD_cons_succ, pow_succ]; ring
  unfold evalPolyMod BaseTermData.toPolyZ
  rw [hhorner cs.reverse, List.reverse_reverse, List.length_reverse]
  simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_monomial,
    Polynomial.eval_monomial]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Int.castRingHom]

/-- Multiply a degree-`< D` polynomial (list of length `D`) by `(T - r)` modulo `ℓ`. -/
def polyMulLinearMod (ℓ D : ℕ) (p : List ℕ) (r : ℕ) : List ℕ :=
  let rNeg := (ℓ - r % ℓ) % ℓ
  List.ofFn fun k : Fin D =>
    ((if k.val = 0 then 0 else p.getD (k.val - 1) 0) + p.getD k.val 0 * rNeg) % ℓ

/-- Lagrange interpolation modulo prime `ℓ`: given `ys = [y_0, ..., y_{D-1}]` with `D ≤ ℓ`,
returns the unique length-`D` coefficient list `[c_0, ..., c_{D-1}]` with `c_k < ℓ`
interpolating `(i, ys[i])` for all `i < D`. -/
def lagrangePolyMod (ℓ : ℕ) (ys : List ℕ) : List ℕ :=
  let D := ys.length
  (List.range D).foldl (fun acc i =>
    let denom := (List.range D).foldl (fun prod j =>
      if j = i then prod else (prod * ((i + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ)
    let invD := powMod ℓ denom (ℓ - 2)
    let coeff := ((ys.getD i 0 % ℓ) * invD) % ℓ
    let basis := (List.range D).foldl (fun poly j =>
      if j = i then poly else polyMulLinearMod ℓ D poly j)
      (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
    List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ)
    (List.replicate D 0)

theorem lagrangePolyMod_length (ℓ : ℕ) (ys : List ℕ) :
    (lagrangePolyMod ℓ ys).length = ys.length := by
  unfold lagrangePolyMod
  suffices ∀ l : List ℕ,
      (l.foldl (fun acc i =>
        let D := ys.length
        let denom := (List.range D).foldl (fun prod j =>
          if j = i then prod else (prod * ((i + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ)
        let invD := powMod ℓ denom (ℓ - 2)
        let coeff := ((ys.getD i 0 % ℓ) * invD) % ℓ
        let basis := (List.range D).foldl (fun poly j =>
          if j = i then poly else polyMulLinearMod ℓ D poly j)
          (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
        List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ)
        (List.replicate ys.length 0)).length = ys.length from this _
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; simp

theorem lagrangePolyMod_lt {ℓ : ℕ} (hℓ : 0 < ℓ) (ys : List ℕ) :
    ∀ c ∈ lagrangePolyMod ℓ ys, c < ℓ := by
  unfold lagrangePolyMod
  suffices ∀ l : List ℕ, ∀ c ∈ l.foldl (fun acc i =>
      let D := ys.length
      let denom := (List.range D).foldl (fun prod j =>
        if j = i then prod else (prod * ((i + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ)
      let invD := powMod ℓ denom (ℓ - 2)
      let coeff := ((ys.getD i 0 % ℓ) * invD) % ℓ
      let basis := (List.range D).foldl (fun poly j =>
        if j = i then poly else polyMulLinearMod ℓ D poly j)
        (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
      List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ)
      (List.replicate ys.length 0), c < ℓ from this _
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro c hc
    simp only [List.foldl_nil, List.mem_replicate] at hc
    rw [hc.2]; exact hℓ
  | append_singleton l i _ =>
    intro c hc
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_ofFn] at hc
    obtain ⟨k, rfl⟩ := hc
    exact Nat.mod_lt _ hℓ

/-- Exact algebraic specification of `lagrangePolyMod` over `ZMod ℓ`:
interpolates `ys[i] mod ℓ` at `i = 0, ..., D - 1`, hence recovers the exact coefficients of
any polynomial `P ∈ (ZMod ℓ)[X]` of `natDegree < D`! -/
theorem lagrangePolyMod_spec {ℓ : ℕ} (hℓ : ℓ.Prime) {ys : List ℕ} (hD : ys.length ≤ ℓ)
    {P : Polynomial (ZMod ℓ)} (hdeg : P.natDegree < ys.length ∨ ys.length = 0)
    (heval : ∀ i < ys.length, P.eval (i : ZMod ℓ) = (ys.getD i 0 : ZMod ℓ)) :
    ∀ k < ys.length, (((lagrangePolyMod ℓ ys).getD k 0 : ℕ) : ZMod ℓ) = P.coeff k := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  set D := ys.length
  by_cases hD0 : D = 0
  · intro k hk; omega
  have hdeg' : P.natDegree < D := hdeg.resolve_right hD0
  -- Interpret any length-`D` list as a polynomial in `(ZMod ℓ)[X]`
  let toP (l : List ℕ) : Polynomial (ZMod ℓ) :=
    ∑ k ∈ Finset.range D, Polynomial.monomial k ((l.getD k 0 : ℕ) : ZMod ℓ)
  have htoP_coeff : ∀ l k, (toP l).coeff k = if k < D then ((l.getD k 0 : ℕ) : ZMod ℓ) else 0 := by
    intro l k; simp [toP, Finsupp.single_apply, Finset.sum_ite_eq']
  have htoP_deg : ∀ l, (toP l).natDegree < D := by
    intro l
    by_cases hz : toP l = 0
    · rw [hz, Polynomial.natDegree_zero]; omega
    · by_contra h
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hz
      rw [← Polynomial.coeff_natDegree, htoP_coeff, if_neg (by omega)] at hne
      exact hne rfl
  -- Step 1: `polyMulLinearMod` multiplies by `(X - r)` when top degree is `< D - 1`
  have hmulLin : ∀ (p : List ℕ) (r : ℕ), p.getD (D - 1) 0 % ℓ = 0 →
      toP (polyMulLinearMod ℓ D p r) = toP p * (Polynomial.X - Polynomial.C (r : ZMod ℓ)) := by
    intro p r htop
    ext k
    rw [htoP_coeff, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    have hrNeg : (((ℓ - r % ℓ) % ℓ : ℕ) : ZMod ℓ) = -(r : ZMod ℓ) := by
      have hlt : r % ℓ < ℓ := Nat.mod_lt r hℓ.pos
      rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    by_cases hk : k < D
    · rw [if_pos hk]
      have hlen_m : (polyMulLinearMod ℓ D p r).length = D := by simp [polyMulLinearMod]
      rw [List.getD_eq_getElem _ _ (by rw [hlen_m]; exact hk)]
      simp only [polyMulLinearMod, List.getElem_ofFn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hrNeg]
      cases k with
      | zero =>
        rw [Polynomial.coeff_mul_X_zero]
        simp [htoP_coeff, hk]
      | succ k' =>
        rw [Polynomial.coeff_mul_X]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, htoP_coeff,
          show k' < D by omega, hk]
        ring
    · rw [if_neg hk]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Polynomial.coeff_mul_X]
        by_cases hk' : k' < D
        · have heq : k' = D - 1 := by omega
          subst heq
          rw [htoP_coeff, if_pos hk', htoP_coeff, if_neg hk]
          have hz : ((p.getD (D - 1) 0 : ℕ) : ZMod ℓ) = 0 := by
            rw [← ZMod.natCast_mod, htop, Nat.cast_zero]
          rw [zero_mul, sub_zero]
          exact hz.symm
        · rw [htoP_coeff, if_neg hk', htoP_coeff, if_neg hk]; simp
  -- Step 2: For each `i < D`, `basis_i` represents `∏_{j < D, j ≠ i} (X - j)`!
  have hbasis_eval : ∀ (i : ℕ), i < D →
      let basis := (List.range D).foldl (fun poly j =>
        if j = i then poly else polyMulLinearMod ℓ D poly j)
        (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
      toP basis = ∏ j ∈ (Finset.range D).erase i, (Polynomial.X - Polynomial.C (j : ZMod ℓ)) := by
    intro i hi
    have hfold : ∀ n ≤ D,
        let poly := (List.range n).foldl (fun poly j =>
          if j = i then poly else polyMulLinearMod ℓ D poly j)
          (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
        toP poly = ∏ j ∈ (Finset.range n).erase i, (Polynomial.X - Polynomial.C (j : ZMod ℓ)) ∧
        ∀ k, ((Finset.range n).erase i).card < k → k < D → poly.getD k 0 % ℓ = 0 := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.erase_empty,
          Finset.prod_empty, Finset.card_empty]
        refine ⟨?_, fun k hk hkD => ?_⟩
        · ext k
          rw [htoP_coeff, Polynomial.coeff_one]
          by_cases hk0 : k = 0
          · subst hk0
            rw [if_pos (by omega), if_pos rfl, List.getD_eq_getElem _ _ (by simp; omega)]
            simp
          · rw [if_neg hk0]
            split_ifs with hkD
            · rw [List.getD_eq_getElem _ _ (by simp [hkD])]; simp [hk0]
            · rfl
        · rw [List.getD_eq_getElem _ _ (by simp [hkD])]
          simp only [List.getElem_ofFn]
          rw [if_neg (by omega)]; simp
      | succ n ih =>
        intro hle
        obtain ⟨hpoly, hzero⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set prev := (List.range n).foldl (fun poly j =>
          if j = i then poly else polyMulLinearMod ℓ D poly j)
          (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
        by_cases hni : n = i
        · subst hni
          rw [if_pos rfl]
          have her : (Finset.range (n + 1)).erase n = (Finset.range n).erase n := by
            ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
          rw [her]
          exact ⟨hpoly, hzero⟩
        · rw [if_neg hni]
          have hcard_lt : ((Finset.range n).erase i).card < D - 1 := by
            by_cases hin : i < n
            · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hin), Finset.card_range]; omega
            · have : n < D - 1 ∨ (n = D - 1 ∧ i = n) := by omega
              rcases this with h1 | ⟨_, h2⟩
              · exact ((Finset.card_erase_le).trans_eq (Finset.card_range n)).trans_lt h1
              · exact (hni h2.symm).elim
          have htop : prev.getD (D - 1) 0 % ℓ = 0 := hzero (D - 1) (by omega) (by omega)
          have hmul := hmulLin prev n htop
          have her : (Finset.range (n + 1)).erase i = insert n ((Finset.range n).erase i) := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]; omega
          have hnotmem : n ∉ (Finset.range n).erase i := by simp
          rw [her, Finset.prod_insert hnotmem, mul_comm, ← hpoly, ← hmul]
          refine ⟨rfl, fun k hk hkD => ?_⟩
          rw [Finset.card_insert_of_notMem hnotmem] at hk
          have hlen_m : (polyMulLinearMod ℓ D prev n).length = D := by simp [polyMulLinearMod]
          rw [List.getD_eq_getElem _ _ (by rw [hlen_m]; exact hkD)]
          simp only [polyMulLinearMod, List.getElem_ofFn]
          have hk_pos : k ≠ 0 := by omega
          rw [if_neg hk_pos, Nat.mod_mod]
          have h1 := hzero (k - 1) (by omega) (by omega)
          have h2 := hzero k (by omega) hkD
          have hadd : (prev.getD (k - 1) 0 + prev.getD k 0 * ((ℓ - n % ℓ) % ℓ)) % ℓ = 0 := by
            rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
          exact hadd
    exact (hfold D le_rfl).1
  -- Step 3: `denom_i` mod `ℓ` equals `∏_{j < D, j ≠ i} (i - j) ≠ 0` and `invD = denom_i⁻¹`
  have hdenom : ∀ i < D,
      (((List.range D).foldl (fun prod j =>
          if j = i then prod else (prod * ((i + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ) : ℕ) : ZMod ℓ) =
        ∏ j ∈ (Finset.range D).erase i, ((i : ZMod ℓ) - (j : ZMod ℓ)) := by
    intro i hi
    suffices ∀ n ≤ D,
        (((List.range n).foldl (fun prod j =>
            if j = i then prod else (prod * ((i + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ) : ℕ) : ZMod ℓ) =
          ∏ j ∈ (Finset.range n).erase i, ((i : ZMod ℓ) - (j : ZMod ℓ)) from this D le_rfl
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hni : n = i
      · subst hni
        rw [if_pos rfl]
        have her : (Finset.range (n + 1)).erase n = (Finset.range n).erase n := by
          ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [her]; exact ih (by omega)
      · rw [if_neg hni, ZMod.natCast_mod, Nat.cast_mul, ih (by omega)]
        have her : (Finset.range (n + 1)).erase i = insert n ((Finset.range n).erase i) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]; omega
        rw [her, Finset.prod_insert (by simp), mul_comm]
        congr 1
        have hlt : n % ℓ < ℓ := Nat.mod_lt n hℓ.pos
        rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_mod]
  -- Step 4: `toP (lagrangePolyMod ℓ ys)` evaluates to `ys[x] mod ℓ` for every `x < D`!
  have hlag_poly : toP (lagrangePolyMod ℓ ys) =
      ∑ i ∈ Finset.range D,
        Polynomial.C ((ys.getD i 0 : ZMod ℓ) *
          (∏ j ∈ (Finset.range D).erase i, ((i : ZMod ℓ) - (j : ZMod ℓ)))⁻¹) *
          ∏ j ∈ (Finset.range D).erase i, (Polynomial.X - Polynomial.C (j : ZMod ℓ)) := by
    unfold lagrangePolyMod
    suffices ∀ n ≤ D,
        toP ((List.range n).foldl (fun acc i =>
          let denom := (List.range D).foldl (fun prod j =>
            if j = i then prod else (prod * ((i + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ)
          let invD := powMod ℓ denom (ℓ - 2)
          let coeff := ((ys.getD i 0 % ℓ) * invD) % ℓ
          let basis := (List.range D).foldl (fun poly j =>
            if j = i then poly else polyMulLinearMod ℓ D poly j)
            (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
          List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ)
          (List.replicate D 0)) =
        ∑ i ∈ Finset.range n,
          Polynomial.C ((ys.getD i 0 : ZMod ℓ) *
            (∏ j ∈ (Finset.range D).erase i, ((i : ZMod ℓ) - (j : ZMod ℓ)))⁻¹) *
            ∏ j ∈ (Finset.range D).erase i, (Polynomial.X - Polynomial.C (j : ZMod ℓ)) from this D le_rfl
    intro n
    induction n with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      ext k; rw [htoP_coeff, Polynomial.coeff_zero]
      split_ifs with hk
      · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]; simp
      · rfl
    | succ n ih =>
      intro hle
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
      set acc := (List.range n).foldl _ (List.replicate D 0)
      set denom := (List.range D).foldl (fun prod j =>
        if j = n then prod else (prod * ((n + ℓ - j % ℓ) % ℓ)) % ℓ) (1 % ℓ)
      set invD := powMod ℓ denom (ℓ - 2)
      set coeff := ((ys.getD n 0 % ℓ) * invD) % ℓ
      set basis := (List.range D).foldl (fun poly j =>
        if j = n then poly else polyMulLinearMod ℓ D poly j)
        (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ else 0)
      have hden_ne : (∏ j ∈ (Finset.range D).erase n, ((n : ZMod ℓ) - (j : ZMod ℓ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        have hjD := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        intro h0
        have heq : (n : ZMod ℓ) = (j : ZMod ℓ) := sub_eq_zero.mp h0
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        exact hne hval.symm
      have hinv : ((invD : ℕ) : ZMod ℓ) =
          (∏ j ∈ (Finset.range D).erase n, ((n : ZMod ℓ) - (j : ZMod ℓ)))⁻¹ := by
        rw [powMod_cast_zmod, hdenom n (by omega)]
        set d := ∏ j ∈ (Finset.range D).erase n, ((n : ZMod ℓ) - (j : ZMod ℓ))
        apply mul_left_cancel₀ hden_ne
        rw [mul_inv_cancel₀ hden_ne, ← pow_succ', show ℓ - 2 + 1 = ℓ - 1 by have := hℓ.two_le; omega]
        exact ZMod.pow_card_sub_one_eq_one hden_ne
      have hstep : toP (List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ) =
          toP acc + Polynomial.C ((coeff : ℕ) : ZMod ℓ) * toP basis := by
        ext k
        rw [htoP_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul, htoP_coeff, htoP_coeff]
        split_ifs with hk
        · rw [List.getD_eq_getElem _ _ (by simp [hk])]
          simp only [List.getElem_ofFn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
        · simp
      rw [hstep, ih (by omega), hbasis_eval n (by omega)]
      congr 2
      simp only [coeff, ZMod.natCast_mod, Nat.cast_mul, hinv]
  -- Step 5: Uniqueness of polynomial of degree `< D` agreeing at `0, ..., D - 1`
  have hP_eq : toP (lagrangePolyMod ℓ ys) = P := by
    by_contra hne
    have hsub_ne : toP (lagrangePolyMod ℓ ys) - P ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (toP (lagrangePolyMod ℓ ys) - P).natDegree < D :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (htoP_deg _) hdeg')
    let pts : Finset (ZMod ℓ) := (Finset.range D).image (Nat.cast : ℕ → ZMod ℓ)
    have hcard : pts.card = D := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hEq
      have hval := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt ((Finset.mem_range.mp ha).trans_le hD),
        Nat.mod_eq_of_lt ((Finset.mem_range.mp hb).trans_le hD)] at hval
      exact hval
    have hroots : pts.val ≤ (toP (lagrangePolyMod ℓ ys) - P).roots := by
      rw [Multiset.le_iff_subset pts.nodup]
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      have hrD : r < D := Finset.mem_range.mp hr
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        heval r hrD, hlag_poly, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single r]
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X]
        have hden_ne : (∏ j ∈ (Finset.range D).erase r, ((r : ZMod ℓ) - (j : ZMod ℓ))) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro j hj
          have hne' := (Finset.mem_erase.mp hj).1
          have hjD := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          intro h0
          have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hval
          exact hne' hval.symm
        rw [mul_assoc, inv_mul_cancel₀ hden_ne, mul_one, sub_self]
      · intro i _ hir
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X]
        have h0 : (∏ j ∈ (Finset.range D).erase i, ((r : ZMod ℓ) - (j : ZMod ℓ))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hir.symm, Finset.mem_range.mpr hrD⟩) (sub_self _)
        rw [h0, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr hrD)).elim
    have hle := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' _)
    simp only [Finset.card_def] at hcard
    omega
  intro k hk
  have hc := congrArg (fun f => f.coeff k) hP_eq
  rwa [htoP_coeff, if_pos hk] at hc

/-- Incremental Garner CRT merge: combines `(M_crt, cs)` mod `M_crt` with `cℓ` mod prime `ℓ`
(coprime to `M_crt`) into `(M_crt * ℓ, cs')`. -/
def crtMerge (M_crt ℓ : ℕ) (cs cℓ : List ℕ) : ℕ × List ℕ :=
  let invM := powMod ℓ (M_crt % ℓ) (ℓ - 2)
  let cs' := List.ofFn fun k : Fin cs.length =>
    let a := cs.getD k.val 0
    let b := cℓ.getD k.val 0
    let delta := (((b % ℓ) + ℓ - a % ℓ) * invM) % ℓ
    a + M_crt * delta
  (M_crt * ℓ, cs')

theorem crtMerge_spec {M_crt ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : Nat.Coprime M_crt ℓ)
    {cs cℓ : List ℕ} (_hlen : cs.length = cℓ.length)
    (hcs_lt : ∀ k < cs.length, cs.getD k 0 < M_crt)
    {target : ℕ → ℤ}
    (hmodM : ∀ k < cs.length, ((cs.getD k 0 : ℕ) : ZMod M_crt) = (target k : ZMod M_crt))
    (hmodℓ : ∀ k < cs.length, ((cℓ.getD k 0 : ℕ) : ZMod ℓ) = (target k : ZMod ℓ)) :
    let res := crtMerge M_crt ℓ cs cℓ
    res.1 = M_crt * ℓ ∧
    res.2.length = cs.length ∧
    (∀ k < cs.length, res.2.getD k 0 < M_crt * ℓ) ∧
    (∀ k < cs.length, ((res.2.getD k 0 : ℕ) : ZMod (M_crt * ℓ)) = (target k : ZMod (M_crt * ℓ))) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hMne : ((M_crt : ℕ) : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ M_crt := (ZMod.natCast_eq_zero_iff M_crt ℓ).mp h0
    have := Nat.dvd_gcd hdvd (dvd_refl ℓ)
    rw [hcop.gcd_eq_one] at this
    have := Nat.le_of_dvd (by decide) this
    have := hℓ.two_le; omega
  have hinvM : ((powMod ℓ (M_crt % ℓ) (ℓ - 2) : ℕ) : ZMod ℓ) * (M_crt : ZMod ℓ) = 1 := by
    rw [powMod_cast_zmod, ZMod.natCast_mod, ← pow_succ,
      show ℓ - 2 + 1 = ℓ - 1 by have := hℓ.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one hMne
  refine ⟨rfl, by simp [crtMerge], ?_, ?_⟩
  · intro k hk
    rw [List.getD_eq_getElem _ _ (by simp [crtMerge, hk])]
    simp only [crtMerge, List.getElem_ofFn]
    have ha := hcs_lt k hk
    have hd : (((cℓ.getD k 0 % ℓ + ℓ - cs.getD k 0 % ℓ) * powMod ℓ (M_crt % ℓ) (ℓ - 2)) % ℓ) < ℓ :=
      Nat.mod_lt _ hℓ.pos
    have hmul : M_crt * (((cℓ.getD k 0 % ℓ + ℓ - cs.getD k 0 % ℓ) * powMod ℓ (M_crt % ℓ) (ℓ - 2)) % ℓ) + M_crt ≤
        M_crt * ℓ := by
      have : (((cℓ.getD k 0 % ℓ + ℓ - cs.getD k 0 % ℓ) * powMod ℓ (M_crt % ℓ) (ℓ - 2)) % ℓ) + 1 ≤ ℓ := by omega
      calc M_crt * _ + M_crt = M_crt * (_ + 1) := by ring
        _ ≤ M_crt * ℓ := Nat.mul_le_mul_left _ this
    omega
  · intro k hk
    rw [List.getD_eq_getElem _ _ (by simp [crtMerge, hk])]
    simp only [crtMerge, List.getElem_ofFn]
    set a := cs.getD k 0
    set b := cℓ.getD k 0
    set delta := ((b % ℓ + ℓ - a % ℓ) * powMod ℓ (M_crt % ℓ) (ℓ - 2)) % ℓ
    have hdvdM : (M_crt : ℤ) ∣ (((a + M_crt * delta : ℕ) : ℤ) - target k) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, hmodM k hk, sub_self]
    have hdvdℓ : (ℓ : ℤ) ∣ (((a + M_crt * delta : ℕ) : ℤ) - target k) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← hmodℓ k hk]
      have hdelta_z : ((delta : ℕ) : ZMod ℓ) * (M_crt : ZMod ℓ) = (b : ZMod ℓ) - (a : ZMod ℓ) := by
        simp only [delta, ZMod.natCast_mod, Nat.cast_mul]
        rw [mul_assoc, mul_comm _ (M_crt : ZMod ℓ)]
        have hsub : ((b % ℓ + ℓ - a % ℓ : ℕ) : ZMod ℓ) = (b : ZMod ℓ) - (a : ZMod ℓ) := by
          have ha_lt : a % ℓ < ℓ := Nat.mod_lt a hℓ.pos
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
            ZMod.natCast_mod, ZMod.natCast_mod]
        rw [hsub, mul_comm (M_crt : ZMod ℓ), hinvM, mul_one]
      have hmul : (M_crt : ZMod ℓ) * ((delta : ℕ) : ZMod ℓ) = (b : ZMod ℓ) - (a : ZMod ℓ) := by
        rw [mul_comm, hdelta_z]
      rw [hmul]; ring
    have hdvd_prod : ((M_crt * ℓ : ℕ) : ℤ) ∣ (((a + M_crt * delta : ℕ) : ℤ) - target k) := by
      rw [Nat.cast_mul]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hcop.gcd_eq_one)).mul_dvd hdvdM hdvdℓ
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M_crt * ℓ)).mpr hdvd_prod
    simp only [Int.cast_sub, Int.cast_natCast] at h0
    exact sub_eq_zero.mp h0

/-! ### `BinaryPT.P` for Auxiliary Primes, Primitive Root, DLog, Lagrange, & CRT -/

private theorem P.nmax {I : Type} {X : I → Tree} {a b : I → ℕ}
    (ha : P X a) (hb : P X b) : P X (fun i => max (a i) (b i)) :=
  (ha.nle hb).ite hb ha |>.congr fun _ => by simp [max_def]

theorem P.isPrimeB {I : Type} {X : I → Tree} {n : I → ℕ}
    (hn : P X n) (hsn : Small X n) : P X (fun i => isPrimeB (n i)) := by
  unfold InnerMath.isPrimeB
  have h1 := (P.const X 2).nle hn
  have h2 : P X (fun i => (List.range (n i)).all fun d => decide (d < 2 ∨ n i % d ≠ 0)) := by
    refine (hn.range hsn).all fun {_ _ _} hσ d _ hd => ?_
    exact ((hd.nlt (P.const _ 2)).bor (((hn.pull hσ).nmod hd).eq (P.const _ 0)).bnot).congr
      fun _ => by simp [Bool.decide_or]
  exact h1.band h2

theorem P.auxPrimes {I : Type} {X : I → Tree} {inp : I → NodeInput}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid) :
    P X (fun i => auxPrimes (inp i)) := by
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  have hdegB : P X (fun i => (inp i).degBound) :=
    ((P.ni_m hinp).nsub (P.const X 1)).nmul (P.ni_totalExpBound hinp)
  have hcb : P X (fun i => (inp i).coeffBoundBits) := by
    unfold NodeInput.coeffBoundBits
    have hdim := P.ni_dim hinp
    have hM0 := P.ni_M₀ hinp
    have hm := P.ni_m hinp
    have hqt := P.ni_quadTables hinp
    have hbc := P.ni_boundC hinp
    have hte := P.ni_totalExpBound hinp
    exact (((P.const X 2).nadd (hdim.nmul (((P.const X 2).nmul hbc).nadd (P.const X 1)).size)).nadd
      (hqt.length.nmul (P.nmax hM0 (P.const X 1)).size)).nadd
      (hte.nmul (P.nmax (hm.nmul hM0) (P.const X 1)).size)
  have hpsl : P X (fun i => (inp i).primeSearchLimit) := by
    unfold NodeInput.primeSearchLimit
    have hH := P.nmax hdegB (P.const X 2)
    have hL := (hH.nadd (P.const X 1)).nadd (hcb.nadd (P.const X 1))
    exact ((P.const X 16).nmul hL).nmul ((P.const X 1).nadd hL.size)
  have hspsl : Small X (fun i => (inp i).primeSearchLimit) :=
    hpadLen_S.mono fun i => (hvalid i).pad_dom_primes
  have hH := P.nmax hdegB (P.const X 2)
  unfold InnerMath.auxPrimes
  refine (hpsl.nadd (P.const X 1)).range hspsl.succ |>.filter ?_
  intro J Y σ hσ ℓ hℓ_mem hℓ
  have hsℓ : Small Y ℓ := hspsl.succ.pull hσ |>.mono fun t => (List.mem_range.mp (hℓ_mem t)).le
  exact ((hH.pull hσ).nlt hℓ).band (P.isPrimeB hℓ hsℓ)

theorem P.powMod {I : Type} {X : I → Tree} {ℓ a k : I → ℕ}
    (hℓ : P X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (ha : P X a) (hk : P X k) (hsk : Small X k) :
    P X (fun i => powMod (ℓ i) (a i) (k i)) := by
  unfold InnerMath.powMod
  refine (hk.range hsk).foldl_of_step ((P.const X 1).nmod hℓ) ?_ ?_
  · intro J Y σ hσ _ _ _ hacc _
    exact (hacc.nmul (ha.pull hσ)).nmod (hℓ.pull hσ)
  · obtain ⟨m, hm⟩ := (hℓ.bitSize.add (Small.const X 4))
    refine ⟨m, fun i j _ => ?_⟩
    suffices ∀ l : List ℕ,
        (l.foldl (fun acc _ => (acc * a i) % ℓ i) (1 % ℓ i)) ≤ ℓ i by
      rw [width_encode_nat]
      have hmi := hm i
      dsimp only at hmi
      exact (Nat.succ_le_succ (Nat.size_le_size (this _))).trans (by omega)
    intro l
    induction l using List.reverseRecOn with
    | nil => exact (Nat.mod_lt 1 (hℓ_pos i)).le
    | append_singleton l _ _ =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (Nat.mod_lt _ (hℓ_pos i)).le

theorem P.isPrimRootB {I : Type} {X : I → Tree} {ℓ g : I → ℕ}
    (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hg : P X g) :
    P X (fun i => isPrimRootB (ℓ i) (g i)) := by
  unfold InnerMath.isPrimRootB
  have h1 := ((P.const X 1).nle hg).band (hg.nlt hℓ) |>.congr fun _ => (Bool.decide_and _ _).symm
  have h2 : P X (fun i => (List.range (ℓ i - 1)).all fun k => decide (k = 0 ∨ InnerMath.powMod (ℓ i) (g i) k ≠ 1)) := by
    refine ((hℓ.nsub (P.const X 1)).range (hsℓ.mono fun _ => Nat.sub_le _ _)).all ?_
    intro J Y σ hσ k hk_mem hk
    have hℓ_pos : ∀ t, 0 < ℓ (σ t) := fun t => by have := List.mem_range.mp (hk_mem t); omega
    have hsk : Small Y k := (hsℓ.pull hσ).mono fun t => (List.mem_range.mp (hk_mem t)).le.trans (Nat.sub_le _ _)
    exact ((hk.eq (P.const Y 0)).bor ((P.powMod (hℓ.pull hσ) hℓ_pos (hg.pull hσ) hk hsk).eq (P.const Y 1)).bnot).congr
      fun _ => by simp [Bool.decide_or]
  exact h1.band h2

theorem P.findPrimRoot {I : Type} {X : I → Tree} {ℓ : I → ℕ}
    (hℓ : P X ℓ) (hsℓ : Small X ℓ) : P X (fun i => findPrimRoot (ℓ i)) := by
  unfold InnerMath.findPrimRoot
  refine ((hℓ.range hsℓ).filter fun {_ _ _} hσ _ _ hg =>
    P.isPrimRootB (hℓ.pull hσ) (hsℓ.pull hσ) hg).headD (P.const X 1)

theorem P.dlogMod {I : Type} {X : I → Tree} {ℓ g v : I → ℕ}
    (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hg : P X g) (hv : P X v) :
    P X (fun i => dlogMod (ℓ i) (g i) (v i)) := by
  unfold InnerMath.dlogMod
  refine (((hℓ.nsub (P.const X 1)).range (hsℓ.mono fun _ => Nat.sub_le _ _)).filter ?_).headD (P.const X 0)
  intro J Y σ hσ α hα_mem hα
  have hℓ_pos : ∀ t, 0 < ℓ (σ t) := fun t => by have := List.mem_range.mp (hα_mem t); omega
  have hsα : Small Y α := (hsℓ.pull hσ).mono fun t => (List.mem_range.mp (hα_mem t)).le.trans (Nat.sub_le _ _)
  exact (P.powMod (hℓ.pull hσ) hℓ_pos (hg.pull hσ) hα hsα).eq ((hv.pull hσ).nmod (hℓ.pull hσ))

theorem P.evalPolyMod {I : Type} {X : I → Tree} {ℓ x : I → ℕ} {cs : I → List ℕ}
    (hℓ : P X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (hcs : P X cs) (hx : P X x) :
    P X (fun i => evalPolyMod (ℓ i) (cs i) (x i)) := by
  unfold InnerMath.evalPolyMod
  refine hcs.reverse.foldl_of_step (P.const X 0) ?_ ?_
  · intro J Y σ hσ _ _ _ hacc hc
    exact ((hacc.nmul (hx.pull hσ)).nadd hc).nmod (hℓ.pull hσ)
  · obtain ⟨m, hm⟩ := (hℓ.bitSize.add (Small.const X 4))
    refine ⟨m, fun i j _ => ?_⟩
    suffices ∀ l : List ℕ, (l.foldl (fun acc c => (acc * x i + c) % ℓ i) 0) ≤ ℓ i by
      rw [width_encode_nat]
      have hmi := hm i
      dsimp only at hmi
      exact (Nat.succ_le_succ (Nat.size_le_size (this _))).trans (by omega)
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l _ _ =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (Nat.mod_lt _ (hℓ_pos i)).le

theorem P.polyMulLinearMod {I : Type} {X : I → Tree} {ℓ D r : I → ℕ} {p : I → List ℕ}
    (hℓ : P X ℓ) (hD : P X D) (hsD : Small X D) (hp : P X p) (hr : P X r) :
    P X (fun i => polyMulLinearMod (ℓ i) (D i) (p i) (r i)) := by
  unfold InnerMath.polyMulLinearMod
  refine hD.ofFn hsD fun {_ _ _} hσ k hk => ?_
  have hrNeg := ((hℓ.pull hσ).nsub ((hr.pull hσ).nmod (hℓ.pull hσ))).nmod (hℓ.pull hσ)
  have ht1 := (hk.finVal.eq (P.const _ 0)).ite (P.const _ 0)
    ((hp.pull hσ).listGetD (hk.finVal.nsub (P.const _ 1)) (P.const _ 0))
  have ht2 := ((hp.pull hσ).listGetD hk.finVal (P.const _ 0)).nmul hrNeg
  exact (ht1.nadd ht2).nmod (hℓ.pull hσ)

theorem P.lagrangePolyMod {I : Type} {X : I → Tree} {ℓ : I → ℕ} {ys : I → List ℕ}
    (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (hys : P X ys) :
    P X (fun i => lagrangePolyMod (ℓ i) (ys i)) := by
  unfold InnerMath.lagrangePolyMod
  have hD := hys.length
  have hsD := hys.length_small
  have hinit : P X (fun i => List.replicate (ys i).length 0) :=
    (hD.ofFn hsD (f := fun _ _ => (0 : ℕ)) fun {_ _ _} _ _ _ => P.const _ 0).congr fun i => by
      simp [List.ofFn_const]
  refine (hD.range hsD).foldl_of_step hinit ?_ ?_
  · intro J Y σ hσ idx hidx _ hacc hidxP
    have hidx_eq : ∀ t, (List.range (ys (σ t)).length)[idx t]'(hidx t) = idx t := fun t =>
      List.getElem_range (by simpa using hidx t)
    have hℓ' := hℓ.pull hσ
    have hsℓ' := hsℓ.pull hσ
    have hD' := hD.pull hσ
    have hsD' := hsD.pull hσ
    have hi : P Y idx := hidxP.congr hidx_eq
    have hdenom : P Y (fun t => (List.range (ys (σ t)).length).foldl (fun prod j =>
        if j = idx t then prod else (prod * ((idx t + ℓ (σ t) - j % ℓ (σ t)) % ℓ (σ t))) % ℓ (σ t))
        (1 % ℓ (σ t))) := by
      refine (hD'.range hsD').foldl_of_step ((P.const Y 1).nmod hℓ') ?_ ?_
      · intro K Z τ hτ _ _ _ hprod hj
        have hstep := (hprod.nmul ((((hi.pull hτ).nadd (hℓ'.pull hτ)).nsub
          (hj.nmod (hℓ'.pull hτ))).nmod (hℓ'.pull hτ))).nmod (hℓ'.pull hτ)
        exact (hj.eq (hi.pull hτ)).ite hprod hstep
      · obtain ⟨m, hm⟩ := hℓ'.bitSize.add (Small.const Y 4)
        refine ⟨m, fun t j _ => ?_⟩
        suffices ∀ l : List ℕ, (l.foldl (fun prod j' =>
            if j' = idx t then prod else (prod * ((idx t + ℓ (σ t) - j' % ℓ (σ t)) % ℓ (σ t))) % ℓ (σ t))
            (1 % ℓ (σ t))) ≤ ℓ (σ t) by
          rw [width_encode_nat]
          have hmt := hm t
          dsimp only at hmt
          exact (Nat.succ_le_succ (Nat.size_le_size (this _))).trans (by omega)
        intro l
        induction l using List.reverseRecOn with
        | nil => exact (Nat.mod_lt 1 (hℓ_pos (σ t))).le
        | append_singleton l j' ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs
          · exact ih
          · exact (Nat.mod_lt _ (hℓ_pos (σ t))).le
    have hinvD := P.powMod hℓ' (fun t => hℓ_pos (σ t)) hdenom (hℓ'.nsub (P.const Y 2))
      (hsℓ'.mono fun _ => Nat.sub_le _ _)
    have hcoeff := ((((hys.pull hσ).listGetD hi (P.const Y 0)).nmod hℓ').nmul hinvD).nmod hℓ'
    have hbasis_init : P Y (fun t => List.ofFn fun k : Fin (ys (σ t)).length =>
        if k.val = 0 then 1 % ℓ (σ t) else 0) :=
      hD'.ofFn hsD' fun {_ _ _} hτ _ hk =>
        (hk.finVal.eq (P.const _ 0)).ite ((P.const _ 1).nmod (hℓ'.pull hτ)) (P.const _ 0)
    have hbasis : P Y (fun t => (List.range (ys (σ t)).length).foldl (fun poly j =>
        if j = idx t then poly else InnerMath.polyMulLinearMod (ℓ (σ t)) (ys (σ t)).length poly j)
        (List.ofFn fun k : Fin (ys (σ t)).length => if k.val = 0 then 1 % ℓ (σ t) else 0)) := by
      refine (hD'.range hsD').foldl_of_step hbasis_init ?_ ?_
      · intro K Z τ hτ _ _ _ hpoly hj
        exact (hj.eq (hi.pull hτ)).ite hpoly
          (P.polyMulLinearMod (hℓ'.pull hτ) (hD'.pull hτ) (hsD'.pull hτ) hpoly hj)
      · obtain ⟨m, hm⟩ := (hsD'.mul (hℓ'.bitSize.add (Small.const Y 3))).succ
        refine ⟨m, fun t j _ => ?_⟩
        suffices ∀ l : List ℕ,
            let poly := l.foldl (fun poly j' =>
              if j' = idx t then poly else InnerMath.polyMulLinearMod (ℓ (σ t)) (ys (σ t)).length poly j')
              (List.ofFn fun k : Fin (ys (σ t)).length => if k.val = 0 then 1 % ℓ (σ t) else 0)
            poly.length = (ys (σ t)).length ∧ ∀ x ∈ poly, x < ℓ (σ t) by
          obtain ⟨hlen, hlt⟩ := this _
          have hwl := width_encode_list_le _ (w := (ℓ (σ t)).size + 1) fun x hx => by
            rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size (hlt x hx).le)
          rw [hlen] at hwl
          have hmt := hm t
          dsimp only at hmt
          exact (by nlinarith : _ ≤ (ys (σ t)).length * ((ℓ (σ t)).size + 3) + 1).trans hmt
        intro l
        induction l using List.reverseRecOn with
        | nil =>
          refine ⟨by simp, fun x hx => ?_⟩
          rw [List.foldl_nil, List.mem_ofFn] at hx
          obtain ⟨k, rfl⟩ := hx
          split_ifs
          · exact Nat.mod_lt _ (hℓ_pos (σ t))
          · exact hℓ_pos (σ t)
        | append_singleton l j' ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs
          · exact ih
          · refine ⟨by simp [InnerMath.polyMulLinearMod], fun x hx => ?_⟩
            rw [InnerMath.polyMulLinearMod, List.mem_ofFn] at hx
            obtain ⟨k, rfl⟩ := hx
            exact Nat.mod_lt _ (hℓ_pos (σ t))
    have hres : P Y (fun t => List.ofFn fun k : Fin (ys (σ t)).length =>
        (((List.take (idx t) (List.range (ys (σ t)).length)).foldl (fun acc i =>
          let D := (ys (σ t)).length
          let denom := (List.range D).foldl (fun prod j =>
            if j = i then prod else (prod * ((i + ℓ (σ t) - j % ℓ (σ t)) % ℓ (σ t))) % ℓ (σ t)) (1 % ℓ (σ t))
          let invD := InnerMath.powMod (ℓ (σ t)) denom (ℓ (σ t) - 2)
          let coeff := (((ys (σ t)).getD i 0 % ℓ (σ t)) * invD) % ℓ (σ t)
          let basis := (List.range D).foldl (fun poly j =>
            if j = i then poly else InnerMath.polyMulLinearMod (ℓ (σ t)) D poly j)
            (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ (σ t) else 0)
          List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ (σ t))
          (List.replicate (ys (σ t)).length 0)).getD k.val 0 +
          (((ys (σ t)).getD (idx t) 0 % ℓ (σ t)) *
            InnerMath.powMod (ℓ (σ t))
              ((List.range (ys (σ t)).length).foldl (fun prod j =>
                if j = idx t then prod else (prod * ((idx t + ℓ (σ t) - j % ℓ (σ t)) % ℓ (σ t))) % ℓ (σ t))
                (1 % ℓ (σ t)))
              (ℓ (σ t) - 2)) % ℓ (σ t) *
          ((List.range (ys (σ t)).length).foldl (fun poly j =>
            if j = idx t then poly else InnerMath.polyMulLinearMod (ℓ (σ t)) (ys (σ t)).length poly j)
            (List.ofFn fun k : Fin (ys (σ t)).length => if k.val = 0 then 1 % ℓ (σ t) else 0)).getD k.val 0) %
          ℓ (σ t)) := by
      refine hD'.ofFn hsD' fun {_ _ _} hτ _ hk => ?_
      exact (((hacc.pull hτ).listGetD hk.finVal (P.const _ 0)).nadd
        ((hcoeff.pull hτ).nmul ((hbasis.pull hτ).listGetD hk.finVal (P.const _ 0)))).nmod (hℓ'.pull hτ)
    exact hres.congr fun t => by simp only [hidx_eq t]
  · obtain ⟨m, hm⟩ := (hsD.mul (hℓ.bitSize.add (Small.const X 3))).succ
    refine ⟨m, fun i j _ => ?_⟩
    suffices ∀ l : List ℕ,
        let acc := l.foldl (fun acc idx =>
          let D := (ys i).length
          let denom := (List.range D).foldl (fun prod j' =>
            if j' = idx then prod else (prod * ((idx + ℓ i - j' % ℓ i) % ℓ i)) % ℓ i) (1 % ℓ i)
          let invD := InnerMath.powMod (ℓ i) denom (ℓ i - 2)
          let coeff := (((ys i).getD idx 0 % ℓ i) * invD) % ℓ i
          let basis := (List.range D).foldl (fun poly j' =>
            if j' = idx then poly else InnerMath.polyMulLinearMod (ℓ i) D poly j')
            (List.ofFn fun k : Fin D => if k.val = 0 then 1 % ℓ i else 0)
          List.ofFn fun k : Fin D => (acc.getD k.val 0 + coeff * basis.getD k.val 0) % ℓ i)
          (List.replicate (ys i).length 0)
        acc.length = (ys i).length ∧ ∀ x ∈ acc, x < ℓ i by
      obtain ⟨hlen, hlt⟩ := this _
      have hwl := width_encode_list_le _ (w := (ℓ i).size + 1) fun x hx => by
        rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size (hlt x hx).le)
      rw [hlen] at hwl
      have hmi := hm i
      dsimp only at hmi
      exact (by nlinarith : _ ≤ (ys i).length * ((ℓ i).size + 3) + 1).trans hmi
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.foldl_nil, List.mem_replicate] at hx
      rw [hx.2]; exact hℓ_pos i
    | append_singleton l idx _ =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp, fun x hx => ?_⟩
      rw [List.mem_ofFn] at hx
      obtain ⟨k, rfl⟩ := hx
      exact Nat.mod_lt _ (hℓ_pos i)

theorem P.crtMerge {I : Type} {X : I → Tree} {M_crt ℓ : I → ℕ} {cs cℓ : I → List ℕ}
    (hM : P X M_crt) (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (hcs : P X cs) (hcℓ : P X cℓ) :
    P X (fun i => crtMerge (M_crt i) (ℓ i) (cs i) (cℓ i)) := by
  unfold InnerMath.crtMerge
  have hinvM := P.powMod hℓ hℓ_pos (hM.nmod hℓ) (hℓ.nsub (P.const X 2)) (hsℓ.mono fun _ => Nat.sub_le _ _)
  have hcs' : P X (fun i => List.ofFn fun k : Fin (cs i).length =>
      let a := (cs i).getD k.val 0
      let b := (cℓ i).getD k.val 0
      let delta := (((b % ℓ i) + ℓ i - a % ℓ i) * InnerMath.powMod (ℓ i) (M_crt i % ℓ i) (ℓ i - 2)) % ℓ i
      a + M_crt i * delta) := by
    refine hcs.length.ofFn hcs.length_small fun {_ _ _} hσ _ hk => ?_
    have ha := (hcs.pull hσ).listGetD hk.finVal (P.const _ 0)
    have hb := (hcℓ.pull hσ).listGetD hk.finVal (P.const _ 0)
    have hℓ' := hℓ.pull hσ
    have hdelta := ((((hb.nmod hℓ').nadd hℓ').nsub (ha.nmod hℓ')).nmul (hinvM.pull hσ)).nmod hℓ'
    exact ha.nadd ((hM.pull hσ).nmul hdelta)
  exact (hM.nmul hℓ).pair hcs'

end AuxPrimeArith

/-! ## Section 2: Damped-Filter & Fourier Forms and Exact Rounding Recovery -/

section InnerFourierDamp

/-- Outer damped-filter frequency radices `8 * h * (cutoff + 1)` for `inp.quadTables`. -/
def innerFreqRadices (inp : NodeInput) : List ℕ :=
  let h := inp.quadTables.length
  inp.quadTables.map fun t => 8 * h * (t.cutoff + 1)

theorem innerFreqRadices_length (inp : NodeInput) :
    (innerFreqRadices inp).length = inp.quadTables.length := by
  simp [innerFreqRadices]

theorem innerFreqRadices_pos {inp : NodeInput} (hV : inp.Valid) :
    ∀ r ∈ innerFreqRadices inp, 0 < r := by
  intro r hr
  simp only [innerFreqRadices, List.mem_map] at hr
  obtain ⟨t, _, rfl⟩ := hr
  have := hV.tables_nonempty; positivity

/-- Table weights reduced modulo `ℓ` into `[0, ℓ - 1]`. -/
def innerReducedWeights (inp : NodeInput) (ℓ : ℕ) : List (List ℤ) :=
  inp.quadTables.map fun t => t.weights.map fun w => ((w % (ℓ : ℤ)).toNat : ℤ)

/-- Base positive-definite Gaussian form `G(z) = outerPf * potentialR(z)` for `inp`. -/
def innerGaussA (inp : NodeInput) : Matrix (Fin inp.dim) (Fin inp.dim) ℚ :=
  Matrix.of fun r c => (inp.outerPf : ℚ) * inp.potentialMat r c

def innerGaussBeta (inp : NodeInput) : Fin inp.dim → ℚ :=
  fun r => (inp.outerPf : ℚ) * inp.potentialLin r

def innerGaussGamma (inp : NodeInput) : ℚ :=
  (inp.outerPf : ℚ) * inp.potentialConst

theorem innerGauss_evalR_eq (inp : NodeInput) (x : Fin inp.dim → ℝ) :
    affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) x =
      (inp.outerPf : ℝ) * inp.potentialR x := by
  have hpot : affineQuadR inp.potentialMat inp.potentialLin inp.potentialConst x = inp.potentialR x := by
    unfold affineQuadR matQuad NodeInput.potentialMat NodeInput.potentialLin NodeInput.potentialConst NodeInput.potentialR
    simp only [Matrix.map_apply, Matrix.of_apply]
    have hgen : ∀ (ts : List QuadTableData),
        (∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
          x r * (((ts.map fun t => t.qForm.matQ inp.dim r c / ((t.cutoff + 1 : ℕ) : ℚ)).sum : ℚ) : ℝ) * x c) +
        (∑ r : Fin inp.dim,
          (((ts.map fun t => t.qForm.linQ inp.dim r / ((t.cutoff + 1 : ℕ) : ℚ)).sum : ℚ) : ℝ) * x r) +
        (((ts.map fun t => t.qForm.constQ / ((t.cutoff + 1 : ℕ) : ℚ)).sum : ℚ) : ℝ) =
        (ts.map fun t => t.qForm.evalR inp.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
          mul_add, add_mul, Finset.sum_add_distrib]
        rw [← ih]
        have ht : t.qForm.evalR inp.dim x / ((t.cutoff + 1 : ℕ) : ℝ) =
            (∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
              x r * ((t.qForm.matQ inp.dim r c : ℝ) / ((t.cutoff + 1 : ℕ) : ℝ)) * x c) +
            (∑ r : Fin inp.dim, (t.qForm.linQ inp.dim r : ℝ) / ((t.cutoff + 1 : ℕ) : ℝ) * x r) +
            (t.qForm.constQ : ℝ) / ((t.cutoff + 1 : ℕ) : ℝ) := by
          unfold QuadFormData.evalR
          have h1 : (∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
              x r * ((t.qForm.matQ inp.dim r c : ℝ) / ((t.cutoff + 1 : ℕ) : ℝ)) * x c) =
              (∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
                x r * (t.qForm.matQ inp.dim r c : ℝ) * x c) / ((t.cutoff + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
          have h2 : (∑ r : Fin inp.dim, (t.qForm.linQ inp.dim r : ℝ) / ((t.cutoff + 1 : ℕ) : ℝ) * x r) =
              (∑ r : Fin inp.dim, (t.qForm.linQ inp.dim r : ℝ) * x r) / ((t.cutoff + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1, h2]; ring
        linarith
    exact hgen inp.quadTables
  rw [← hpot]
  unfold affineQuadR matQuad innerGaussA innerGaussBeta innerGaussGamma
  simp only [Matrix.map_apply, Matrix.of_apply, Rat.cast_mul, Rat.cast_natCast]
  have hm : (∑ r : Fin inp.dim, ∑ c : Fin inp.dim,
      x r * ((inp.outerPf : ℝ) * (inp.potentialMat r c : ℝ)) * x c) =
      (inp.outerPf : ℝ) * ∑ r : Fin inp.dim, ∑ c : Fin inp.dim, x r * (inp.potentialMat r c : ℝ) * x c := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  have hl : (∑ r : Fin inp.dim, (inp.outerPf : ℝ) * (inp.potentialLin r : ℝ) * x r) =
      (inp.outerPf : ℝ) * ∑ r : Fin inp.dim, (inp.potentialLin r : ℝ) * x r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  rw [hm, hl]; ring

theorem innerGauss_valid {inp : NodeInput} (hV : inp.Valid) :
    ((innerGaussA inp).map (Rat.cast : ℚ → ℝ)).PosDef ∧
    (∀ x : Fin inp.dim → ℝ, 0 ≤ affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) x) ∧
    Summable (fun z : Fin inp.dim → ℤ =>
      Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
        (fun i => (z i : ℝ)))) ∧
    (∑' z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
        (fun i => (z i : ℝ)))) ≤ (2 : ℝ) ^ inp.massBits := by
  have hpf1 : (1 : ℝ) ≤ (inp.outerPf : ℝ) := by
    have : 1 ≤ inp.outerPf := by unfold NodeInput.outerPf; omega
    exact_mod_cast this
  have hpot_nn : ∀ x : Fin inp.dim → ℝ, 0 ≤ inp.potentialR x := fun x => by
    unfold NodeInput.potentialR
    have hgen : ∀ ts : List QuadTableData, (∀ t ∈ ts, ∀ y, 0 ≤ t.qForm.evalR inp.dim y) →
        0 ≤ (ts.map fun t => t.qForm.evalR inp.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
      intro ts hts
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (div_nonneg (hts t List.mem_cons_self x) (by positivity))
          (ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))
    exact hgen inp.quadTables hV.tables_nonneg_real
  have hpd : ((innerGaussA inp).map (Rat.cast : ℚ → ℝ)).PosDef := by
    have hmap : (innerGaussA inp).map (Rat.cast : ℚ → ℝ) =
        (inp.outerPf : ℝ) • (inp.potentialMat.map (Rat.cast : ℚ → ℝ)) := by
      ext r c; simp [innerGaussA]
    rw [hmap]
    exact hV.potential_posDef.smul (by linarith)
  have hnn : ∀ x : Fin inp.dim → ℝ,
      0 ≤ affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) x := fun x => by
    rw [innerGauss_evalR_eq]; exact mul_nonneg (by linarith) (hpot_nn x)
  have hexp_le : ∀ z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
        (fun i => (z i : ℝ))) ≤
      Real.exp (-Real.pi * inp.potentialR (fun i => (z i : ℝ)) / 2) := fun z => by
    rw [innerGauss_evalR_eq]
    apply Real.exp_le_exp.mpr
    have hp := hpot_nn (fun i => (z i : ℝ))
    have hhalf : inp.potentialR (fun i => (z i : ℝ)) / 2 ≤ (inp.outerPf : ℝ) * inp.potentialR (fun i => (z i : ℝ)) := by
      nlinarith
    nlinarith [Real.pi_pos]
  have hsum := hV.mass_summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hexp_le
  have hmass : (∑' z : Fin inp.dim → ℤ,
      Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
        (fun i => (z i : ℝ)))) ≤ (2 : ℝ) ^ inp.massBits := by
    refine (hsum.tsum_le_tsum hexp_le hV.mass_summable).trans (hV.mass_bound.trans ?_)
    exact_mod_cast (Nat.lt_size_self inp.massBoundB).le
  exact ⟨hpd, hnn, hsum, hmass⟩

/-- Check whether any base polynomial evaluates to `0 (mod ℓ)` at `x`. -/
def anyBaseZeroMod (inp : NodeInput) (ℓ x : ℕ) : Bool :=
  inp.bases.any fun b => decide (evalPolyMod ℓ b.poly x = 0)

/-- Discrete logs `α_b = dlogMod ℓ g (evalPolyMod ℓ b.poly x)` for all `b ∈ inp.bases`. -/
def baseDlogs (inp : NodeInput) (ℓ g x : ℕ) : List ℕ :=
  inp.bases.map fun b => dlogMod ℓ g (evalPolyMod ℓ b.poly x)

/-- Combined rational phase `(C, b, c)` for `(inp, ℓ, g, x, c, freqDigits)`:
`(c / (ℓ - 1)) * ( ((ℓ - 1) / 2) * signZ(z) + ∑_b α_b * exp_b(z) )
  + ∑_j (freqDigits[j] / L_j) * J_j(z)`. -/
def innerPhaseMat (inp : NodeInput) (ℓ c : ℕ) (alphas freqDigits : List ℕ) :
    Matrix (Fin inp.dim) (Fin inp.dim) ℚ :=
  let h := inp.quadTables.length
  let qChar : ℚ := (c : ℚ) / ((ℓ - 1 : ℕ) : ℚ)
  Matrix.of fun r col =>
    qChar * (∑ k : Fin inp.bases.length,
      ((alphas.getD k.val 0 : ℕ) : ℚ) * (inp.bases[k.val]).exp.matQ inp.dim r col) +
    ∑ j : Fin h,
      ((freqDigits.getD j.val 0 : ℕ) : ℚ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℚ) *
        (inp.quadTables[j.val]).qForm.matQ inp.dim r col

def innerPhaseLin (inp : NodeInput) (ℓ c : ℕ) (alphas freqDigits : List ℕ) : Fin inp.dim → ℚ :=
  let h := inp.quadTables.length
  let qChar : ℚ := (c : ℚ) / ((ℓ - 1 : ℕ) : ℚ)
  let half : ℚ := (((ℓ - 1) / 2 : ℕ) : ℚ)
  fun r =>
    qChar * (half * ((inp.signLin.getD r.val 0 : ℤ) : ℚ) +
      ∑ k : Fin inp.bases.length,
        ((alphas.getD k.val 0 : ℕ) : ℚ) * (inp.bases[k.val]).exp.linQ inp.dim r) +
    ∑ j : Fin h,
      ((freqDigits.getD j.val 0 : ℕ) : ℚ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℚ) *
        (inp.quadTables[j.val]).qForm.linQ inp.dim r

def innerPhaseConst (inp : NodeInput) (ℓ c : ℕ) (alphas freqDigits : List ℕ) : ℚ :=
  let h := inp.quadTables.length
  let qChar : ℚ := (c : ℚ) / ((ℓ - 1 : ℕ) : ℚ)
  let half : ℚ := (((ℓ - 1) / 2 : ℕ) : ℚ)
  qChar * (half * (inp.signConst : ℚ) +
    ∑ k : Fin inp.bases.length,
      ((alphas.getD k.val 0 : ℕ) : ℚ) * (inp.bases[k.val]).exp.constQ) +
  ∑ j : Fin h,
    ((freqDigits.getD j.val 0 : ℕ) : ℚ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℚ) *
      (inp.quadTables[j.val]).qForm.constQ

/-- Exact integer exponent `P_tot(z) = ((ℓ - 1) / 2) * signZ(z) + ∑_b α_b * exp_b(z)`. -/
def innerTotalExpZ (inp : NodeInput) (ℓ : ℕ) (alphas : List ℕ) (z : Fin inp.dim → ℤ) : ℤ :=
  (((ℓ - 1) / 2 : ℕ) : ℤ) * inp.signZ z +
    ∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℤ) * (inp.bases[k.val]).exp.evalZ inp.dim z

theorem innerPhase_eval_eq (inp : NodeInput) (ℓ c : ℕ) (alphas freqDigits : List ℕ)
    (z : Fin inp.dim → ℤ) :
    quadPhase (innerPhaseMat inp ℓ c alphas freqDigits)
      (innerPhaseLin inp ℓ c alphas freqDigits)
      (innerPhaseConst inp ℓ c alphas freqDigits) z =
    (c : ℝ) * (innerTotalExpZ inp ℓ alphas z : ℝ) / ((ℓ - 1 : ℕ) : ℝ) +
    ∑ j : Fin inp.quadTables.length,
      ((freqDigits.getD j.val 0 : ℕ) : ℝ) * (((inp.quadTables[j.val]).qForm.evalZ inp.dim z : ℤ) : ℝ) /
        ((8 * inp.quadTables.length * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) := by
  have hQ_eval : ∀ q : QuadFormData,
      quadPhase (q.matQ inp.dim) (q.linQ inp.dim) q.constQ z = (q.evalZ inp.dim z : ℝ) := fun q => by
    have hq := q.evalZ_eq_quadPhaseQ inp.dim z
    have hcast : (quadPhaseQ (q.matQ inp.dim) (q.linQ inp.dim) q.constQ z : ℝ) =
        quadPhase (q.matQ inp.dim) (q.linQ inp.dim) q.constQ z := by
      rfl
    rw [← hcast, hq]; norm_cast
  unfold quadPhase quadPhaseQ innerPhaseMat innerPhaseLin innerPhaseConst innerTotalExpZ NodeInput.signZ
  simp only [Matrix.of_apply, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sum,
    Rat.cast_natCast, Rat.cast_intCast, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  set qChar : ℝ := (c : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
  set half : ℝ := (((ℓ - 1) / 2 : ℕ) : ℝ)
  set h := inp.quadTables.length
  -- Distribute every sum cleanly
  have hM : (∑ r : Fin inp.dim, ∑ col : Fin inp.dim,
      (qChar * (∑ k : Fin inp.bases.length,
          ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.matQ inp.dim r col : ℝ)) +
        ∑ j : Fin h,
          ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
            ((inp.quadTables[j.val]).qForm.matQ inp.dim r col : ℝ)) * (z r : ℝ) * (z col : ℝ)) =
      qChar * (∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) *
        ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.bases[k.val]).exp.matQ inp.dim r col : ℝ) * (z col : ℝ)) +
      ∑ j : Fin h,
        ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
          ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.quadTables[j.val]).qForm.matQ inp.dim r col : ℝ) * (z col : ℝ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc (∑ col : Fin inp.dim, ∑ r : Fin inp.dim, ∑ k : Fin inp.bases.length, _)
          = ∑ col : Fin inp.dim, ∑ k : Fin inp.bases.length, ∑ r : Fin inp.dim, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin inp.bases.length, ∑ col : Fin inp.dim, ∑ r : Fin inp.dim, _ := Finset.sum_comm
        _ = ∑ k : Fin inp.bases.length, ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ r : Fin inp.dim, ∑ col : Fin inp.dim, ∑ j : Fin h, _)
          = ∑ r : Fin inp.dim, ∑ j : Fin h, ∑ col : Fin inp.dim, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin h, ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
  have hM' : (∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) *
      (qChar * (∑ k : Fin inp.bases.length,
          ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.matQ inp.dim r col : ℝ)) +
        ∑ j : Fin h,
          ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
            ((inp.quadTables[j.val]).qForm.matQ inp.dim r col : ℝ)) * (z col : ℝ)) =
      qChar * (∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) *
        ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.bases[k.val]).exp.matQ inp.dim r col : ℝ) * (z col : ℝ)) +
      ∑ j : Fin h,
        ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
          ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.quadTables[j.val]).qForm.matQ inp.dim r col : ℝ) * (z col : ℝ) := by
    rw [← hM]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hL : (∑ r : Fin inp.dim,
      (qChar * (half * ((inp.signLin.getD r.val 0 : ℤ) : ℝ) +
          ∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.linQ inp.dim r : ℝ)) +
        ∑ j : Fin h,
          ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
            ((inp.quadTables[j.val]).qForm.linQ inp.dim r : ℝ)) * (z r : ℝ)) =
      qChar * (half * (∑ r : Fin inp.dim, ((inp.signLin.getD r.val 0 : ℤ) : ℝ) * (z r : ℝ)) +
        ∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) *
          ∑ r : Fin inp.dim, ((inp.bases[k.val]).exp.linQ inp.dim r : ℝ) * (z r : ℝ)) +
      ∑ j : Fin h,
        ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
          ∑ r : Fin inp.dim, ((inp.quadTables[j.val]).qForm.linQ inp.dim r : ℝ) * (z r : ℝ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hM', hL]
  have hBase : ∀ k : Fin inp.bases.length,
      (∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.bases[k.val]).exp.matQ inp.dim r col : ℝ) * (z col : ℝ)) +
      (∑ r : Fin inp.dim, ((inp.bases[k.val]).exp.linQ inp.dim r : ℝ) * (z r : ℝ)) +
      ((inp.bases[k.val]).exp.constQ : ℝ) = ((inp.bases[k.val]).exp.evalZ inp.dim z : ℝ) := fun k => by
    have hq := hQ_eval (inp.bases[k.val]).exp
    unfold quadPhase quadPhaseQ at hq
    push_cast at hq
    exact hq
  have hQuad : ∀ j : Fin h,
      (∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.quadTables[j.val]).qForm.matQ inp.dim r col : ℝ) * (z col : ℝ)) +
      (∑ r : Fin inp.dim, ((inp.quadTables[j.val]).qForm.linQ inp.dim r : ℝ) * (z r : ℝ)) +
      ((inp.quadTables[j.val]).qForm.constQ : ℝ) = ((inp.quadTables[j.val]).qForm.evalZ inp.dim z : ℝ) := fun j => by
    have hq := hQ_eval (inp.quadTables[j.val]).qForm
    unfold quadPhase quadPhaseQ at hq
    push_cast at hq
    exact hq
  have hSumB : (∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) *
      ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.bases[k.val]).exp.matQ inp.dim r col : ℝ) * (z col : ℝ)) +
      (∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) *
      ∑ r : Fin inp.dim, ((inp.bases[k.val]).exp.linQ inp.dim r : ℝ) * (z r : ℝ)) +
      (∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.constQ : ℝ)) =
      ∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.evalZ inp.dim z : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hBase k]; ring
  have hSumQ : (∑ j : Fin h,
      ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
        ∑ r : Fin inp.dim, ∑ col : Fin inp.dim, (z r : ℝ) * ((inp.quadTables[j.val]).qForm.matQ inp.dim r col : ℝ) * (z col : ℝ)) +
      (∑ j : Fin h,
      ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
        ∑ r : Fin inp.dim, ((inp.quadTables[j.val]).qForm.linQ inp.dim r : ℝ) * (z r : ℝ)) +
      (∑ j : Fin h,
      ((freqDigits.getD j.val 0 : ℕ) : ℝ) / ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) *
        ((inp.quadTables[j.val]).qForm.constQ : ℝ)) =
      ∑ j : Fin h,
        ((freqDigits.getD j.val 0 : ℕ) : ℝ) * ((inp.quadTables[j.val]).qForm.evalZ inp.dim z : ℝ) /
          ((8 * h * ((inp.quadTables[j.val]).cutoff + 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hQuad j]; ring
  have hDiv : (c : ℝ) * (half * ((inp.signConst : ℝ) + ∑ r : Fin inp.dim, ((inp.signLin.getD r.val 0 : ℤ) : ℝ) * (z r : ℝ)) +
      ∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.evalZ inp.dim z : ℝ)) /
      ((ℓ - 1 : ℕ) : ℝ) =
      qChar * (half * ((inp.signConst : ℝ) + ∑ r : Fin inp.dim, ((inp.signLin.getD r.val 0 : ℤ) : ℝ) * (z r : ℝ)) +
      ∑ k : Fin inp.bases.length, ((alphas.getD k.val 0 : ℕ) : ℝ) * ((inp.bases[k.val]).exp.evalZ inp.dim z : ℝ)) := by
    dsimp only [qChar]; ring
  rw [hDiv]
  dsimp only [h] at hSumQ ⊢
  linear_combination qChar * hSumB + hSumQ

/-- Executable `BinaryPT.P` approximation of `ECIdentity.Fourier.weight (ℓ - 1) (ee (1 / (ℓ - 1))) (representatives g) c`
to complex error `≤ 1 / 2 ^ P_prec`. -/
def approxFourierWeight (ℓ g c P_prec : ℕ) : ℚ × ℚ :=
  let prec := P_prec + 2 * ℓ.size + 5
  let raw := ∑ j ∈ Finset.range (ℓ - 1),
    cScale ((powMod ℓ g j : ℕ) : ℚ) (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec)
  dyadicRoundPair raw (P_prec + 2)

theorem ee_inv_root_prim {m : ℕ} (hm : 0 < m) :
    IsPrimitiveRoot (ee (1 / (m : ℝ))) m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · unfold ee
    rw [← Complex.exp_nat_mul]
    have heq : (m : ℂ) * (2 * ↑Real.pi * Complex.I * ↑(1 / (m : ℝ))) = 2 * ↑Real.pi * Complex.I := by
      push_cast; field_simp [hm']; rw [div_self (by exact_mod_cast hm.ne')]
    rw [heq, Complex.exp_two_pi_mul_I]
  · intro k hk
    unfold ee at hk
    rw [← Complex.exp_nat_mul] at hk
    rw [Complex.exp_eq_one_iff] at hk
    obtain ⟨n, hn⟩ := hk
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    have h1 : (k : ℂ) / (m : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      have : (2 * ↑Real.pi * Complex.I : ℂ) * ((k : ℂ) / (m : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I * ↑(1 / (m : ℝ))) := by
        push_cast; ring
      rw [this, hn]; ring
    have h2 : (k : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff (by exact_mod_cast hm.ne')).mp h1
    have h3 : (k : ℤ) = n * (m : ℤ) := by exact_mod_cast h2
    have hnn : 0 ≤ n := by
      by_contra hlt
      have : n * (m : ℤ) < 0 := mul_neg_of_neg_of_pos (by omega) (by exact_mod_cast hm)
      omega
    refine ⟨n.toNat, ?_⟩
    have : (k : ℤ) = (m : ℤ) * (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hnn]; linarith
    exact_mod_cast this

theorem approxFourierWeight_error {ℓ g : ℕ} (hℓ : ℓ.Prime) (c P_prec : ℕ) :
    ‖toComplex (approxFourierWeight ℓ g c P_prec) -
      ECIdentity.Fourier.weight (ℓ - 1) (ee (1 / ((ℓ - 1 : ℕ) : ℝ)))
        (ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) c‖ ≤
      1 / (2 : ℝ) ^ P_prec := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hm : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ.one_lt
  set ζ := ee (1 / ((ℓ - 1 : ℕ) : ℝ))
  set prec := P_prec + 2 * ℓ.size + 5
  have hraw : ‖toComplex (∑ j ∈ Finset.range (ℓ - 1),
        cScale ((powMod ℓ g j : ℕ) : ℚ) (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec)) -
      ECIdentity.Fourier.weight (ℓ - 1) ζ (ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) c‖ ≤
      1 / (2 : ℝ) ^ (P_prec + 1) := by
    rw [toComplex_finsetSum]
    have hsum_eq : (∑ j ∈ Finset.range (ℓ - 1),
        toComplex (cScale ((powMod ℓ g j : ℕ) : ℚ) (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec))) =
        ∑ j ∈ Finset.range (ℓ - 1),
          ((ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ) j : ℤ) : ℂ) *
            toComplex (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [toComplex_cScale]
      congr 1
      unfold ECIdentity.Fourier.representatives
      rw [← powMod_cast_zmod, ZMod.val_natCast, powMod_eq, Nat.mod_mod]
      norm_cast
    rw [hsum_eq]
    have hwe := ECIdentity.Fourier.weight_error (ζ := ζ) (m := ℓ - 1) (ℓ := ℓ)
      (f := ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) (h := c) (n := P_prec + 1)
      (w := fun j => toComplex (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec))
      (Nat.sub_le _ _)
      (fun j _ => by
        unfold ECIdentity.Fourier.representatives
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (ZMod.val_lt _).le)
      (fun j _ => by
        have hee := ApproxPT.approxEE_error (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec
        have hpow_eq : ((ζ ^ j)⁻¹) ^ c =
            Complex.exp (2 * ↑Real.pi * Complex.I * ((-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ)) : ℚ) : ℝ)) := by
          unfold ζ ee
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        rw [hpow_eq]
        have hcl : Nat.clog 2 ℓ ≤ ℓ.size := Nat.clog_le_of_le_pow (Nat.lt_size_self ℓ).le
        exact hee.trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by dsimp only [prec]; omega))))
    exact hwe
  have hround := dyadicRoundPair_error (∑ j ∈ Finset.range (ℓ - 1),
    cScale ((powMod ℓ g j : ℕ) : ℚ) (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec)) (P_prec + 2)
  unfold approxFourierWeight
  dsimp only
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (toComplex (dyadicRoundPair (∑ j ∈ Finset.range (ℓ - 1),
      cScale ((powMod ℓ g j : ℕ) : ℚ) (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec)) (P_prec + 2)))
    (toComplex (∑ j ∈ Finset.range (ℓ - 1),
      cScale ((powMod ℓ g j : ℕ) : ℚ) (approxEE (-(((j * c : ℕ) : ℚ) / ((ℓ - 1 : ℕ) : ℚ))) prec)))
    (ECIdentity.Fourier.weight (ℓ - 1) ζ (ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) c)
  have hsum_bd : 1 / (2 : ℝ) ^ (P_prec + 2) + 1 / (2 : ℝ) ^ (P_prec + 1) ≤ 1 / (2 : ℝ) ^ P_prec := by
    rw [pow_add (2 : ℝ) P_prec 2, pow_add (2 : ℝ) P_prec 1]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ P_prec := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  linarith

theorem P.approxFourierWeight {I : Type} {X : I → Tree} {ℓ g c P_prec : I → ℕ}
    (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hg : P X g) (hc : P X c)
    (hP : P X P_prec) (hsP : Small X P_prec) :
    P X (fun i => approxFourierWeight (ℓ i) (g i) (c i) (P_prec i)) := by
  unfold InnerMath.approxFourierWeight
  have hprec := (hP.nadd ((P.const X 2).nmul hℓ.size)).nadd (P.const X 5)
  have hsprec : Small X (fun i => P_prec i + 2 * (ℓ i).size + 5) :=
    (hsP.add ((Small.const X 2).mul hℓ.bitSize)).add (Small.const X 5)
  have hraw : P X (fun i => ∑ j ∈ Finset.range (ℓ i - 1),
      cScale ((InnerMath.powMod (ℓ i) (g i) j : ℕ) : ℚ)
        (approxEE (-(((j * c i : ℕ) : ℚ) / ((ℓ i - 1 : ℕ) : ℚ))) (P_prec i + 2 * (ℓ i).size + 5))) := by
    refine (hℓ.nsub (P.const X 1)).qpairSumRange (hsℓ.mono fun _ => Nat.sub_le _ _) ?_
    intro J Y σ hσ j hj_lt hj
    have hℓ_pos : ∀ t, 0 < ℓ (σ t) := fun t => by have := hj_lt t; omega
    have hsj : Small Y j := (hsℓ.pull hσ).mono fun t => (hj_lt t).le.trans (Nat.sub_le _ _)
    have hpow := (P.powMod (hℓ.pull hσ) hℓ_pos (hg.pull hσ) hj hsj).qnat
    have harg := ((hj.nmul (hc.pull hσ)).qnat.qdiv ((hℓ.pull hσ).nsub (P.const Y 1)).qnat).qneg
    exact P_cScale hpow (P_approxEE harg (hprec.pull hσ) (hsprec.pull hσ))
  exact P_dyadicRoundPair hraw (hP.nadd (P.const X 2)) (hsP.add (Small.const X 2))

open Classical in
/-- Exact `ZMod ℓ` identity: for `z ∈ targetBox` and `allBasesNonzero`, the integer sum
with damped-exact weights mod `ℓ` and primitive-root representatives equals `(nodeTargetPoly inp).eval x mod ℓ`. -/
theorem targetPoly_eval_zmod_eq {inp : NodeInput} (hV : inp.Valid)
    {ℓ g : ℕ} (hℓ : ℓ.Prime) (hodd : 2 < ℓ)
    (hg : IsPrimitiveRoot ((g : ℕ) : ZMod ℓ) (ℓ - 1))
    {x : ℕ} (hnb : anyBaseZeroMod inp ℓ x = false) :
    let alphas := baseDlogs inp ℓ g x
    let S_int : ℤ :=
      ∑ z ∈ targetBox inp.dim inp.boundC,
        if inp.inAffRegion z then
          (∏ j : Fin inp.quadTables.length,
            if 0 ≤ (inp.quadTables[j.val]).qForm.evalZ inp.dim z ∧
               (inp.quadTables[j.val]).qForm.evalZ inp.dim z ≤ ((inp.quadTables[j.val]).cutoff : ℤ) then
              ((((inp.quadTables[j.val]).weights.getD
                ((inp.quadTables[j.val]).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ)).toNat : ℕ) : ℤ)
            else 0) *
          ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)
            (ECIdentity.Fourier.residue (ℓ - 1) (innerTotalExpZ inp ℓ alphas z))
        else 0
    (S_int : ZMod ℓ) = ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  intro alphas S_int
  have hℓpos : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast hℓ.pos
  have hm : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ.one_lt
  unfold nodeTargetPoly
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have haff_iff : (∀ iv ∈ inp.affIntervals, iv.holds inp.dim z) ↔ inp.inAffRegion z := Iff.rfl
  unfold nodeSummandPoly
  by_cases haff : inp.inAffRegion z
  · rw [if_pos haff, if_pos (haff_iff.mpr haff)]
    by_cases hquad : inp.inQuadRegion z
    · -- Inside `inQuadRegion z`: every quadratic constraint is in `[0, cutoff]` and every base exp ≥ 1
      have hwt_eq : ((∏ j : Fin inp.quadTables.length,
            if 0 ≤ (inp.quadTables[j.val]).qForm.evalZ inp.dim z ∧
               (inp.quadTables[j.val]).qForm.evalZ inp.dim z ≤ ((inp.quadTables[j.val]).cutoff : ℤ) then
              ((((inp.quadTables[j.val]).weights.getD
                ((inp.quadTables[j.val]).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ)).toNat : ℕ) : ℤ)
            else 0 : ℤ) : ZMod ℓ) =
          (((inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)).prod : ℤ) : ZMod ℓ) := by
        rw [Int.cast_prod]
        have hlist : (inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)) =
            List.ofFn fun j : Fin inp.quadTables.length =>
              (inp.quadTables[j.val]).weightAt ((inp.quadTables[j.val]).qForm.evalZ inp.dim z) := by
          refine List.ext_getElem (by simp) fun k h1 h2 => by simp
        rw [hlist, List.prod_ofFn, Int.cast_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hj := hquad _ (List.getElem_mem j.isLt)
        rw [if_pos hj]
        unfold QuadTableData.weightAt
        rw [if_pos hj]
        have hnn : 0 ≤ (inp.quadTables[j.val]).weights.getD ((inp.quadTables[j.val]).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast hℓ.ne_zero)
        have hcast : ((((inp.quadTables[j.val]).weights.getD ((inp.quadTables[j.val]).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ)).toNat : ℕ) : ℤ) =
            (inp.quadTables[j.val]).weights.getD ((inp.quadTables[j.val]).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ) :=
          Int.toNat_of_nonneg hnn
        rw [hcast]
        exact ZMod.intCast_mod _ ℓ
      -- Character evaluation equals `sgn * ∏ base ^ exp` mod `ℓ`
      have hrep_eq : ((ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)
            (ECIdentity.Fourier.residue (ℓ - 1) (innerTotalExpZ inp ℓ alphas z)) : ℤ) : ZMod ℓ) =
          ((if inp.signZ z % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ZMod ℓ) *
          (((inp.bases.map fun (b : BaseTermData) => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).prod.map
            (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ)) := by
        unfold ECIdentity.Fourier.representatives
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, ECIdentity.Fourier.pow_residue hm hg]
        unfold innerTotalExpZ
        have hg_ne : ((g : ℕ) : ZMod ℓ) ≠ 0 := hg.ne_zero hm.ne'
        rw [zpow_add₀ hg_ne, _root_.zpow_mul, zpow_natCast, primRoot_half_eq_neg_one hℓ hodd hg]
        have hsgn : (-1 : ZMod ℓ) ^ inp.signZ z = ((if inp.signZ z % 2 = 0 then (1 : ℤ) else -1 : ℤ) : ZMod ℓ) := by
          rcases Int.even_or_odd (inp.signZ z) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [if_pos (by omega), hk, show k + k = 2 * k by ring, _root_.zpow_mul]
            norm_num
          · rw [if_neg (by omega), hk, zpow_add₀ (by norm_num : (-1 : ZMod ℓ) ≠ 0), _root_.zpow_mul]
            norm_num
        rw [hsgn]
        congr 1
        have hzpow_sum : ∀ (s : Finset (Fin inp.bases.length)) (f : Fin inp.bases.length → ℤ),
            ((g : ℕ) : ZMod ℓ) ^ (∑ k ∈ s, f k) = ∏ k ∈ s, ((g : ℕ) : ZMod ℓ) ^ (f k) := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hg_ne, ih]
        rw [hzpow_sum]
        have hlist : (inp.bases.map fun b => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat) =
            List.ofFn fun k : Fin inp.bases.length =>
              (inp.bases[k.val]).toPolyZ ^ ((inp.bases[k.val]).exp.evalZ inp.dim z).toNat := by
          refine List.ext_getElem (by simp) fun k h1 h2 => by simp
        rw [hlist, List.prod_ofFn, Polynomial.map_prod, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hne_b : evalPolyMod ℓ (inp.bases[k.val]).poly x ≠ 0 := by
          unfold anyBaseZeroMod at hnb
          simp only [List.any_eq_false, decide_eq_true_eq] at hnb
          exact hnb _ (List.getElem_mem k.isLt)
        have hnz_z : ((evalPolyMod ℓ (inp.bases[k.val]).poly x : ℕ) : ZMod ℓ) ≠ 0 := by
          have hlt : evalPolyMod ℓ (inp.bases[k.val]).poly x < ℓ := by
            unfold evalPolyMod
            cases hr : (inp.bases[k.val]).poly.reverse with
            | nil => exact hℓ.pos
            | cons a tl =>
              rw [← hr]
              induction (inp.bases[k.val]).poly.reverse using List.reverseRecOn with
              | nil => exact hℓ.pos
              | append_singleton l c _ =>
                rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                exact Nat.mod_lt _ hℓ.pos
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hdlog := dlogMod_spec hℓ hg hnz_z
        have halp : alphas.getD k.val 0 = dlogMod ℓ g (evalPolyMod ℓ (inp.bases[k.val]).poly x) := by
          rw [List.getD_eq_getElem _ _ (by simp [alphas, baseDlogs, k.isLt])]
          simp [alphas, baseDlogs]
        have hexp_pos : 1 ≤ (inp.bases[k.val]).exp.evalZ inp.dim z :=
          hV.bases_exp_pos z hquad _ (List.getElem_mem k.isLt)
        have hexp_eq : (inp.bases[k.val]).exp.evalZ inp.dim z =
            (((inp.bases[k.val]).exp.evalZ inp.dim z).toNat : ℤ) :=
          (Int.toNat_of_nonneg (by omega)).symm
        rw [halp, _root_.zpow_mul, zpow_natCast, hdlog.2, hexp_eq, zpow_natCast, Polynomial.map_pow,
          Polynomial.eval_pow, evalPolyMod_cast_zmod]
        rfl
      rw [Int.cast_mul, hwt_eq, hrep_eq, Polynomial.map_mul, Polynomial.eval_mul,
        Polynomial.map_C, Polynomial.eval_C]
      simp only [Int.castRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_mul]
      ring
    · -- Outside `inQuadRegion z`: BOTH sides are 0!
      unfold NodeInput.inQuadRegion at hquad
      push Not at hquad
      obtain ⟨t, ht, hbad⟩ := hquad
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
      have h0L : (∏ j : Fin inp.quadTables.length,
          if 0 ≤ (inp.quadTables[j.val]).qForm.evalZ inp.dim z ∧
             (inp.quadTables[j.val]).qForm.evalZ inp.dim z ≤ ((inp.quadTables[j.val]).cutoff : ℤ) then
            ((((inp.quadTables[j.val]).weights.getD
              ((inp.quadTables[j.val]).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ)).toNat : ℕ) : ℤ)
          else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨idx, hidx⟩) (if_neg fun h => absurd h.2 (not_le.mpr (hbad h.1)))
      have h0R : (inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨inp.quadTables[idx]'hidx, List.getElem_mem hidx, ?_⟩
        unfold QuadTableData.weightAt
        exact if_neg fun h => absurd h.2 (not_le.mpr (hbad h.1))
      rw [h0L, h0R]; simp
  · rw [if_neg haff, if_neg (mt haff_iff.mp haff)]; simp

private lemma evalZ_cast_eq_evalR (dim : ℕ) (q : QuadFormData) (z : Fin dim → ℤ) :
    (q.evalZ dim z : ℝ) = q.evalR dim (fun i => (z i : ℝ)) := by
  have hq := q.evalZ_eq_quadPhaseQ dim z
  have h1 : (quadPhaseQ (q.matQ dim) (q.linQ dim) q.constQ z : ℝ) =
      q.evalR dim (fun i => (z i : ℝ)) := by
    unfold quadPhaseQ QuadFormData.evalR
    push_cast
    rfl
  rw [← h1, hq, Rat.cast_intCast]

open Classical in
/-- **Master Exact Single-Point Recovery Theorem (`innerEvalAtX_exact`):**
Given `inp.Valid`, `ℓ ∈ auxPrimes inp`, `x ≤ inp.degBound` with `anyBaseZeroMod inp ℓ x = false`,
if for each `c < ℓ - 1` and each frequency tuple `b` we have an approximation `sHat c b`
within `< 1 / 2 ^ inp.windowPrecM` of the affine-filtered Gaussian sum, and `cHat c b` within
`≤ 1 / 2 ^ inp.windowPrecM` of `DampedFilter.prodCoeff`, then averaging over `c < ℓ - 1` and
rounding `Re` to the nearest integer (with final rounding allowance `≤ 1 / 16`) recovers
`((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ)` EXACTLY! -/
theorem innerEvalAtX_exact {inp : NodeInput} (hV : inp.Valid)
    {ℓ : ℕ} (hℓ_mem : ℓ ∈ auxPrimes inp) {x : ℕ} (hnb : anyBaseZeroMod inp ℓ x = false)
    {S_hat : ℕ → (∀ j : Fin inp.quadTables.length,
        Fin (DampedFilter.period inp.quadTables.length
          (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) j)) → ℂ}
    {C_hat : (∀ j : Fin inp.quadTables.length,
        Fin (DampedFilter.period inp.quadTables.length
          (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) j)) → ℂ}
    {W_hat : ℕ → ℂ}
    {finalAvg : ℂ}
    (hW : ∀ c < ℓ - 1, ‖W_hat c - ECIdentity.Fourier.weight (ℓ - 1)
        (ee (1 / ((ℓ - 1 : ℕ) : ℝ)))
        (ECIdentity.Fourier.representatives ((findPrimRoot ℓ : ℕ) : ZMod ℓ)) c‖ ≤
        1 / (2 : ℝ) ^ inp.windowPrecM)
    (hC : ∀ b, ‖C_hat b - DampedFilter.prodCoeff (inp.outerPf : ℝ)
        (fun j : Fin inp.quadTables.length => (inp.quadTables[j.val]'j.isLt).cutoff)
        (fun j v => ((((inp.quadTables[j.val]'j.isLt).weights.getD v 0 % (ℓ : ℤ)).toNat : ℕ) : ℝ)) b‖ ≤
        1 / (2 : ℝ) ^ inp.windowPrecM)
    (hS : ∀ c < ℓ - 1, ∀ b,
        let alphas := baseDlogs inp ℓ (findPrimRoot ℓ) x
        let freqDigits := List.ofFn fun j : Fin inp.quadTables.length => (b j).val
        ‖S_hat c b - ∑' z : Fin inp.dim → ℤ,
          if inp.inAffRegion z then
            ECIdentity.HalfGrid.packet
              (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
              (quadPhase (innerPhaseMat inp ℓ c alphas freqDigits)
                (innerPhaseLin inp ℓ c alphas freqDigits)
                (innerPhaseConst inp ℓ c alphas freqDigits) z)
          else 0‖ ≤ 1 / (2 : ℝ) ^ inp.windowPrecM)
    (hAvg : ‖finalAvg - (∑ c ∈ Finset.range (ℓ - 1),
        W_hat c * ∑ b, C_hat b * S_hat c b) / ((ℓ - 1 : ℕ) : ℂ)‖ ≤ 1 / 16) :
    ((round finalAvg.re : ℤ) : ZMod ℓ) =
      ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ) := by
  obtain ⟨hℓ_gt, hℓ_le, hℓ_pr⟩ := (mem_auxPrimes_iff inp ℓ).mp hℓ_mem
  have hodd : 2 < ℓ := by omega
  have hm : 0 < ℓ - 1 := by omega
  have hh : 0 < inp.quadTables.length := hV.tables_nonempty
  haveI : Fact ℓ.Prime := ⟨hℓ_pr⟩
  let g := findPrimRoot ℓ
  have hg := (findPrimRoot_spec hℓ_pr).2.2
  let ζ := ee (1 / ((ℓ - 1 : ℕ) : ℝ))
  have hζ := ee_inv_root_prim hm
  let alphas := baseDlogs inp ℓ g x
  let h := inp.quadTables.length
  let cut : Fin h → ℕ := fun j => (inp.quadTables[j.val]'j.isLt).cutoff
  let wtR : Fin h → ℕ → ℝ := fun j v =>
    ((((inp.quadTables[j.val]'j.isLt).weights.getD v 0 % (ℓ : ℤ)).toNat : ℕ) : ℝ)
  let evalJ : (Fin inp.dim → ℤ) → Fin h → ℕ := fun z j =>
    ((inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z).toNat
  have hJ_nn : ∀ z (j : Fin h), 0 ≤ (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z := fun z j => by
    have hr := hV.tables_nonneg_real _ (List.getElem_mem j.isLt) (fun i => (z i : ℝ))
    have hcast := evalZ_cast_eq_evalR inp.dim (inp.quadTables[j.val]'j.isLt).qForm z
    exact_mod_cast (hcast ▸ hr)
  have hJ_cast : ∀ z (j : Fin h), ((evalJ z j : ℕ) : ℝ) = ((inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z : ℝ) :=
    fun z j => by exact_mod_cast Int.toNat_of_nonneg (hJ_nn z j)
  have hpot_eq : ∀ z, DampedFilter.potential cut (evalJ z) = inp.potentialR (fun i => (z i : ℝ)) := by
    intro z
    unfold DampedFilter.potential NodeInput.potentialR
    have hlist : (inp.quadTables.map fun t => t.qForm.evalR inp.dim (fun i => (z i : ℝ)) / ((t.cutoff + 1 : ℕ) : ℝ)) =
        List.ofFn fun j : Fin h =>
          (inp.quadTables[j.val]'j.isLt).qForm.evalR inp.dim (fun i => (z i : ℝ)) / (((inp.quadTables[j.val]'j.isLt).cutoff + 1 : ℕ) : ℝ) := by
      refine List.ext_getElem (by simp [h]) fun k h1 h2 => by simp
    rw [hlist, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [hJ_cast, evalZ_cast_eq_evalR]
  -- Exact integer target `S_int`
  let S_int : ℤ :=
    ∑ z ∈ targetBox inp.dim inp.boundC,
      if inp.inAffRegion z then
        (∏ j : Fin h,
          if 0 ≤ (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z ∧
             (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z ≤ ((inp.quadTables[j.val]'j.isLt).cutoff : ℤ) then
            ((((inp.quadTables[j.val]'j.isLt).weights.getD
              ((inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ)).toNat : ℕ) : ℤ)
          else 0) *
        ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)
          (ECIdentity.Fourier.residue (ℓ - 1) (innerTotalExpZ inp ℓ alphas z))
      else 0
  suffices hclose : ‖finalAvg - (S_int : ℂ)‖ < 1 / 4 by
    rw [DampedFilter.round_exact_int hclose]
    exact targetPoly_eval_zmod_eq hV hℓ_pr hodd hg hnb
  -- Exact damped sum at frequency `c`: `D_exact c := ∑' z, if inAff z then dampedProd(J z) * (ζ^P_tot(z))^c else 0`
  let W_ex (c : ℕ) : ℂ :=
    ECIdentity.Fourier.weight (ℓ - 1) ζ (ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) c
  let C_ex : (∀ j : Fin h, Fin (DampedFilter.period h cut j)) → ℂ :=
    DampedFilter.prodCoeff (inp.outerPf : ℝ) cut wtR
  let S_ex (c : ℕ) (b : ∀ j : Fin h, Fin (DampedFilter.period h cut j)) : ℂ :=
    ∑' z : Fin inp.dim → ℤ,
      if inp.inAffRegion z then
        ECIdentity.HalfGrid.packet
          (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
          (quadPhase (innerPhaseMat inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val))
            (innerPhaseLin inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val))
            (innerPhaseConst inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val)) z)
      else 0
  let D_ex (c : ℕ) : ℂ := ∑ b, C_ex b * S_ex c b
  let E_ex (c : ℕ) : ℂ :=
    ∑ z ∈ targetBox inp.dim inp.boundC,
      if inp.inAffRegion z then
        (DampedFilter.exactProd cut wtR (evalJ z) : ℂ) * (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c
      else 0
  -- 1. Show `(∑ c ∈ range (ℓ-1), W_ex c * E_ex c) / (ℓ - 1) = (S_int : ℂ)` by `Fourier.inversion`!
  have hInv : (∑ c ∈ Finset.range (ℓ - 1), W_ex c * E_ex c) / ((ℓ - 1 : ℕ) : ℂ) = (S_int : ℂ) := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hm.ne')).mpr
    simp_rw [E_ex, Finset.mul_sum]
    rw [Finset.sum_comm, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases haff : inp.inAffRegion z
    · simp only [haff, ↓reduceIte]
      have hpull : (∑ c ∈ Finset.range (ℓ - 1),
            W_ex c * ((DampedFilter.exactProd cut wtR (evalJ z) : ℂ) * (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c)) =
          (DampedFilter.exactProd cut wtR (evalJ z) : ℂ) *
            ∑ c ∈ Finset.range (ℓ - 1), W_ex c * (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, ECIdentity.Fourier.inversion hm hζ]
      have hprod_cast : (DampedFilter.exactProd cut wtR (evalJ z) : ℂ) =
          ((∏ j : Fin h,
            if 0 ≤ (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z ∧
               (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z ≤ ((inp.quadTables[j.val]'j.isLt).cutoff : ℤ) then
              ((((inp.quadTables[j.val]'j.isLt).weights.getD
                ((inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z).toNat 0 % (ℓ : ℤ)).toNat : ℕ) : ℤ)
            else 0 : ℤ) : ℂ) := by
        unfold DampedFilter.exactProd DampedFilter.exactAxis
        push_cast
        refine Finset.prod_congr rfl fun j _ => ?_
        have hnn := hJ_nn z j
        have hiff : evalJ z j ≤ cut j ↔
            0 ≤ (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z ∧
            (inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z ≤ ((inp.quadTables[j.val]'j.isLt).cutoff : ℤ) := by
          dsimp only [evalJ, cut]; omega
        by_cases hc : evalJ z j ≤ cut j
        · rw [if_pos hc, if_pos (hiff.mp hc)]; simp [wtR, evalJ]
        · rw [if_neg hc, if_neg (mt hiff.mpr hc)]; simp
      rw [hprod_cast, Int.cast_mul]; ring
    · simp [haff]
  -- 2. Show `D_ex c = ∑' z, if inAff z then dampedProd(J z) * (ζ^P_tot(z))^c else 0` and bound `‖D_ex c - E_ex c‖`!
  obtain ⟨_, _, hGsum, hGmass⟩ := innerGauss_valid hV
  have hwt_bd : ∀ j : Fin h, ∀ v ≤ cut j, |wtR j v| ≤ (ℓ : ℝ) := fun j v _ => by
    dsimp only [wtR]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hℓ_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_pr.ne_zero
    have hℓ_posZ : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ_pr.pos
    have hnn := Int.emod_nonneg ((inp.quadTables[j.val]'j.isLt).weights.getD v 0) hℓ_ne
    have hlt := Int.emod_lt_of_pos ((inp.quadTables[j.val]'j.isLt).weights.getD v 0) hℓ_posZ
    have : ((inp.quadTables[j.val]'j.isLt).weights.getD v 0 % (ℓ : ℤ)).toNat < ℓ := by omega
    exact_mod_cast this.le
  have hAlias : ∀ c < ℓ - 1, ‖D_ex c - E_ex c‖ ≤ 1 / (2 : ℝ) ^ (inp.outerP0 + 10) := by
    intro c _
    have hD_tsum : D_ex c = ∑' z : Fin inp.dim → ℤ,
        if inp.inAffRegion z then
          (DampedFilter.dampedProd (inp.outerPf : ℝ) cut wtR (evalJ z) : ℂ) *
            (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c
        else 0 := by
      have hterm_sum : ∀ b : (∀ j : Fin h, Fin (DampedFilter.period h cut j)),
          Summable fun z : Fin inp.dim → ℤ =>
            C_ex b * (if inp.inAffRegion z then
              ECIdentity.HalfGrid.packet
                (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
                (quadPhase (innerPhaseMat inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val))
                  (innerPhaseLin inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val))
                  (innerPhaseConst inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val)) z)
            else 0) := fun b => by
        refine Summable.of_norm_bounded (hGsum.mul_left ‖C_ex b‖) fun z => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        split_ifs
        · rw [ECIdentity.HalfGrid.packet_norm]
        · rw [norm_zero]; exact (Real.exp_pos _).le
      unfold D_ex S_ex
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun b _ => hterm_sum b)]
      refine tsum_congr fun z => ?_
      by_cases haff : inp.inAffRegion z
      · simp only [haff, ↓reduceIte]
        rw [DampedFilter.dampedProd_eq_fourier hh, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold ECIdentity.HalfGrid.packet
        rw [innerGauss_evalR_eq, innerPhase_eval_eq, hpot_eq]
        have hlist_get : ∀ j : Fin h, (List.ofFn fun j' : Fin h => (b j').val).getD j.val 0 = (b j).val := fun j => by
          rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp
        have hphase_eq : Complex.exp (2 * ↑Real.pi * Complex.I *
            (((c : ℝ) * (innerTotalExpZ inp ℓ alphas z : ℝ) / ((ℓ - 1 : ℕ) : ℝ) +
              ∑ j : Fin h, (((List.ofFn fun j' : Fin h => (b j').val).getD j.val 0 : ℕ) : ℝ) *
                ((inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z : ℝ) /
                ((8 * h * ((inp.quadTables[j.val]'j.isLt).cutoff + 1) : ℕ) : ℝ) : ℝ) : ℂ)) =
            ee (∑ j : Fin h, ((b j).val : ℝ) * (evalJ z j : ℝ) /
              ((DampedFilter.period h cut j : ℕ) : ℝ)) * (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c := by
          dsimp only [ζ]
          unfold ee
          rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have hsum_eq : (∑ j : Fin h, (((List.ofFn fun j' : Fin h => (b j').val).getD j.val 0 : ℕ) : ℝ) *
              ((inp.quadTables[j.val]'j.isLt).qForm.evalZ inp.dim z : ℝ) /
              ((8 * h * ((inp.quadTables[j.val]'j.isLt).cutoff + 1) : ℕ) : ℝ)) =
              ∑ j : Fin h, ((b j).val : ℝ) * (evalJ z j : ℝ) / ((DampedFilter.period h cut j : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hlist_get, hJ_cast]; rfl
          rw [hsum_eq]; push_cast; ring
        rw [hphase_eq, show -Real.pi * ((inp.outerPf : ℝ) * inp.potentialR (fun i => (z i : ℝ))) =
            -Real.pi * (inp.outerPf : ℝ) * inp.potentialR (fun i => (z i : ℝ)) by ring]
        ring
      · simp [haff]
    have hE_tsum : E_ex c = ∑' z : Fin inp.dim → ℤ,
        if inp.inAffRegion z then
          (DampedFilter.exactProd cut wtR (evalJ z) : ℂ) *
            (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c
        else 0 := by
      symm
      rw [tsum_eq_sum (s := targetBox inp.dim inp.boundC)]
      intro z hz
      by_cases haff : inp.inAffRegion z
      · rw [if_pos haff]
        have hnotq : ¬ inp.inQuadRegion z := fun hq => hz ((mem_targetBox_iff _ _ _).mpr (hV.quad_box z hq))
        unfold NodeInput.inQuadRegion at hnotq; push Not at hnotq
        obtain ⟨t, ht, hbad⟩ := hnotq
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
        have h0 : DampedFilter.exactProd cut wtR (evalJ z) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨idx, hidx⟩)
          unfold DampedFilter.exactAxis
          have hnn := hJ_nn z ⟨idx, hidx⟩
          have hgt := hbad hnn
          exact if_neg (by dsimp only [evalJ, cut]; omega)
        simp [h0]
      · simp [haff]
    rw [hD_tsum, hE_tsum]
    have hPf1 : (1 : ℝ) ≤ (inp.outerPf : ℝ) := by
      have : 1 ≤ inp.outerPf := by unfold NodeInput.outerPf; omega
      exact_mod_cast this
    have hpt : ∀ z : Fin inp.dim → ℤ,
        ‖(if inp.inAffRegion z then (DampedFilter.dampedProd (inp.outerPf : ℝ) cut wtR (evalJ z) : ℂ) *
            (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c else 0) -
         (if inp.inAffRegion z then (DampedFilter.exactProd cut wtR (evalJ z) : ℂ) *
            (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c else 0)‖ ≤
        ((ℓ : ℝ) ^ h * Real.exp (-3 * Real.pi * (inp.outerPf : ℝ) * (h : ℝ))) *
          Real.exp (-Real.pi * inp.potentialR (fun i => (z i : ℝ)) / 2) := by
      intro z
      by_cases haff : inp.inAffRegion z
      · rw [if_pos haff, if_pos haff, ← sub_mul, norm_mul, norm_pow, norm_zpow,
          hζ.norm'_eq_one hm.ne', _root_.one_zpow, one_pow, mul_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, ← hpot_eq]
        exact DampedFilter.alias_pointwise_bound hh hPf1 (Nat.cast_nonneg _) cut wtR hwt_bd (evalJ z)
      · rw [if_neg haff, if_neg haff, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) (Real.exp_pos _).le
    have hsum_diff := (hV.mass_summable.mul_left ((ℓ : ℝ) ^ h * Real.exp (-3 * Real.pi * (inp.outerPf : ℝ) * (h : ℝ)))).of_nonneg_of_le
      (fun _ => norm_nonneg _) hpt
    have hsum_E : Summable fun z : Fin inp.dim → ℤ =>
        if inp.inAffRegion z then (DampedFilter.exactProd cut wtR (evalJ z) : ℂ) *
          (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c else 0 := by
      apply summable_of_ne_finset_zero (s := targetBox inp.dim inp.boundC)
      intro z hz
      by_cases haff : inp.inAffRegion z
      · rw [if_pos haff]
        have hnotq : ¬ inp.inQuadRegion z := fun hq => hz ((mem_targetBox_iff _ _ _).mpr (hV.quad_box z hq))
        unfold NodeInput.inQuadRegion at hnotq; push Not at hnotq
        obtain ⟨t, ht, hbad⟩ := hnotq
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ht
        have h0 : DampedFilter.exactProd cut wtR (evalJ z) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨idx, hidx⟩)
          unfold DampedFilter.exactAxis
          have hnn := hJ_nn z ⟨idx, hidx⟩
          have hgt := hbad hnn
          exact if_neg (by dsimp only [evalJ, cut]; omega)
        simp [h0]
      · simp [haff]
    have hsum_D : Summable fun z : Fin inp.dim → ℤ =>
        if inp.inAffRegion z then (DampedFilter.dampedProd (inp.outerPf : ℝ) cut wtR (evalJ z) : ℂ) *
          (ζ ^ innerTotalExpZ inp ℓ alphas z) ^ c else 0 := by
      have hadd := hsum_diff.of_norm.add hsum_E
      exact hadd.congr fun z => sub_add_cancel _ _
    rw [← hsum_D.tsum_sub hsum_E]
    have hnorm1 := (norm_tsum_le_tsum_norm hsum_diff).trans
      (hsum_diff.tsum_le_tsum hpt (hV.mass_summable.mul_left _))
    rw [tsum_mul_left] at hnorm1
    have hnorm := hnorm1.trans (mul_le_mul_of_nonneg_left hV.mass_bound
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le))
    refine hnorm.trans ?_
    have hℓ_pow : (ℓ : ℝ) ^ h ≤ (2 : ℝ) ^ (h * (inp.primeSearchLimit + 1).size) := by
      rw [mul_comm h, pow_mul]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ h
      have : ℓ < 2 ^ (inp.primeSearchLimit + 1).size :=
        (by omega : ℓ < inp.primeSearchLimit + 1).trans (Nat.lt_size_self _)
      exact_mod_cast this.le
    have hB_le : (inp.massBoundB : ℝ) ≤ (2 : ℝ) ^ inp.massBits := by
      exact_mod_cast (Nat.lt_size_self inp.massBoundB).le
    have h2Pf_nn : (0 : ℝ) ≤ (2 : ℝ) ^ inp.outerPf := by positivity
    have hexp_le : Real.exp (-3 * Real.pi * (inp.outerPf : ℝ) * (h : ℝ)) ≤
        1 / (2 : ℝ) ^ inp.outerPf := by
      rw [one_div, ← Real.exp_log (x := (2 : ℝ) ^ inp.outerPf) (by positivity), ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h2 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have h3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hpos : (inp.outerPf : ℝ) * Real.log 2 ≤ 3 * Real.pi * (inp.outerPf : ℝ) * (h : ℝ) := by
        have h3h : (1 : ℝ) ≤ 3 * Real.pi * (h : ℝ) := by nlinarith only [h2, h3]
        have hpf : (0 : ℝ) ≤ (inp.outerPf : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, h3h, hpf]
      linarith only [hpos]
    calc (ℓ : ℝ) ^ h * Real.exp (-3 * Real.pi * (inp.outerPf : ℝ) * (h : ℝ)) * (inp.massBoundB : ℝ)
        ≤ (2 : ℝ) ^ (h * (inp.primeSearchLimit + 1).size) * (1 / (2 : ℝ) ^ inp.outerPf) * (2 : ℝ) ^ inp.massBits := by
          exact mul_le_mul
            (mul_le_mul hℓ_pow hexp_le (Real.exp_pos _).le (pow_nonneg (by norm_num) _))
            hB_le (Nat.cast_nonneg _)
            (mul_nonneg (pow_nonneg (by norm_num) _) (div_nonneg zero_le_one h2Pf_nn))
      _ ≤ 1 / (2 : ℝ) ^ (inp.outerP0 + 10) := by
          rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
            ← pow_add, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by dsimp only [h]; unfold NodeInput.outerPf; omega)
  -- 3. Bound inner frequency approximation error `‖∑ b, C_hat b * S_hat c b - D_ex c‖`!
  have hNf_le : (Fintype.card (∀ j : Fin h, Fin (DampedFilter.period h cut j)) : ℝ) ≤
      (2 : ℝ) ^ inp.outerLogNf := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    have hlist : (∏ j : Fin h, DampedFilter.period h cut j) ≤ 2 ^ inp.outerLogNf := by
      unfold NodeInput.outerLogNf
      have heq : (∏ j : Fin h, DampedFilter.period h cut j) =
          (inp.quadTables.map fun t => 8 * h * (t.cutoff + 1)).prod := by
        have h1 : (inp.quadTables.map fun t => 8 * h * (t.cutoff + 1)) =
            List.ofFn fun j : Fin h => DampedFilter.period h cut j := by
          refine List.ext_getElem (by simp [h]) fun k h1 h2 => by simp [DampedFilter.period, cut, h]
        rw [h1, List.prod_ofFn]
      rw [heq]
      suffices ∀ ts : List QuadTableData,
          (ts.map fun t => 8 * h * (t.cutoff + 1)).prod ≤
            2 ^ (ts.map fun t => (8 * h * (t.cutoff + 1)).size).sum from this _
      intro ts
      induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
        exact Nat.mul_le_mul (Nat.lt_size_self _).le ih
    exact_mod_cast hlist
  have hC_bd : ∀ b, ‖C_ex b‖ ≤ (2 : ℝ) ^ inp.outerLogWf := by
    intro b
    unfold C_ex DampedFilter.prodCoeff
    rw [norm_prod]
    have h1 : ∏ j : Fin h, ‖DampedFilter.axisCoeff (inp.outerPf : ℝ) (DampedFilter.period h cut j) (cut j) (wtR j) (b j)‖ ≤
        ∏ j : Fin h, ((cut j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * inp.outerPf) * (ℓ : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      have hLpos := DampedFilter.period_pos hh cut j
      have hn := DampedFilter.norm_axisCoeff_le hLpos (Nat.cast_nonneg inp.outerPf) (wtR j) (hwt_bd j) (b j)
      have hL1 : (1 : ℝ) ≤ (DampedFilter.period h cut j : ℝ) := by exact_mod_cast hLpos
      have hexp := DampedFilter.exp_pi_le_two_pow_five (Nat.cast_nonneg (α := ℝ) inp.outerPf)
      rw [show (5 : ℝ) * (inp.outerPf : ℝ) = ((5 * inp.outerPf : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast] at hexp
      exact hn.trans ((div_le_self (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (Nat.cast_nonneg _)) hL1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    refine h1.trans ?_
    have h2 : (∏ j : Fin h, ((cut j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (5 * inp.outerPf) * (ℓ : ℝ)) ≤
        ∏ j : Fin h, (2 : ℝ) ^ ((cut j + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size) := by
      refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)) fun j _ => ?_
      rw [pow_add, pow_add]
      have hc1 : ((cut j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (cut j + 1).size := by exact_mod_cast (Nat.lt_size_self _).le
      have hℓ1 : (ℓ : ℝ) ≤ (2 : ℝ) ^ (inp.primeSearchLimit + 1).size := by
        exact_mod_cast ((by omega : ℓ < inp.primeSearchLimit + 1).trans (Nat.lt_size_self _)).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc1 (pow_nonneg (by norm_num) _)) hℓ1 (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
    refine h2.trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum_eq : (∑ j : Fin h, ((cut j + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size)) =
        inp.outerLogWf := by
      unfold NodeInput.outerLogWf
      have hlist : (inp.quadTables.map fun t => (t.cutoff + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size) =
          List.ofFn fun j : Fin h => (cut j + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size := by
        refine List.ext_getElem (by simp [h]) fun k h1 h2 => by simp [cut]
      dsimp only
      rw [hlist, List.sum_ofFn]
    rw [hsum_eq]
  have hS_bd : ∀ c b, ‖S_ex c b‖ ≤ (2 : ℝ) ^ inp.massBits := fun c b => by
    unfold S_ex
    have hle : ∀ z : Fin inp.dim → ℤ,
        ‖if inp.inAffRegion z then
          ECIdentity.HalfGrid.packet
            (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
            (quadPhase (innerPhaseMat inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val))
              (innerPhaseLin inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val))
              (innerPhaseConst inp ℓ c alphas (List.ofFn fun j : Fin h => (b j).val)) z)
        else 0‖ ≤
        Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
          (fun r => (z r : ℝ))) := fun z => by
      split_ifs
      · rw [ECIdentity.HalfGrid.packet_norm]
      · rw [norm_zero]; exact (Real.exp_pos _).le
    have hsum := hGsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hle hGsum).trans hGmass)
  have hFreq_err : ∀ c < ℓ - 1, ‖(∑ b, C_hat b * S_hat c b) - D_ex c‖ ≤
      1 / (2 : ℝ) ^ (inp.outerP0 + 10) := by
    intro c hc
    have hWf : (∑ b : (∀ j : Fin h, Fin (DampedFilter.period h cut j)), ‖C_ex b‖) ≤
        (2 : ℝ) ^ (inp.outerLogNf + inp.outerLogWf) := by
      calc ∑ b, ‖C_ex b‖ ≤ ∑ _b, (2 : ℝ) ^ inp.outerLogWf := Finset.sum_le_sum fun b _ => hC_bd b
        _ = (Fintype.card (∀ j : Fin h, Fin (DampedFilter.period h cut j)) : ℝ) * (2 : ℝ) ^ inp.outerLogWf := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ inp.outerLogNf * (2 : ℝ) ^ inp.outerLogWf :=
            mul_le_mul_of_nonneg_right hNf_le (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (inp.outerLogNf + inp.outerLogWf) := (pow_add _ _ _).symm
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ inp.windowPrecM := by positivity
    have hsp := DampedFilter.sum_product_approx_error Finset.univ C_ex C_hat (S_ex c) (S_hat c)
      (div_nonneg zero_le_one h2M_pos.le)
      (fun b _ => hC b) (fun b _ => hS c hc b) (fun b _ => hS_bd c b) hWf
    refine hsp.trans ?_
    rw [Finset.card_univ]
    have hη1 : (1 : ℝ) / (2 : ℝ) ^ inp.windowPrecM ≤ (2 : ℝ) ^ inp.massBits :=
      (div_le_one h2M_pos).mpr (one_le_pow₀ (by norm_num)) |>.trans (one_le_pow₀ (by norm_num))
    have hbr : (Fintype.card (∀ j : Fin h, Fin (DampedFilter.period h cut j)) : ℝ) *
          ((2 : ℝ) ^ inp.massBits + 1 / (2 : ℝ) ^ inp.windowPrecM) +
          (2 : ℝ) ^ (inp.outerLogNf + inp.outerLogWf) ≤
        (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf + 2) := by
      have h1 : (Fintype.card (∀ j : Fin h, Fin (DampedFilter.period h cut j)) : ℝ) *
          ((2 : ℝ) ^ inp.massBits + 1 / (2 : ℝ) ^ inp.windowPrecM) ≤
          (2 : ℝ) ^ inp.outerLogNf * (2 * (2 : ℝ) ^ inp.massBits) :=
        mul_le_mul hNf_le (by linarith only [hη1]) (add_nonneg (pow_nonneg (by norm_num) _) (div_nonneg zero_le_one h2M_pos.le)) (pow_nonneg (by norm_num) _)
      have h2 : (2 : ℝ) ^ inp.outerLogNf * (2 * (2 : ℝ) ^ inp.massBits) ≤
          2 * (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) := by
        rw [show (2 : ℝ) ^ inp.outerLogNf * (2 * (2 : ℝ) ^ inp.massBits) =
            2 * (2 : ℝ) ^ (inp.outerLogNf + inp.massBits) by rw [pow_add]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      have h3 : (2 : ℝ) ^ (inp.outerLogNf + inp.outerLogWf) ≤
          (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf + 2) =
          4 * (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) := by
        rw [pow_add]; norm_num; ring
      have h5 : (0 : ℝ) ≤ (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) :=
        pow_nonneg (by norm_num) _
      linarith only [h1, h2, h3, h4, h5]
    calc 1 / (2 : ℝ) ^ inp.windowPrecM * _
        ≤ 1 / (2 : ℝ) ^ inp.windowPrecM * (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf + 2) :=
          mul_le_mul_of_nonneg_left hbr (div_nonneg zero_le_one h2M_pos.le)
      _ ≤ 1 / (2 : ℝ) ^ (inp.outerP0 + 10) := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ h2M_pos (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by unfold NodeInput.windowPrecM; omega)
  -- 4. Combine Fourier average error (`W_hat * ∑ C_hat * S_hat` vs `W_ex * E_ex`)!
  have hAvg_err : ‖(∑ c ∈ Finset.range (ℓ - 1), W_hat c * ∑ b, C_hat b * S_hat c b) / ((ℓ - 1 : ℕ) : ℂ) -
      (S_int : ℂ)‖ ≤ 1 / 16 := by
    rw [← hInv, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < (ℓ - 1 : ℕ))]
    have hterm : ∀ c ∈ Finset.range (ℓ - 1),
        ‖W_hat c * (∑ b, C_hat b * S_hat c b) - W_ex c * E_ex c‖ ≤ 1 / 16 := by
      intro c hc
      have hclt := Finset.mem_range.mp hc
      have hWe_bd : ‖W_ex c‖ ≤ (ℓ : ℝ) ^ 2 :=
        ECIdentity.Fourier.norm_weight hm hζ (Nat.sub_le _ _) (fun j _ => by
          unfold ECIdentity.Fourier.representatives
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (ZMod.val_lt _).le) c
      have hE_bd : ‖E_ex c‖ ≤ (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf + 1) := by
        have hD_bd : ‖D_ex c‖ ≤ (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) := by
          unfold D_ex
          calc ‖∑ b, C_ex b * S_ex c b‖ ≤ ∑ b, ‖C_ex b‖ * ‖S_ex c b‖ :=
                norm_sum_le_of_le _ fun b _ => by rw [norm_mul]
            _ ≤ ∑ _b, ((2 : ℝ) ^ inp.outerLogWf * (2 : ℝ) ^ inp.massBits) :=
                Finset.sum_le_sum fun b _ => mul_le_mul (hC_bd b) (hS_bd c b) (norm_nonneg _) (pow_nonneg (by norm_num) _)
            _ = (Fintype.card _ : ℝ) * ((2 : ℝ) ^ inp.outerLogWf * (2 : ℝ) ^ inp.massBits) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ inp.outerLogNf * ((2 : ℝ) ^ inp.outerLogWf * (2 : ℝ) ^ inp.massBits) :=
                mul_le_mul_of_nonneg_right hNf_le (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
            _ = (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) := by
                rw [pow_add, pow_add]; ring
        have h1 := norm_sub_norm_le (E_ex c) (D_ex c)
        rw [norm_sub_rev] at h1
        have h2 := hAlias c hclt
        have h3 : 1 / (2 : ℝ) ^ (inp.outerP0 + 10) ≤ (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf) :=
          (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)) |>.trans (one_le_pow₀ (by norm_num))
        rw [pow_succ]; linarith only [h1, h2, h3, hD_bd]
      have htot_S : ‖(∑ b, C_hat b * S_hat c b) - E_ex c‖ ≤ 1 / (2 : ℝ) ^ (inp.outerP0 + 9) := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (∑ b, C_hat b * S_hat c b) (D_ex c) (E_ex c)
        have hadd : 1 / (2 : ℝ) ^ (inp.outerP0 + 10) + 1 / (2 : ℝ) ^ (inp.outerP0 + 10) =
            1 / (2 : ℝ) ^ (inp.outerP0 + 9) := by
          rw [show inp.outerP0 + 10 = (inp.outerP0 + 9) + 1 by omega, pow_succ]
          have hne : (2 : ℝ) ^ (inp.outerP0 + 9) ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith only [htri, hadd, hFreq_err c hclt, hAlias c hclt]
      have hsplit : W_hat c * (∑ b, C_hat b * S_hat c b) - W_ex c * E_ex c =
          (W_hat c - W_ex c) * E_ex c +
          (W_hat c - W_ex c) * ((∑ b, C_hat b * S_hat c b) - E_ex c) +
          W_ex c * ((∑ b, C_hat b * S_hat c b) - E_ex c) := by ring
      rw [hsplit]
      have hℓ2 : (ℓ : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (inp.primeSearchLimit + 1).size) := by
        rw [mul_comm 2, pow_mul]
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
        exact_mod_cast ((by omega : ℓ < inp.primeSearchLimit + 1).trans (Nat.lt_size_self _)).le
      have h2M_pos' : (0 : ℝ) < (2 : ℝ) ^ inp.windowPrecM := by positivity
      have h2P9_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (inp.outerP0 + 9) := by positivity
      have ht1 : ‖W_hat c - W_ex c‖ * ‖E_ex c‖ ≤ 1 / 64 := by
        calc ‖W_hat c - W_ex c‖ * ‖E_ex c‖
            ≤ (1 / (2 : ℝ) ^ inp.windowPrecM) * (2 : ℝ) ^ (inp.outerLogNf + inp.massBits + inp.outerLogWf + 1) :=
              mul_le_mul (hW c hclt) hE_bd (norm_nonneg _) (div_nonneg zero_le_one h2M_pos'.le)
          _ ≤ 1 / 64 := by
              rw [one_div_mul_eq_div, div_le_div_iff₀ h2M_pos' (by norm_num)]
              have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
              rw [h64, one_mul, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by unfold NodeInput.windowPrecM; omega)
      have ht2 : ‖W_hat c - W_ex c‖ * ‖(∑ b, C_hat b * S_hat c b) - E_ex c‖ ≤ 1 / 64 := by
        have h1 : 1 / (2 : ℝ) ^ inp.windowPrecM ≤ 1 / 8 := by
          rw [div_le_div_iff₀ h2M_pos' (by norm_num), one_mul, one_mul]
          have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [this]; exact pow_le_pow_right₀ (by norm_num) (by unfold NodeInput.windowPrecM; omega)
        have h2 : 1 / (2 : ℝ) ^ (inp.outerP0 + 9) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
          have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [this]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc ‖W_hat c - W_ex c‖ * ‖(∑ b, C_hat b * S_hat c b) - E_ex c‖
            ≤ (1 / (2 : ℝ) ^ inp.windowPrecM) * (1 / (2 : ℝ) ^ (inp.outerP0 + 9)) :=
              mul_le_mul (hW c hclt) htot_S (norm_nonneg _) (div_nonneg zero_le_one h2M_pos'.le)
          _ ≤ (1 / 8) * (1 / 8) := mul_le_mul h1 h2 (div_nonneg zero_le_one h2P9_nn) (by norm_num)
          _ = 1 / 64 := by norm_num
      have ht3 : ‖W_ex c‖ * ‖(∑ b, C_hat b * S_hat c b) - E_ex c‖ ≤ 1 / 32 := by
        calc ‖W_ex c‖ * ‖(∑ b, C_hat b * S_hat c b) - E_ex c‖
            ≤ (2 : ℝ) ^ (2 * (inp.primeSearchLimit + 1).size) * (1 / (2 : ℝ) ^ (inp.outerP0 + 9)) :=
              mul_le_mul (hWe_bd.trans hℓ2) htot_S (norm_nonneg _) (pow_nonneg (by norm_num) _)
          _ ≤ 1 / 32 := by
              rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
              have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
              rw [this, ← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (by unfold NodeInput.outerP0; omega)
      have htri := (norm_add_le
        ((W_hat c - W_ex c) * E_ex c + (W_hat c - W_ex c) * ((∑ b, C_hat b * S_hat c b) - E_ex c))
        (W_ex c * ((∑ b, C_hat b * S_hat c b) - E_ex c))).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [norm_mul, norm_mul, norm_mul] at htri
      linarith only [htri, ht1, ht2, ht3]
    calc ‖∑ c ∈ Finset.range (ℓ - 1), (W_hat c * (∑ b, C_hat b * S_hat c b) - W_ex c * E_ex c)‖
        ≤ ∑ _c ∈ Finset.range (ℓ - 1), (1 / 16 : ℝ) := norm_sum_le_of_le _ hterm
      _ = 1 / 16 * ((ℓ - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have htri := norm_sub_le_norm_sub_add_norm_sub finalAvg
    ((∑ c ∈ Finset.range (ℓ - 1), W_hat c * ∑ b, C_hat b * S_hat c b) / ((ℓ - 1 : ℕ) : ℂ)) (S_int : ℂ)
  linarith only [htri, hAvg, hAvg_err]

end InnerFourierDamp

end Sqrt12.InnerMath

#print axioms Sqrt12.InnerMath.auxPrimes_prod_gt
#print axioms Sqrt12.InnerMath.findPrimRoot_spec
#print axioms Sqrt12.InnerMath.dlogMod_spec
#print axioms Sqrt12.InnerMath.lagrangePolyMod_spec
#print axioms Sqrt12.InnerMath.crtMerge_spec
#print axioms Sqrt12.InnerMath.P.auxPrimes
#print axioms Sqrt12.InnerMath.P.lagrangePolyMod
#print axioms Sqrt12.InnerMath.P.crtMerge
#print axioms Sqrt12.InnerMath.innerGauss_valid
#print axioms Sqrt12.InnerMath.innerPhase_eval_eq
#print axioms Sqrt12.InnerMath.innerEvalAtX_exact
