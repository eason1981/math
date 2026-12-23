import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxRecDepth 8000

/-!
# Complete theta sums, duplication, and half characteristics

This file checks the analytic identities and local error inequalities used
in Appendix A. The lattice, bit vectors and real vectors have type
`Fin d → ℤ`, `Fin d → Fin 2` and `Fin d → ℝ`, respectively. The period array
τ is complex. A lattice point x contributes
`exp(2πi ((x-a)ᵀτ(x-a)/2 + wᵀ(x-a)))`, as proved in `term_convention`.
Both a and w are real vectors.

* `pairEquiv` and `cosetEquiv` are actual bijections on the full integer
  lattices. `duplication` and `walsh` assume absolute convergence at the
  parent centers. `PositiveImag.absolute` proves this premise from
  vᵀ(Im τ)v > 0 for each nonzero real v. `PositiveImag.duplication` and
  `PositiveImag.walsh` thus require just this positivity.
* `inverse_walsh`, `translate` and `T_translate` fix the signs of the three
  phases. The forward transform uses +(ν-a)ᵀη/2, the inverse +(a-ν)ᵀη/2.
  An integral frequency translation l contributes -lᵀa.
* `T τ a w p` includes the positive exponential normalization relative to
  the integral point p. A proof of `Nearest τ a p` certifies the desired
  normalization. `nearest_exists` proves existence, and `T_nearest_equal`
  proves independence from ties. `peak` is the maximum absolute value
  over the half-frequency shifts, as certified by `peak_upper` and
  `peak_attained`.
* `Separated` means every nonzero integral vector has squared length
  at least 1/2 for Im τ. Under positivity and separation, `half_mass_bound`,
  `T_upper_bound` and `peak_lower` prove the explicit bounds with A₀ and
  L₁. An alternative proof of the mass bound uses a parity injection
  (`mass_per_coset`) and dyadic iteration. `nonvanishing` quantifies
  the existence of a large component for every center and frequency.
* `normalized_duplication`, `normalized_walsh` and `normalized_factors`
  give the normalized formulas with correction factors of modulus at
  most one. `InTable.read`, `same_center_tables`, `adjacent_center_tables`
  and `walsh_table` specify the required table offsets.
* `terminal_error` bounds the absolute truncation error for one closest
  point per parity coset. `terminal_with_roundoff` adds a specified
  absolute error for each retained summand. `root_sign`, `square_start`,
  `pivot_from_squares`, `pivot_from_rough_values` and `recovery_path`
  concern selection and propagation of approximate entries. The
  hypotheses on supplied errors are explicit.

The stability statements are inequalities on exact real and complex numbers.
Construction of approximations, integer lattice algorithms, bit costs and
the recursive evaluator itself are outside the scope of this file.
-/

noncomputable section

namespace BinaryEC.Duplication

open Finset
open scoped BigOperators Real

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Bits (d : ℕ) := Fin d → Fin 2
abbrev Period (d : ℕ) := Fin d → Fin d → ℂ

variable {d : ℕ}

def parity (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

def intBits (ν : Bits d) : Lattice d := fun i => (ν i).val

def embed (x : Lattice d) : Vec d := fun i => (x i : ℝ)

def bits (ν : Bits d) : Vec d := embed (intBits ν)

def half (x : Vec d) : Vec d := fun i => x i / 2

def twice (x : Vec d) : Vec d := fun i => 2 * x i

def scale (s : ℂ) (τ : Period d) : Period d := fun i j => s * τ i j

def dot (w v : Vec d) : ℝ := ∑ i, w i * v i

def q (τ : Period d) (v : Vec d) : ℂ :=
  ∑ i, ∑ j, τ i j * (v i : ℂ) * (v j : ℂ) / 2

def wave (s : ℝ) : ℂ := Complex.exp ((↑(2 * π * s : ℝ) : ℂ) * Complex.I)

def base (τ : Period d) (v : Vec d) : ℂ :=
  Complex.exp (2 * (π : ℂ) * Complex.I * q τ v)

def term (τ : Period d) (a w : Vec d) (x : Lattice d) : ℂ :=
  base τ (embed x - a) * wave (dot w (embed x - a))

def theta (τ : Period d) (a w : Vec d) : ℂ := ∑' x, term τ a w x

def Absolute (τ : Period d) (a : Vec d) : Prop :=
  Summable (fun x : Lattice d => ‖base τ (embed x - a)‖)

theorem wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_int (m : ℤ) : wave (m : ℝ) = 1 := by
  unfold wave
  rw [show (↑(2 * π * (m : ℝ) : ℝ) : ℂ) * Complex.I =
    (m : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem wave_half : wave (1/2) = -1 := by
  unfold wave
  rw [show (2 * π * (1/2) : ℝ) = π by ring,Complex.exp_pi_mul_I]

theorem wave_neg_half : wave (-1/2) = -1 := by
  rw [show (-1/2 : ℝ) = ((-1:ℤ):ℝ) + 1/2 by push_cast; ring,
    wave_add,wave_int,wave_half,one_mul]

theorem wave_norm (s : ℝ) : ‖wave s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  unfold wave
  rw [mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem Absolute.terms {τ : Period d} {a : Vec d} (h : Absolute τ a) (w : Vec d) :
    Summable (fun x => ‖term τ a w x‖) := by
  simp only [term,norm_mul,wave_norm,mul_one]
  exact h

theorem term_convention (τ : Period d) (a w : Vec d) (x : Lattice d) :
    term τ a w x =
      Complex.exp (2 * (π:ℂ) * Complex.I *
       (q τ (embed x-a) + (dot w (embed x-a) : ℂ))) := by
  rw [term,base,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Exact lattice decompositions -/

def first (ν : Bits d) (u v : Lattice d) : Lattice d := u + v + intBits ν

def second (u v : Lattice d) : Lattice d := u - v

/-- x+y=2u+ν and x-y=2v+ν. Both signs use the same parity bit. -/
def pairEquiv (d : ℕ) :
    (Bits d × Lattice d × Lattice d) ≃ (Lattice d × Lattice d) where
  toFun p := (first p.1 p.2.1 p.2.2, second p.2.1 p.2.2)
  invFun p := (fun i => parity (p.1 i + p.2 i),
               fun i => (p.1 i + p.2 i) / 2,
               fun i => (p.1 i - p.2 i) / 2)
  left_inv := by
    rintro ⟨ν,u,v⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      apply Fin.ext
      simp only [first,second,intBits,parity,Pi.add_apply,Pi.sub_apply]
      omega
    · funext i
      simp only [first,second,intBits,Pi.add_apply,Pi.sub_apply]
      omega
    · funext i
      simp only [first,second,intBits,Pi.add_apply,Pi.sub_apply]
      omega
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · funext i
      simp only [first,intBits,parity,Pi.add_apply]
      omega
    · funext i
      simp only [second,Pi.sub_apply]
      omega

def coset (ν : Bits d) (u : Lattice d) : Lattice d := fun i => 2*u i + intBits ν i

/-- x=2u+ν with u integral. -/
def cosetEquiv (d : ℕ) : (Bits d × Lattice d) ≃ Lattice d where
  toFun p := coset p.1 p.2
  invFun x := (fun i => parity (x i), fun i => x i / 2)
  left_inv := by
    rintro ⟨ν,u⟩
    apply Prod.ext
    · funext i
      apply Fin.ext
      simp only [coset,intBits,parity]
      omega
    · funext i
      simp only [coset,intBits]
      omega
  right_inv := by
    intro x
    funext i
    simp only [coset,intBits,parity]
    omega

theorem first_plus_second (ν : Bits d) (u v : Lattice d) :
    first ν u v + second u v = coset ν u := by
  funext i
  simp only [first,second,coset,Pi.add_apply,Pi.sub_apply]
  ring

theorem first_minus_second (ν : Bits d) (u v : Lattice d) :
    first ν u v - second u v = coset ν v := by
  funext i
  simp only [first,second,coset,Pi.add_apply,Pi.sub_apply]
  ring

/-! ## Duplication -/

theorem centered_first (a b : Vec d) (ν : Bits d) (u v : Lattice d) :
    embed (first ν u v) - a =
      (embed u - half (a+b-bits ν)) + (embed v - half (a-b-bits ν)) := by
  funext i
  simp only [embed,bits,half,first,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

theorem centered_second (a b : Vec d) (ν : Bits d) (u v : Lattice d) :
    embed (second u v) - b =
      (embed u - half (a+b-bits ν)) - (embed v - half (a-b-bits ν)) := by
  funext i
  simp only [embed,bits,half,second,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

theorem q_parallelogram (τ : Period d) (s t : Vec d) :
    q τ (s+t) + q τ (s-t) = q (scale 2 τ) s + q (scale 2 τ) t := by
  unfold q
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [scale,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

theorem dot_parallelogram (w z s t : Vec d) :
    dot w (s+t) + dot z (s-t) = dot (w+z) s + dot (w-z) t := by
  unfold dot
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem base_duplication (τ : Period d) (s t : Vec d) :
    base τ (s+t) * base τ (s-t) = base (scale 2 τ) s * base (scale 2 τ) t := by
  unfold base
  rw [← Complex.exp_add,← Complex.exp_add,← mul_add,← mul_add,q_parallelogram]

/-- Pointwise identity, with a negative half characteristic in each child center. -/
theorem term_duplication (τ : Period d) (a b w z : Vec d) (ν : Bits d)
    (u v : Lattice d) :
    term τ a w (first ν u v) * term τ b z (second u v) =
      term (scale 2 τ) (half (a+b-bits ν)) (w+z) u *
      term (scale 2 τ) (half (a-b-bits ν)) (w-z) v := by
  unfold term
  rw [centered_first a b ν u v,centered_second a b ν u v, mul_mul_mul_comm,
    base_duplication,← wave_add,dot_parallelogram,wave_add,mul_mul_mul_comm]

/-- Formula (ftdup). Only summability at the two parent centers is required. -/
theorem duplication (τ : Period d) (a b w z : Vec d)
    (ha : Absolute τ a) (hb : Absolute τ b) :
    theta τ a w * theta τ b z =
    ∑ ν : Bits d, theta (scale 2 τ) (half (a+b-bits ν)) (w+z) *
      theta (scale 2 τ) (half (a-b-bits ν)) (w-z) := by
  let f : Lattice d × Lattice d → ℂ := fun p => term τ a w p.1 * term τ b z p.2
  have hf : Summable f := summable_mul_of_summable_norm (ha.terms w) (hb.terms z)
  let g := f ∘ pairEquiv d
  have hg : Summable g := (pairEquiv d).summable_iff.mpr hf
  calc
    _ = ∑' p, f p := tsum_mul_tsum_of_summable_norm (ha.terms w) (hb.terms z)
    _ = ∑' p, g p := ((pairEquiv d).tsum_eq f).symm
    _ = ∑ ν : Bits d, ∑' p : Lattice d × Lattice d, g (ν,p) := by
      rw [hg.tsum_prod,tsum_fintype]
    _ = _ := by
      apply sum_congr rfl
      intro ν _
      have hs : Summable (fun p : Lattice d × Lattice d => g (ν,p)) :=
        hg.comp_injective (i := fun p => (ν,p)) (by intro p q h; exact (Prod.mk.inj h).2)
      rw [hs.tsum_prod]
      change (∑' u, ∑' v, term τ a w (first ν u v) * term τ b z (second u v)) = _
      simp only [term_duplication,tsum_mul_left,tsum_mul_right]
      rfl

/-! ## Walsh decomposition and integral shifts -/

def intDot (x y : Lattice d) : ℤ := ∑ i, x i * y i

theorem intDot_real (x y : Lattice d) :
    (intDot x y : ℝ) = dot (embed x) (embed y) := by
  unfold intDot dot embed
  push_cast
  rfl

theorem coset_center (a : Vec d) (ν : Bits d) (u : Lattice d) :
    embed (coset ν u) - a = twice (embed u - half (a-bits ν)) := by
  funext i
  simp only [embed,bits,coset,twice,half,Pi.sub_apply]
  push_cast
  ring

theorem q_twice (τ : Period d) (s : Vec d) : q τ (twice s) = q (scale 4 τ) s := by
  unfold q
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [twice,scale]
  push_cast
  ring

theorem dot_walsh (a w : Vec d) (ν η : Bits d) (u : Lattice d) :
    dot (w+half (bits η)) (embed (coset ν u) - a) =
    dot (bits ν-a) (half (bits η)) +
    dot (twice w) (embed u-half (a-bits ν)) + (intDot u (intBits η) : ℝ) := by
  rw [intDot_real,coset_center]
  unfold dot
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply,twice,half,bits]
  ring

/-- The integer dot product disappears, leaving +(ν-a)ᵀη/2 in the phase. -/
theorem term_walsh (τ : Period d) (a w : Vec d) (ν η : Bits d) (u : Lattice d) :
    term τ a (w+half (bits η)) (coset ν u) =
      wave (dot (bits ν-a) (half (bits η))) *
      term (scale 4 τ) (half (a-bits ν)) (twice w) u := by
  unfold term
  rw [dot_walsh a w ν η u,wave_add,wave_add,wave_int,mul_one,
    coset_center,base,q_twice,← base,mul_left_comm]

/-- Formula (ftwalsh), for any frequency and any half characteristic. -/
theorem walsh (τ : Period d) (a w : Vec d) (η : Bits d)
    (ha : Absolute τ a) :
    theta τ a (w+half (bits η)) =
    ∑ ν : Bits d, wave (dot (bits ν-a) (half (bits η))) *
      theta (scale 4 τ) (half (a-bits ν)) (twice w) := by
  let f := term τ a (w+half (bits η))
  have hf : Summable f := (ha.terms _).of_norm
  have hg : Summable (f ∘ cosetEquiv d) := (cosetEquiv d).summable_iff.mpr hf
  calc
    _ = ∑' p, (f ∘ cosetEquiv d) p := ((cosetEquiv d).tsum_eq f).symm
    _ = ∑ ν : Bits d, ∑' u : Lattice d, f (coset ν u) := by
      rw [hg.tsum_prod,tsum_fintype]
      rfl
    _ = _ := by
      apply sum_congr rfl
      intro ν _
      simp only [f,term_walsh,tsum_mul_left]
      rfl

theorem translated_center (a : Vec d) (x k : Lattice d) :
    embed (x+k) - (a + embed k) = embed x - a := by
  funext i
  simp only [embed,Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

theorem term_translate (τ : Period d) (a w : Vec d) (k l x : Lattice d) :
    term τ (a + embed k) (w + embed l) (x+k) =
    wave (-dot (embed l) a) * term τ a w x := by
  have hd : dot (w + embed l) (embed x-a) =
      -dot (embed l) a + dot w (embed x-a) + (intDot l x : ℝ) := by
    rw [intDot_real]
    unfold dot
    rw [← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  unfold term
  rw [translated_center,hd,wave_add,wave_add,wave_int,mul_one,mul_left_comm]

/-- Translating center and frequency by lattice vectors gives a negative
frequency-center phase. The integer translation itself has no residual phase. -/
theorem translate (τ : Period d) (a w : Vec d) (k l : Lattice d) :
    theta τ (a + embed k) (w + embed l) =
    wave (-dot (embed l) a) * theta τ a w := by
  unfold theta
  rw [← (Equiv.addRight k).tsum_eq]
  change (∑' x, term τ (a+embed k) (w+embed l) (x+k)) = _
  simp only [term_translate,tsum_mul_left]

theorem translate_norm (τ : Period d) (a w : Vec d) (k l : Lattice d) :
    ‖theta τ (a+embed k) (w+embed l)‖ = ‖theta τ a w‖ := by
  rw [translate,norm_mul,wave_norm,one_mul]

/-! ## Exact inverse Walsh formula and the child norm bound -/

def walshBit (α β e : Fin 2) : ℂ :=
  wave (((α.val:ℝ) - β.val) * ((e.val : ℝ) / 2))

theorem walshBit_zero {α β : Fin 2} (h : α ≠ β) :
    ∑ e, walshBit α β e = 0 := by
  rw [Fin.sum_univ_two]
  have hc : α.val = 0 ∧ β.val = 1 ∨ α.val = 1 ∧ β.val = 0 := by omega
  rcases hc with h' | h'
  · simp only [walshBit,h'.1,h'.2,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
      zero_sub,zero_div,mul_zero,wave_zero]
    rw [show (-1:ℝ)*(1/2) = -1/2 by ring,wave_neg_half,add_neg_cancel]
  · simp only [walshBit,h'.1,h'.2,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,
      sub_zero,zero_div,mul_zero,wave_zero,one_mul,wave_half,add_neg_cancel]

theorem wave_walsh_product (ν μ η : Bits d) :
    wave (dot (bits ν-bits μ) (half (bits η))) =
      ∏ i, walshBit (ν i) (μ i) (η i) := by
  rw [dot,wave_sum]
  apply prod_congr rfl
  intro i _
  simp only [walshBit,bits,embed,intBits,Pi.sub_apply,half,Int.cast_natCast]

theorem walsh_orthogonal (ν μ : Bits d) :
    ∑ η : Bits d, wave (dot (bits ν-bits μ) (half (bits η))) =
      if μ=ν then (2:ℂ)^d else 0 := by
  by_cases he : μ=ν
  · subst μ
    simp [dot,wave_zero,Bits]
  · rw [if_neg he]
    have hh : ∃ i, ν i ≠ μ i := by
      by_contra h
      apply he
      funext i
      exact (not_not.mp (fun h' => h ⟨i,h'⟩)).symm
    obtain ⟨i,hi⟩ := hh
    let f := fun (k : Fin d) (e : Fin 2) => walshBit (ν k) (μ k) e
    simp_rw [wave_walsh_product]
    rw [← Fintype.prod_sum f]
    exact Finset.prod_eq_zero (mem_univ i) (walshBit_zero hi)

theorem inverse_phase (a : Vec d) (ν μ η : Bits d) :
    wave (dot (a-bits μ) (half (bits η))) *
      wave (dot (bits ν-a) (half (bits η))) =
      wave (dot (bits ν-bits μ) (half (bits η))) := by
  rw [← wave_add]
  congr 1
  unfold dot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

/-- Unnormalized inverse transform. The inverse uses +(a-μ)ᵀη/2. -/
theorem inverse_walsh (τ : Period d) (a w : Vec d) (μ : Bits d)
    (ha : Absolute τ a) :
    ∑ η : Bits d, wave (dot (a-bits μ) (half (bits η))) *
      theta τ a (w+half (bits η)) =
    (2:ℂ)^d * theta (scale 4 τ) (half (a-bits μ)) (twice w) := by
  simp_rw [fun η => walsh τ a w η ha,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,inverse_phase,← sum_mul,walsh_orthogonal,ite_mul,zero_mul]
  exact Fintype.sum_ite_eq μ
    (fun ν => (2:ℂ)^d * theta (scale 4 τ) (half (a-bits ν)) (twice w))

theorem walsh_bound (τ : Period d) (a w : Vec d) (μ : Bits d)
    (ha : Absolute τ a) {L : ℝ} (hL : ∀ η : Bits d, ‖theta τ a (w+half (bits η))‖ ≤ L) :
    ‖theta (scale 4 τ) (half (a-bits μ)) (twice w)‖ ≤ L := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
  calc
    _ = ‖(2:ℂ)^d * theta (scale 4 τ) (half (a-bits μ)) (twice w)‖ := by
      rw [norm_mul,norm_pow]
      norm_num
    _ ≤ ∑ _η : Bits d, L := by
      rw [← inverse_walsh τ a w μ ha]
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro η _
      rw [norm_mul,wave_norm,one_mul]
      exact hL η
    _ = _ := by simp [Bits]

/-! ## From the two identities to the propagation inequality -/

theorem embed_zero : embed (0 : Lattice d) = 0 := by funext i; simp [embed]

theorem bits_zero : bits (0 : Bits d) = 0 := by funext i; simp [bits,embed,intBits]

theorem half_zero : half (0 : Vec d) = 0 := by funext i; simp [half]

theorem scale_four (τ : Period d) : scale 2 (scale 2 τ) = scale 4 τ := by
  funext i j
  simp only [scale]
  ring

theorem half_add_self (a : Vec d) : half a + half a = a := by
  funext i
  simp only [half,Pi.add_apply]
  ring

theorem shift_add_self (w : Vec d) (η : Bits d) :
    (w+half (bits η)) + (w+half (bits η)) = twice w + embed (intBits η) := by
  funext i
  simp only [Pi.add_apply,twice,half,bits]
  ring

theorem embed_shift_norm (τ : Period d) (a w : Vec d) (l : Lattice d) :
    ‖theta τ a (w+embed l)‖ = ‖theta τ a w‖ := by
  simpa only [embed_zero,add_zero] using translate_norm τ a w 0 l

theorem Absolute.half_center {τ : Period d} {a : Vec d} (ha : Absolute τ a)
    (h₀ : Absolute τ 0) : Absolute (scale 2 τ) (half a) := by
  have h := Summable.mul_norm (ha.terms 0) (h₀.terms 0)
  let inc : Lattice d → Lattice d × Lattice d :=
    fun u => (first 0 u 0,second u 0)
  have hin : Function.Injective inc := by
    intro u v he
    have h' := (Prod.mk.inj he).2
    simpa only [second,sub_zero] using h'
  have hs := h.comp_injective hin
  have hn : ‖base (scale 2 τ) (embed 0 - half a)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  apply (summable_mul_right_iff hn).mp
  apply hs.congr
  intro u
  simp only [Function.comp_apply,inc,term_duplication]
  simp only [bits_zero,sub_zero,add_zero,
    term,norm_mul,wave_norm,mul_one]

/-- The integral Gaussian mass at zero. In the notation of the appendix
this is C(Im τ). -/
def mass (τ : Period d) : ℝ := ∑' x : Lattice d, ‖base τ (embed x)‖

theorem mass_eq_cosets (τ : Period d) (h₀ : Absolute τ 0) :
    mass τ = ∑ ν : Bits d, ∑' u : Lattice d,
      ‖base (scale 4 τ) (embed u - half (0-bits ν))‖ := by
  let f := fun x : Lattice d => ‖base τ (embed x)‖
  have hf : Summable f := by
    simpa only [Absolute,sub_zero] using h₀
  have hg := (cosetEquiv d).summable_iff.mpr hf
  calc
    _ = ∑' p, (f ∘ cosetEquiv d) p := ((cosetEquiv d).tsum_eq f).symm
    _ = ∑ ν : Bits d, ∑' u : Lattice d, f (coset ν u) := by
      rw [hg.tsum_prod,tsum_fintype]
      rfl
    _ = _ := by
      apply sum_congr rfl
      intro ν _
      apply tsum_congr
      intro u
      have hc := coset_center 0 ν u
      rw [sub_zero] at hc
      rw [show f (coset ν u) = ‖base τ (embed (coset ν u))‖ by rfl,hc,base,q_twice,← base]

theorem Absolute.walsh_child {τ : Period d} {a : Vec d} (ha : Absolute τ a)
    (ν : Bits d) : Absolute (scale 4 τ) (half (a-bits ν)) := by
  have hi : Function.Injective (coset ν) := by
    intro u v h
    funext i
    have hr := congrFun h i
    simp only [coset] at hr
    omega
  apply (ha.comp_injective hi).congr
  intro u
  simp only [Function.comp_apply,coset_center,base,q_twice]

theorem coset_theta_bound (τ : Period d) (h₀ : Absolute τ 0) :
    ∑ ν : Bits d, ‖theta (scale 4 τ) (half (0-bits ν)) 0‖ ≤ mass τ := by
  rw [mass_eq_cosets τ h₀]
  apply sum_le_sum
  intro ν _
  have h := norm_tsum_le_tsum_norm ((h₀.walsh_child ν).terms 0)
  simp only [term,norm_mul,wave_norm,mul_one] at h
  exact h

/-- The unnormalized form of (ftprop). -/
theorem doubling_bound (τ : Period d) (a w : Vec d) (η : Bits d)
    (ha : Absolute τ a) (h₀ : Absolute τ 0) {L : ℝ}
    (hL : ∀ μ : Bits d, ‖theta τ a (w+half (bits μ))‖ ≤ L) :
    ‖theta (scale 2 τ) (half a) (w+half (bits η))‖^2 ≤ mass τ * L := by
  have h₂ := ha.half_center h₀
  have hp : 0 ≤ L := le_trans (norm_nonneg _) (hL 0)
  rw [pow_two,← norm_mul,duplication _ _ _ _ _ h₂ h₂,scale_four,half_add_self,
    shift_add_self,sub_self,sub_self]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ (∑ ν : Bits d, ‖theta (scale 4 τ) (half (0-bits ν)) 0‖) * L := by
      rw [sum_mul]
      apply sum_le_sum
      intro ν _
      rw [norm_mul,embed_shift_norm,mul_comm]
      exact mul_le_mul_of_nonneg_left (walsh_bound τ a w ν ha hL) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (coset_theta_bound τ h₀) hp

/-! ## Unpacking the Gaussian norm and its center normalization -/

/-- Squared length for the imaginary part of τ. -/
def sqdist (τ : Period d) (v : Vec d) : ℝ :=
  ∑ i, ∑ j, (τ i j).im * v i * v j

theorem sqdist_eq (τ : Period d) (v : Vec d) : sqdist τ v = 2 * (q τ v).im := by
  unfold sqdist q
  simp only [Complex.im_sum,Complex.div_ofNat_im,Complex.im_mul_ofReal,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem base_norm (τ : Period d) (v : Vec d) :
    ‖base τ v‖ = Real.exp (-π * sqdist τ v) := by
  rw [base,Complex.norm_exp,sqdist_eq]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem mass_gaussian (τ : Period d) :
    mass τ = ∑' x : Lattice d, Real.exp (-π * sqdist τ (embed x)) := by
  simp only [mass,base_norm]

theorem sqdist_neg (τ : Period d) (v : Vec d) : sqdist τ (-v) = sqdist τ v := by
  simp [sqdist]

theorem sqdist_scale (τ : Period d) (v : Vec d) (R : ℝ) :
    sqdist (scale R τ) v = R * sqdist τ v := by
  simp only [sqdist,scale,Complex.im_ofReal_mul,mul_sum,mul_assoc]

theorem sqdist_half (τ : Period d) (a : Vec d) :
    2 * sqdist (scale 2 τ) (half a) = sqdist τ a := by
  simp only [sqdist,half,scale,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem centered_sqdist (τ : Period d) (a x : Vec d) :
    sqdist (scale 2 τ) (x-half a) - sqdist (scale 2 τ) (half a) =
      sqdist τ x + (sqdist τ (x-a) - sqdist τ a) := by
  unfold sqdist
  simp only [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [half,scale,Pi.sub_apply,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

/-- 0 is a closest lattice point for a. -/
def AtOrigin (τ : Period d) (a : Vec d) : Prop :=
  ∀ m : Lattice d, sqdist τ a ≤ sqdist τ (embed m-a)

/-- The squared norm cannot be negative on a lattice direction when 0
is a closest point. This also handles the empty dimension. -/
theorem AtOrigin.nonneg {τ : Period d} {a : Vec d} (ha : AtOrigin τ a) (m : Lattice d) :
    0 ≤ sqdist τ (embed m) := by
  have h₁ := ha m
  have h₂ := ha (-m)
  have hn : embed (-m) = -embed m := by funext i; simp [embed]
  rw [hn] at h₂
  have h : sqdist τ (embed m-a) + sqdist τ (-embed m-a) =
      2*sqdist τ (embed m) + 2*sqdist τ a := by
    unfold sqdist
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [Pi.neg_apply,Pi.sub_apply]
    ring
  linarith

theorem AtOrigin.step {τ : Period d} {a : Vec d} (ha : AtOrigin τ a) :
    AtOrigin (scale 2 τ) (half a) := by
  intro m
  rw [← sub_nonneg,centered_sqdist]
  exact add_nonneg (ha.nonneg m) (sub_nonneg.mpr (ha m))

/-- Largest unnormalized absolute value among the half-frequency shifts. -/
def rawPeak (τ : Period d) (a w : Vec d) : ℝ :=
  univ.sup' univ_nonempty (fun η : Bits d => ‖theta τ a (w+half (bits η))‖)

theorem rawPeak_le_iff (τ : Period d) (a w : Vec d) (L : ℝ) :
    rawPeak τ a w ≤ L ↔ ∀ η : Bits d, ‖theta τ a (w+half (bits η))‖ ≤ L := by
  simp only [rawPeak,sup'_le_iff,mem_univ,true_implies]

theorem rawPeak_attained (τ : Period d) (a w : Vec d) :
    ∃ η : Bits d, rawPeak τ a w = ‖theta τ a (w+half (bits η))‖ := by
  obtain ⟨η,_,h⟩ := exists_mem_eq_sup' univ_nonempty
    (fun η : Bits d => ‖theta τ a (w+half (bits η))‖)
  exact ⟨η,h⟩

theorem rawPeak_step (τ : Period d) (a w : Vec d) (ha : Absolute τ a)
    (h₀ : Absolute τ 0) :
    rawPeak (scale 2 τ) (half a) w ^ 2 ≤ mass τ * rawPeak τ a w := by
  obtain ⟨η,hη⟩ := rawPeak_attained (scale 2 τ) (half a) w
  rw [hη]
  exact doubling_bound τ a w η ha h₀ ((rawPeak_le_iff _ _ _ _).mp le_rfl)

/-- Normalization at a closest lattice point p, with its coordinates supplied. -/
def peak (τ : Period d) (a w : Vec d) (p : Lattice d) : ℝ :=
  Real.exp (π * sqdist τ (embed p-a)) * rawPeak τ a w

theorem peak_zero (τ : Period d) (a w : Vec d) :
    peak τ a w 0 = Real.exp (π * sqdist τ a) * rawPeak τ a w := by
  rw [peak,embed_zero,zero_sub,sqdist_neg]

/-- Formula (ftprop) at origin-normalized centers. When the origin is
closest to a, AtOrigin.step certifies that it is also closest to a/2.
The inequality for these explicit weights holds even without that assumption. -/
theorem propagation (τ : Period d) (a w : Vec d) (ha : Absolute τ a)
    (h₀ : Absolute τ 0) :
    peak (scale 2 τ) (half a) w 0 ^ 2 ≤ mass τ * peak τ a w 0 := by
  rw [peak_zero,peak_zero,mul_pow,pow_two (Real.exp _),← Real.exp_add,
    ← mul_add,← two_mul,sqdist_half,mul_left_comm (mass τ)]
  exact mul_le_mul_of_nonneg_left (rawPeak_step τ a w ha h₀) (Real.exp_nonneg _)

/-! ## Absolute convergence from positive definiteness -/

/-- The imaginary part is strictly positive on nonzero real vectors. -/
def PositiveImag (τ : Period d) : Prop :=
  ∀ v : Vec d, v ≠ 0 → 0 < sqdist τ v

def euclidean (v : Vec d) : ℝ := ∑ i, v i ^ 2

theorem euclidean_positive (v : Vec d) (hv : v ≠ 0) : 0 < euclidean v := by
  have h : ∃ i, v i ≠ 0 := by
    by_contra hn
    exact hv (funext (fun i => not_not.mp (fun he => hn ⟨i,he⟩)))
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem continuous_sqdist (τ : Period d) : Continuous (sqdist τ) := by
  unfold sqdist
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

theorem compact_sphere (d : ℕ) : IsCompact {v : Vec d | euclidean v = 1} := by
  have hc : Continuous (euclidean (d:=d)) := by
    unfold euclidean
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).pow 2
  apply (isCompact_Icc (a := fun _ : Fin d => (-1:ℝ)) (b := fun _ => (1:ℝ))).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro v hv
  have h : ∀ i, v i ^ 2 ≤ 1 := by
    intro i
    have hb : v i ^ 2 ≤ euclidean v :=
      single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact hb.trans (le_of_eq hv)
  constructor
  · intro i
    change -1 ≤ v i
    nlinarith [h i]
  · intro i
    change v i ≤ 1
    nlinarith [h i]

theorem PositiveImag.lower {τ : Period d} (hτ : PositiveImag τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c*euclidean v ≤ sqdist τ v := by
  let S : Set (Vec d) := {v | euclidean v = 1}
  have he : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ S, c ≤ sqdist τ u := by
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,hm⟩ := (compact_sphere d).exists_isMinOn hs (continuous_sqdist τ).continuousOn
      have hn : x ≠ 0 := by
        intro h
        subst x
        simp [euclidean] at hx
      exact ⟨sqdist τ x,hτ x hn,fun _ hu => hm hu⟩
    · exact ⟨1,one_pos,fun u hu => False.elim (hs ⟨u,hu⟩)⟩
  obtain ⟨c,hc,hs⟩ := he
  refine ⟨c,hc,fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [euclidean,sqdist]
  have h := euclidean_positive v hv
  let r := Real.sqrt (euclidean v)
  have hr : r^2 = euclidean v := Real.sq_sqrt h.le
  let u : Vec d := fun i => v i/r
  have hu : u ∈ S := by
    change (∑ i, (v i/r)^2) = 1
    simp only [div_pow, hr]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ h.ne'
  have hq : sqdist τ u = sqdist τ v / euclidean v := by
    simp only [sqdist,u,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← hr,← inv_pow]
    ring
  have hu' := hs u hu
  rw [hq] at hu'
  exact (le_div_iff₀ h).mp hu'

/-- Product of one-dimensional geometric majorants over the integer lattice. -/
theorem summable_linear_exp (d : ℕ) (c : ℝ) (hc : c < 0) :
    Summable (fun x : Lattice d => Real.exp ((∑ i, |(x i : ℝ)|) * c)) := by
  have h : Summable (fun n : ℤ => Real.exp (|(n:ℝ)| * c)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hs := Real.summable_exp_nat_mul_iff.mpr hc
    constructor
    · simpa using hs
    · simpa using hs
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let tail : Lattice (d+1) → ℤ × Lattice d := fun x => (x 0,fun i => x i.succ)
    have hi : Function.Injective tail := by
      intro x y hxy
      obtain ⟨h₀,ht⟩ := Prod.mk.inj hxy
      funext i
      exact Fin.cases h₀ (fun j => congrFun ht j) i
    have hh := h.mul_of_nonneg ih (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    apply (hh.comp_injective hi).congr
    intro x
    simp only [Function.comp_apply,tail]
    rw [Fin.sum_univ_succ,add_mul,Real.exp_add]

theorem PositiveImag.absolute {τ : Period d} (hτ : PositiveImag τ) (a : Vec d) :
    Absolute τ a := by
  obtain ⟨c,hc,hq⟩ := hτ.lower
  let A := ∑ i, (|a i| + 1/4)
  have hn : -π*c < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hc
  have hs := (summable_linear_exp d (-π*c) hn).mul_left (Real.exp (π*c*A))
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have h₁ : (∑ i, |(x i:ℝ)|) - A ≤ euclidean (embed x - a) := by
    unfold A euclidean
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    simp only [embed,Pi.sub_apply]
    have hed : |(x i:ℝ) - a i| ≤ ((x i:ℝ) - a i)^2 + 1/4 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg ((x i:ℝ)-a i+1/2)]
      · nlinarith [sq_nonneg ((x i:ℝ)-a i-1/2)]
    have had := abs_add_le ((x i:ℝ)-a i) (a i)
    rw [sub_add_cancel] at had
    linarith
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hc.le).trans (hq (embed x-a))
  rw [base_norm,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]

theorem PositiveImag.nonneg {τ : Period d} (hτ : PositiveImag τ) (v : Vec d) :
    0 ≤ sqdist τ v := by
  by_cases h : v = 0
  · subst v; simp [sqdist]
  · exact (hτ v h).le

theorem PositiveImag.scaled {τ : Period d} (hτ : PositiveImag τ) {c : ℝ} (hc : 0 < c) :
    PositiveImag (scale c τ) := by
  intro v hv
  rw [sqdist_scale]
  exact mul_pos hc (hτ v hv)

theorem PositiveImag.doubled {τ : Period d} (hτ : PositiveImag τ) :
    PositiveImag (scale 2 τ) := by
  simpa using hτ.scaled (show (0:ℝ) < 2 by norm_num)

/-- No convergence assumption beyond strict positivity of the imaginary part. -/
theorem PositiveImag.duplication {τ : Period d} (hτ : PositiveImag τ) (a b w z : Vec d) :
    theta τ a w * theta τ b z =
    ∑ ν : Bits d, theta (scale 2 τ) (half (a+b-bits ν)) (w+z) *
      theta (scale 2 τ) (half (a-b-bits ν)) (w-z) :=
  BinaryEC.Duplication.duplication τ a b w z (hτ.absolute a) (hτ.absolute b)

theorem PositiveImag.walsh {τ : Period d} (hτ : PositiveImag τ) (a w : Vec d) (η : Bits d) :
    theta τ a (w+half (bits η)) =
    ∑ ν : Bits d, wave (dot (bits ν-a) (half (bits η))) *
      theta (scale 4 τ) (half (a-bits ν)) (twice w) :=
  BinaryEC.Duplication.walsh τ a w η (hτ.absolute a)

/-! ## A discrete Gaussian mass estimate by parity, without volume bounds -/

def wt (τ : Period d) (x : Lattice d) := ‖base τ (embed x)‖

theorem wt_nonneg (τ : Period d) (x : Lattice d) : 0 ≤ wt τ x := norm_nonneg _

theorem wt_zero (τ : Period d) : wt τ 0 = 1 := by
  rw [wt,embed_zero,base_norm]
  simp [sqdist]

theorem PositiveImag.summable_wt {τ : Period d} (hτ : PositiveImag τ) :
    Summable (wt τ) := by
  unfold wt; simpa only [Absolute,sub_zero] using hτ.absolute 0

theorem mass_nonneg (τ : Period d) : 0 ≤ mass τ := tsum_nonneg (wt_nonneg _)

theorem mass_ge_one {τ : Period d} (hτ : PositiveImag τ) : 1 ≤ mass τ := by
  have h := hτ.summable_wt.le_tsum 0 (fun x _ => wt_nonneg τ x)
  rw [wt_zero] at h
  exact h

theorem mass_scale_le {τ : Period d} (hτ : PositiveImag τ) {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) :
    mass (scale s τ) ≤ mass (scale r τ) := by
  apply Summable.tsum_le_tsum _ (hτ.scaled (lt_of_lt_of_le hr hrs)).summable_wt
    (hτ.scaled hr).summable_wt
  intro x
  rw [wt,wt,base_norm,base_norm,sqdist_scale,sqdist_scale,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hrs (hτ.nonneg _))
    (neg_nonpos.mpr Real.pi_pos.le)

theorem scale_one (τ : Period d) : scale 1 τ = τ := by
  funext i j
  simp [scale]

theorem scale_mul (r s : ℂ) (τ : Period d) : scale r (scale s τ) = scale (r*s) τ := by
  funext i j
  simp [scale,mul_assoc]

theorem mass_scaled_le {τ : Period d} (hτ : PositiveImag τ) {r : ℝ} (hr : 1 ≤ r) :
    mass (scale r τ) ≤ mass τ := by
  simpa only [Complex.ofReal_one,scale_one] using mass_scale_le hτ one_pos hr

theorem wt_pair (τ : Period d) (ν : Bits d) (u v : Lattice d) :
    wt τ (coset ν u) * wt τ (coset ν v) =
      wt (scale 2 τ) (first ν u v) * wt (scale 2 τ) (second u v) := by
  have h₁ : embed (coset ν u) = embed (first ν u v) + embed (second u v) := by
    rw [← first_plus_second ν u v]
    funext i
    simp [embed]
  have h₂ : embed (coset ν v) = embed (first ν u v) - embed (second u v) := by
    rw [← first_minus_second ν u v]
    funext i
    simp [embed]
  unfold wt
  rw [h₁,h₂,← norm_mul,base_duplication,norm_mul]

theorem mass_per_coset {τ : Period d} (hτ : PositiveImag τ) (ν : Bits d) :
    (∑' u, wt τ (coset ν u)) ≤ mass (scale 2 τ) := by
  have h : Summable (fun u => wt τ (coset ν u)) := by
    apply hτ.summable_wt.comp_injective (i := coset ν)
    intro u v h
    funext i
    have hi := congrFun h i
    simp only [coset] at hi
    omega
  have h₂ := hτ.doubled.summable_wt
  have hm := h.mul_of_nonneg h (fun _ => wt_nonneg _ _) (fun _ => wt_nonneg _ _)
  have hn := h₂.mul_of_nonneg h₂ (wt_nonneg _) (wt_nonneg _)
  apply le_of_sq_le_sq _ (mass_nonneg _)
  change (∑' u, wt τ (coset ν u))^2 ≤ (∑' x, wt (scale 2 τ) x)^2
  rw [pow_two,pow_two,h.tsum_mul_tsum h hm,h₂.tsum_mul_tsum h₂ hn]
  let e : Lattice d × Lattice d → Lattice d × Lattice d := fun p => pairEquiv d (ν,p)
  have hi : Function.Injective e := fun _ _ he => (Prod.mk.inj ((pairEquiv d).injective he)).2
  exact Summable.tsum_le_tsum_of_inj e hi (fun _ _ => mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _))
    (fun p => (wt_pair τ ν p.1 p.2).le) hm hn

theorem mass_step {τ : Period d} (hτ : PositiveImag τ) :
    mass τ ≤ (2:ℝ)^d * mass (scale 2 τ) := by
  have h := (cosetEquiv d).summable_iff.mpr hτ.summable_wt
  calc
    _ = ∑' p, (wt τ ∘ cosetEquiv d) p := ((cosetEquiv d).tsum_eq _).symm
    _ = ∑ ν : Bits d, ∑' u, wt τ (coset ν u) := by rw [h.tsum_prod,tsum_fintype]; rfl
    _ ≤ ∑ _ν : Bits d, mass (scale 2 τ) := sum_le_sum (fun ν _ => mass_per_coset hτ ν)
    _ = _ := by simp [Bits]

theorem mass_iterate {τ : Period d} (hτ : PositiveImag τ) (j : ℕ) :
    mass τ ≤ (2:ℝ)^(d*j) * mass (scale (2^j) τ) := by
  induction j with
  | zero => simp [scale_one]
  | succ j ih =>
    have hj : PositiveImag (scale (2^j) τ) := by
      simpa using hτ.scaled (show (0:ℝ) < 2^j by positivity)
    apply ih.trans
    have hstep := mul_le_mul_of_nonneg_left (mass_step hj)
      (show (0:ℝ) ≤ 2^(d*j) by positivity)
    rw [scale_mul,← pow_succ',← mul_assoc,← pow_add,← Nat.mul_succ] at hstep
    exact hstep

/-- Minimum squared length at least one half, exactly (ftmin). -/
def Separated (τ : Period d) : Prop :=
  ∀ x : Lattice d, x ≠ 0 → 1/2 ≤ sqdist τ (embed x)

/-- Constants of the appendix. -/
def A₀ (d : ℕ) : ℕ := 4 * (d+1)^2
def L₁ (d : ℕ) : ℕ := 2 * (A₀ d + 3) * (A₀ d + 1)

theorem two_le_exp : 2 ≤ Real.exp (π/4) := by
  calc
    (2:ℝ) ≤ (∑ i ∈ range 3, (3/4:ℝ)^i / (i.factorial:ℝ)) := by
      norm_num [sum_range_succ,Nat.factorial]
    _ ≤ Real.exp (3/4) := Real.sum_le_exp_of_nonneg (by norm_num) 3
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])

theorem scaled_tail_term {τ : Period d} (hs : Separated τ) {R : ℕ} (hR : 1 ≤ R)
    {x : Lattice d} (hx : x ≠ 0) :
    (2:ℝ)^R * wt (scale (R:ℝ) τ) x ≤ wt (scale ((1/2:ℝ):ℂ) τ) x := by
  rw [wt,wt,base_norm,base_norm,sqdist_scale,sqdist_scale]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) two_le_exp R) (Real.exp_nonneg _))
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hq : (R:ℝ) * (1/4) ≤ ((R:ℝ)-1/2) * sqdist τ (embed x) := by
    nlinarith [mul_nonneg (show 0 ≤ (R:ℝ)-1/2 by linarith)
      (show 0 ≤ sqdist τ (embed x)-1/2 by linarith [hs x hx])]
  nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]

/-- The off-origin Gaussian mass scaled by 2^R is bounded by C(V/2). -/
theorem scaled_tail {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {R : ℕ} (hR : 1 ≤ R) :
    (2:ℝ)^R * (mass (scale (R:ℝ) τ) - 1) ≤ mass (scale ((1/2:ℝ):ℂ) τ) := by
  have hr : (0:ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  have h := (hτ.scaled hr).summable_wt
  have h' := (hτ.scaled (show 0 < (1/2:ℝ) by norm_num)).summable_wt
  let f := fun x : Lattice d => if x = 0 then (0:ℝ) else wt (scale (R:ℝ) τ) x
  have hf : Summable f := by
    apply h.of_nonneg_of_le
    · intro x; unfold f; split <;> simp [wt_nonneg]
    · intro x; unfold f; split <;> simp [wt_nonneg]
  have hmass : mass (scale (R:ℝ) τ) = 1 + ∑' x, f x := by
    have ht := h.tsum_eq_add_tsum_ite 0
    rw [wt_zero] at ht
    exact ht
  rw [hmass,add_sub_cancel_left,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (hf.mul_left _) h'
  intro x
  unfold f
  split
  · rw [mul_zero]; exact wt_nonneg _ _
  · rename_i hne
    exact scaled_tail_term hs hR hne

/-- The choice k=2d+2 gives R=2^(k-1) and d k+1 ≤ R. -/
theorem depth_inequality (d : ℕ) :
    d*(2*d+2)+1 ≤ 2^(2*d+1) := by
  have hd : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hq : (d+1)^2 ≤ (2^d)^2 := Nat.pow_le_pow_left hd 2
  rw [pow_succ,Nat.mul_comm 2 d,pow_mul]
  nlinarith

/-- Instead of a shell-count estimate, iterate the parity injection.
With k=2d+2, C(V/2) ≤ 2^(dk) C(RV), where R=2^(k-1). Absorbing the
nonzero tail into the left side proves the same bound 2^A₀. -/
theorem half_mass_bound {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ) :
    mass (scale ((1/2:ℝ):ℂ) τ) ≤ (2:ℝ)^(A₀ d) := by
  let k := 2*d+2
  let R : ℕ := 2^(2*d+1)
  have hR : 1 ≤ R := Nat.pow_pos (by decide)
  have hδ : d*k+1 ≤ R := depth_inequality d
  have h := mass_iterate (hτ.scaled (show 0 < (1/2:ℝ) by norm_num)) k
  have hr : (2:ℂ)^k * ((1/2:ℝ):ℂ) = ((R:ℝ):ℂ) := by
    unfold k R
    push_cast
    rw [show 2*d+2 = 2*d+1+1 by omega,pow_succ]
    ring
  rw [scale_mul,hr] at h
  have htail := scaled_tail hτ hs hR
  have hle : (2:ℝ)^(d*k+1) ≤ (2:ℝ)^R := pow_le_pow_right₀ (by norm_num) hδ
  have hR' : (0:ℝ) < R := by exact_mod_cast (show 0 < R from hR)
  have hx := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (mass_ge_one (hτ.scaled hR')))
  have hhalf : mass (scale ((1/2:ℝ):ℂ) τ) ≤ (2:ℝ)^(d*k+1) := by
    rw [pow_succ] at hx ⊢
    linarith
  exact hhalf.trans (pow_le_pow_right₀ (by norm_num) (by unfold k A₀; nlinarith))

theorem mass_bound {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ) :
    mass τ ≤ (2:ℝ)^(A₀ d) := by
  have h := mass_scale_le hτ (r:=1/2) (s:=1) (by norm_num) (by norm_num)
  rw [Complex.ofReal_one,scale_one] at h
  exact h.trans (half_mass_bound hτ hs)

/-! ## Lower bound for at least one half characteristic -/

def shrink (R : ℝ) (a : Vec d) : Vec d := fun i => a i/R

/-- Distance gaps at scale R. -/
theorem distance_gap (τ : Period d) (a x : Vec d) {R : ℝ} (hR : 0 < R) :
    sqdist (scale R τ) (x-shrink R a) - sqdist (scale R τ) (shrink R a) =
      (R-1)*sqdist τ x + (sqdist τ (x-a) - sqdist τ a) := by
  rw [sqdist_scale,sqdist_scale]
  unfold sqdist
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [shrink,Pi.sub_apply]
  field_simp
  ring

theorem AtOrigin.shrink {τ : Period d} {a : Vec d} (ha : AtOrigin τ a)
    {R : ℝ} (hR : 1 ≤ R) :
    AtOrigin (scale R τ) (BinaryEC.Duplication.shrink R a) := by
  intro m
  rw [← sub_nonneg,distance_gap _ _ _ (zero_lt_one.trans_le hR)]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hR) (ha.nonneg m)) (sub_nonneg.mpr (ha m))

/-- Gaussian summands normalized at an arbitrary integral anchor p. -/
def normalizedTerm (τ : Period d) (a w : Vec d) (p x : Lattice d) : ℂ :=
  (Real.exp (π * sqdist τ (embed p-a)) : ℂ) * term τ a w x

def T (τ : Period d) (a w : Vec d) (p : Lattice d) : ℂ :=
  (Real.exp (π * sqdist τ (embed p-a)) : ℂ) * theta τ a w

theorem normalized_norm (τ : Period d) (a w : Vec d) (p x : Lattice d) :
    ‖normalizedTerm τ a w p x‖ =
    Real.exp (-π * (sqdist τ (embed x-a) - sqdist τ (embed p-a))) := by
  rw [normalizedTerm,term,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _),wave_norm,mul_one,base_norm,← Real.exp_add]
  congr 1
  ring

theorem normalized_abs {τ : Period d} (hτ : PositiveImag τ) (a w : Vec d) (p : Lattice d) :
    Summable fun x => ‖normalizedTerm τ a w p x‖ := by
  unfold normalizedTerm
  simp only [norm_mul]
  exact ((hτ.absolute a).terms w).mul_left _

theorem normalized_sum (τ : Period d) (a w : Vec d) (p : Lattice d) :
    T τ a w p = ∑' x, normalizedTerm τ a w p x := by
  unfold T normalizedTerm theta
  rw [tsum_mul_left]

theorem T_norm (τ : Period d) (a w : Vec d) (p : Lattice d) :
    ‖T τ a w p‖ = Real.exp (π * sqdist τ (embed p-a)) * ‖theta τ a w‖ := by
  rw [T,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]

theorem peak_upper (τ : Period d) (a w : Vec d) (p : Lattice d) (η : Bits d) :
    ‖T τ a (w+half (bits η)) p‖ ≤ peak τ a w p := by
  rw [T_norm,peak]
  exact mul_le_mul_of_nonneg_left ((rawPeak_le_iff _ _ _ _).mp le_rfl η)
    (Real.exp_nonneg _)

theorem peak_attained (τ : Period d) (a w : Vec d) (p : Lattice d) :
    ∃ η : Bits d, peak τ a w p = ‖T τ a (w+half (bits η)) p‖ := by
  obtain ⟨η,h⟩ := rawPeak_attained τ a w
  exact ⟨η,by rw [T_norm,peak,h]⟩

theorem peak_nonneg (τ : Period d) (a w : Vec d) (p : Lattice d) :
    0 ≤ peak τ a w p := (norm_nonneg _).trans (peak_upper τ a w p 0)

theorem peak_ge_T (τ : Period d) (a w : Vec d) (p : Lattice d) :
    ‖T τ a w p‖ ≤ peak τ a w p := by
  simpa only [bits_zero,half_zero,add_zero] using peak_upper τ a w p 0

theorem normalized_scaled_le {τ : Period d} {a : Vec d} (ha : AtOrigin τ a)
    (w : Vec d) (R : ℝ) (hR : 1 ≤ R) (m : Lattice d) :
    ‖normalizedTerm (scale R τ) (shrink R a) w 0 m‖ ≤ wt (scale ((R-1:ℝ):ℂ) τ) m := by
  rw [normalized_norm,embed_zero,zero_sub,sqdist_neg,
    distance_gap _ _ _ (zero_lt_one.trans_le hR),wt,base_norm,sqdist_scale,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (sub_nonneg.mpr (ha m)))
    (neg_nonpos.mpr Real.pi_pos.le)

/-- The nonzero tail of normalized summands is controlled by the off-origin
mass of a lattice Gaussian at scale R-1. -/
theorem large_scale_estimate {τ : Period d} (hτ : PositiveImag τ) {a : Vec d}
    (ha : AtOrigin τ a) (w : Vec d) {R : ℝ} (hR : 1 < R) :
    1 ≤ ‖T (scale R τ) (shrink R a) w 0‖ + (mass (scale ((R-1:ℝ):ℂ) τ) - 1) := by
  let f := normalizedTerm (scale R τ) (shrink R a) w 0
  let g := wt (scale ((R-1:ℝ):ℂ) τ)
  have hf : Summable fun x => ‖f x‖ :=
    normalized_abs (hτ.scaled (zero_lt_one.trans hR)) _ _ _
  have hg : Summable g := (hτ.scaled (sub_pos.mpr hR)).summable_wt
  have hf0 : ‖f 0‖ = 1 := by
    unfold f
    rw [normalized_norm,sub_self,mul_zero,Real.exp_zero]
  let f' : Lattice d → ℂ := fun x => if x=0 then 0 else f x
  let g' : Lattice d → ℝ := fun x => if x=0 then 0 else g x
  have hf' : Summable fun x => ‖f' x‖ := by
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    unfold f'
    split <;> simp
  have hg' : Summable g' := by
    apply hg.of_nonneg_of_le
    · intro x; unfold g' g; split <;> simp [wt_nonneg]
    · intro x; unfold g' g; split <;> simp [wt_nonneg]
  have h₁ : ‖∑' x, f' x‖ ≤ ∑' x, g' x := by
    apply (norm_tsum_le_tsum_norm hf').trans
    apply Summable.tsum_le_tsum _ hf' hg'
    intro x
    unfold f' g'
    split
    · simp
    · exact normalized_scaled_le ha w R hR.le x
  have hmass : mass (scale ((R-1:ℝ):ℂ) τ) = 1 + ∑' x, g' x := by
    have h := hg.tsum_eq_add_tsum_ite 0
    have hg0 : g 0 = 1 := wt_zero _
    rw [hg0] at h
    exact h
  have htheta : T (scale R τ) (shrink R a) w 0 = f 0 + ∑' x, f' x := by
    rw [normalized_sum]
    exact hf.of_norm.tsum_eq_add_tsum_ite 0
  rw [hmass,add_sub_cancel_left,htheta]
  have h := norm_sub_le (f 0 + ∑' x, f' x) (∑' x, f' x)
  rw [add_sub_cancel_right,hf0] at h
  exact h.trans (add_le_add_right h₁ _)

theorem quarter_tail {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {R : ℕ} (hR : A₀ d + 2 ≤ R) :
    mass (scale (R:ℝ) τ) - 1 ≤ 1/4 := by
  have ht := (scaled_tail hτ hs (R:=R) (by omega)).trans (half_mass_bound hτ hs)
  have hp : (2:ℝ)^(A₀ d + 2) ≤ 2^R := pow_le_pow_right₀ (by norm_num) hR
  rw [pow_add] at hp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^R by positivity)
  exact ht.trans (by linarith)

/-- Once the dilation is at least A₀+3, even the unshifted frequency has
normalized absolute value at least 3/4. -/
theorem large_scale_peak {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {a : Vec d} (ha : AtOrigin τ a) (w : Vec d)
    {R : ℕ} (hR : A₀ d + 3 ≤ R) :
    3/4 ≤ peak (scale (R:ℝ) τ) (shrink R a) w 0 := by
  have hr : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have ht := quarter_tail hτ hs (R:=R-1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at ht
  apply le_trans _ (peak_ge_T _ _ _ _)
  linarith [large_scale_estimate hτ ha w hr]

theorem shrink_one (a : Vec d) : shrink 1 a = a := by funext i; simp [shrink]

theorem shrink_succ (a : Vec d) (j : ℕ) :
    shrink ((2:ℝ)^(j+1)) a = half (shrink ((2:ℝ)^j) a) := by
  funext i
  rw [shrink,half,shrink,pow_succ,div_mul_eq_div_div]

/-- After j duplications the power of the scale 2^j peak is bounded by
2^(A₀(2^j-1)) times the original peak. -/
theorem propagation_iterate {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    (a w : Vec d) (j : ℕ) :
    peak (scale (↑((2:ℝ)^j)) τ) (shrink ((2:ℝ)^j) a) w 0 ^ (2^j) ≤
      (2:ℝ)^(A₀ d * (2^j-1)) * peak τ a w 0 := by
  induction j with
  | zero => simp [scale_one,shrink_one]
  | succ j ih =>
    let σ := scale (↑((2:ℝ)^j)) τ
    let b := shrink ((2:ℝ)^j) a
    have hσ : PositiveImag σ := hτ.scaled (show 0 < (2:ℝ)^j by positivity)
    have hm : mass σ ≤ (2:ℝ)^A₀ d :=
      (mass_scaled_le hτ (r:=(2:ℝ)^j) (one_le_pow₀ (by norm_num))).trans (mass_bound hτ hs)
    have hp : peak (scale 2 σ) (half b) w 0^2 ≤ (2:ℝ)^A₀ d * peak σ b w 0 :=
      (propagation σ b w (hσ.absolute _) (hσ.absolute _)).trans
        (mul_le_mul_of_nonneg_right hm (peak_nonneg _ _ _ _))
    have hstep : scale (↑((2:ℝ)^(j+1))) τ = scale 2 σ := by
      unfold σ
      rw [scale_mul,pow_succ',Complex.ofReal_mul,Complex.ofReal_ofNat]
    have h₁ : 2^(j+1)-1 = 2^j + (2^j-1) := by
      have hj : 1 ≤ 2^j := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
    rw [hstep,shrink_succ,h₁,pow_succ' (2:ℕ) j, pow_mul]
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) hp (2^j))
    rw [mul_pow,← pow_mul,Nat.mul_add,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem depth_choice (d : ℕ) :
    ∃ j : ℕ, A₀ d + 3 ≤ 2^j ∧ 2^j < 2*(A₀ d + 3) := by
  have hx : ∃ j : ℕ, A₀ d + 3 ≤ 2^j :=
    ⟨A₀ d+3, Nat.lt_two_pow_self.le⟩
  let j := Nat.find hx
  have h : A₀ d + 3 ≤ 2^j := Nat.find_spec hx
  have hj : 0 < j := by
    by_contra he
    have he' : j = 0 := by omega
    rw [he',pow_zero] at h
    omega
  have hmin : ¬ A₀ d + 3 ≤ 2^(j-1) := Nat.find_min hx (show j-1 < j by omega)
  have h₂ : 2^j = 2*2^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel hj]
  exact ⟨j,h,by omega⟩

/-- Bound (ftlower) when 0 is a closest point. -/
theorem peak_lower_at_origin {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {a : Vec d} (ha : AtOrigin τ a) (w : Vec d) :
    (2:ℝ)^(-(L₁ d : ℤ)) ≤ peak τ a w 0 := by
  obtain ⟨j,hj,hj'⟩ := depth_choice d
  have hlo := large_scale_peak hτ hs ha w (R:=2^j) hj
  rw [Nat.cast_pow,Nat.cast_ofNat] at hlo
  let z := peak (scale (↑((2:ℝ)^j)) τ) (shrink ((2:ℝ)^j) a) w 0
  have hz : 1 ≤ 2*z := by unfold z; linarith
  have he : 2^j + A₀ d * (2^j-1) ≤ L₁ d := by
    unfold L₁
    have h₀ := Nat.mul_le_mul_left (A₀ d) (Nat.sub_le (2^j) 1)
    have h₁ := Nat.mul_le_mul_left (A₀ d) hj'.le
    nlinarith
  rw [zpow_neg,zpow_natCast,inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
  calc
    (1:ℝ) ≤ (2*z)^(2^j) := one_le_pow₀ hz
    _ = (2:ℝ)^(2^j) * z^(2^j) := mul_pow _ _ _
    _ ≤ (2:ℝ)^(2^j) * ((2:ℝ)^(A₀ d * (2^j-1)) * peak τ a w 0) :=
      mul_le_mul_of_nonneg_left (propagation_iterate hτ hs a w j) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he)
        (peak_nonneg _ _ _ _)

/-! ## Arbitrary nearest points and the nonvanishing estimate -/

/-- A nearest integral point for the real center a. -/
def Nearest (τ : Period d) (a : Vec d) (p : Lattice d) : Prop :=
  ∀ m : Lattice d, sqdist τ (embed p-a) ≤ sqdist τ (embed m-a)

/-- Since the Gaussian weights are summable, only finitely many of
them can be as large as their strictly positive value at zero. -/
theorem nearest_exists {τ : Period d} (hτ : PositiveImag τ) (a : Vec d) :
    ∃ p, Nearest τ a p := by
  let f := fun m : Lattice d => ‖base τ (embed m-a)‖
  have hs : Summable f := hτ.absolute a
  have hp : 0 < f 0 := by
    unfold f
    rw [base_norm]
    exact Real.exp_pos _
  let s := (f ⁻¹' Set.Iio (f 0))ᶜ
  have hfin : s.Finite := Filter.mem_cofinite.mp (hs.tendsto_cofinite_zero (Iio_mem_nhds hp))
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ f 0 ≤ f x := by
    intro x
    simp [s]
  have hzero := (hmem 0).mpr le_rfl
  obtain ⟨p,_,hmax⟩ := exists_max_image hfin.toFinset f ⟨0,hzero⟩
  use p
  intro m
  have hf : f m ≤ f p := by
    by_cases hm : f 0 ≤ f m
    · exact hmax m ((hmem m).mpr hm)
    · exact (le_of_not_ge hm).trans (hmax 0 hzero)
  unfold f at hf
  rw [base_norm,base_norm,Real.exp_le_exp] at hf
  exact le_of_mul_le_mul_left (by linarith : π * sqdist τ (embed p-a) ≤
    π * sqdist τ (embed m-a)) Real.pi_pos

theorem Nearest.recenter {τ : Period d} {a : Vec d} {p : Lattice d} (h : Nearest τ a p) :
    AtOrigin τ (a-embed p) := by
  intro m
  have hm := h (m+p)
  have he : embed (m+p)-a = embed m-(a-embed p) := by
    funext i
    simp only [embed,Pi.sub_apply,Pi.add_apply,Int.cast_add]
    ring
  rw [he,← neg_sub a (embed p),sqdist_neg] at hm
  exact hm

theorem rawPeak_recenter (τ : Period d) (a w : Vec d) (p : Lattice d) :
    rawPeak τ (a-embed p) w = rawPeak τ a w := by
  have h : ∀ η : Bits d, ‖theta τ (a-embed p) (w+half (bits η))‖ =
      ‖theta τ a (w+half (bits η))‖ := by
    intro η
    have ht := translate_norm τ (a-embed p) (w+half (bits η)) p 0
    rw [sub_add_cancel,embed_zero,add_zero] at ht
    exact ht.symm
  unfold rawPeak
  simp_rw [h]

theorem peak_recenter (τ : Period d) (a w : Vec d) (p : Lattice d) :
    peak τ (a-embed p) w 0 = peak τ a w p := by
  rw [peak_zero,peak,rawPeak_recenter,← neg_sub a (embed p),sqdist_neg]

/-- Formula (ftlower) for a specified closest point. -/
theorem peak_lower {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    (a w : Vec d) {p : Lattice d} (hp : Nearest τ a p) :
    (2:ℝ)^(-(L₁ d : ℤ)) ≤ peak τ a w p := by
  rw [← peak_recenter]
  exact peak_lower_at_origin hτ hs hp.recenter w

/-- For every center and frequency there is a closest point and a
half-frequency shift attaining the promised nonvanishing lower bound. -/
theorem nonvanishing {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    (a w : Vec d) :
    ∃ p : Lattice d, Nearest τ a p ∧
      ∃ η : Bits d, (2:ℝ)^(-(L₁ d : ℤ)) ≤ ‖T τ a (w+half (bits η)) p‖ := by
  obtain ⟨p,hp⟩ := nearest_exists hτ a
  obtain ⟨η,hη⟩ := peak_attained τ a w p
  exact ⟨p,hp,η,(peak_lower hτ hs a w hp).trans hη.le⟩

/-! ## Parity-coset nearest points, uniform upper bound, and terminal error -/

/-- v indexes the selected nearest point 2v+ν inside the parity coset. -/
def NearCoset (τ : Period d) (a : Vec d) (ν : Bits d) (v : Lattice d) : Prop :=
  ∀ u : Lattice d, sqdist τ (embed (coset ν v)-a) ≤ sqdist τ (embed (coset ν u)-a)

theorem sqdist_twice (τ : Period d) (s : Vec d) :
    sqdist τ (twice s) = 4*sqdist τ s := by
  unfold sqdist
  simp only [twice,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem nearCoset_exists {τ : Period d} (hτ : PositiveImag τ) (a : Vec d) (ν : Bits d) :
    ∃ v, NearCoset τ a ν v := by
  obtain ⟨v,hv⟩ := nearest_exists hτ (half (a-bits ν))
  use v
  intro u
  rw [coset_center,coset_center,sqdist_twice,sqdist_twice]
  exact mul_le_mul_of_nonneg_left (hv u) (by norm_num)

theorem sqdist_parallelogram (τ : Period d) (s t : Vec d) :
    sqdist τ (s+t) + sqdist τ (s-t) = 2*sqdist τ s + 2*sqdist τ t := by
  unfold sqdist
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem midpoint_identity (τ : Period d) (a : Vec d) (ν : Bits d) (u v : Lattice d) :
    sqdist τ (embed (coset ν u)-a) + sqdist τ (embed (coset ν v)-a) =
    2*sqdist τ (embed (first ν u v)-a) + 2*sqdist τ (embed (u-v)) := by
  have h₁ : embed (coset ν u)-a = (embed (first ν u v)-a) + embed (u-v) := by
    rw [← first_plus_second ν u v]
    funext i
    simp only [embed,second,Pi.add_apply,Pi.sub_apply,Int.cast_add]
    ring
  have h₂ : embed (coset ν v)-a = (embed (first ν u v)-a) - embed (u-v) := by
    rw [← first_minus_second ν u v]
    funext i
    simp only [embed,second,Pi.sub_apply,Int.cast_sub]
    ring
  rw [h₁,h₂,sqdist_parallelogram]

/-- Formula (ftmid). The midpoint is integral even when the nearest
point in the parity coset is not unique. -/
theorem midpoint_bound {τ : Period d} {a : Vec d} {p : Lattice d} (hp : Nearest τ a p)
    {ν : Bits d} {v : Lattice d} (hv : NearCoset τ a ν v) (u : Lattice d) :
    sqdist τ (embed (u-v)) ≤
    sqdist τ (embed (coset ν u)-a) - sqdist τ (embed p-a) := by
  linarith [midpoint_identity τ a ν u v,hp (first ν u v),hv u]

def line (τ : Period d) (a w : Vec d) (p : Lattice d) (ν : Bits d)
    (v m : Lattice d) : ℂ :=
  normalizedTerm τ a w p (coset ν (m+v))

theorem line_bound {τ : Period d} {a : Vec d} {p : Lattice d} (hp : Nearest τ a p)
    (w : Vec d) {ν : Bits d} {v : Lattice d} (hv : NearCoset τ a ν v)
    (m : Lattice d) : ‖line τ a w p ν v m‖ ≤ wt τ m := by
  have h := midpoint_bound hp hv (m+v)
  rw [add_sub_cancel_right] at h
  rw [line,normalized_norm,wt,base_norm,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr Real.pi_pos.le)

theorem T_lines {τ : Period d} (hτ : PositiveImag τ) (a w : Vec d) (p : Lattice d)
    (v : Bits d → Lattice d) :
    T τ a w p = ∑ ν : Bits d, ∑' m, line τ a w p ν (v ν) m := by
  let f := normalizedTerm τ a w p
  have hf : Summable f := (normalized_abs hτ a w p).of_norm
  have h := (cosetEquiv d).summable_iff.mpr hf
  calc
    _ = ∑' x, f x := normalized_sum τ a w p
    _ = ∑' t, (f ∘ cosetEquiv d) t := ((cosetEquiv d).tsum_eq f).symm
    _ = ∑ ν : Bits d, ∑' u, f (coset ν u) := by rw [h.tsum_prod,tsum_fintype]; rfl
    _ = _ := by
      apply sum_congr rfl
      intro ν _
      exact ((Equiv.addRight (v ν)).tsum_eq (fun u => f (coset ν u))).symm

theorem T_mass_bound {τ : Period d} (hτ : PositiveImag τ) {a : Vec d}
    (w : Vec d) {p : Lattice d} (hp : Nearest τ a p) :
    ‖T τ a w p‖ ≤ (2:ℝ)^d * mass τ := by
  choose v hv using nearCoset_exists hτ a
  rw [T_lines hτ a w p v]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _ν : Bits d, mass τ := by
      apply sum_le_sum
      intro ν _
      have h := line_bound hp w (hv ν)
      have hs := hτ.summable_wt.of_nonneg_of_le (fun _ => norm_nonneg _) h
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hτ.summable_wt)
    _ = _ := by simp [Bits]

theorem T_upper_bound {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {a : Vec d} (w : Vec d) {p : Lattice d} (hp : Nearest τ a p) :
    ‖T τ a w p‖ ≤ (2:ℝ)^(d+A₀ d) := by
  rw [pow_add]
  exact (T_mass_bound hτ w hp).trans
    (mul_le_mul_of_nonneg_left (mass_bound hτ hs) (by positivity))

/-- Keep one nearest summand per parity coset at the terminal node. -/
def leaf (τ : Period d) (a w : Vec d) (p : Lattice d) (v : Bits d → Lattice d) : ℂ :=
  ∑ ν : Bits d, normalizedTerm τ a w p (coset ν (v ν))

theorem line_error {τ : Period d} (hτ : PositiveImag τ) {a : Vec d}
    (w : Vec d) {p : Lattice d} (hp : Nearest τ a p)
    {ν : Bits d} {v : Lattice d} (hv : NearCoset τ a ν v) :
    ‖(∑' m, line τ a w p ν v m) - normalizedTerm τ a w p (coset ν v)‖ ≤ mass τ-1 := by
  let f := line τ a w p ν v
  have h : ∀ m, ‖f m‖ ≤ wt τ m := line_bound hp w hv
  have hf := hτ.summable_wt.of_nonneg_of_le (fun _ => norm_nonneg _) h
  have he : normalizedTerm τ a w p (coset ν v) = f 0 := by simp [f,line]
  let f' : Lattice d → ℂ := fun m => if m = 0 then 0 else f m
  let g' : Lattice d → ℝ := fun m => if m = 0 then 0 else wt τ m
  have hf' : Summable (fun m => ‖f' m‖) := by
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    unfold f'
    split <;> simp
  have hg' : Summable g' := by
    apply hτ.summable_wt.of_nonneg_of_le
    · intro m; unfold g'; split <;> simp [wt_nonneg]
    · intro m; unfold g'; split <;> simp [wt_nonneg]
  have h₁ : ∑' m, line τ a w p ν v m = f 0 + ∑' m, f' m :=
    hf.of_norm.tsum_eq_add_tsum_ite 0
  have h₂ : mass τ = 1 + ∑' m, g' m := by
    have h₀ := hτ.summable_wt.tsum_eq_add_tsum_ite 0
    rw [wt_zero] at h₀
    exact h₀
  rw [h₁,h₂,he,add_sub_cancel_left,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hf').trans
  apply Summable.tsum_le_tsum _ hf' hg'
  intro m
  unfold f' g'
  split
  · simp
  · exact h m

theorem leaf_error {τ : Period d} (hτ : PositiveImag τ) {a : Vec d}
    (w : Vec d) {p : Lattice d} (hp : Nearest τ a p)
    {v : Bits d → Lattice d} (hv : ∀ ν, NearCoset τ a ν (v ν)) :
    ‖T τ a w p - leaf τ a w p v‖ ≤ (2:ℝ)^d * (mass τ-1) := by
  rw [T_lines hτ a w p v,leaf,← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _ν : Bits d, (mass τ-1) :=
      sum_le_sum (fun ν _ => line_error hτ w hp (hv ν))
    _ = _ := by simp [Bits,mul_sub]

/-- Terminal error bound. In the recursion R=2^j, but dyadicity is
unnecessary for this estimate. -/
theorem terminal_error {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {s R : ℕ} (hR : s+d+A₀ d+8 ≤ R)
    {a : Vec d} (w : Vec d) {p : Lattice d} (hp : Nearest (scale (R:ℝ) τ) a p)
    {v : Bits d → Lattice d} (hv : ∀ ν, NearCoset (scale (R:ℝ) τ) a ν (v ν)) :
    ‖T (scale (R:ℝ) τ) a w p - leaf (scale (R:ℝ) τ) a w p v‖ ≤
      (2:ℝ) ^ (-((s+8:ℕ) : ℤ)) := by
  have hr : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hg := hτ.scaled hr
  apply (leaf_error hg w hp hv).trans
  have ht := (scaled_tail hτ hs (R:=R) (by omega)).trans (half_mass_bound hτ hs)
  have hpow : (2:ℝ)^(s+8+d+A₀ d) ≤ (2:ℝ)^R := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb := (mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr (mass_ge_one hg))).trans ht
  rw [zpow_neg,zpow_natCast,← one_div,le_div_iff₀ (by positivity)]
  rw [pow_add,pow_add] at hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^A₀ d by positivity)
  nlinarith

/-! ## Exact formulas in the normalized table

Correction factors are exponentials of minus π times a nonnegative gap.
Only the parent anchors have to be nearest for the norm bound. -/

def radius (τ : Period d) (a : Vec d) (p : Lattice d) : ℝ :=
  sqdist τ (embed p-a)

def weight (s : ℝ) : ℂ := (Real.exp (π*s) : ℂ)

theorem weight_add (r s : ℝ) : weight r * weight s = weight (r+s) := by
  unfold weight
  rw [mul_add,Real.exp_add,Complex.ofReal_mul]

theorem weight_norm {s : ℝ} (h : 0 ≤ s) : ‖weight (-s)‖ ≤ 1 := by
  unfold weight
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),
    Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (neg_nonpos.mpr h)

theorem T_as_product (τ : Period d) (a w : Vec d) (p : Lattice d) :
    T τ a w p = weight (radius τ a p) * theta τ a w := rfl

theorem T_translate (τ : Period d) (a w : Vec d) (k l p : Lattice d) :
    T τ (a+embed k) (w+embed l) (p+k) =
    wave (-dot (embed l) a) * T τ a w p := by
  rw [T,T,translated_center,translate,mul_left_comm]

theorem T_nearest_equal (τ : Period d) (a w : Vec d) {p q : Lattice d}
    (hp : Nearest τ a p) (hq : Nearest τ a q) : T τ a w p = T τ a w q := by
  rw [T,T,le_antisymm (hp q) (hq p)]

theorem Nearest.translate {τ : Period d} {a : Vec d} {p : Lattice d} (h : Nearest τ a p)
    (k : Lattice d) : Nearest τ (a+embed k) (p+k) := by
  intro m
  have hm := h (m-k)
  rw [← translated_center a (m-k) k,sub_add_cancel] at hm
  rw [translated_center]
  exact hm

def plusCenter (a b : Vec d) (ν : Bits d) := half (a+b-bits ν)
def minusCenter (a b : Vec d) (ν : Bits d) := half (a-b-bits ν)
def walshCenter (a : Vec d) (ν : Bits d) := half (a-bits ν)

def dupGap (τ : Period d) (a b : Vec d) (p r : Lattice d)
    (ν : Bits d) (u v : Lattice d) : ℝ :=
  (radius (scale 2 τ) (plusCenter a b ν) u + radius (scale 2 τ) (minusCenter a b ν) v)
    - (radius τ a p + radius τ b r)

def walshGap (τ : Period d) (a : Vec d) (p : Lattice d) (ν : Bits d) (u : Lattice d) : ℝ :=
  radius (scale 4 τ) (walshCenter a ν) u - radius τ a p

theorem radius_double (τ : Period d) (a : Vec d) (p : Lattice d) :
    radius (scale 2 τ) a p = 2 * radius τ a p := by
  simpa only [radius,Complex.ofReal_ofNat] using sqdist_scale τ (embed p-a) 2

theorem dupGap_nonneg {τ : Period d} {a b : Vec d} {p r : Lattice d}
    (hp : Nearest τ a p) (hr : Nearest τ b r) (ν : Bits d) (u v : Lattice d) :
    0 ≤ dupGap τ a b p r ν u v := by
  have hd := add_le_add (hp (first ν u v)) (hr (second u v))
  rw [centered_first a b ν u v,centered_second a b ν u v,sqdist_parallelogram] at hd
  unfold dupGap
  rw [sub_nonneg,radius_double,radius_double]
  exact hd

theorem walshGap_nonneg {τ : Period d} {a : Vec d} {p : Lattice d}
    (hp : Nearest τ a p) (ν : Bits d) (u : Lattice d) :
    0 ≤ walshGap τ a p ν u := by
  have hd := hp (coset ν u)
  rw [coset_center,sqdist_twice] at hd
  unfold walshGap
  rw [sub_nonneg,← scale_four,radius_double,radius_double]
  change _ ≤ 2 * (2 * sqdist τ (embed u-half (a-bits ν)))
  rw [← mul_assoc]
  norm_num
  exact hd

/-- Both normalized corrections have norm at most one. -/
theorem normalized_factors {τ : Period d} {a b : Vec d} {p r : Lattice d}
    (hp : Nearest τ a p) (hr : Nearest τ b r) (ν η : Bits d) (u v : Lattice d) :
    ‖weight (-dupGap τ a b p r ν u v)‖ ≤ 1 ∧
      ‖weight (-walshGap τ a p ν u) * wave (dot (bits ν-a) (half (bits η)))‖ ≤ 1 := by
  rw [norm_mul,wave_norm,mul_one]
  exact ⟨weight_norm (dupGap_nonneg hp hr ν u v),weight_norm (walshGap_nonneg hp ν u)⟩

theorem normalized_duplication {τ : Period d} (hτ : PositiveImag τ)
    (a b w z : Vec d) (p r : Lattice d) (u v : Bits d → Lattice d) :
    T τ a w p * T τ b z r =
    ∑ ν : Bits d, weight (-dupGap τ a b p r ν (u ν) (v ν)) *
      T (scale 2 τ) (plusCenter a b ν) (w+z) (u ν) *
      T (scale 2 τ) (minusCenter a b ν) (w-z) (v ν) := by
  rw [T_as_product,T_as_product,mul_mul_mul_comm,weight_add,hτ.duplication,mul_sum]
  apply sum_congr rfl
  intro ν _
  rw [T_as_product,T_as_product]
  have h : ∀ x y z : ℝ, weight (-(y+z-x)) * weight y * weight z = weight x := by
    intro x y z
    rw [weight_add,weight_add]
    congr 1
    ring
  unfold dupGap plusCenter minusCenter
  rw [← mul_assoc (weight _) (weight _) (theta _ _ _),mul_mul_mul_comm,
    h]

theorem normalized_walsh {τ : Period d} (hτ : PositiveImag τ)
    (a w : Vec d) (η : Bits d) (p : Lattice d) (u : Bits d → Lattice d) :
    T τ a (w+half (bits η)) p =
    ∑ ν : Bits d, weight (-walshGap τ a p ν (u ν)) *
      wave (dot (bits ν-a) (half (bits η))) *
      T (scale 4 τ) (walshCenter a ν) (twice w) (u ν) := by
  rw [T_as_product,hτ.walsh,mul_sum]
  apply sum_congr rfl
  intro ν _
  rw [T_as_product]
  have h : ∀ x y : ℝ, weight (-(y-x)) * weight y = weight x := by
    intro x y
    rw [weight_add]
    congr 1
    ring
  unfold walshGap walshCenter
  rw [mul_mul_mul_comm, h]

/-! ## The half-characteristic tables used by the recursion -/

/-- (a,z) can be read from the table with baseline (c,w), after integral
center and frequency translations. -/
def InTable (c w a z : Vec d) : Prop :=
  ∃ (δ η : Bits d) (k l : Lattice d),
    a = c + half (bits δ) + embed k ∧ z = w + half (bits η) + embed l

theorem embed_add (u v : Lattice d) : embed (u+v) = embed u + embed v := by
  funext i
  simp [embed]

theorem embed_sub (u v : Lattice d) : embed (u-v) = embed u - embed v := by
  funext i
  simp [embed]

theorem embed_neg (u : Lattice d) : embed (-u) = -embed u := by
  funext i
  simp [embed]

theorem split_offset (u : Lattice d) :
    ∃ (δ : Bits d) (k : Lattice d), half (embed u) = half (bits δ) + embed k := by
  obtain ⟨⟨δ,k⟩, he⟩ := (cosetEquiv d).surjective u
  change coset δ k = u at he
  subst u
  refine ⟨δ,k,?_⟩
  funext i
  simp only [half,embed,coset,bits,Pi.add_apply]
  push_cast
  ring

theorem half_shifts_in_table (c w : Vec d) (u v : Lattice d) :
    InTable c w (c + half (embed u)) (w + half (embed v)) := by
  obtain ⟨δ,k,hu⟩ := split_offset u
  obtain ⟨η,l,hv⟩ := split_offset v
  exact ⟨δ,η,k,l,by rw [hu,add_assoc],by rw [hv,add_assoc]⟩

/-- Integral frequency reduction contributes the phase with a minus sign
evaluated at the child center before the integral translation. -/
theorem InTable.read {τ : Period d} {c w a z : Vec d} (h : InTable c w a z)
    {p : Lattice d} (hp : Nearest τ a p) :
    ∃ (δ η : Bits d) (q l : Lattice d),
      Nearest τ (c+half (bits δ)) q ∧
      T τ a z p = wave (-dot (embed l) (c+half (bits δ))) *
        T τ (c+half (bits δ)) (w+half (bits η)) q := by
  obtain ⟨δ,η,k,l,ha,hz⟩ := h
  subst a z
  refine ⟨δ,η,p-k,l,?_,?_⟩
  · have hh := hp.translate (-k)
    simp only [embed_neg,← sub_eq_add_neg,add_sub_cancel_right] at hh
    exact hh
  · have hh := T_translate τ (c+half (bits δ)) (w+half (bits η)) k l (p-k)
    rw [sub_add_cancel] at hh
    exact hh

def diff (δ ε : Bits d) : Bits d := fun i => parity (intBits δ i + intBits ε i)
def carryPlus (δ ε : Bits d) : Lattice d := fun i => (intBits δ i + intBits ε i)/2
def carryMinus (δ ε : Bits d) : Lattice d := fun i => (intBits δ i - intBits ε i)/2

theorem diff_plus (δ ε : Bits d) (i : Fin d) :
    bits δ i + bits ε i = 2 * embed (carryPlus δ ε) i + bits (diff δ ε) i := by
  have h : intBits δ i + intBits ε i = 2 * (carryPlus δ ε i) + intBits (diff δ ε) i := by
    simp only [carryPlus,intBits,diff,parity]
    omega
  unfold bits embed
  exact_mod_cast h

theorem diff_minus (δ ε : Bits d) (i : Fin d) :
    bits δ i - bits ε i = 2 * embed (carryMinus δ ε) i + bits (diff δ ε) i := by
  have h : intBits δ i - intBits ε i = 2 * (carryMinus δ ε i) + intBits (diff δ ε) i := by
    simp only [carryMinus,intBits,diff,parity]
    omega
  unfold bits embed
  exact_mod_cast h

/-- The two duplication centers share a single baseline offset
(δ XOR ε)/4. In particular, a negative quarter coordinate is in the
same half-integer class as its positive counterpart. -/
theorem duplication_tables (a w : Vec d) (δ ε η ζ ν : Bits d) :
    InTable (a+half (half (bits (diff δ ε)))) (twice w)
      (plusCenter (a+half (bits δ)) (a+half (bits ε)) ν)
      ((w+half (bits η))+(w+half (bits ζ))) ∧
    InTable (half (half (bits (diff δ ε)))) 0
      (minusCenter (a+half (bits δ)) (a+half (bits ε)) ν)
      ((w+half (bits η))-(w+half (bits ζ))) := by
  constructor
  · convert half_shifts_in_table (a+half (half (bits (diff δ ε)))) (twice w)
      (carryPlus δ ε - intBits ν) (intBits η + intBits ζ) using 1
    · funext i
      rw [embed_sub]
      change ((a i + bits δ i / 2 + (a i + bits ε i / 2) - bits ν i) / 2) =
        a i + bits (diff δ ε) i / 2 / 2 + (embed (carryPlus δ ε) i - bits ν i) / 2
      linarith [diff_plus δ ε i]
    · rw [embed_add]
      funext i
      simp only [twice,half,Pi.add_apply,bits]
      ring
  · convert half_shifts_in_table (half (half (bits (diff δ ε)))) 0
      (carryMinus δ ε - intBits ν) (intBits η - intBits ζ) using 1
    · funext i
      rw [embed_sub]
      change ((a i + bits δ i / 2 - (a i + bits ε i / 2) - bits ν i) / 2) =
        bits (diff δ ε) i / 2 / 2 + (embed (carryMinus δ ε) i - bits ν i) / 2
      linarith [diff_minus δ ε i]
    · rw [embed_sub]
      funext i
      simp only [half,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,bits]
      ring

theorem walsh_table (a w : Vec d) (ν : Bits d) :
    InTable (half a) (twice w) (walshCenter a ν) (twice w) := by
  have h := half_shifts_in_table (half a) (twice w) (-intBits ν) 0
  rw [embed_zero,half_zero,add_zero,embed_neg] at h
  have hc : walshCenter a ν = half a + half (-embed (intBits ν)) := by
    funext i
    simp only [walshCenter,bits,half,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    ring
  rw [hc]
  exact h

theorem same_center_tables (a w : Vec d) (δ η ζ ν : Bits d) :
    InTable a (twice w) (plusCenter (a+half (bits δ)) (a+half (bits δ)) ν)
      ((w+half (bits η))+(w+half (bits ζ))) ∧
    InTable 0 0 (minusCenter (a+half (bits δ)) (a+half (bits δ)) ν)
      ((w+half (bits η))-(w+half (bits ζ))) := by
  have hd : diff δ δ = 0 := by
    funext i
    apply Fin.ext
    simp only [diff,parity,Pi.zero_apply,Fin.val_zero]
    omega
  simpa only [hd,bits_zero,half_zero,add_zero] using duplication_tables a w δ δ η ζ ν

def basisBit (j : Fin d) : Bits d := fun i => if i=j then 1 else 0

/-- For adjacent centers the baseline offset is the j-th quarter unit
vector, for both child tables. -/
theorem adjacent_center_tables (a w : Vec d) (δ ε η ζ ν : Bits d) (j : Fin d)
    (h : ∀ i, δ i ≠ ε i ↔ i=j) :
    InTable (a+half (half (bits (basisBit j)))) (twice w)
      (plusCenter (a+half (bits δ)) (a+half (bits ε)) ν)
      ((w+half (bits η))+(w+half (bits ζ))) ∧
    InTable (half (half (bits (basisBit j)))) 0
      (minusCenter (a+half (bits δ)) (a+half (bits ε)) ν)
      ((w+half (bits η))-(w+half (bits ζ))) := by
  have hd : diff δ ε = basisBit j := by
    funext i
    have h' := h i
    apply Fin.ext
    simp only [diff,parity,intBits,basisBit]
    split
    · rename_i hi
      have hn := h'.mpr hi
      rw [Fin.val_one]
      omega
    · rename_i hi
      have he := not_not.mp (mt h'.mp hi)
      rw [he,Fin.val_zero]
      omega
  simpa only [hd] using duplication_tables a w δ ε η ζ ν

/-! ## Local stability of table reconstruction

The lemmas here are deterministic inequalities for complex input errors.
They do not assume a particular implementation of complex arithmetic. -/

section Stability

variable {L U ε E : ℝ}

theorem anchor_from_squares {ι : Type} (z b : ι → ℂ) (i : ι) (hL : 0 < L)
    (hlarge : ∃ j, 2*L ≤ ‖z j‖)
    (he : ε < L^2/16) (hb : ∀ j, ‖b j-(z j)^2‖ ≤ ε)
    (hmax : ∀ j, ‖b j‖ ≤ ‖b i‖) : L ≤ ‖z i‖ := by
  obtain ⟨j,hj⟩ := hlarge
  have h₁ := (norm_sub_norm_le (b i) ((z i)^2)).trans (hb i)
  have h₂ := norm_sub_norm_le ((z j)^2) (b j)
  rw [norm_pow] at h₁
  rw [norm_sub_rev,norm_pow] at h₂
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [hmax j,hb j,pow_le_pow_left₀ (by linarith : 0 ≤ 2*L) hj 2]

theorem anchor_from_values {ι : Type} (z b : ι → ℂ) (i : ι) (hL : 0 < L)
    (hlarge : ∃ j, 2*L ≤ ‖z j‖)
    (hb : ∀ j, ‖b j-z j‖ ≤ L/16) (hmax : ∀ j, ‖b j‖ ≤ ‖b i‖) : L ≤ ‖z i‖ := by
  obtain ⟨j,hj⟩ := hlarge
  have h₁ := (norm_sub_norm_le (b i) (z i)).trans (hb i)
  have h₂ := norm_sub_norm_le (z j) (b j)
  rw [norm_sub_rev] at h₂
  linarith [hmax j,hb j]

theorem selected_component {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    (a w : Vec d) {p : Lattice d} (hp : Nearest τ a p)
    (b : Bits d → ℂ) (i : Bits d)
    (hL : 0 < L) (hsmall : 2*L ≤ (2:ℝ)^(-(L₁ d : ℤ)))
    (he : ε < L^2/16)
    (hb : ∀ j, ‖b j-(T τ a (w+half (bits j)) p)^2‖ ≤ ε)
    (hmax : ∀ j, ‖b j‖ ≤ ‖b i‖) :
    L ≤ ‖T τ a (w+half (bits i)) p‖ := by
  obtain ⟨j,hj⟩ := peak_attained τ a w p
  exact anchor_from_squares (fun k => T τ a (w+half (bits k)) p) b i hL
    ⟨j,hsmall.trans ((peak_lower hτ hs a w hp).trans hj.le)⟩ he hb hmax

theorem complex_separation (u z : ℂ) : 2*‖z‖ ≤ ‖u-z‖ + ‖u+z‖ := by
  have h := norm_sub_le (u+z) (u-z)
  rw [show u+z-(u-z) = 2*z by ring,norm_mul,add_comm ‖u+z‖] at h
  norm_num at h
  exact h

theorem via_middle (u v w : ℂ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
  have h := norm_add_le (u-v) (v-w)
  rw [sub_add_sub_cancel] at h
  exact h

/-- u and -u are the exact roots of the approximated square. r and s
approximate those two roots, and r is the one closer to a rough anchor y.
The conclusion bounds the recovered value and excludes an ambiguous tie. -/
theorem root_sign (u z r s y : ℂ) (hL : 0 < L) (hz : L ≤ ‖z‖)
    (hsq : ‖u^2-z^2‖ ≤ ε) (hr : ‖r-u‖ ≤ ε) (hs : ‖s-(-u)‖ ≤ ε)
    (hy : ‖y-z‖ ≤ L/16) (hsep : ε/L+ε < L/8)
    (hsel : ‖r-y‖ ≤ ‖s-y‖) :
    ‖r-z‖ ≤ ε/L+ε ∧ ‖r-y‖ < ‖s-y‖ := by
  have hprod : ‖u-z‖ * ‖u+z‖ ≤ ε := by
    rw [← norm_mul, show (u-z)*(u+z) = u^2-z^2 by ring]
    exact hsq
  have h₀ := complex_separation u z
  have hr₀ := via_middle u r z
  rw [norm_sub_rev u r] at hr₀
  have hs₀ := via_middle s (-u) z
  have hr₁ := via_middle r y z
  have hs₁ := via_middle s z y
  rw [norm_sub_rev z] at hs₁
  have hn : ‖-u-z‖ = ‖u+z‖ := by rw [show -u-z=-(u+z) by ring,norm_neg]
  rw [hn] at hs₀
  have hpos : L ≤ ‖u+z‖ := by
    by_contra! hbad
    have hm : L ≤ ‖u-z‖ := by linarith
    have hh : ‖u+z‖ ≤ ε/L := by
      rw [le_div_iff₀ hL,mul_comm]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans hprod
    linarith
  have hu : ‖u-z‖ ≤ ε/L := by
    rw [le_div_iff₀ hL]
    exact (mul_le_mul_of_nonneg_left hpos (norm_nonneg _)).trans hprod
  have hh : ‖r-z‖ ≤ ε/L+ε := by linarith [via_middle r u z]
  refine ⟨hh,?_⟩
  have h₁ := via_middle r z y
  rw [norm_sub_rev z] at h₁
  have h₂ := via_middle (-u) s z
  rw [hn,norm_sub_rev (-u) s] at h₂
  have hε : 0 ≤ ε := (norm_nonneg _).trans hr
  linarith [via_middle s y z,div_nonneg hε hL.le]

/-- Stability of recovering w from an approximated product z w and a
previously recovered anchor. The final additional ε accounts for division
rounding. -/
theorem division_error (z w p y r : ℂ) (hL : 0 < L) (hz : L ≤ ‖z‖)
    (hw : ‖w‖ ≤ U) (hp : ‖p-z*w‖ ≤ ε)
    (hy : ‖y-z‖ ≤ E) (hE : E ≤ L/2) (hr : ‖r-p/y‖ ≤ ε) :
    ‖r-w‖ ≤ 2*(ε+U*E)/L + ε := by
  have h₁ := norm_sub_norm_le z y
  rw [norm_sub_rev] at h₁
  have hl : L/2 ≤ ‖y‖ := by linarith
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h₂ := norm_add_le (p-z*w) ((z-y)*w)
  rw [show p-z*w+(z-y)*w = p-w*y by ring,norm_mul,norm_sub_rev z y] at h₂
  have he : ‖p-w*y‖ ≤ ε+U*E := by
    rw [mul_comm U]
    exact h₂.trans (add_le_add hp (mul_le_mul hy hw (norm_nonneg _) ((norm_nonneg _).trans hy)))
  have h₃ : ‖p/y-w‖ ≤ 2*(ε+U*E)/L := by
    rw [le_div_iff₀ hL]
    have he' : ‖p/y-w‖ * ‖y‖ ≤ ε+U*E := by
      rw [← norm_mul,sub_mul,div_mul_cancel₀ p hn]
      exact he
    nlinarith [mul_le_mul_of_nonneg_left hl (norm_nonneg (p/y-w))]
  linarith [via_middle r (p/y) w]

theorem approx_mul {x y x' y' : ℂ} {A : ℝ}
    (hA : ‖x‖ ≤ A) (hx : ‖x'-x‖ ≤ ε) (hε : ε ≤ 1) (hy : ‖y'-y‖ ≤ E) :
    ‖x'*y'-x*y‖ ≤ ε * ‖y‖ + (A+1) * E := by
  have h : ‖x'‖ ≤ A+1 := by linarith [norm_sub_norm_le x' x]
  have h₀ := norm_add_le ((x'-x)*y) (x'*(y'-y))
  rw [show (x'-x)*y+x'*(y'-y)=x'*y'-x*y by ring,norm_mul,norm_mul] at h₀
  exact h₀.trans (add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    (mul_le_mul h hy (norm_nonneg _) ((norm_nonneg _).trans h)))

def AccurateProduct (U ε k : ℝ) (z z' : ℂ) : Prop :=
  ‖z‖ ≤ (U+1)^2 ∧ ‖z'-z‖ ≤ k*(U+1)^2*ε

theorem product_base {x y x' y' : ℂ} (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U)
    (hx' : ‖x'-x‖ ≤ ε) (hy' : ‖y'-y‖ ≤ ε) (hε : ε ≤ 1) :
    AccurateProduct U ε 2 (x*y) (x'*y') := by
  have h₀ := (norm_nonneg _).trans hx
  have he := (norm_nonneg _).trans hx'
  constructor
  · rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) h₀).trans (by nlinarith)
  · apply (approx_mul hx hx' hε hy').trans
    calc
      _ ≤ ε * U + (U+1)*ε :=
        add_le_add_left (mul_le_mul_of_nonneg_left hy he) _
      _ = (2*U+1)*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) he

theorem AccurateProduct.extend {z z' p p' : ℂ} {k : ℝ}
    (h : AccurateProduct U ε k z z') (hp : ‖p‖ ≤ 1)
    (hp' : ‖p'-p‖ ≤ ε) (hε : ε ≤ 1) :
    AccurateProduct U ε (1+2*k) (p*z) (p'*z') := by
  constructor
  · rw [norm_mul]
    exact (mul_le_mul hp h.1 (norm_nonneg _) zero_le_one).trans (one_mul _).le
  · apply (approx_mul hp hp' hε h.2).trans
    have he := (norm_nonneg _).trans hp'
    calc
      _ ≤ ε*(U+1)^2 + (1+1)*(k*(U+1)^2*ε) :=
        add_le_add_left (mul_le_mul_of_nonneg_left h.1 he) _
      _ = _ := by ring

/-- A summand consists of at most two child values and three factors of
modulus at most one (the Gaussian correction and two lookup phases).
For a shorter product one can insert exact factors 1. -/
theorem five_factor_error {x y p r g x' y' p' r' g' : ℂ}
    (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U) (hp : ‖p‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hx' : ‖x'-x‖ ≤ ε) (hy' : ‖y'-y‖ ≤ ε) (hp' : ‖p'-p‖ ≤ ε)
    (hr' : ‖r'-r‖ ≤ ε) (hg' : ‖g'-g‖ ≤ ε) (hε : ε ≤ 1) :
    ‖g'*(r'*(p'*(x'*y'))) - g*(r*(p*(x*y)))‖ ≤ 23*(U+1)^2*ε := by
  have h := (((product_base hx hy hx' hy' hε).extend hp hp' hε).extend hr hr' hε).extend hg hg' hε
  have hk : 1+2*(1+2*(1+2*(2:ℝ))) = 23 := by norm_num
  rw [hk] at h
  exact h.2

theorem sum_table_error (f g : Bits d → ℂ) (he : 0 ≤ ε)
    (h : ∀ ν, ‖g ν - f ν‖ ≤ 23*(U+1)^2*ε) :
    ‖(∑ ν, g ν) - ∑ ν, f ν‖ ≤ (2:ℝ)^(d+8)*(U+1)^2*ε := by
  rw [← sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _ν : Bits d, 23*(U+1)^2*ε := sum_le_sum (fun ν _ => h ν)
    _ = (2:ℝ)^d * (23*(U+1)^2*ε) := by simp [Bits]
    _ ≤ _ := by
      rw [pow_add,mul_assoc ((2:ℝ)^d * 2^8),mul_assoc ((2:ℝ)^d),
        mul_assoc (23:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

/-- Growth of one division error, expressed as a multiple of a running
bound A dominating both the product error ε and the input error E. -/
theorem division_growth {A : ℝ} (hL : 0 < L) (hl : L ≤ 1) (hU : 1 ≤ U)
    (hA : 0 ≤ A) (he : ε ≤ A) (hE : E ≤ A) :
    2*(ε+U*E)/L+ε ≤ (8*U/L)*A := by
  rw [div_mul_eq_mul_div]
  have h₁ : U*E ≤ U*A := mul_le_mul_of_nonneg_left hE (zero_le_one.trans hU)
  have h₂ : ε*L ≤ A := (mul_le_mul_of_nonneg_right he hL.le).trans
    (by simpa using mul_le_mul_of_nonneg_left hl hA)
  have h₃ : A ≤ U*A := by simpa using mul_le_mul_of_nonneg_right hU hA
  apply le_of_mul_le_mul_right _ hL
  rw [add_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
  linarith

end Stability

/-! ## Explicit working precision for the product-to-value recovery paths

The budget bounds are in real arithmetic and cover absolute errors. They
are independent of how the root, exponential and division approximations
are obtained. An implementation of the rounding operations is outside
these theorems. -/

def magnitude (d : ℕ) : ℝ := 2^(d+A₀ d)
def threshold (d : ℕ) : ℝ := ((2:ℝ)^(L₁ d+1))⁻¹
def extra (d : ℕ) : ℕ := 100*(d+2)*(L₁ d + A₀ d + d + 5)
def productError (d s : ℕ) : ℝ :=
  2^(d+8)*(magnitude d+1)^2*((2:ℝ)^(s+extra d))⁻¹
def amplification (d : ℕ) : ℝ := 8*magnitude d / threshold d
def allowance (d s j : ℕ) : ℝ := amplification d ^ j * productError d s

theorem threshold_pos (d : ℕ) : 0 < threshold d := by unfold threshold; positivity

theorem threshold_small (d : ℕ) : threshold d ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem threshold_double (d : ℕ) : 2*threshold d = (2:ℝ)^(-(L₁ d : ℤ)) := by
  rw [threshold,zpow_neg,zpow_natCast,pow_succ,mul_inv]
  ring

theorem magnitude_ge (d : ℕ) : 1 ≤ magnitude d := one_le_pow₀ (by norm_num)

theorem productError_pos (d s : ℕ) : 0 < productError d s := by
  unfold productError magnitude
  positivity

def perStep (d : ℕ) := 3+(d+A₀ d)+(L₁ d+1)

theorem amplification_eq (d : ℕ) : amplification d = 2^(perStep d) := by
  rw [amplification,threshold,magnitude,div_eq_mul_inv,inv_inv,
    perStep]
  conv_rhs => rw [pow_add,pow_add]
  norm_num

theorem amplification_ge (d : ℕ) : 1 ≤ amplification d := by
  rw [amplification_eq]
  exact one_le_pow₀ (by norm_num)

theorem allowance_ge (d s j : ℕ) : productError d s ≤ allowance d s j := by
  have h : 1 ≤ amplification d ^ j := one_le_pow₀ (amplification_ge d)
  simpa only [one_mul, allowance] using mul_le_mul_of_nonneg_right h (productError_pos d s).le

theorem allowance_pos (d s j : ℕ) : 0 < allowance d s j :=
  (productError_pos d s).trans_le (allowance_ge d s j)

def productExponent (d : ℕ) := d+8+(d+A₀ d+1)*2

theorem productError_upper (d s : ℕ) :
    productError d s ≤ 2^(productExponent d) * ((2:ℝ)^(s+extra d))⁻¹ := by
  unfold productError
  rw [productExponent,pow_add (2:ℝ) (d+8) _,pow_mul]
  have h : magnitude d + 1 ≤ (2:ℝ)^(d+A₀ d+1) := by
    rw [pow_succ]
    have h₀ := magnitude_ge d
    unfold magnitude at h₀ ⊢
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold magnitude; positivity) h 2)
      (by positivity)) (by positivity)

theorem sufficient_bits (d : ℕ) :
    perStep d * (d+2) + productExponent d + 2*L₁ d+6 < extra d := by
  unfold perStep productExponent extra
  nlinarith

theorem allowance_small (d s j : ℕ) (hj : j ≤ d+2) :
    allowance d s j < ((2:ℝ)^(s+2*L₁ d+6))⁻¹ := by
  have h₁ : allowance d s j ≤
      2^(perStep d*j + productExponent d)*((2:ℝ)^(s+extra d))⁻¹ := by
    rw [allowance,amplification_eq,← pow_mul,pow_add _ (perStep d*j) _,mul_assoc]
    exact mul_le_mul_of_nonneg_left (productError_upper d s) (by positivity)
  apply lt_of_le_of_lt h₁
  rw [← div_eq_mul_inv,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  have h := Nat.mul_le_mul_left (perStep d) hj
  have h' := sufficient_bits d
  omega

theorem allowance_target (d s j : ℕ) (hj : j ≤ d+2) :
    allowance d s j < ((2:ℝ)^s)⁻¹ ∧ allowance d s j < threshold d/2 ∧
      allowance d s j < threshold d^2/16 := by
  have h := allowance_small d s j hj
  have h₁ : threshold d / 2 = ((2:ℝ)^(L₁ d+2))⁻¹ := by
    rw [threshold,div_eq_mul_inv,← mul_inv,← pow_succ]
  have h₂ : threshold d ^ 2 / 16 = ((2:ℝ)^(2*L₁ d+6))⁻¹ := by
    rw [threshold,inv_pow,div_eq_mul_inv,← mul_inv,← pow_mul,
      show 2*L₁ d+6 = (L₁ d+1)*2+4 by omega,pow_add]
    norm_num
  rw [h₁,h₂]
  refine ⟨h.trans_le ?_,h.trans_le ?_,h.trans_le ?_⟩
  all_goals
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem productError_small (d s : ℕ) : productError d s < threshold d^2/16 := by
  have h := (allowance_target d s 0 (by omega)).2.2
  simpa only [allowance,pow_zero,one_mul] using h

theorem rootError_small (d s : ℕ) :
    productError d s / threshold d + productError d s < threshold d / 8 := by
  have h := productError_small d s
  have h₀ := threshold_pos d
  have h₁ := threshold_small d
  have h₂ : productError d s / threshold d < threshold d / 16 := by
    rw [div_lt_iff₀ h₀]
    nlinarith
  nlinarith

theorem rough_precision (d : ℕ) :
    ((2:ℝ)^(4*L₁ d+32))⁻¹ < threshold d/16 := by
  rw [threshold,div_eq_mul_inv,← mul_inv,show (16:ℝ) = 2^4 by norm_num,
    ← pow_add,inv_lt_inv₀ (by positivity) (by positivity)]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem rootError_start (d s : ℕ) :
    productError d s / threshold d + productError d s ≤ allowance d s 1 := by
  rw [allowance,pow_one,amplification,div_mul_eq_mul_div]
  have h := threshold_pos d
  apply le_of_mul_le_mul_right _ h
  rw [add_mul,div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
  have h₁ := mul_le_mul_of_nonneg_left (threshold_small d) (productError_pos d s).le
  have h₂ := mul_le_mul_of_nonneg_right (magnitude_ge d) (productError_pos d s).le
  linarith [productError_pos d s]

/-- A path starts either from the directly computed Walsh anchor (error
at most ε) or a sign-selected root (error at most ε/λ+ε). Each subsequent
step uses a product and a division. This bounds all paths up to d+1 steps. -/
theorem path_bound (d s : ℕ) (E : ℕ → ℝ)
    (h₀ : E 0 ≤ productError d s / threshold d + productError d s)
    (hstep : ∀ j < d+1, E j ≤ threshold d/2 →
      E (j+1) ≤ 2*(productError d s + magnitude d * E j) / threshold d + productError d s)
    (j : ℕ) (hj : j ≤ d+1) :
    E j < ((2:ℝ)^s)⁻¹ ∧ E j < threshold d/2 := by
  have h : E j ≤ allowance d s (j+1) := by
    induction j with
    | zero => exact h₀.trans (rootError_start d s)
    | succ j ih =>
      have hi := ih (by omega)
      have hsmall := hi.trans ((allowance_target d s (j+1) (by omega)).2.1.le)
      have h₁ := hstep j (by omega) hsmall
      have h₂ := division_growth (threshold_pos d) (threshold_small d) (magnitude_ge d)
        (allowance_pos d s (j+1)).le (allowance_ge d s (j+1)) hi
      apply (h₁.trans h₂).trans
      rw [allowance,allowance,pow_succ' _ (j+1),mul_assoc,amplification]
  have h₁ := allowance_target d s (j+1) (by omega)
  exact ⟨h.trans_lt h₁.1,h.trans_lt h₁.2.1⟩

/-! ## Specialization of the stability estimates to the constants above -/

/-- A path through the half-center cube can follow the coordinates in order.
Taking an already-zero bit causes a harmless repeated center. -/
def prefixBits (δ : Bits d) (j : ℕ) : Bits d :=
  fun i => if i.val < j then δ i else 0

theorem prefix_start (δ : Bits d) : prefixBits δ 0 = 0 := by
  funext i
  simp [prefixBits]

theorem prefix_end (δ : Bits d) : prefixBits δ d = δ := by
  funext i
  simp [prefixBits,i.isLt]

theorem prefix_step (δ : Bits d) (j : Fin d) :
    prefixBits δ j.val = prefixBits δ (j.val+1) ∨
      ∀ i, prefixBits δ j.val i ≠ prefixBits δ (j.val+1) i ↔ i=j := by
  by_cases h : δ j = 0
  · left
    funext i
    by_cases hi : i=j
    · subst i
      simp [prefixBits,h]
    · simp only [prefixBits,show i.val < j.val+1 ↔ i.val < j.val by omega]
  · right
    intro i
    by_cases hi : i=j
    · subst i
      simp [prefixBits,Ne.symm h]
    · simp only [prefixBits,show i.val < j.val+1 ↔ i.val < j.val by omega]
      simp [hi]

theorem pivot_from_squares {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    (a w : Vec d) {p : Lattice d} (hp : Nearest τ a p)
    (s : ℕ) (b : Bits d → ℂ) (i : Bits d)
    (hb : ∀ j, ‖b j - T τ a (w+half (bits j)) p ^ 2‖ ≤ productError d s)
    (hmax : ∀ j, ‖b j‖ ≤ ‖b i‖) :
    threshold d ≤ ‖T τ a (w+half (bits i)) p‖ :=
  selected_component hτ hs a w hp b i (threshold_pos d) (threshold_double d).le
    (productError_small d s) hb hmax

theorem pivot_from_rough_values {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    (a w : Vec d) {p : Lattice d} (hp : Nearest τ a p)
    (b : Bits d → ℂ) (i : Bits d)
    (hb : ∀ j, ‖b j - T τ a (w+half (bits j)) p‖ ≤ ((2:ℝ)^(4*L₁ d+32))⁻¹)
    (hmax : ∀ j, ‖b j‖ ≤ ‖b i‖) :
    threshold d ≤ ‖T τ a (w+half (bits i)) p‖ := by
  apply anchor_from_values (fun j => T τ a (w+half (bits j)) p) b i (threshold_pos d)
  · obtain ⟨j,hj⟩ := peak_attained τ a w p
    exact ⟨j,(threshold_double d).le.trans ((peak_lower hτ hs a w hp).trans hj.le)⟩
  · exact fun j => (hb j).trans (rough_precision d).le
  · exact hmax

theorem square_start (d n : ℕ) (u z r s y : ℂ)
    (hz : threshold d ≤ ‖z‖) (hsq : ‖u^2-z^2‖ ≤ productError d n)
    (hr : ‖r-u‖ ≤ productError d n) (hs : ‖s-(-u)‖ ≤ productError d n)
    (hy : ‖y-z‖ ≤ ((2:ℝ)^(4*L₁ d+32))⁻¹)
    (hsel : ‖r-y‖ ≤ ‖s-y‖) :
    ‖r-z‖ ≤ productError d n / threshold d + productError d n ∧ ‖r-y‖ < ‖s-y‖ :=
  root_sign u z r s y (threshold_pos d) hz hsq hr hs (hy.trans (rough_precision d).le)
    (rootError_small d n) hsel

/-- A complex recovery path. z are exact entries, y are the approximations,
and P j approximates the nonconjugated product z j * z (j+1). The parent
anchor itself is never zero at the prescribed precision. -/
theorem recovery_path (d s : ℕ) (z y P : ℕ → ℂ)
    (hstart : ‖y 0-z 0‖ ≤ productError d s / threshold d + productError d s)
    (hbig : ∀ j < d+1, threshold d ≤ ‖z j‖)
    (hsmall : ∀ j < d+1, ‖z (j+1)‖ ≤ magnitude d)
    (hprod : ∀ j < d+1, ‖P j - z j*z (j+1)‖ ≤ productError d s)
    (hdiv : ∀ j < d+1, y j ≠ 0 → ‖y (j+1)-P j/y j‖ ≤ productError d s)
    (j : ℕ) (hj : j ≤ d+1) :
    ‖y j-z j‖ < ((2:ℝ)^s)⁻¹ ∧ ‖y j-z j‖ < threshold d/2 := by
  refine path_bound d s (fun i => ‖y i-z i‖) hstart ?_ j hj
  intro i hi he
  have hne : y i ≠ 0 := by
    intro h
    change ‖y i-z i‖ ≤ threshold d/2 at he
    rw [h,zero_sub,norm_neg] at he
    linarith [hbig i hi,threshold_pos d]
  exact division_error (z i) (z (i+1)) (P i) (y i) (y (i+1)) (threshold_pos d)
    (hbig i hi) (hsmall i hi) (hprod i hi) le_rfl he (hdiv i hi hne)

/-- The node sum of precomputed products incurs at most the stated
product error when each summand satisfies five_factor_error. -/
theorem product_budget (d s : ℕ) (f g : Bits d → ℂ)
    (h : ∀ ν, ‖g ν - f ν‖ ≤ 23*(magnitude d+1)^2 * ((2:ℝ)^(s+extra d))⁻¹) :
    ‖(∑ ν, g ν) - ∑ ν, f ν‖ ≤ productError d s :=
  sum_table_error f g (by positivity) h

/-- Estimate at a terminal node with per-summand absolute error supplied.
The terminal truncation tail and the rounding errors are both included. -/
theorem terminal_with_roundoff {τ : Period d} (hτ : PositiveImag τ) (hs : Separated τ)
    {s R : ℕ} (hR : s+d+A₀ d+8 ≤ R)
    {a : Vec d} (w : Vec d) {p : Lattice d} (hp : Nearest (scale (R:ℝ) τ) a p)
    {v : Bits d → Lattice d} (hv : ∀ ν, NearCoset (scale (R:ℝ) τ) a ν (v ν))
    (b : Bits d → ℂ)
    (hb : ∀ ν, ‖b ν - normalizedTerm (scale (R:ℝ) τ) a w p (coset ν (v ν))‖ ≤
      ((2:ℝ)^(s+d+8))⁻¹) :
    ‖(∑ ν, b ν) - T (scale (R:ℝ) τ) a w p‖ < ((2:ℝ)^s)⁻¹ := by
  let σ := scale (R:ℝ) τ
  have ht := terminal_error hτ hs hR w hp hv
  rw [norm_sub_rev,zpow_neg,zpow_natCast] at ht
  have herr : ‖(∑ ν, b ν) - leaf σ a w p v‖ ≤ ((2:ℝ)^(s+8))⁻¹ := by
    rw [leaf,← sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _ν : Bits d, ((2:ℝ)^(s+d+8))⁻¹ := sum_le_sum (fun ν _ => hb ν)
      _ = _ := by
        simp only [sum_const,card_univ,Bits,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat]
        rw [show s+d+8=d+(s+8) by omega,pow_add (2:ℝ) d _,mul_inv,
          ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  apply lt_of_le_of_lt (via_middle _ (leaf σ a w p v) _)
  apply lt_of_le_of_lt (add_le_add herr ht)
  rw [pow_add (2:ℝ) s _,mul_inv]
  have h : (0:ℝ) < ((2:ℝ)^s)⁻¹ := by positivity
  norm_num
  linarith

end BinaryEC.Duplication
