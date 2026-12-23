import ECSolve.GaussGrid
import ECSolve.GaussCodes
import ECSolve.GaussReduce

/-!
# Exterior coefficients with explicit integer codes

The rational phase is reduced modulo one before Taylor evaluation.
The scalar multiplier consists of a signed integer, one inverse root
per active coordinate, and one inverse root per Poisson pivot. The
precision allowance also covers the final conversion to a dyadic code.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson
open BinaryEC.Smoothing (Plan Tag spacing spacing_pos orientation orientation_abs)

variable {d n p P B m I H L : ℕ} {K : Ax d → ℕ}

def activeCount (c : Plan K) := (Finset.univ.filter fun i => (c i).isSome).card

theorem activeCount_le (c : Plan K) : activeCount c ≤ Fintype.card (Ax d) :=
  Finset.card_le_univ _

def polarity {j : ℕ} : Tag j → ℤ
  | none => 1
  | some (_,i,k) => signZ i * signZ k

def amplitude (Δ : ℕ) (c : Plan K) : ℤ :=
  (∏ i, polarity (c i)) * ((Δ:ℤ)^2)^activeCount c

private theorem selected (c : Plan K) (f : Ax d → ℝ) (b : ℝ)
    (hf : ∀ i, f i = if (c i).isSome then b else 1) :
    (∏ i, f i) = b ^ activeCount c := by
  simp_rw [hf]
  rw [← Finset.prod_filter,Finset.prod_const]
  rfl

theorem root_three : root (3*Complex.I) = ((Real.sqrt 3:ℝ):ℂ) := by
  symm
  apply root_unique
  · rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    push_cast
    rw [← mul_assoc,mul_comm (-Complex.I),mul_assoc,neg_mul,Complex.I_mul_I]
    ring
  · rw [Complex.ofReal_re]
    positivity

theorem density_eq (c : Plan K) :
    (densityFactor c:ℂ) = ((root (3*Complex.I))⁻¹)^activeCount c := by
  have he : densityFactor c = (Real.sqrt 3)⁻¹ ^ activeCount c := by
    apply selected c
    intro i
    cases c i <;> simp [axisFactor]
  rw [he,root_three,Complex.ofReal_pow,Complex.ofReal_inv]

theorem amplitude_eq (Δ : ℕ) (c : Plan K) :
    (amplitude Δ c:ℝ) = orientation c * volumeFactor Δ c := by
  have hv : volumeFactor Δ c = ((Δ:ℝ)^2) ^ activeCount c := by
    apply selected c
    intro i
    cases c i <;> simp [jac]
  rw [amplitude,hv,Int.cast_mul,Int.cast_prod,Int.cast_pow,Int.cast_pow,Int.cast_natCast]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    cases c i <;> simp [polarity,Smoothing.polarity,signZ_eq]

theorem amplitude_le (h : Budget n p (Fintype.card (Ax d)) B m P) (c : Plan K) :
    |amplitude (delta P (Fintype.card (Ax d))) c| ≤ (2:ℤ)^P := by
  have ht : |(amplitude (delta P (Fintype.card (Ax d))) c:ℝ)| ≤ (2:ℝ)^P := by
    rw [amplitude_eq,delta_eq _ h.dim,abs_mul,orientation_abs,one_mul,
      abs_of_pos (volumeFactor_pos (spacing_pos h.dim h.big) c),← Real.rpow_natCast]
    apply (volume_bound h c).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) P])
  exact_mod_cast ht

def allowance (P H r : ℕ) : ℕ := P+2+(H+2)*(1+r+1+4*P)

def factorBits (q H L : ℕ) := H + inverseRootBits q H + unitPhaseBits q L

def product (q : ℕ) (t : ℤ) (k : ℕ) (a : ℚ) (zs : List Cq) : Cq :=
  let v := Cq.power (Cq.rootInv q (0,3)) k
  let w := Cq.prod ((t:ℚ),0) v
  let u := Cq.prod w (unitPhasePair q a)
  Cq.prod u (Cq.roots q zs)

noncomputable def intended (t : ℤ) (k : ℕ) (a : ℚ) (zs : List Cq) : ℂ :=
  (t:ℂ) * ((root (3*Complex.I))⁻¹)^k * ThetaPoisson.E (a:ℂ) * scalar zs

theorem product_bound {t : ℤ} {k : ℕ} {a : ℚ} {zs : List Cq}
    (ht : |t| ≤ (2:ℤ)^H) (ha : a.den ≤ 2^L)
    (hz : ∀ z ∈ zs, PoleBits H z) (q : ℕ) :
    ProductBound H (factorBits q H L) q (1+k+1+zs.length) (intended t k a zs)
      (embedPair (product q t k a zs)) := by
  let J := factorBits q H L
  have ht' : ProductBound H J q 1 (t:ℂ) (embedPair ((t:ℚ),0)) := by
    rw [Cq.int_embed]
    refine ProductBound.single ?_ ((int_entry ht).mono (by unfold J factorBits;omega)) ?_
    · rw [Complex.norm_intCast]
      exact_mod_cast ht
    · simp
  have hr : inverseRootBits q H ≤ J := by unfold J factorBits; omega
  have hs : ProductBound H J q 1 (root (3*Complex.I))⁻¹ (embedPair (Cq.rootInv q (0,3))) := by
    have h₃ : (3:ℚ).den ≤ 2^H := by simpa using Nat.one_le_pow H 2 (by decide)
    simpa only [Cq.value,Rat.cast_zero,Rat.cast_ofNat,zero_add] using
      Cq.root_bound (0,3) h₃ (by decide) hr
  have hu : ProductBound H J q 1 (ThetaPoisson.E (a:ℂ)) (embedPair (unitPhasePair q a)) := by
    refine ProductBound.single ?_ (EntryBits.mono (unitPhase_size q L a ha) (by unfold J factorBits;omega)) ?_
    · rw [← Complex.ofReal_ratCast,ThetaPoisson.E_real,Duplication.wave_norm]
      exact one_le_pow₀ (by norm_num)
    · simpa [unitPhase] using unitPhase_error q a
  rw [product,Cq.prod_embed,Cq.prod_embed,Cq.prod_embed,Cq.power_embed]
  exact ((ht'.mul (hs.pow k)).mul hu).mul (Cq.roots_bound hz hr)

def factor (P H : ℕ) (c : Plan K) (zs : List Cq) (a : ℚ) : GaussianInt :=
  let r := Fintype.card (Ax d)
  let q := allowance P H r
  Cq.factor P (product q (amplitude (delta P r) c) (activeCount c) (phaseFraction a) zs)

noncomputable def exactFactor (P : ℕ) (c : Plan K) (zs : List Cq) (a : ℚ) :=
  intended (amplitude (delta P (Fintype.card (Ax d))) c)
    (activeCount c) (phaseFraction a) zs

theorem factor_valid (h : Budget n p (Fintype.card (Ax d)) B m P) (hH : P ≤ H)
    (c : Plan K) {zs : List Cq} (hz : ∀ z ∈ zs, PoleBits H z)
    (hlen : zs.length ≤ 4*P) (a : ℚ) :
    ‖exactFactor P c zs a - decode (P+1) (factor P H c zs a)‖ ≤
      (2:ℝ)^(-((P+1:ℕ):ℝ)) := by
  let r := Fintype.card (Ax d)
  let q := allowance P H r
  have ht := (amplitude_le h c).trans (pow_le_pow_right₀ (by norm_num) hH)
  have ha := Nat.le_pow_clog (by decide : 1 < 2) (phaseFraction a).den
  have hb := product_bound (k:=activeCount c) (a:=phaseFraction a) ht ha hz q
  have hm : 1+activeCount c+1+zs.length ≤ 1+r+1+4*P :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (activeCount_le c) 1) 1) hlen
  have he := hb.final_error (p:=P+2) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _)
  unfold factor
  rw [Cq.factor_eq]
  exact factorCode_valid he

theorem exactFactor_eq (P : ℕ) (c : Plan K) (zs : List Cq) (a b : ℚ) :
    exactFactor P c zs (a+b) =
      outer (spacing P (Fintype.card (Ax d))) c a (scalar zs) * ThetaPoisson.E (b:ℂ) := by
  have hφ : ThetaPoisson.E ((phaseFraction (a+b):ℚ):ℂ) =
      ThetaPoisson.E (a:ℂ) * ThetaPoisson.E (b:ℂ) := by
    rw [← ThetaPoisson.E_add,← Rat.cast_add]
    simpa using phaseFraction_eq (a+b)
  rw [exactFactor,intended,hφ,← density_eq,← Complex.ofReal_intCast,amplitude_eq,
    delta_eq _ Fintype.card_pos,outer,Complex.ofReal_mul,Complex.ofReal_ratCast]
  ring

end ECSolve.Gauss
