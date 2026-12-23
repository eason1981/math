import ThetaReduction
import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Existence of the triangular shortest-projection bases and box data

`shortest_exists` uses the summability of a positive definite Gaussian
to obtain a finite set containing a shortest nonzero lattice vector.
`Shortest.primitive` and `Shortest.extend` extend such a vector to a
unimodular basis. The extension proof uses integer quotient and remainder,
row swaps, transvections, and the determinant formula for a replaced column.

`hkz_fin` proceeds by induction on the dimension. It projects by the real
Schur complement, keeps the shortest vector as first column, and lifts the
projected basis by an integral block diagonal matrix. `hasHKZ` transports
the resulting Gram decomposition to an arbitrary finite type with a
distinguished first axis. The geometric hypotheses `HKZRows` required for
enumeration concern the shortest vectors in the successive projections.
They impose no size reduction on off-diagonal entries.

`finalBasis_exists` removes the geometric hypothesis of the termination
theorem, and `dyadic_box_exists` removes the reduction-data assumption of
`ThetaBox.dyadic_box`. The result is a mathematical existence theorem
with an analytic error and explicit finite output data. It does not bound
the cost or bit complexity of choosing the bases or outer coefficients.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Primitive shortest vectors and their unimodular extensions -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Shortest (V : Matrix ι ι ℝ) (x : ι → ℤ) : Prop :=
  x ≠ 0 ∧ ∀ y : ι → ℤ, y ≠ 0 → lengthSq V x ≤ lengthSq V y

omit [DecidableEq ι] in
lemma length_pos {V : Matrix ι ι ℝ} (hV : Definite V) {x : ι → ℤ}
    (hx : x ≠ 0) : 0 < lengthSq V x := by
  apply hV (realIndex x)
  intro he
  apply hx
  funext i
  exact Int.cast_injective (α:=ℝ) (by
    rw [Pi.zero_apply,Int.cast_zero]
    exact congrFun he i)

omit [DecidableEq ι] in
lemma length_mul (V : Matrix ι ι ℝ) (d : ℤ) (x : ι → ℤ) :
    lengthSq V (d • x) = (d:ℝ)^2 * lengthSq V x := by
  have he : realIndex (d • x) = (d:ℝ) • realIndex x := by
    funext i
    simp [realIndex]
  change realIndex (d • x) ⬝ᵥ V *ᵥ realIndex (d • x) = _
  rw [he,mulVec_smul,smul_dotProduct,dotProduct_smul]
  change (d:ℝ) * ((d:ℝ) * lengthSq V x) = _
  ring

omit [DecidableEq ι] in
theorem Shortest.primitive {V : Matrix ι ι ℝ} (hV : Definite V)
    {x : ι → ℤ} (hx : Shortest V x) {d : ℤ} {z : ι → ℤ} (he : x = d • z) :
    IsUnit d := by
  have hn : z ≠ 0 := fun hz => hx.1 (by rw [he,hz,smul_zero])
  have hd : d ≠ 0 := fun hd => hx.1 (by rw [he,hd,zero_smul])
  have hl := hx.2 z hn
  rw [he,length_mul] at hl
  have hs : (d:ℝ)^2 ≤ 1 :=
    le_of_mul_le_mul_right (by rwa [one_mul]) (length_pos hV hn)
  have hs' : d^2 ≤ 1 := by exact_mod_cast hs
  rw [Int.isUnit_iff]
  have hu : d ≤ 1 := by nlinarith
  have hv : -1 ≤ d := by nlinarith
  omega

/-- Summability forces a finite superlevel set of positive mass.
Removing zero leaves a finite set containing the chosen test vector. -/
theorem shortest_exists {V : Matrix ι ι ℝ} (hV : Definite V) (i : ι) :
    ∃ x, Shortest V x := by
  let T := Complex.I • liftMat V
  have ht : imPart T = V := by
    ext i j
    change (Complex.I * (V i j:ℂ)).im = V i j
    simp
  have hp : Pos T := by intro v hv; rw [ht]; exact hV v hv
  let p : State ι := ⟨0,0,0⟩
  let f := fun x => ‖pointValue T p x‖
  have h (x : ι → ℤ) : f x = Real.exp (-π * lengthSq V x) := by
    rw [show f x = _ from pointValue_norm T p x,ell,ht,show p.a=0 from rfl,sub_zero]
    rfl
  let e : ι → ℤ := Pi.single i 1
  have he : e ≠ 0 := fun h => one_ne_zero (α:=ℤ) (by simpa [e] using congrFun h i)
  have hpos : 0 < f e := by rw [h]; exact Real.exp_pos _
  have hfin : (f ⁻¹' Set.Iio (f e))ᶜ.Finite :=
    Filter.mem_cofinite.mp ((hp.point_abs p).tendsto_cofinite_zero (Iio_mem_nhds hpos))
  let S := hfin.toFinset.erase 0
  have hm (y : ι → ℤ) : y ∈ S ↔ y ≠ 0 ∧ f e ≤ f y := by simp [S]
  have hmem := (hm e).mpr ⟨he,le_rfl⟩
  obtain ⟨x,hx,hx'⟩ := Finset.exists_max_image S f ⟨e,hmem⟩
  refine ⟨x,((hm x).mp hx).1,fun y hy => ?_⟩
  have hh : f y ≤ f x := by
    by_cases hl : f e ≤ f y
    · exact hx' y ((hm y).mpr ⟨hy,hl⟩)
    · exact (le_of_not_ge hl).trans (hx' e hmem)
  rw [h,h,Real.exp_le_exp] at hh
  exact le_of_mul_le_mul_left (by linarith :
    π * lengthSq V x ≤ π * lengthSq V y) Real.pi_pos

lemma swap_unit (i j : ι) : IsUnit (Matrix.swap ℤ i j).det :=
  IsUnit.of_mul_eq_one (Matrix.swap ℤ i j).det (by rw [← det_mul,swap_mul_self,det_one])

/-- Minimize the absolute first component among all integer coordinate
changes. A nonzero remainder would give a smaller positive value by an
elementary shear followed by a swap. -/
theorem euclidean_pivot (p : ι) {x : ι → ℤ} (hx : x ≠ 0) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ (U *ᵥ x) p ≠ 0 ∧ ∀ i, (U *ᵥ x) p ∣ (U *ᵥ x) i := by
  classical
  let good (n : ℕ) := ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ (U *ᵥ x) p ≠ 0 ∧
    ((U *ᵥ x) p).natAbs = n
  have hex : ∃ n, good n := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      exact hx (funext (fun j => not_not.mp (fun h' => h ⟨j,h'⟩)))
    exact ⟨_,Matrix.swap ℤ p j,swap_unit _ _,by rwa [swap_mulVec_apply],rfl⟩
  obtain ⟨U,hU,hp,he⟩ := Nat.find_spec hex
  refine ⟨U,hU,hp,fun i => ?_⟩
  by_cases hi : i = p
  · subst i; exact dvd_refl _
  let y := U *ᵥ x
  let q := y i / y p
  let V := Matrix.swap ℤ p i * (transvection i p (-q) * U)
  have hu : IsUnit V.det := by
    unfold V
    rw [det_mul,det_mul,det_transvection_of_ne _ _ hi,one_mul]
    exact (swap_unit p i).mul hU
  have hv : (V *ᵥ x) p = y i % y p := by
    unfold V
    rw [← mulVec_mulVec,swap_mulVec_apply,← mulVec_mulVec,transvection,
      add_mulVec,one_mulVec,Matrix.single_mulVec,Pi.add_apply,Function.update_self]
    change y i + -q * y p = _
    unfold q
    linarith [Int.emod_add_mul_ediv (y i) (y p)]
  apply Int.dvd_of_emod_eq_zero
  by_contra h
  have hne : (V *ᵥ x) p ≠ 0 := hv.symm ▸ h
  have hmin : Nat.find hex ≤ ((V *ᵥ x) p).natAbs :=
    Nat.find_min' hex ⟨V,hu,hne,rfl⟩
  rw [← he,hv] at hmin
  have hsmall := Int.emod_lt_abs (y i) (show y p ≠ 0 from hp)
  rw [Int.abs_eq_natAbs] at hsmall
  have hnonneg := Int.emod_nonneg (y i) (show y p ≠ 0 from hp)
  have hle : (y p).natAbs ≤ (y i % y p).natAbs := hmin
  omega

theorem Shortest.extend {V : Matrix ι ι ℝ} (hV : Definite V)
    {x : ι → ℤ} (hx : Shortest V x) (p : ι) :
    ∃ B : Matrix ι ι ℤ, IsUnit B.det ∧ B.col p = x := by
  obtain ⟨U,hU,_,hd⟩ := euclidean_pivot p hx.1
  let y := U *ᵥ x
  choose z hz using hd
  have he : y = y p • z := funext hz
  have hi : U⁻¹ *ᵥ y = x := by rw [show y=U *ᵥ x from rfl,mulVec_mulVec,
    nonsing_inv_mul _ hU,one_mulVec]
  have hc : x = y p • (U⁻¹ *ᵥ z) := by rw [← mulVec_smul,← he,hi]
  have hp := hx.primitive hV hc
  let B := (1 : Matrix ι ι ℤ).updateCol p y
  have hb : B.det = y p := by unfold B; rw [← cramer_apply,cramer_one]; rfl
  have hcol : B.col p = y := funext fun i => Matrix.updateCol_self
  refine ⟨U⁻¹ * B,?_,?_⟩
  · rw [det_mul,hb]
    exact (IsUnit.of_mul_eq_one _ (det_nonsing_inv_mul_det _ hU)).mul hp
  · rw [← mulVec_single_one,← mulVec_mulVec,mulVec_single_one,hcol,hi]

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Congruences, recursive projections and triangular Gram factors -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma congruence_pull (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) (e : κ ≃ ι) :
    congruence (V.submatrix e e) (U.submatrix e e) = (congruence V U).submatrix e e := by
  have h : realMat (U.submatrix e e) = (realMat U).submatrix e e := rfl
  rw [congruence,h,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,congruence]

lemma Definite.pull {V : Matrix ι ι ℝ} (h : Definite V) (e : κ ≃ ι) :
    Definite (V.submatrix e e) := by
  intro v hv
  let x := v ∘ e.symm
  have he : x ∘ e = v := by funext i; simp [x]
  have hx : x ≠ 0 := fun hn => hv (by rw [← he,hn];rfl)
  rw [← he,qform,mul_pull,dot_pull]
  exact h x hx

lemma length_pull_eq (V : Matrix ι ι ℝ) (e : κ ≃ ι) (v : κ → ℤ) :
    lengthSq (V.submatrix e e) v = lengthSq V (indexEquiv e v) := by
  have he : realIndex (indexEquiv e v) ∘ e = realIndex v := by
    funext i
    simp [indexEquiv,realIndex]
  change realIndex v ⬝ᵥ (V.submatrix e e) *ᵥ realIndex v = _
  rw [← he,mul_pull,dot_pull]
  rfl

omit [Fintype κ] in
lemma congruence_symm {V : Matrix ι ι ℝ} (hs : Vᵀ=V) (U : Matrix ι ι ℤ) :
    (congruence V U)ᵀ = congruence V U := by
  rw [congruence,transpose_mul,transpose_mul,transpose_transpose,hs,Matrix.mul_assoc]

omit [Fintype κ] in
lemma congruence_mul (V : Matrix ι ι ℝ) (U B : Matrix ι ι ℤ) :
    congruence V (U*B) = congruence (congruence V U) B := by
  have he : realMat (U*B) = realMat U * realMat B := Matrix.map_mul
  simp only [congruence,he,transpose_mul,Matrix.mul_assoc]

omit [Fintype κ] in
lemma qform_congruence (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) (v : ι → ℝ) :
    qform (congruence V U) v = qform V (realMat U *ᵥ v) := by
  rw [qform,congruence,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose,qform]

omit [Fintype κ] in
lemma length_congruence (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) (v : ι → ℤ) :
    lengthSq (congruence V U) v = lengthSq V (U *ᵥ v) := by
  have he : realIndex (U *ᵥ v) = realMat U *ᵥ realIndex v :=
    funext (RingHom.map_mulVec (Int.castRingHom ℝ) U v)
  change qform (congruence V U) (realIndex v) = qform V (realIndex (U *ᵥ v))
  rw [qform_congruence,he]

omit [Fintype κ] in
lemma congruence_diag (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) (i : ι) :
    congruence V U i i = lengthSq V (U.col i) := by
  rw [congruence,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [transpose_apply,Matrix.mul_apply,lengthSq,dotProduct,mulVec,col_apply,real_entry]

omit [Fintype κ] in
lemma schur_change (a : ℝ) (t : ι → ℝ) (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) :
    schur a ((realMat U)ᵀ *ᵥ t) (congruence V U) = congruence (schur a t V) U := by
  have he (x : ι → ℝ) (M : Matrix ι ι ℝ) :
      schur a x M = M - a⁻¹ • vecMulVec x x := by
    ext i j
    rw [schur,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
    ring
  rw [he,he,congruence,congruence,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,mulVec_transpose]

omit [Fintype ι] [Fintype κ] in
lemma schur_symm (a : ℝ) (t : ι → ℝ) {V : Matrix ι ι ℝ} (hs : Vᵀ = V) :
    (schur a t V)ᵀ = schur a t V := by
  ext i j
  have h : V j i = V i j := congrArg (fun M => M i j) hs
  simp [schur,h,mul_comm]

omit [Fintype κ] in
lemma schur_definite {a : ℝ} {t : ι → ℝ} {V : Matrix ι ι ℝ}
    (ha : 0 < a) (hp : Definite (period a t V)) : Definite (schur a t V) := by
  intro v hv
  let x := -(t ⬝ᵥ v / a)
  have hn : pair x v ≠ 0 := fun he => hv (funext (fun i => congrFun he (.inr i)))
  have h := hp _ hn
  rw [qform,schur_square ha] at h
  simpa only [x,qform,neg_add_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] using h

variable [DecidableEq ι]

omit [Fintype κ] in
lemma Definite.congr {V : Matrix ι ι ℝ} (hp : Definite V) {U : Matrix ι ι ℤ}
    (hu : IsUnit U.det) : Definite (congruence V U) := by
  intro v hv
  rw [qform_congruence]
  apply hp
  intro he
  apply hv
  have h' := congrArg ((realMat U)⁻¹ *ᵥ ·) he
  rwa [mulVec_mulVec,nonsing_inv_mul _ (det_unit_real U hu),one_mulVec,mulVec_zero] at h'

omit [Fintype κ] in
lemma first_shortest {V : Matrix ι ι ℝ} {x : ι → ℤ} (hx : Shortest V x)
    {U : Matrix ι ι ℤ} (hu : IsUnit U.det) (i : ι) (he : U.col i = x) :
    LowerBound (congruence V U) (congruence V U i i) := by
  intro v hv
  rw [congruence_diag,he,length_congruence]
  apply hx.2
  intro hzero
  exact hv ((basisEquiv _ hu).injective (by change U *ᵥ v = U *ᵥ (0 : ι → ℤ);rw [hzero,mulVec_zero]))

def pad (U : Matrix ι ι ℤ) : Matrix (Axis ι) (Axis ι) ℤ :=
  Matrix.fromBlocks (1:Matrix Unit Unit ℤ) 0 0 U

omit [Fintype κ] in
lemma pad_unit {U : Matrix ι ι ℤ} (hu : IsUnit U.det) : IsUnit (pad U).det := by
  rw [pad,det_fromBlocks_zero₁₂,det_one,one_mul]
  exact hu

omit [Fintype κ] [DecidableEq ι] in
lemma pad_change (a : ℝ) (t : ι → ℝ) (V : Matrix ι ι ℝ) (U : Matrix ι ι ℤ) :
    congruence (period a t V) (pad U) =
      period a ((realMat U)ᵀ *ᵥ t) (congruence V U) := by
  have he : realMat (pad U) =
      Matrix.fromBlocks (1:Matrix Unit Unit ℝ) 0 0 (realMat U) := by
    rw [realMat,pad,fromBlocks_map]
    simp [realMat]
  rw [congruence,he,period,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.mul_one,zero_add,add_zero]
  rw [period,congruence]
  congr 1
  · ext i j
    simp only [Matrix.mul_apply,Matrix.of_apply,mulVec,dotProduct,transpose_apply,mul_comm]

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Adjoining the shortest vector to the basis of the projected lattice -/

variable {n : ℕ}

def headEquiv (n : ℕ) : Fin (n+1) ≃ Axis (Fin n) where
  toFun := Fin.cases (.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i <;> simp

lemma head_zero (n : ℕ) : headEquiv n 0 = .inl () := rfl
lemma head_succ (i : Fin n) : headEquiv n i.succ = .inr i := by
  simp [headEquiv]

def augment (a : ℝ) (t : Fin n → ℝ) (A : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => Real.sqrt a
  | 0, _+1 => 0
  | i+1, 0 => extendCentre t i / Real.sqrt a
  | i+1, j+1 => A i j

lemma augment_gram {a : ℝ} (ha : 0 < a) {t : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {A : ℕ → ℕ → ℝ} (he : schur a t V = rows A n * (rows A n)ᵀ) :
    (period a t V).submatrix (headEquiv n) (headEquiv n) =
      rows (augment a t A) (n+1) * (rows (augment a t A) (n+1))ᵀ := by
  have hs := (Real.sqrt_pos.mpr ha).ne'
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [rows,head_zero,period,augment,Real.mul_self_sqrt ha.le]
  · simp [rows,head_zero,head_succ,period,augment,extendCentre]
    field_simp
  · simp [rows,head_zero,head_succ,period,augment,extendCentre,hs]
  · rename_i i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) he
    simp only [schur,Matrix.of_apply,Matrix.mul_apply,rows,transpose_apply] at h
    simp [rows,head_succ,period,augment,extendCentre,div_mul_div_comm,Real.mul_self_sqrt ha.le]
    linarith

lemma projected_zero (A : ℕ → ℕ → ℝ) (r : ℕ) (z : ℕ → ℤ) :
    projectedSq A 0 r z =
      lengthSq (rows A r * (rows A r)ᵀ) (fun i => z i.val) := by
  change projectedSq A 0 r z = Enumeration.form _ (fun i : Fin r => (z i.val:ℝ))
  rw [projectedSq,Nat.Ico_zero_eq_range,form_gram]
  have he (j : Fin r) := Fin.sum_univ_eq_sum_range (fun i => (z i:ℝ) * A i j.val) r
  simp_rw [he]
  exact (Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Finset.range r, (z i:ℝ) * A i j)^2) r).symm

lemma projected_succ (a : ℝ) (t : Fin n → ℝ) (A : ℕ → ℕ → ℝ) (k : ℕ) (z : ℕ → ℤ) :
    projectedSq (augment a t A) (k+1) (n+1) z =
      projectedSq A k n (fun i => z (i+1)) := by
  rw [projectedSq,projectedSq,← Finset.sum_Ico_add']
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_Ico_add']
  rfl

lemma augment_hkz {a : ℝ} (ha : 0 < a) (t : Fin n → ℝ)
    {A : ℕ → ℕ → ℝ} (hA : HKZRows n A)
    (hl : LowerBound (rows (augment a t A) (n+1) * (rows (augment a t A) (n+1))ᵀ) a) :
    HKZRows (n+1) (augment a t A) := by
  constructor
  · intro i j hij hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i => exact hA.lower i j (by omega) (by omega)
  · intro i hi
    cases i with
    | zero => exact Real.sqrt_pos.mpr ha
    | succ i => exact hA.positive i (by omega)
  · intro k hk z hz
    cases k with
    | zero =>
      rw [augment,Real.sq_sqrt ha.le,projected_zero]
      apply hl
      obtain ⟨i,hi,hne⟩ := hz
      intro he
      exact hne (congrFun he ⟨i,(Finset.mem_Ico.mp hi).2⟩)
    | succ k =>
      rw [augment,projected_succ]
      apply hA.shortest k (by omega)
      obtain ⟨i,hi,hne⟩ := hz
      rw [Finset.mem_Ico] at hi
      cases i with
      | zero => omega
      | succ i => exact ⟨i,Finset.mem_Ico.mpr (by omega),hne⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Existence by induction on dimension -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma lower_pull {V : Matrix ι ι ℝ} {a : ℝ} (hl : LowerBound V a) (e : κ ≃ ι) :
    LowerBound (V.submatrix e e) a := by
  intro x hx
  rw [length_pull_eq]
  apply hl
  intro he
  exact hx ((indexEquiv e).injective (he.trans (by rfl)))

variable [DecidableEq ι]

omit [Fintype κ] in
lemma lower_congruence {V : Matrix ι ι ℝ} {a : ℝ} (hl : LowerBound V a)
    {U : Matrix ι ι ℤ} (hu : IsUnit U.det) :
    LowerBound (congruence V U) a := by
  intro x hx
  rw [length_congruence]
  apply hl
  intro he
  exact hx ((basisEquiv _ hu).injective
    (by change U *ᵥ x = U *ᵥ (0 : ι → ℤ);rw [he,mulVec_zero]))

omit [Fintype κ] in
lemma shortest_split {V : Matrix (Axis ι) (Axis ι) ℝ} (hs : Vᵀ = V) (hp : Definite V) :
    ∃ (U : Matrix (Axis ι) (Axis ι) ℤ) (a : ℝ) (t : ι → ℝ) (W : Matrix ι ι ℝ),
      IsUnit U.det ∧ congruence V U = period a t W ∧
      0 < a ∧ LowerBound (period a t W) a ∧
      (schur a t W)ᵀ = schur a t W ∧ Definite (schur a t W) := by
  let p : Axis ι := .inl ()
  obtain ⟨x,hx⟩ := shortest_exists hp p
  obtain ⟨U,hu,hU⟩ := hx.extend hp p
  have hsym := congruence_symm hs U
  obtain ⟨a,t,W,he⟩ := decompose hsym
  have ha : 0 < a := by
    have h : (congruence V U) p p = a := by rw [he]; rfl
    rw [← h,congruence_diag,hU]
    exact length_pos hp hx.1
  have hl := first_shortest hx hu p hU
  have hh := hp.congr hu
  rw [he] at hl hh hsym
  have hw : Wᵀ = W := by
    ext i j
    exact congrArg (fun M : Matrix (Axis ι) (Axis ι) ℝ => M (.inr i) (.inr j)) hsym
  exact ⟨U,a,t,W,hu,he,ha,hl,schur_symm a t hw,schur_definite ha hh⟩

/-- A triangular shortest-projection basis for any positive definite
symmetric Gram matrix of dimension n. -/
theorem hkz_fin (n : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (hs : Vᵀ = V) (hp : Definite V) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (A : ℕ → ℕ → ℝ),
      IsUnit U.det ∧ HKZRows n A ∧ congruence V U = rows A n * (rows A n)ᵀ := by
  induction n with
  | zero =>
    refine ⟨1,0,by rw [det_one]; exact isUnit_one,?_,?_⟩
    · constructor <;> intros <;> omega
    · ext i; exact Fin.elim0 i
  | succ n ih =>
    let e := headEquiv n
    let T := V.submatrix e.symm e.symm
    have ht : Tᵀ=T := by rw [show T=V.submatrix e.symm e.symm from rfl,transpose_submatrix,hs]
    obtain ⟨U,a,t,W,hu,he,ha,hl,hs',hp'⟩ := shortest_split ht (hp.pull e.symm)
    obtain ⟨D,A,hd,hA,hg⟩ := ih _ hs' hp'
    let S := U * pad D
    let v := (realMat D)ᵀ *ᵥ t
    let B := augment a v A
    have hsU : IsUnit S.det := by
      unfold S
      rw [det_mul]
      exact hu.mul (pad_unit hd)
    have hS : congruence T S = period a v (congruence W D) := by
      unfold S
      rw [congruence_mul,he,pad_change]
    have hgram : (congruence T S).submatrix e e = rows B (n+1) * (rows B (n+1))ᵀ := by
      rw [hS]
      exact augment_gram ha ((schur_change a t W D).trans hg)
    have hl' : LowerBound (congruence T S) a := by
      rw [hS]
      have h := lower_congruence hl (pad_unit hd)
      rw [pad_change] at h
      exact h
    have h₀ := lower_pull hl' e
    rw [hgram] at h₀
    have hv : T.submatrix e e = V := by
      ext i j
      simp [T]
    refine ⟨S.submatrix e e,B,?_,augment_hkz ha v hA h₀,?_⟩
    · rw [det_submatrix_equiv_self]
      exact hsU
    · exact (congrArg (fun M => congruence M (S.submatrix e e)) hv).symm.trans
        ((congruence_pull T S e).trans hgram)

/-- The purely geometric hypothesis in the termination theorem holds
unconditionally, including when the distinguished axis is the only one. -/
theorem hasHKZ (ι : Type*) [Fintype ι] [DecidableEq ι] : HasHKZ ι := by
  intro V hs hp
  let r := Fintype.card (Axis ι)
  let p : Axis ι := .inl ()
  let i : Fin r := ⟨0,Fintype.card_pos⟩
  let f := (Fintype.equivFin (Axis ι)).symm
  let e : Fin r ≃ Axis ι := f.trans (Equiv.swap (f i) p)
  have he : e i = p := Equiv.swap_apply_left _ _
  have ht : (V.submatrix e e)ᵀ = V.submatrix e e := by rw [transpose_submatrix,hs]
  obtain ⟨D,A,hd,hA,hg⟩ := hkz_fin r (V.submatrix e e) ht (hp.pull e)
  let U := D.submatrix e.symm e.symm
  have hu : U.submatrix e e = D := by ext i j; simp [U]
  refine ⟨U,A,e,?_,hA,he,?_⟩
  · unfold U
    rw [det_submatrix_equiv_self]
    exact hd
  · rw [← congruence_pull,hu,hg]

theorem finalBasis_exists (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    {m : ℕ} (hm : 0 < m) {b : Axis ι → ℕ} (hb : ∀ i, 0 < b i)
    {K : Axis ι → ℕ} (c : Smoothing.Plan K) : Nonempty (FinalBasis A m b c) :=
  finalBasis_of_hkz (hasHKZ ι) A hs hm hb c

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing
open scoped BigOperators Real

/-! ## Consequence for finite box sums -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unconditional existence of all the reduction and moment data.
The family works simultaneously for all real constant terms d. -/
theorem dyadic_box_exists {n p B m : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (l : Axis ι → ℝ) (hl : ∀ i, QReal (l i)) :
    let r := Fintype.card (Axis ι)
    let P := precision n p r B m
    (groups P b:ℝ) < (2:ℝ)^((P:ℝ)/5) ∧
    ∃ (D : ∀ c : Plan (depth P b), FinalBasis A m b c) (w : Data n p P B a l D),
      w.Accurate ∧ (∀ (d : ℝ) (f : Factors P b), w.ValidFactors d f →
        w.totalNorm f ≤ (2:ℝ)^(2*P+3) ∧
        ‖(∑ y ∈ box a b, character A m l d y) - decode P (w.numerator f)‖ <
          (2:ℝ)^(-(p:ℝ)-3)) ∧
      (∀ d, w.ValidFactors d (w.roundFactors d)) := by
  intro r P
  let D := fun c : Plan (depth P b) => Classical.choice (finalBasis_exists A hs hm hb c)
  obtain ⟨hg,w,hw⟩ := dyadic_box hn hp hB hm a b hb hb' A hs l hl D
  exact ⟨hg,D,w,hw⟩

/-- The resulting dyadic numbers have a common denominator and uniformly
bounded Gaussian integer numerators. -/
theorem dyadic_approximation {n p B m : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (l : Axis ι → ℝ) (hl : ∀ i, QReal (l i)) :
    let P := precision n p (Fintype.card (Axis ι)) B m
    ∃ z : ℝ → GaussianInt, ∀ d : ℝ,
      ‖GaussianInt.toComplex (z d)‖ ≤ (2:ℝ)^(2*P+3) ∧
      ‖(∑ y ∈ box a b, character A m l d y) - decode P (z d)‖ < (2:ℝ)^(-(p:ℝ)-3) := by
  obtain ⟨_,_,w,_,hw,hf⟩ := dyadic_box_exists hn hp hB hm a b hb hb' A hs l hl
  exact ⟨fun d => w.numerator (w.roundFactors d),fun d =>
    ⟨(w.numerator_norm _).trans (hw d _ (hf d)).1,(hw d _ (hf d)).2⟩⟩

end BinaryEC.ThetaBox
