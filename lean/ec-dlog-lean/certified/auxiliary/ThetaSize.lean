import ThetaHKZ

/-!
# Size reduction and bounds on triangular Gram factors

`sized_hkz_fin` sharpens the existence argument from `ThetaHKZ`.
At each level it lifts the projected basis with an extra integral
shear parallel to the shortest vector. The new off-diagonal entry in
each row has magnitude at most half the corresponding diagonal.
`sized_basis` applies this result to any symmetric complex period with
positive imaginary part, including those below the stopping threshold.

`adjacent` proves gᵢ₊₁² ≥ 3gᵢ²/4. If B ≥ 1 bounds both the determinant
of the Gram matrix and the reciprocal of the first squared length, set
H = 2^r B. Then 1/H ≤ gᵢ² ≤ B H^r, and all the entries of the Gram
matrix have absolute value at most r B H^r. These estimates apply to
each size-reduced frame independently of how it was found.
-/

noncomputable section

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## A shear lifts the projected basis with small off-diagonal entries -/

def SizeReduced (r : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < r, ∀ j < i, |A i j| ≤ A j j / 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shear (s : ι → ℤ) : Matrix (Axis ι) (Axis ι) ℤ :=
  Matrix.fromBlocks (1:Matrix Unit Unit ℤ) (Matrix.of fun _ j => s j) 0 1

lemma shear_unit (s : ι → ℤ) : IsUnit (shear s).det := by
  rw [shear,det_fromBlocks_zero₂₁,det_one,det_one,one_mul]
  exact isUnit_one

def cross (a : ℝ) (t : ι → ℝ) (s : ι → ℤ) (i : ι) : ℝ :=
  t i + a*(s i:ℝ)

def tail (a : ℝ) (t : ι → ℝ) (V : Matrix ι ι ℝ) (s : ι → ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => V i j + t i*(s j:ℝ) + (s i:ℝ)*t j + a*(s i:ℝ)*(s j:ℝ)

theorem shear_change (a : ℝ) (t : ι → ℝ) (V : Matrix ι ι ℝ) (s : ι → ℤ) :
    congruence (period a t V) (shear s) = period a (cross a t s) (tail a t V s) := by
  have he : realMat (shear s) =
      Matrix.fromBlocks (1:Matrix Unit Unit ℝ) (Matrix.of fun _ j => (s j:ℝ)) 0 1 := by
    rw [realMat,shear,fromBlocks_map]
    simp
    rfl
  rw [congruence,he,period,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.mul_one,add_zero,period]
  congr 1 <;> ext i j <;> simp [Matrix.mul_apply,tail,cross] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem schur_shear {a : ℝ} (ha : 0 < a) (t : ι → ℝ) (V : Matrix ι ι ℝ) (s : ι → ℤ) :
    schur a (cross a t s) (tail a t V s) = schur a t V := by
  ext i j
  simp only [schur,tail,cross,Matrix.of_apply]
  field_simp
  ring

def shearRound (a : ℝ) (t : ι → ℝ) : ι → ℤ := fun i => -round (t i / a)

omit [Fintype ι] [DecidableEq ι] in
lemma cross_bound {a : ℝ} (ha : 0 < a) (t : ι → ℝ) (i : ι) :
    |cross a t (shearRound a t) i| ≤ a/2 := by
  have h := abs_sub_round (t i/a)
  have he : cross a t (shearRound a t) i = a * (t i / a - (round (t i / a):ℝ)) := by
    simp only [cross,shearRound,Int.cast_neg]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_left h ha.le]

variable {n : ℕ}

lemma size_augment {a : ℝ} (ha : 0 < a) (v : Fin n → ℝ)
    {A : ℕ → ℕ → ℝ} (hA : SizeReduced n A) :
    SizeReduced (n+1) (augment a (cross a v (shearRound a v)) A) := by
  intro i hi j hj
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero =>
      have hi' : i < n := by omega
      have hs := Real.sqrt_pos.mpr ha
      simp only [augment,extendCentre,dif_pos hi',abs_div,abs_of_pos hs]
      apply (div_le_iff₀ hs).mpr
      rw [div_mul_eq_mul_div,Real.mul_self_sqrt ha.le]
      exact cross_bound ha v _
    | succ j => exact hA i (by omega) j (by omega)

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Choosing size-reduced bases at every stage of the chain -/

/-- The inductive step includes the integer lifts of the projected vectors.
Rounding their components parallel to the first axis preserves the Schur
complement and the shortest-vector condition. -/
theorem sized_hkz_fin (n : ℕ) (V : Matrix (Fin n) (Fin n) ℝ) (hs : Vᵀ = V) (hp : Definite V) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (A : ℕ → ℕ → ℝ),
      IsUnit U.det ∧ HKZRows n A ∧ SizeReduced n A ∧
      congruence V U = rows A n * (rows A n)ᵀ := by
  induction n with
  | zero =>
    refine ⟨1,0,by rw [det_one]; exact isUnit_one,?_,?_,?_⟩
    · constructor <;> intros <;> omega
    · intro i hi; omega
    · ext i; exact Fin.elim0 i
  | succ n ih =>
    let e := headEquiv n
    let T := V.submatrix e.symm e.symm
    have ht : Tᵀ=T := by rw [show T=V.submatrix e.symm e.symm from rfl,transpose_submatrix,hs]
    obtain ⟨U,a,t,W,hu,he,ha,hl,hs',hp'⟩ := shortest_split ht (hp.pull e.symm)
    obtain ⟨D,A,hd,hA,hsize,hg⟩ := ih _ hs' hp'
    let v := (realMat D)ᵀ *ᵥ t
    let s := shearRound a v
    let S := U * pad D * shear s
    let B := augment a (cross a v s) A
    have hsU : IsUnit S.det := by
      unfold S
      rw [det_mul,det_mul]
      exact (hu.mul (pad_unit hd)).mul (shear_unit s)
    have hS : congruence T S = period a (cross a v s) (tail a v (congruence W D) s) := by
      unfold S
      rw [congruence_mul,congruence_mul,he,pad_change,shear_change]
    have hgram : (congruence T S).submatrix e e = rows B (n+1) * (rows B (n+1))ᵀ := by
      rw [hS]
      exact augment_gram ha ((schur_shear ha v _ s).trans ((schur_change a t W D).trans hg))
    have hl' : LowerBound (congruence T S) a := by
      unfold S
      rw [congruence_mul,congruence_mul,he]
      exact lower_congruence (lower_congruence hl (pad_unit hd)) (shear_unit s)
    have h₀ := lower_pull hl' e
    rw [hgram] at h₀
    have hv : T.submatrix e e = V := by ext i j; simp [T]
    refine ⟨S.submatrix e e,B,?_,augment_hkz ha (cross a v s) hA h₀,
      size_augment ha v hsize,?_⟩
    · rw [det_submatrix_equiv_self]
      exact hsU
    · exact (congrArg (fun M => congruence M (S.submatrix e e)) hv).symm.trans
        ((congruence_pull T S e).trans hgram)

variable {ι : Type*} [Fintype ι]

/-- Geometric data after a basis change, before deciding whether to stop.
A frame does not require the shortest squared length to have reached 1/2. -/
def SizedFrame (T : Full ι) : Prop :=
  let r := Fintype.card (Axis ι)
  ∃ (A : ℕ → ℕ → ℝ) (e : Fin r ≃ Axis ι), HKZRows r A ∧ SizeReduced r A ∧
    e ⟨0,Fintype.card_pos⟩ = .inl () ∧
    (imPart T).submatrix e e = rows A r * (rows A r)ᵀ

def pivot (T : Full ι) : ℝ := (T (.inl ()) (.inl ())).im

lemma SizedFrame.pivot_eq {T : Full ι} (A : ℕ → ℕ → ℝ)
    (e : Fin (Fintype.card (Axis ι)) ≃ Axis ι)
    (hA : HKZRows (Fintype.card (Axis ι)) A)
    (he : e ⟨0,Fintype.card_pos⟩ = .inl ())
    (hg : (imPart T).submatrix e e =
      rows A (Fintype.card (Axis ι)) * (rows A (Fintype.card (Axis ι)))ᵀ) :
    pivot T = A 0 0 ^ 2 := by
  have h := hA.pivot (Fintype.card_pos (α:=Axis ι))
  rw [← hg,Matrix.submatrix_apply,he] at h
  exact h

lemma SizedFrame.stop {T : Full ι} (h : SizedFrame T) (hstop : 1/2 ≤ pivot T) :
    Reduced T := by
  obtain ⟨A,e,hA,_,he,hg⟩ := h
  rw [pivot_eq A e hA he hg] at hstop
  exact ⟨e,A,hA.stop Fintype.card_pos hstop,hg⟩

lemma hkz_lower {r : ℕ} {A : ℕ → ℕ → ℝ} (h : HKZRows r A) (hr : 0 < r) :
    LowerBound (rows A r * (rows A r)ᵀ) (A 0 0 ^ 2) := by
  intro x hx
  let z (i : ℕ) := if hi : i < r then x ⟨i,hi⟩ else (0:ℤ)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hn
    exact hx (funext fun i => not_not.mp (fun h => hn ⟨i,h⟩))
  have hz : (fun j : Fin r => z j.val) = x := by funext j; simp [z]
  have hh := h.shortest 0 hr z ⟨i.val,Finset.mem_Ico.mpr ⟨Nat.zero_le _,i.isLt⟩,
    (congrFun hz i).symm ▸ hi⟩
  rw [projected_zero,hz] at hh
  exact hh

lemma SizedFrame.shortest {T : Full ι} (h : SizedFrame T) :
    LowerBound (imPart T) (pivot T) := by
  obtain ⟨A,e,hA,_,he,hg⟩ := h
  have hl := hkz_lower hA Fintype.card_pos
  rw [← hg,← pivot_eq A e hA he hg] at hl
  have hv := lower_pull hl e.symm
  have ht : ((imPart T).submatrix e e).submatrix e.symm e.symm = imPart T := by
    ext i j
    simp
  rwa [ht] at hv

variable [DecidableEq ι]

theorem sized_basis {T : Full ι} (hs : Tᵀ=T) (hp : Pos T) :
    ∃ U : Matrix (Axis ι) (Axis ι) ℤ, IsUnit U.det ∧
      SizedFrame ((complexMat U)ᵀ * T * complexMat U) := by
  let r := Fintype.card (Axis ι)
  let p : Axis ι := .inl ()
  let i : Fin r := ⟨0,Fintype.card_pos⟩
  let f := (Fintype.equivFin (Axis ι)).symm
  let e : Fin r ≃ Axis ι := f.trans (Equiv.swap (f i) p)
  have he : e i = p := Equiv.swap_apply_left _ _
  have hi : (imPart T)ᵀ = imPart T := by rw [imPart,← Matrix.transpose_map,hs]
  have ht : ((imPart T).submatrix e e)ᵀ = (imPart T).submatrix e e := by
    rw [transpose_submatrix,hi]
  obtain ⟨D,A,hd,hA,hsize,hg⟩ := sized_hkz_fin r ((imPart T).submatrix e e) ht
    ((show Definite (imPart T) from hp).pull e)
  let U := D.submatrix e.symm e.symm
  have hu : U.submatrix e e = D := by ext i j; simp [U]
  refine ⟨U,?_,A,e,hA,hsize,he,?_⟩
  · unfold U
    rw [det_submatrix_equiv_self]
    exact hd
  · rw [show imPart ((complexMat U)ᵀ * T * complexMat U) = congruence (imPart T) U from
      im_congruence T U,← congruence_pull,hu,hg]

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Enumeration
open scoped BigOperators Real

/-! ## Adjacent lengths and Gram entry bounds -/

variable {r i : ℕ} {A : ℕ → ℕ → ℝ}

theorem adjacent (hA : HKZRows r A) (hs : SizeReduced r A) (hi : i+1 < r) :
    3*(A i i)^2/4 ≤ (A (i+1) (i+1))^2 := by
  let z : ℕ → ℤ := Pi.single (i+1) 1
  have hi' : i+1 ∈ Finset.Ico i r := Finset.mem_Ico.mpr ⟨by omega,hi⟩
  have hl := hA.shortest i (by omega) z ⟨i+1,hi',by simp [z]⟩
  have he (j : ℕ) : (∑ k ∈ Finset.Ico i r, (z k:ℝ)*A k j) = A (i+1) j := by
    rw [Finset.sum_eq_single_of_mem _ hi']
    · simp [z]
    · intro k _ hk
      simp [z,Pi.single_eq_of_ne hk]
  simp only [projectedSq,he] at hl
  have hsub : ({i,i+1}:Finset ℕ) ⊆ Finset.Ico i r := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
    omega
  have hsum := Finset.sum_subset (f:=fun j => (A (i+1) j)^2) hsub (by
    intro j hj hn
    rw [Finset.mem_Ico] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rw [hA.lower (i+1) j (by omega) hj.2]
    norm_num)
  rw [← hsum,Finset.sum_pair (by omega : i ≠ i+1)] at hl
  have h := hs (i+1) hi i (by omega)
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  linarith

lemma gram_prod (hA : HKZRows r A) :
    (rows A r * (rows A r)ᵀ).det = ∏ i : Fin r, (A i.val i.val)^2 := by
  have ht : (rows A r).BlockTriangular OrderDual.toDual :=
    fun i j hij => hA.lower _ _ (show i.val < j.val from hij) j.isLt
  rw [det_mul,det_transpose,det_of_lowerTriangular _ ht,← sq,← Finset.prod_pow]
  rfl

/-- The common bounds use any B ≥ 1 which dominates both the determinant
and the reciprocal of the first squared length. -/
def spread (r : ℕ) (B : ℝ) := (2:ℝ)^r * B

def gramHeight (r : ℕ) (B : ℝ) := B * spread r B ^ r

variable {B : ℝ}

lemma spread_one (r : ℕ) (hB : 1 ≤ B) : 1 ≤ spread r B :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB

lemma height_one (r : ℕ) (hB : 1 ≤ B) : 1 ≤ gramHeight r B :=
  one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (spread_one r hB))

lemma diagonal_lower (hA : HKZRows r A) (hs : SizeReduced r A) (hB : 1 ≤ B)
    (h₀ : 1/B ≤ A 0 0 ^ 2) (hi : i < r) :
    1 ≤ spread r B * (A i i)^2 := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  have h : 1 ≤ (2:ℝ)^i * B * (A i i)^2 := by
    induction i with
    | zero =>
      rw [pow_zero,one_mul,mul_comm B]
      exact (div_le_iff₀ hb).mp h₀
    | succ j ih =>
      have ha := adjacent hA hs hi
      have hh : A j j ^ 2 ≤ 2 * A (j+1) (j+1)^2 := by linarith [sq_nonneg (A j j)]
      apply (ih (by omega)).trans
      rw [pow_succ _ j]
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^j*B by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) hb.le) (sq_nonneg _))

lemma diagonal_upper (hA : HKZRows r A) (hs : SizeReduced r A) (hB : 1 ≤ B)
    (h₀ : 1/B ≤ A 0 0 ^ 2) (hd : (rows A r * (rows A r)ᵀ).det ≤ B)
    (hi : i < r) : A i i ^ 2 ≤ gramHeight r B := by
  let f (j : Fin r) := spread r B * (A j.val j.val)^2
  have hm (j : Fin r) : 1 ≤ f j := diagonal_lower hA hs hB h₀ j.isLt
  have hi' : 1 ≤ spread r B := spread_one r hB
  calc
    _ ≤ f ⟨i,hi⟩ := le_mul_of_one_le_left (sq_nonneg _) hi'
    _ = ∏ j ∈ ({⟨i,hi⟩}:Finset (Fin r)), f j := (Finset.prod_singleton _ _).symm
    _ ≤ ∏ j, f j := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun j _ => zero_le_one.trans (hm j)) (fun j _ _ => hm j)
    _ = (rows A r * (rows A r)ᵀ).det * spread r B ^ r := by
      rw [gram_prod hA]
      unfold f
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (pow_nonneg (zero_le_one.trans hi') _)

lemma row_upper (hA : HKZRows r A) (hs : SizeReduced r A) (hB : 1 ≤ B)
    (h₀ : 1/B ≤ A 0 0 ^ 2) (hd : (rows A r * (rows A r)ᵀ).det ≤ B)
    {j : ℕ} (hi : i < r) (hj : j < r) :
    |A i j| ≤ Real.sqrt (gramHeight r B) := by
  have hu := Real.le_sqrt_of_sq_le (diagonal_upper hA hs hB h₀ hd hj)
  rcases lt_trichotomy i j with hij|rfl|hij
  · rw [hA.lower i j hij hj,abs_zero]
    exact Real.sqrt_nonneg _
  · rwa [abs_of_pos (hA.positive _ hi)]
  · exact (hs i hi j hij).trans (by linarith [hA.positive _ hj])

lemma gram_upper (hA : HKZRows r A) (hs : SizeReduced r A) (hB : 1 ≤ B)
    (h₀ : 1/B ≤ A 0 0 ^ 2) (hd : (rows A r * (rows A r)ᵀ).det ≤ B)
    (i j : Fin r) :
    |(rows A r * (rows A r)ᵀ) i j| ≤ (r:ℝ)*gramHeight r B := by
  rw [Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hn := zero_le_one.trans (height_one r hB)
  calc
    _ ≤ ∑ _k : Fin r, gramHeight r B := by
      apply Finset.sum_le_sum
      intro k _
      rw [transpose_apply,abs_mul]
      exact (mul_le_mul (row_upper hA hs hB h₀ hd i.isLt k.isLt)
        (row_upper hA hs hB h₀ hd j.isLt k.isLt) (abs_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn)
    _ = _ := by simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SizedFrame.im_upper {T : Full ι} (h : SizedFrame T) (hB : 1 ≤ B)
    (h₀ : 1/B ≤ pivot T) (hd : (imPart T).det ≤ B) (i j : Axis ι) :
    |(T i j).im| ≤ (Fintype.card (Axis ι):ℝ) * gramHeight (Fintype.card (Axis ι)) B := by
  obtain ⟨A,e,hA,hs,he,hg⟩ := h
  rw [pivot_eq A e hA he hg] at h₀
  rw [← det_submatrix_equiv_self e, hg] at hd
  have hu := gram_upper hA hs hB h₀ hd (e.symm i) (e.symm j)
  rw [← hg,Matrix.submatrix_apply,e.apply_symm_apply,e.apply_symm_apply] at hu
  exact hu

end BinaryEC.ThetaBox
