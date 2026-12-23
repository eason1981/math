import ECSolve.CountStep

/-!
# Composition in the Kummer coordinate

Substituting the two entries of the inner pair in the homogeneous outer
pair preserves coprimality. The strict degree inequality at infinity picks
out a single leading term.
-/

noncomputable section
namespace ECSolve.Count.Coord

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter

variable {K : Type*} [Field K] {W : Affine K}
  {A B : Coord K} {x z : K} {n : ℕ} {p : K[X]}

def substPoly (B : Coord K) (n : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (n+1), C (p.coeff i) * B.num^i * B.den^(n-i)

def comp (A B : Coord K) : Coord K :=
  ⟨substPoly B A.num.natDegree A.num,substPoly B A.num.natDegree A.den⟩

lemma eval_subst (hn : p.natDegree ≤ n) (hx : B.num.eval x = B.den.eval x * z) :
    (substPoly B n p).eval x = B.den.eval x ^ n * p.eval z := by
  rw [substPoly,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hn),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [eval_mul,eval_pow,eval_mul,eval_C,eval_pow,hx,mul_pow]
  calc
    _ = ((B.den.eval x)^i * (B.den.eval x)^(n-i)) * (p.coeff i * z^i) := by ring
    _ = _ := by rw [← pow_add,he]

lemma eval_subst_inf (p : K[X]) (n : ℕ) (hx : B.den.eval x = 0) :
    (substPoly B n p).eval x = p.coeff n * (B.num.eval x)^n := by
  rw [substPoly,eval_finsetSum,Finset.sum_range_succ]
  have he : ∀ i ∈ Finset.range n, (C (p.coeff i)*B.num^i*B.den^(n-i)).eval x = 0 := by
    intro i hi
    have hn : n-i ≠ 0 := (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne'
    rw [eval_mul,eval_pow,hx,zero_pow hn,mul_zero]
  rw [Finset.sum_eq_zero he,zero_add,Nat.sub_self,pow_zero,mul_one,eval_mul,eval_C,eval_pow]

lemma degree_tail (hb : B.Good) (hd : B.den ≠ 0) (p : K[X]) (n : ℕ) :
    (∑ i ∈ Finset.range n, C (p.coeff i) * B.num^i * B.den^(n-i)).degree <
      ↑(n * B.num.natDegree) := by
  apply (degree_sum_le ..).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [mul_assoc]
  apply const_mul_lt
  have he := Nat.mul_lt_mul_of_pos_left (hb.den_lt hd) (Nat.sub_pos_of_lt h)
  have hu := Nat.add_lt_add_left he (i*B.num.natDegree)
  rw [← Nat.add_mul,Nat.add_sub_of_le h.le] at hu
  rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ hb.num_ne) (pow_ne_zero _ hd)),
    natDegree_mul (pow_ne_zero _ hb.num_ne) (pow_ne_zero _ hd),natDegree_pow,natDegree_pow]
  exact Nat.cast_lt.mpr hu

lemma degree_comp_num (ha : A.Good) (hb : B.Good) (hd : B.den ≠ 0) :
    (comp A B).num.degree = ↑(A.num.natDegree * B.num.natDegree) := by
  change (substPoly _ _ _).degree = _
  rw [substPoly,Finset.sum_range_succ,coeff_natDegree,Nat.sub_self,pow_zero,mul_one]
  have hu := isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ha.num_ne)
  have htop : (C A.num.leadingCoeff * B.num^A.num.natDegree).degree =
      ↑(A.num.natDegree * B.num.natDegree) := by
    rw [degree_C_mul_of_isUnit hu,degree_eq_natDegree (pow_ne_zero _ hb.num_ne),natDegree_pow]
  rw [degree_add_eq_right_of_degree_lt ((degree_tail hb hd _ _).trans_eq htop.symm),htop]

lemma degree_comp_den (ha : A.Good) (hb : B.Good) (hd : B.den ≠ 0) :
    (comp A B).den.degree < ↑(A.num.natDegree * B.num.natDegree) := by
  change (substPoly _ _ _).degree < _
  have he := coeff_eq_zero_of_degree_lt (ha.pole.trans_eq (degree_eq_natDegree ha.num_ne))
  rw [substPoly,Finset.sum_range_succ,he,map_zero,zero_mul,zero_mul,add_zero]
  exact degree_tail hb hd _ _

lemma good_comp [IsAlgClosed K] (ha : A.Good) (hb : B.Good) (hd : B.den ≠ 0) :
    (comp A B).Good := by
  refine ⟨(degree_comp_den ha hb hd).trans_eq (degree_comp_num ha hb hd).symm,
    coprime_of_eval_ne ?_⟩
  intro x
  change ¬ ((substPoly _ _ _).eval x = 0 ∧ (substPoly _ _ _).eval x = 0)
  by_cases hz : B.den.eval x = 0
  · have hne : B.num.eval x ≠ 0 := fun h => coprime_eval_ne hb.cop x ⟨h,hz⟩
    rw [eval_subst_inf _ _ hz,coeff_natDegree]
    exact fun h => mul_ne_zero (leadingCoeff_ne_zero.mpr ha.num_ne) (pow_ne_zero _ hne) h.1
  let z := B.num.eval x / B.den.eval x
  have hu : B.num.eval x = B.den.eval x * z := (mul_div_cancel₀ _ hz).symm
  rw [eval_subst le_rfl hu,eval_subst ha.den_le hu]
  rintro ⟨he,hf⟩
  exact coprime_eval_ne ha.cop z ⟨(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz),
    (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ hz)⟩

lemma comp_size (ha : A.Good) (hb : B.Good) (hd : B.den ≠ 0) :
    (comp A B).num.natDegree = A.num.natDegree * B.num.natDegree := by
  have he := degree_comp_num ha hb hd
  rw [degree_eq_natDegree (degree_ne_bot.mp (ne_bot_of_gt (degree_comp_den ha hb hd |>.trans_eq
    he.symm)))] at he
  exact Nat.cast_injective he

lemma comp_at (ha : A.Good) {y : K} {P : W.Point} {hp : W.Nonsingular z y}
    (hg : B.At x (.some _ _ hp)) (hf : A.At z P) : (comp A B).At x P := by
  obtain ⟨hn,he⟩ := (represents_some _).mp hg
  unfold At comp
  rw [eval_subst le_rfl he,eval_subst ha.den_le he]
  exact Represents.scale hf (pow_ne_zero _ hn)

variable [DecidableEq K] {f g : W.Point →+ W.Point}

lemma Models.tendsto_cofinite (hg : B.Models g) (hb : B.Good) (hd : B.den ≠ 0) :
    Tendsto g cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro Q
  rw [Set.finite_coe_iff]
  suffices hf : ∀ᶠ P in cofinite, g P ≠ Q by
    simpa [eventually_cofinite,Set.preimage] using hf
  cases Q with
  | zero =>
    apply (hg.and (cofinite_eval_px hd)).mono
    rintro P ⟨hp,hn⟩ hu
    exact hn ((Represents.zero_iff hp).mpr hu)
  | some u v hu =>
    have hn : B.num - C u * B.den ≠ 0 := by
      rw [← degree_ne_bot,degree_sub_eq_left_of_degree_lt (const_mul_lt u hb.pole)]
      exact degree_ne_bot.mpr hb.num_ne
    apply (hg.and (cofinite_eval_px hn)).mono
    rintro P ⟨hp,hne⟩ he
    rw [he] at hp
    apply hne
    rw [eval_sub,eval_mul,eval_C,(represents_some hu |>.mp hp).2,mul_comm,sub_self]

lemma Models.comp (hf : A.Models f) (hg : B.Models g) (ha : A.Good) (hb : B.Good)
    (hd : B.den ≠ 0) : (A.comp B).Models (f.comp g) := by
  have ht := hg.tendsto_cofinite hb hd
  apply (hg.and (ht.eventually (hf.and (eventually_cofinite_ne 0)))).mono
  rintro P ⟨h₁,h₂,h₃⟩
  rw [AddMonoidHom.comp_apply]
  cases e : g P with
  | zero => exact (h₃ e).elim
  | some u v hu =>
    rw [e] at h₁ h₂
    exact comp_at ha h₁ h₂

end ECSolve.Count.Coord
