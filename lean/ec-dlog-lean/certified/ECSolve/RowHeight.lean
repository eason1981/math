import ECSolve.NetHeight

/-!
# A shifted row and a pair of marked rows

The full four-parameter identity allows one to evaluate a pair even
when the sum of the represented points vanishes. Its three pivots in
the pair case are a signed difference of columns and two small anchors.
-/

noncomputable section
namespace ECSolve.Height

variable {ι K R A : Type*} [Field K] [CommRing R] [AddCommGroup A]
    {V : Vars ι K R} {σ : R →+* K} {F : Frame A R} {u v : A}

theorem raise_cost {m n : ℕ} (h : Cost V σ F m v) (he : m ≤ n) : Cost V σ F n v :=
  h.mono (cap_mono he)

theorem shift_plus (t a : A) (k : ℤ) : t+k • a+a = t+(k+1) • a := by
  rw [add_zsmul,one_zsmul,add_assoc]

theorem shift_minus (t a : A) (k : ℤ) : t+k • a-a = t+(k-1) • a := by
  rw [sub_zsmul,one_zsmul,sub_eq_add_neg,add_assoc]

theorem by_row (H : Anchor V σ F) (h : Row V σ F u) (k : ℤ) :
    Cost V σ F (k.natAbs+1) (u+k • F.e) := by
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases h₀ : k.natAbs ≤ 2
    · exact (h.low k h₀).mono cap_zero
    let i := if k < 0 then (k+1)/2 else k/2
    let j := k-i
    have hi : (i-j).natAbs ≤ 1 ∧ i.natAbs < n ∧ (i+1).natAbs < n ∧ (i-1).natAbs < n ∧
        j.natAbs ≤ n ∧ (j+1).natAbs ≤ n ∧ (j-1).natAbs ≤ n := by
      unfold j i; split <;> omega
    obtain ⟨hd,hi₀,hi₁,hi₂,hj₀,hj₁,hj₂⟩ := hi
    have sub (l : ℤ) (hl : l.natAbs < n) : Cost V σ F n (u+l • F.e) :=
      raise_cost (ih _ hl l rfl) hl
    rw [show u+k • F.e = u+i • F.e+j • F.e by
      rw [add_assoc,← add_zsmul,show i+j=k by unfold j;omega]]
    have he : u+i • F.e-j • F.e = u+(i-j) • F.e := by
      rw [sub_zsmul F.e i j,sub_eq_add_neg,add_assoc]
    apply pair_step (m := n) (Nat.lt_succ_self _)
    · rw [he];exact h.nz _ hd
    · rw [he];exact (h.low _ (hd.trans (by decide))).mono cap_zero
    · exact sub i hi₀
    · rw [shift_plus];exact sub _ hi₁
    · rw [shift_minus];exact sub _ hi₂
    · exact raise_cost (H.axis _) hj₀
    · rw [show j • F.e+F.e = (j+1) • F.e by rw [add_zsmul F.e j 1,one_zsmul]]
      exact raise_cost (H.axis _) hj₁
    · rw [show j • F.e-F.e = (j-1) • F.e by rw [sub_zsmul F.e j 1,one_zsmul,sub_eq_add_neg]]
      exact raise_cost (H.axis _) hj₂

theorem by_pair (H : Anchor V σ F) (hu : Row V σ F u) (hv : Row V σ F v)
    (hp : σ (F.W (u-v)) ≠ 0) (hd : Bdd V σ 16 (F.W (u-v))) (k : ℤ) :
    Cost V σ F (k.natAbs+4) (u+v+k • F.e) := by
  let i := k/2
  let l := k%2
  let p := u+i • F.e
  let q := v+i • F.e
  let s := l • F.e
  have Hk : k = i+i+l := by unfold i l;omega
  have hl : l = 0 ∨ l = 1 := by unfold l;omega
  have ht : u+v+k • F.e = p+q+s := by
    unfold p q s
    rw [Hk,add_zsmul F.e (i+i) l,add_zsmul F.e i i];abel
  have hdif : p-q = u-v := by unfold p q;abel
  have he : F.e+s = (l+1) • F.e := by rw [add_zsmul,one_zsmul,add_comm]
  have hs : σ (F.W (F.e+s)) ≠ 0 := by
    rw [he]
    rcases hl with hl|hl
    · rw [hl,zero_add,one_zsmul,F.one,map_one];exact one_ne_zero
    rw [hl,add_zsmul F.e 1 1, one_zsmul,F.two]
    exact H.ha
  have lo : (i+1+l).natAbs ≤ k.natAbs+2 ∧ (i-1).natAbs ≤ k.natAbs+2 ∧
      (i+l).natAbs ≤ k.natAbs+2 ∧ i.natAbs ≤ k.natAbs+2 := by unfold i l;omega
  have row {w : A} (h : Row V σ F w) (j : ℤ) (hj : j.natAbs ≤ k.natAbs+2) :
      Cost V σ F (k.natAbs+3) (w+j • F.e) :=
    raise_cost (by_row H h j) (by omega)
  rw [ht]
  apply ward_step (m := k.natAbs+3) (r := F.e) (by omega)
  · rw [hdif];exact hp
  · exact hs
  · rw [F.one,map_one];exact one_ne_zero
  · rw [hdif];exact hd.mono cap_zero
  · rw [he];exact raise_cost (H.axis _) (by omega)
  · unfold Cost;rw [F.one];exact Bdd.one
  · change Cost _ _ _ _ (v+i • F.e+F.e+l • F.e)
    rw [shift_plus,add_assoc,← add_zsmul]
    exact row hv _ lo.1
  · unfold q; rw [shift_minus]
    exact row hv _ lo.2.1
  · unfold p s; rw [add_assoc,← add_zsmul]
    exact row hu _ lo.2.2.1
  · exact row hu _ lo.2.2.2
  · rw [add_comm F.e p];unfold p s
    rw [shift_plus,add_assoc,← add_zsmul]
    exact row hu _ lo.1
  · rw [← neg_sub p F.e]
    apply flip
    unfold p
    rw [shift_minus]
    exact row hu _ lo.2.1
  · unfold q s;rw [add_assoc,← add_zsmul]
    exact row hv _ lo.2.2.1
  exact row hv _ lo.2.2.2

end ECSolve.Height
