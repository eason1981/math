import ECSolve.RowHeight

/-!
# Arbitrarily many signed columns with multiplicity one

Remove two points. In the translated four-argument relation only one
divisor then depends on the remaining columns. Choose between two consecutive
translates so that it is nonzero at the destination. All other occurrences
have fewer columns and the anchor displacement increases by at most two.
-/

noncomputable section
namespace ECSolve.Height

variable {ι K R A : Type*} [Field K] [CommRing R] [AddCommGroup A]
    {V : Vars ι K R} {σ : R →+* K} {F : Frame A R}

def Cross (V : Vars ι K R) (σ : R →+* K) (F : Frame A R) (p q : A) : Prop :=
  σ (F.W (p-q)) ≠ 0 ∧ Bdd V σ 16 (F.W (p-q))

def Escape (σ : R →+* K) (F : Frame A R) : Prop :=
  ∀ v, σ (F.W v) ≠ 0 ∨ σ (F.W (v+F.e)) ≠ 0

theorem select_pivot (h : Escape σ F) (v : A) :
    ∃ t : ℤ, (t = 1 ∨ t = 2) ∧ σ (F.W (t • F.e-v)) ≠ 0 := by
  rcases h (F.e-v) with h|h
  · exact ⟨1,Or.inl rfl,by rwa [one_zsmul]⟩
  exact ⟨2,Or.inr rfl,by rwa [show (2:ℤ) • F.e-v = F.e-v+F.e by abel]⟩

theorem extend (H : Anchor V σ F) (he : Escape σ F) {p q w : A} (hp : Row V σ F p)
    (hq : Row V σ F q) (hx : Cross V σ F p q) {m : ℕ} (hm : 3 ≤ m) (k : ℤ)
    (hs : ∀ t : ℤ, 0 ≤ t → t ≤ 2 →
      Cost V σ F m (w+(k-t) • F.e) ∧
      Cost V σ F m (p+w+(k-t) • F.e) ∧
      Cost V σ F m (q+w+(k-t) • F.e)) :
    Cost V σ F (m+1) (p+(q+w)+k • F.e) := by
  let s := w+k • F.e
  obtain ⟨t,h₀,hden⟩ := select_pivot he s
  let r := t • F.e - s
  have h₁ : r+s=t • F.e := sub_add_cancel _ _
  have h₂ : σ (F.W (t • F.e)) ≠ 0 := by
    rcases h₀ with h|h
    · rw [h,one_zsmul,F.one,map_one];exact one_ne_zero
    rw [h,show (2:ℤ) • F.e = F.e+F.e by abel,F.two]
    exact H.ha
  have h₃ : r = -(w + (k-t) • F.e) := by unfold r s; rw [sub_zsmul];abel
  have h₄ (x : A) : x-r = x+w + (k-t) • F.e := by rw [h₃];abel
  have hl := hs t (by omega) (by omega)
  have hi := hs 0 le_rfl (by decide)
  rw [sub_zero] at hi
  rw [show p+(q+w)+k • F.e = p+q+s by unfold s;abel]
  apply ward_step (m := m) (r := r) (Nat.lt_succ_self _)
  · exact hx.1
  · rw [h₁];exact h₂
  · exact hden
  · exact hx.2.mono cap_zero
  · rw [h₁];exact raise_cost (H.axis t) (by omega)
  · rw [h₃];exact flip hl.1
  · rw [add_assoc,h₁];exact raise_cost (by_row H hq t) (by omega)
  · rw [h₄];exact hl.2.2
  · rw [show p+s = p+w+k • F.e by unfold s;abel];exact hi.2.1
  · simpa using (raise_cost (by_row H hp 0) (show (0:ℤ).natAbs+1 ≤ m by omega))
  · rw [add_comm r,add_assoc,h₁];exact raise_cost (by_row H hp t) (by omega)
  · rw [← neg_sub p r, h₄];exact flip hl.2.1
  · rw [show q+s = q+w+k • F.e by unfold s;abel];exact hi.2.2
  · simpa using (raise_cost (by_row H hq 0) (show (0:ℤ).natAbs+1 ≤ m by omega))

theorem block (H : Anchor V σ F) (he : Escape σ F)
    (l : List A) (h : ∀ v ∈ l, Row V σ F v) (hx : l.Pairwise (Cross V σ F)) (k : ℤ) :
    Cost V σ F (4*l.length+k.natAbs) (l.sum+k • F.e) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    cases l with
    | nil =>
      simp only [List.length_nil] at hn
      rw [List.sum_nil,zero_add]
      exact raise_cost (H.axis k) (by omega)
    | cons p l =>
      obtain ⟨hpx,hlx⟩ := List.pairwise_cons.mp hx
      obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp h
      cases l with
      | nil =>
        simp only [List.sum_cons,List.sum_nil,add_zero]
        simp only [List.length_cons,List.length_nil] at hn
        exact raise_cost (by_row H hp k) (by omega)
      | cons q l =>
        have hpair := hpx q List.mem_cons_self
        obtain ⟨hq,hrest⟩ := List.forall_mem_cons.mp hl
        by_cases hl₀ : l = []
        · subst l
          simp only [List.length_cons,List.length_nil] at hn
          simp only [List.sum_cons,List.sum_nil,add_zero]
          exact raise_cost (by_pair H hp hq hpair.1 hpair.2 k) (by omega)
        have lpos : 0 < l.length := List.length_pos_iff.mpr hl₀
        simp only [List.length_cons] at hn
        obtain ⟨_,hxrest⟩ := List.pairwise_cons.mp hlx
        let m := 4*(l.length+1) + k.natAbs+2
        have hpw : (p::l).Pairwise (Cross V σ F) := List.pairwise_cons.mpr
          ⟨fun v hv => hpx v (List.mem_cons_of_mem _ hv), hxrest⟩
        have hvw : ∀ v ∈ p :: l, Row V σ F v := List.forall_mem_cons.mpr ⟨hp,hrest⟩
        rw [List.sum_cons,List.sum_cons]
        apply raise_cost (m := m+1) _ (by unfold m;omega)
        apply extend H he hp hq hpair (by unfold m;omega)
        intro t h₁ h₂
        have hbound : (k-t).natAbs ≤ k.natAbs+2 := by omega
        have h₀ := ih l.length (by omega) l hrest hxrest (k-t) rfl
        have h₃ := ih (l.length+1) (by omega) (p::l) hvw hpw (k-t) rfl
        have h₄ := ih (l.length+1) (by omega) (q::l) hl hlx (k-t) rfl
        rw [List.sum_cons] at h₃ h₄
        exact ⟨raise_cost h₀ (by unfold m;omega),raise_cost h₃ (by unfold m;omega),
          raise_cost h₄ (by unfold m;omega)⟩

end ECSolve.Height
