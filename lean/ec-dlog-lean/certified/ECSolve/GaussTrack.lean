import ECSolve.GaussState

/-!
# Exact transport along the computed path

The trace holds a period, the list of elementary transformations, and
the pivots used in the inverse square roots. A proof-only invariant
matches these specific values to the analytic theta identity.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix

variable {d : ℕ}

structure Context (d : ℕ) where
  T₀ : Full (Fin d)
  symm : T₀ᵀ = T₀
  pos : Pos T₀
  q : ℕ
  h : ℕ
  cap : ℕ
  control : ∀ {s k T M N}, Visit T₀ s k T M N → k ≤ cap ∧ Shared T h
  basis : ∀ {k T M N}, Visit T₀ .ready k T M N → ∀ {U : ZMat d}, IsUnit U.det →
    SizedFrame ((complexMat U)ᵀ * T * complexMat U) →
    Within (complexMat U) ((2:ℝ)^q) ∧ Within (complexMat U)⁻¹ ((2:ℝ)^q)
  shift : ∀ {k T M N}, Visit T₀ .framed k T M N →
    Within (complexMat (centerMatrix T)) ((2:ℝ)^q)

def Move.Bounded (q : ℕ) : Move d → Prop
  | .basis S => S.Valid ∧ Within (complexMat S.U) ((2:ℝ)^q) ∧
      Within (complexMat S.U)⁻¹ ((2:ℝ)^q)
  | .shift H => Within (complexMat H) ((2:ℝ)^q)
  | .rotate => True

theorem Move.Bounded.valid {m : Move d} {q : ℕ} (h : m.Bounded q) : m.Valid := by
  cases m with
  | basis => exact h.1
  | shift | rotate => trivial

theorem path_control {path : List (Move d)} {q : ℕ}
    (h : ∀ m ∈ path, Move.Bounded q m) :
    Controlled ((2:ℝ)^q) path.length (action path) := by
  intro p D B he hg hb
  induction path with
  | nil => simpa only [List.length_nil,pow_zero,mul_one,action,List.foldr_nil] using And.intro hg hb
  | cons m rest ih =>
    obtain ⟨hg',hb'⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons,pow_succ,← mul_assoc]
    have hm := h m List.mem_cons_self
    have hq : 0 ≤ (2:ℝ)^q := by positivity
    cases m with
    | basis S =>
      exact ⟨hg'.basis S.U hm.1.1,hb'.basis hq hm.1.1 hm.2.1 hm.2.2⟩
    | shift H => exact ⟨hg'.shift he H,hb'.shift hq hm⟩
    | rotate => exact ⟨hg'.turn,hb'.turn (gain_lower _ hq)⟩

def PoleBits (h : ℕ) (z : Cq) : Prop :=
  0 < z.2 ∧ FractionBits z.1 h ∧ FractionBits z.2 h

noncomputable def scalar : List Cq → ℂ
  | [] => 1
  | z :: tail => scalar tail / root (Cq.value z)

structure Trace (d : ℕ) where
  table : Table d
  path : List (Move d)
  poles : List Cq

namespace Trace

def begin (T : Table d) : Trace d := ⟨T,[],[]⟩

def basis (t : Trace d) (S : Basis d) : Trace d :=
  ⟨Table.basis S.U t.table,.basis S :: t.path,t.poles⟩

def shift (t : Trace d) : Trace d :=
  let H := Table.translation t.table
  ⟨Table.shift t.table H,.shift H :: t.path,t.poles⟩

def rotate (t : Trace d) : Trace d :=
  ⟨Table.rotate t.table,.rotate :: t.path,Table.head t.table :: t.poles⟩

structure Good (E : Context d) (s : Stage) (t : Trace d) : Prop where
  path : ∀ m ∈ t.path, Move.Bounded E.q m
  poles : ∀ z ∈ t.poles, PoleBits E.h z
  length : t.path.length = moves t.poles.length s
  certified : ∃ M N, Visit E.T₀ s t.poles.length (Table.value t.table) M N ∧
    Transport E.T₀ (Table.value t.table) M N (scalar t.poles) (action t.path)

namespace Good
variable {E : Context d} {s : Stage} {t : Trace d}

theorem start {T : Table d} (h : Table.value T = E.T₀) :
    Good E .ready (begin T) := by
  refine ⟨by simp [begin],by simp [begin],rfl,E.T₀,1,?_⟩
  simp only [begin,h,List.length_nil,scalar]
  exact ⟨.start,⟨E.symm,E.pos,Matrix.mul_one _,Amplitude.start,Generated.start,
    fun p => (one_mul _).symm,fun _ _ _ he => he⟩⟩

theorem bounds (g : Good E s t) :
    t.poles.length ≤ E.cap ∧ Shared (Table.value t.table) E.h := by
  obtain ⟨_,_,hv,_⟩ := g.certified
  exact E.control hv

theorem properties (g : Good E s t) :
    (Table.value t.table)ᵀ = Table.value t.table ∧ Pos (Table.value t.table) := by
  obtain ⟨_,_,_,ht⟩ := g.certified
  exact ⟨ht.symm,ht.pos⟩

theorem act (g : Good E s t) (p : QPoint d) :
    QPoint.value (push t.path p) = action t.path (QPoint.value p) :=
  push_val (fun m hm => (g.path m hm).valid) p

theorem basis (g : Good E .ready t) {S : Basis d} (hs : S.Valid)
    (hf : Ordered d ((complexMat S.U)ᵀ * Table.value t.table * complexMat S.U)) :
    Good E .framed (t.basis S) := by
  obtain ⟨M,N,hv,ht⟩ := g.certified
  have hu := hs.1
  have hi := det_unit_complex S.U hu
  refine ⟨?_,g.poles,?_,(complexMat S.U)ᵀ * M,(complexMat S.U)⁻¹ * N,?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · exact ⟨hs,E.basis hv hu hf.frame⟩
    · exact g.path _ h
  · change t.path.length + 1 = _
    rw [g.length]
    rfl
  · simp only [Trace.basis,Table.basis_val]
    refine ⟨hv.basis _ hu hf.frame,⟨basis_symm _ _ ht.symm,ht.pos.basis S.U hu,?_,
      ht.amplitude.basis hi (fun _ _ => Gaussian.intCast _)
        (by rw [complex_inverse _ hu]; exact fun _ _ => Gaussian.intCast _),
      .basis _ hu ht.generated,?_,?_⟩⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (complexMat S.U),mul_nonsing_inv _ hi,
        Matrix.one_mul,Matrix.mul_assoc,ht.represented]
    · intro p
      rw [ht.values p,eval_basis _ _ hu]
      rfl
    · intro p q D hl
      exact (ht.linked p q D hl).basis _ hu

theorem shift (g : Good E .framed t) (hp : pivot (Table.value t.table) < 1/2) :
    Good E .centered t.shift := by
  obtain ⟨M,N,hv,ht⟩ := g.certified
  have hh := center_symm ht.symm
  refine ⟨?_,g.poles,?_,M - complexMat (centerMatrix (Table.value t.table))*N,N,?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · change Within (complexMat (Table.translation t.table)) _
      rw [Table.translation_val]
      exact E.shift hv
    · exact g.path _ h
  · change t.path.length + 1 = _
    rw [g.length]
    rfl
  · simp only [Trace.shift,Table.shift_val,Table.translation_val]
    refine ⟨hv.shift ht.symm hp,⟨?_,ht.pos.shift _,?_,ht.amplitude,
      .shift _ hh ht.generated,?_,?_⟩⟩
    · rw [transpose_sub,ht.symm,complexMat_symmetric.mpr hh]
    · rw [Matrix.sub_mul,ht.represented]
    · intro p
      rw [ht.values p,eval_shift _ _ hh]
      rfl
    · intro p q D hl
      exact (ht.linked p q D hl).shift _ hh

private theorem rotated {k : ℕ} {z : ℂ} {v : Fin d → ℂ}
    {W : Matrix (Fin d) (Fin d) ℂ} {T₀ M N : Full (Fin d)}
    {C : ℂ} {F : State (Ax d) → State (Ax d)}
    (hv : Visit T₀ .centered k (period z v W) M N)
    (ht : Transport T₀ (period z v W) M N C F) :
    0 < z.im ∧ Visit T₀ .ready (k+1) (after z v W) (splice (-N) M) (splice M N) ∧
      Transport T₀ (after z v W) (splice (-N) M) (splice M N) (C / root z) (turn ∘ F) := by
  have hy := pivot_positive ht.pos
  have hw : Wᵀ = W := by
    ext i j
    exact congrArg (fun A : Full (Fin d) => A (.inr i) (.inr j)) ht.symm
  have hz := positive_im_ne_zero hy
  refine ⟨hy,hv.poisson hy,⟨after_symmetric z v hw,ht.pos.after_step,
    (row_change hz v W M N ht.represented).2.1,
    ht.amplitude.poisson hz v W ht.represented (root_sq z),.poisson ht.generated,
    fun p => (ht.values p).trans (eval_poisson ht.pos C (F p)),?_⟩⟩
  intro p q D hl
  exact (ht.linked p q D hl).poisson hz hw

theorem rotate (g : Good E .centered t) : Good E .ready t.rotate := by
  obtain ⟨M,N,hv,ht⟩ := g.certified
  have he := Table.decomp t.table ht.symm
  rw [he] at hv ht
  obtain ⟨hp,hv',ht'⟩ := rotated hv ht
  refine ⟨?_,?_,?_,splice (-N) M,splice M N,?_⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · trivial
    · exact g.path _ h
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · rw [Cq.im] at hp
      have hs := g.bounds.2
      let i : Ax d := .inl ()
      exact ⟨Rat.cast_pos.mp hp,hs.real i i (Cq.re _).symm,hs.imag i i (Cq.im _).symm⟩
    · exact g.poles _ h
  · simp only [Trace.rotate,List.length_cons,g.length,moves]
    omega
  · simp only [Trace.rotate,Table.rotate_val,List.length_cons,scalar]
    exact ⟨hv',ht'⟩

end Good
end Trace
end ECSolve.Gauss
