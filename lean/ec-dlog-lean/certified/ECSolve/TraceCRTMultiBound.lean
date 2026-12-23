import ECSolve.TraceCRTMultiTape
import ECSolve.TraceCRTBounds

/-!
# Numbered finite control and rates on the fixed 68-tape machine

The transition table takes a numbered state and one symbol per tape.
A stack-machine upper bound T becomes 6T. This change leaves the leading
constant in the square-root exponent unchanged.
-/

namespace ECSolve.TraceCRT.BinaryPT

open StackVM

namespace MultiTape

variable {Q R : Type}

private theorem number (q : Q) [Finite Q] :
    ∃ n : ℕ, ∃ e : Q ≃ Fin (n+1), e q = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp (inferInstance : Finite Q)
  cases n with
  | zero => exact Fin.elim0 (e q)
  | succ n =>
    exact ⟨n, e.trans (Equiv.swap (e q) 0), Equiv.swap_apply_left _ _⟩

def renamed (e : Q ≃ R) (δ : Control Q) : Control R :=
  fun q w => (δ (e.symm q) w).map fun z => (e z.1, z.2)

def configMap (e : Q ≃ R) (c : Config Q) : Config R := (e c.1, c.2)

theorem step_rename (e : Q ≃ R) (δ : Control Q) (c : Config Q) :
    step (renamed e δ) (configMap e c) = (step δ c).map (configMap e) := by
  simp only [step, renamed, configMap, Equiv.symm_apply_apply]
  cases δ c.1 (heads c.2) <;> rfl

theorem Steps.rename {δ : Control Q} {j : ℕ} {c d : Config Q}
    (h : Steps δ j c d) (e : Q ≃ R) :
    Steps (renamed e δ) j (configMap e c) (configMap e d) := by
  have hstep : Function.Semiconj (Option.map (configMap e))
      (fun z => z.bind (step δ)) (fun z => z.bind (step (renamed e δ))) := by
    intro z
    cases z with
    | none => rfl
    | some z => exact (step_rename e δ z).symm
  have hh := hstep.iterate_right j (some c)
  unfold Steps at h
  rw [h] at hh
  exact hh.symm

/-- All alphabets are fixed, and both the initial and terminal work
tapes are blank. Every input uses the same finite transition table. -/
theorem simulate (m : Machine) :
    ∃ s : ℕ, ∃ δ : Control (Fin (s+1)), ∀ {x y : Word} {t : ℕ},
      m.Runs (io x []) (io y []) t → Within δ x y (6*t) := by
  obtain ⟨s, e, he⟩ := number (Phase.start (some m.start))
  refine ⟨s, renamed e (control m), ?_⟩
  intro x y t h
  obtain ⟨j, hj, hr⟩ := simulate_executes h
  have hh := hr.rename e
  simp only [cfg, configMap, tapes_io, he] at hh
  refine ⟨j, hj, e (.start none), hh, ?_⟩
  rw [show (e (.start none), loaded y) = configMap e (.start none, loaded y) by rfl,
    step_rename]
  rfl

end MultiTape

open Filter Real ECIdentity.Rate

def multiTime (p a k n : ℕ) := 6 * scaledTime p a k n

theorem multiTime_rate (p a k : ℕ) : ScaleRate (multiTime p a k) (max 1 (k : ℝ)) := by
  unfold multiTime; simpa only [zero_add] using (ScaleRate.const 6 (by decide)).mul (scaledTime_rate p a k)

variable {I : Type} {X : I → Tree} {q : I → ℕ}
  {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

theorem P.multiTape (h : P X v) :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∀ i,
      MultiTape.Within δ (X i).bits (encode (v i)).bits (((X i).bits.length + 2)^k) := by
  obtain ⟨m, d, hm⟩ := h.stackMachine arithmetic
  obtain ⟨s, δ, hδ⟩ := MultiTape.simulate m
  obtain ⟨k, hk⟩ := (PolyBound.const 6).mul (.cap d)
  refine ⟨s, k, δ, fun i => (hδ (hm i)).mono ?_⟩
  rw [Tree.bits_length]
  exact (hk _).trans (Nat.pow_le_pow_left (by omega) _)

/-- A deterministic computation from the original binary input. No input
length, auxiliary work tape, advice or running time is supplied separately. -/
theorem P.multiTape_subexponential (hv : P (BinaryPT.scaled X q) v) (hq : P X q)
    (hw : Small (fun i => encode (q i)) (fun i => (X i).width)) :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ time : ℕ → ℕ,
      (∀ i, MultiTape.Within δ (X i).bits (encode (v i)).bits (time (q i))) ∧
      Tendsto (fun u => log (time u) / lScale u) atTop (nhds (max 1 (k : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop,
        (time u : ℝ) ≤ exp ((max 1 (k : ℝ) + ε) * lScale u)) := by
  obtain ⟨p, hp⟩ := hw.bitSpan_pow
  obtain ⟨m, b, k, hm⟩ := hv.scaled_machine hq
  obtain ⟨s, δ, ht⟩ := MultiTape.simulate m
  refine ⟨s, k, δ, fun u => multiTime p b k (BinaryPT.bitSpan u), ?_,
    (multiTime_rate p b k).field, fun _ hε => (multiTime_rate p b k).upper hε⟩
  intro i
  have hr := hm i [] []
  rw [List.append_nil, List.append_nil] at hr
  apply (ht hr).mono
  apply Nat.mul_le_mul_left
  unfold scaledTime runCost BinaryPT.scaleBudget
  gcongr <;> exact hp i

#print axioms MultiTape.simulate
#print axioms P.multiTape
#print axioms P.multiTape_subexponential

end ECSolve.TraceCRT.BinaryPT
