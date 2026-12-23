import ECSolve.TraceCRTQuery
import ECSolve.TraceCRTLists

/-!
# Uniform programs for local trace queries and bounded CRT

The binary program for a query is needed only on the list of actual requests.
The state of the outer loop stores the product and a residue modulo it. The
inner loop stores one candidate lift. The trial division loop needs one bit.
-/

namespace ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {q ℓ m x v k : I → ℕ} {f : I → ℕ → ℕ}

theorem P.traceBound (hq : P X q) : P X (fun i => bound (q i)) :=
  (P.const X 2).nmul hq.succ

theorem P.traceEndpoint (hq : P X q) : P X (fun i => endpoint (q i)) := by
  have a := hq.size.nadd (P.const X 6)
  exact ((P.const X 16).nmul a).nmul ((P.const X 1).nadd a.size)

theorem P.traceEndpoint_small (hq : P X q) : Small X (fun i => endpoint (q i)) :=
  (((Small.const X 16).mul (hq.bitSize.add (Small.const X 6))).mul
    (hq.bitSize.add (Small.const X 7))).mono fun _ => endpoint_le _

theorem P.nonzeroNat (hq : P X q) : P X (fun i => decide (q i ≠ 0)) :=
  (hq.eq (P.const X 0)).bnot.congr fun _ => by simp

theorem P.traceTrials (hℓ : P X ℓ) (hk : P X k) (hs : Small X k) :
    P X (fun i => trials (ℓ i) (k i)) := by
  refine hk.loop hs (fun i j => trials (ℓ i) j) ?_ (P.const X true) ?_
  · obtain ⟨d, hd⟩ := Small.const X 2
    refine ⟨d, fun i j _ => le_trans ?_ (hd i)⟩
    rw [width_encode_bool]
    exact Nat.succ_le_succ (Bool.toNat_le _)
  · intro J Y σ hσ j _ hj hstate
    exact hstate.band (((hℓ.pull hσ).nmod (hj.nadd (P.const Y 2))).nonzeroNat)

theorem P.traceUsable (hq : P X q) (hℓ : P X ℓ) (hs : Small X ℓ) :
    P X (fun i => usable (q i) (ℓ i)) :=
  (((P.const X 2).nlt hℓ).band (hq.nmod hℓ).nonzeroNat).band
    (hℓ.traceTrials (hℓ.nsub (P.const X 2)) (hs.mono fun _ => Nat.sub_le _ _))

theorem P.traceLift (hm : P X m) (hx : P X x) (hℓ : P X ℓ) (hv : P X v)
    (hs : Small X ℓ) : P X (fun i => liftDigit (m i) (x i) (ℓ i) (v i) (ℓ i)) := by
  refine hℓ.loop hs (fun i j => liftDigit (m i) (x i) (ℓ i) (v i) j) ?_ (P.const X 0) ?_
  · obtain ⟨d, hd⟩ := (hx.nadd (hm.nmul hℓ)).width
    refine ⟨d, fun i j hj => le_trans ?_ (hd i)⟩
    exact Nat.succ_le_succ (Nat.size_le_size ((liftDigit_le _ _ _ _ _).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _)))
  · intro J Y σ hσ j _ hj hstate
    have hz := (hx.pull hσ).nadd ((hm.pull hσ).nmul hj)
    exact ((hz.nmod (hℓ.pull hσ)).eq (hv.pull hσ)).ite hz hstate

/-- The step branch invokes the residue subprogram only after both the
remaining-modulus and prime tests succeed. -/
theorem P.traceScan (hq : P X q) (hk : P X k)
    (hle : ∀ i, k i ≤ endpoint (q i) + 1)
    (hf : PFOnList X (fun i => requests (q i)) f) :
    P X (fun i => scan (q i) (f i) (k i)) := by
  have hsmall := hq.traceEndpoint_small.succ.mono hle
  refine hk.loop hsmall (fun i j => scan (q i) (f i) j) ?_
    (P.const X ((1, 0) : ℕ × ℕ)) ?_
  · have cap := hq.traceBound.nmul hk.succ
    obtain ⟨d, hd⟩ := (cap.pair cap).width
    refine ⟨d, fun i j hj => le_trans ?_ (hd i)⟩
    obtain ⟨hx, hm⟩ := scan_range (q i) (f i) j
    have hu := hm.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hj))
    exact Nat.succ_le_succ (Nat.add_le_add
      (Nat.succ_le_succ (Nat.size_le_size hu))
      (Nat.succ_le_succ (Nat.size_le_size (hx.le.trans hu))))
  · intro J Y σ hσ j hj hp hstate
    have hsize : Small Y j := (hsmall.pull hσ).mono fun t => (hj t).le
    have ht : P Y (fun t => asks (q (σ t)) (j t)) := by
      have hq' := hq.pull hσ
      exact ((hstate.fst.nle hq'.traceBound).band (hq'.traceUsable hp hsize)).congr
        fun t => (asks_eq _ (f (σ t)) _).symm
    apply ht.boolCases
    · intro L Z τ hτ hyes
      have hj' := hp.pull hτ
      have hmem (t : L) : j (τ t) ∈ requests (q (σ (τ t))) :=
        mem_requests.mpr ⟨Nat.le_of_lt_succ ((hj _).trans_le (hle _)), hyes t⟩
      have hv := hf (hσ.trans hτ) hmem hj'
      have hs := hstate.pull hτ
      have hnew := (hs.fst.nmul hj').pair
        (hs.fst.traceLift hs.snd hj' hv (hsize.pull hτ))
      apply hnew.congr
      intro t
      rw [scan_step, if_pos (hyes t)]
    · intro L Z τ hτ hno
      apply (hstate.pull hτ).congr
      intro t
      rw [scan_step, if_neg (by simp [hno t])]

theorem P.traceAsks (hq : P X q) (hk : P X k)
    (hle : ∀ i, k i ≤ endpoint (q i)) :
    P X (fun i => asks (q i) (k i)) := by
  have hz : PFOnList X (fun i => requests (q i)) (fun _ _ => (0 : ℕ)) :=
    fun {_ Y _} _ {_} _ _ => P.const Y 0
  have hs := hq.traceScan (f := fun _ _ => 0) hk (fun i => (hle i).trans (Nat.le_succ _)) @hz
  exact (hs.fst.nle hq.traceBound).band (hq.traceUsable hk (hq.traceEndpoint_small.mono hle))

theorem P.traceRequests (hq : P X q) : P X (fun i => requests (q i)) := by
  refine (hq.traceEndpoint.succ.range hq.traceEndpoint_small.succ).filter
    (p := fun i => asks (q i)) ?_
  intro J Y σ hσ k hm hk
  exact (hq.pull hσ).traceAsks hk (fun t => Nat.le_of_lt_succ (List.mem_range.mp (hm t)))

/-- This composition rule accepts any implementation of the local residue
routine, with no constraints on how it behaves outside the schedule. -/
theorem P.traceRecover (hq : P X q) (hf : PFOnList X (fun i => requests (q i)) f) :
    P X (fun i => recover (q i) (f i)) :=
  (hq.traceScan hq.traceEndpoint.succ (fun _ => le_rfl) hf).snd

#print axioms P.traceRequests
#print axioms P.traceRecover

end ECSolve.TraceCRT.BinaryPT
