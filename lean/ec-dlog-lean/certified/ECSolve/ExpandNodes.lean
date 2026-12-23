import ECIdentity.Flatten

/-!
# Interpolation from a bounded scan of field elements

A zero truncated base would have no nonzero evaluations.  Adding one
term of degree K+1 makes every representative nonzero, including the
representative of a vanishing Tate parameter.  Reduction in the jet
ring removes the added terms.  For each family of bases one list of
candidate nodes works for all exponent arrays within the same bound.
-/

noncomputable section

namespace ECSolve.Expand

open Finset Polynomial ECIdentity ECIdentity.Uniqueness
open ECIdentity.Flatten (Jet Node)
open PowerSeries (trunc)

variable {β σ L : Type*} {K D : ℕ}

section Representatives

variable [CommRing L]

def guard (K : ℕ) (f : PowerSeries L) : L[X] := trunc (K+1) f + X^(K+1)

theorem guard_coeff (K : ℕ) (f : PowerSeries L) :
    (guard K f).coeff (K+1) = 1 := by
  simp [guard, PowerSeries.coeff_trunc]

theorem guard_ne_zero [Nontrivial L] (K : ℕ) (f : PowerSeries L) : guard K f ≠ 0 := by
  intro hn
  have := guard_coeff K f
  rw [hn, coeff_zero] at this
  exact zero_ne_one this

theorem guard_degree [Nontrivial L] (K : ℕ) (f : PowerSeries L) :
    (guard K f).natDegree ≤ K+1 :=
  natDegree_add_le_of_degree_le (PowerSeries.natDegree_trunc_lt _ _).le
    (natDegree_X_pow _).le

theorem cut_guard (K : ℕ) (f : PowerSeries L) :
    cut L K (guard K f : PowerSeries L) = cut L K f := by
  rw [guard, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, map_add, map_pow,
    cut_nilpotent _ PowerSeries.constantCoeff_X, add_zero, Flatten.cut_iff_trunc]
  exact PowerSeries.trunc_trunc_of_le f le_rfl

theorem guard_eq_iff (K : ℕ) (f g : PowerSeries L) :
    guard K f = guard K g ↔ cut L K f = cut L K g := by
  rw [guard, guard, add_left_inj, Flatten.cut_iff_trunc]

variable [Fintype β]

def scalar (u : β → L[X]) (x : L) (i : β) : L := (u i).eval x

def polySum (box : Finset (σ → ℤ)) (u : β → L[X]) (p : β → (σ → ℤ) → ℤ) : L[X] :=
  ∑ z ∈ box, ∏ i, (u i)^(p i z).toNat

theorem polySum_eval (box : Finset (σ → ℤ)) (u : β → L[X]) (p : β → (σ → ℤ) → ℤ)
    (x : L) : (polySum box u p).eval x = Node box (scalar u x) p := by
  simp only [polySum, eval_finsetSum, eval_prod, eval_pow, Node, scalar]

theorem polySum_degree {box : Finset (σ → ℤ)} {u : β → L[X]} {p : β → (σ → ℤ) → ℤ}
    (hu : ∀ i, (u i).natDegree ≤ K+1)
    (hp : ∀ z ∈ box, ∑ i, (p i z).toNat ≤ D) :
    (polySum box u p).natDegree ≤ (K+1)*D := by
  refine natDegree_sum_le_of_forall_le _ _ fun z hz => (natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => natDegree_pow_le_of_le (p i z).toNat (hu i))).trans ?_
  rw [← sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (hp z hz)

theorem polySum_cut (box : Finset (σ → ℤ)) (f : β → PowerSeries L)
    (p : β → (σ → ℤ) → ℤ) (K : ℕ) :
    cut L K (polySum box (guard K ∘ f) p : PowerSeries L) =
      ∑ z ∈ box, ∏ i, (cut L K (f i))^(p i z).toNat := by
  rw [polySum, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [Function.comp_apply, map_sum, map_prod, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, cut_guard]

end Representatives

/-- Number of nonzero nodes required after filtering. -/
def nodeCount (K D : ℕ) : ℕ := (K+1)*D + 1

/-- Number of distinct candidate elements sufficient for all slots. -/
def scanCount (K D slots : ℕ) : ℕ := nodeCount K D + (K+1)*slots

section Selection

variable [Field L] [DecidableEq L] [Fintype β]

/-- Select from a prescribed short list. This does not enumerate the field. -/
def nodes (K D : ℕ) (pool : List L) (u : β → L[X]) : Finset L :=
  ((pool.filter (fun x => decide ((∏ i, scalar u x i) ≠ 0))).take (nodeCount K D)).toFinset

theorem nodes_good (K D : ℕ) (pool : List L) (u : β → L[X]) {x : L}
    (hx : x ∈ nodes K D pool u) (i : β) : scalar u x i ≠ 0 := by
  have h := List.mem_filter.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  exact prod_ne_zero_iff.mp (of_decide_eq_true h.2) i (mem_univ _)

theorem nodes_card {pool : List L} {u : β → L[X]} (hn : pool.Nodup)
    (hc : scanCount K D (Fintype.card β) ≤ pool.length)
    (hu : ∀ i, u i ≠ 0) (hd : ∀ i, (u i).natDegree ≤ K+1) :
    (nodes K D pool u).card = nodeCount K D := by
  let P := ∏ i, u i
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hu i)
  have hdeg : P.natDegree ≤ (K+1)*Fintype.card β := by
    apply (natDegree_prod_le _ _).trans
    apply (sum_le_sum (fun i _ => hd i)).trans
    simp only [sum_const, card_univ, smul_eq_mul, mul_comm, le_refl]
  let bad := pool.toFinset.filter fun x => P.eval x = 0
  have hb : bad.card ≤ P.natDegree := by
    by_contra! h
    exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P bad
      (fun _ hx => (mem_filter.mp hx).2) h)
  let good := pool.filter fun x => decide ((∏ i, scalar u x i) ≠ 0)
  have ng : good.Nodup := hn.filter _
  have hg : good.toFinset = pool.toFinset.filter fun x => ¬ P.eval x = 0 := by
    ext x; simp [good, P, eval_prod, scalar]; exact fun _ => decide_eq_true_iff
  have he : bad.card + good.length = pool.length := by
    rw [← List.toFinset_card_of_nodup ng, hg, ← List.toFinset_card_of_nodup hn]
    exact card_filter_add_card_filter_not _
  change (good.take (nodeCount K D)).toFinset.card = nodeCount K D
  rw [List.toFinset_card_of_nodup (ng.sublist (List.take_sublist _ _)), List.length_take]
  unfold scanCount at hc
  omega

theorem guarded_nodes {pool : List L} (hn : pool.Nodup)
    (hc : scanCount K D (Fintype.card β) ≤ pool.length) (f : β → PowerSeries L) :
    (nodes K D pool (guard K ∘ f)).card = nodeCount K D :=
  nodes_card hn hc (fun _ => guard_ne_zero _ _) (fun _ => guard_degree _ _)

omit [DecidableEq L] [Field L] in
theorem pool_exists [Fintype L] {n : ℕ} (hn : n ≤ Fintype.card L) :
    ∃ pool : List L, pool.Nodup ∧ pool.length = n := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card L by simpa using hn)
  exact ⟨List.ofFn e, List.nodup_ofFn.mpr e.injective, List.length_ofFn⟩

theorem interpolate {box : Finset (σ → ℤ)} {u : β → L[X]} {p : β → (σ → ℤ) → ℤ}
    (hu : ∀ i, (u i).natDegree ≤ K+1)
    (hp : ∀ z ∈ box, ∑ i, (p i z).toNat ≤ D)
    {t : Finset L} (ht : t.card = nodeCount K D)
    {r : L → L} (hr : ∀ x ∈ t, r x = Node box (scalar u x) p) :
    Lagrange.interpolate t id r = polySum box u p := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq r (Set.injOn_id _) ?_ ?_
  · refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Nat.cast_lt, ht]
    exact Nat.lt_succ_of_le (polySum_degree hu hp)
  · exact fun x hx => (polySum_eval box u p x).trans (hr x hx).symm

end Selection
end ECSolve.Expand

