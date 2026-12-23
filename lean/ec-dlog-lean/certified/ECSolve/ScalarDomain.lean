import ECSolve.ScalarPhase
import ECIdentity.Joint

/-!
# Reindexing a box without enumerating its points

An explicit permutation supplies the coordinate order for a phase
query. The only exponent evaluations needed later are at offsets
zero, a unit vector or a sum of two unit vectors lying in the box.
-/

namespace ECSolve.Scalar

open Finset

structure Domain (σ : Type*) (d : ℕ) where
  axis : σ ≃ Fin d
  lo : σ → ℤ
  len : σ → ℕ

variable {σ : Type*} {d : ℕ}

def step (i j : Fin d) : ℤ := if i = j then 1 else 0

def sites (d : ℕ) : Finset (Fin d → ℤ) :=
  insert 0 (univ.image step ∪ univ.image (fun ij : Fin d × Fin d => step ij.1 + step ij.2))

theorem sites_card (d : ℕ) : (sites d).card ≤ 1 + d + d*d := by
  apply (card_insert_le _ _).trans
  have h₁ : (univ.image (@step d)).card ≤ d := card_image_le.trans (by simp)
  have h₂ : (univ.image (fun ij : Fin d × Fin d => step ij.1 + step ij.2)).card ≤ d*d :=
    card_image_le.trans (by simp)
  exact (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) 1).trans
    (by omega)

namespace Domain

variable (B : Domain σ d)

def length (j : Fin d) : ℕ := B.len (B.axis.symm j)

def point (x : Fin d → ℤ) (i : σ) : ℤ := B.lo i + x (B.axis i)

def offsets (z : σ → ℤ) (j : Fin d) : ℤ :=
  z (B.axis.symm j) - B.lo (B.axis.symm j)

def Inside (x : Fin d → ℤ) : Prop := ∀ j, 0 ≤ x j ∧ x j < B.length j

instance (x : Fin d → ℤ) : Decidable (B.Inside x) := by unfold Inside; infer_instance

def read (f : (σ → ℤ) → ℤ) (x : Fin d → ℤ) : ℤ :=
  if B.Inside x then f (B.point x) else 0

def probes : Finset (Fin d → ℤ) := (sites d).filter B.Inside

theorem probes_card : B.probes.card ≤ 1 + d + d*d :=
  (card_filter_le _ _).trans (sites_card d)

noncomputable def cube : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun j => Ico 0 (B.length j : ℤ))

theorem mem_cube {x : Fin d → ℤ} : x ∈ B.cube ↔ B.Inside x := by
  simp only [cube, Fintype.mem_piFinset, mem_Ico, Inside]

theorem point_offsets (z : σ → ℤ) : B.point (B.offsets z) = z := by
  ext i
  simp [point, offsets]

theorem offsets_point (x : Fin d → ℤ) : B.offsets (B.point x) = x := by
  ext i
  simp [point, offsets]

theorem inside_mono {x y : Fin d → ℤ} (hx : B.Inside x) (hy : 0 ≤ y) (hxy : y ≤ x) :
    B.Inside y :=
  fun j => ⟨hy j, (hxy j).trans_lt (hx j).2⟩

variable [Fintype σ] [DecidableEq σ]

noncomputable def box : Finset (σ → ℤ) :=
  Fintype.piFinset (fun i => Ico (B.lo i) (B.lo i + B.len i))

theorem point_mem {x : Fin d → ℤ} : B.point x ∈ B.box ↔ B.Inside x := by
  simp only [box, Fintype.mem_piFinset, mem_Ico, point, Inside, length]
  constructor
  · intro hx j
    simpa only [Equiv.apply_symm_apply, le_add_iff_nonneg_right, add_lt_add_iff_left]
      using hx (B.axis.symm j)
  · intro hx i
    simpa only [Equiv.symm_apply_apply, le_add_iff_nonneg_right, add_lt_add_iff_left]
      using hx (B.axis i)

theorem box_card : B.box.card = ∏ i, B.len i := by
  simp only [box, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

theorem card_le {L : ℕ} (hw : ∀ i, B.len i ≤ L) : B.box.card ≤ L^d := by
  rw [box_card]
  calc
    _ ≤ ∏ _i : σ, L := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => hw i
    _ = _ := by rw [prod_const, card_univ, Fintype.card_congr B.axis, Fintype.card_fin]

theorem sum_cube {A : Type*} [AddCommMonoid A] (f : (σ → ℤ) → A) :
    (∑ x ∈ B.cube, f (B.point x)) = ∑ z ∈ B.box, f z := by
  refine sum_bij' (fun x _ => B.point x) (fun z _ => B.offsets z)
    (fun _ hx => B.point_mem.mpr (B.mem_cube.mp hx)) ?_
    (fun x _ => B.offsets_point x) (fun z _ => B.point_offsets z) (fun _ _ => rfl)
  intro z hz
  rw [mem_cube, ← point_mem, point_offsets]
  exact hz

theorem read_bound {f : (σ → ℤ) → ℤ} {H : ℕ} (h : ∀ z ∈ B.box, (f z).natAbs ≤ H)
    (x : Fin d → ℤ) : (B.read f x).natAbs ≤ H := by
  unfold read
  split
  · exact h _ (B.point_mem.mpr ‹_›)
  · exact Nat.zero_le _

/-- The polynomial witness is needed only for correctness. The reduction
uses the supplied exponent values at a subset of the box. -/
def Quadratic (f : (σ → ℤ) → ℤ) : Prop :=
  ∃ p : MvPolynomial σ ℚ, p.totalDegree ≤ 2 ∧
    ∀ z ∈ B.box, ECIdentity.Joint.evalInt z p = (f z : ℚ)

theorem of_poly {f : (σ → ℤ) → ℤ} (h : ECIdentity.Joint.Poly id 2 f) :
    B.Quadratic f := by
  obtain ⟨p,hp,he,_⟩ := h
  exact ⟨p,hp,fun z _ => he z⟩

end Domain
end ECSolve.Scalar
