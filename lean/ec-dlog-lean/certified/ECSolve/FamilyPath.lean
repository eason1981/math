import ECSolve.FamilyBranch

/-!
# Simultaneous deformation of any finite set of marked columns

Changing the sign of one nodal parameter preserves all abscissae and the
anchor. The ordinate of a column on the resulting formal path depends
only on the sign selected for that column.
-/

noncomputable section
namespace ECSolve.Family

open PowerSeries Chart ECIdentity.NodalDet ECIdentity.Uniqueness

structure Data (ι K : Type*) [Field K] [LinearOrder ι] where
  o : ι
  F : Frame (ι → ℤ) K
  x : ι → K
  y : ι → K
  z : ι → K
  anchor : F.e = axis o
  x0 : x o = 0
  mark : ∀ {i}, i ≠ o → F.Mark (axis i) (x i) (y i)
  seeds : Seeds z o

namespace Data

variable {ι K : Type*} [Field K] [LinearOrder ι] (D : Data ι K)

def branch (ε : ι → Bool) (i : ι) : K :=
  if i = D.o then D.z i else if ε i then D.z i else (D.z i)⁻¹

theorem branch_anchor (ε : ι → Bool) : D.branch ε D.o = D.z D.o := by simp [branch]

theorem branch_cases (ε : ι → Bool) (i : ι) :
    D.branch ε i = D.z i ∨ D.branch ε i = (D.z i)⁻¹ := by
  unfold branch
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem branch_x (ε : ι → Bool) (i : ι) : nodalX (D.branch ε i) = nodalX (D.z i) := by
  rcases D.branch_cases ε i with h|h <;> rw [h]
  exact inverse_abscissa (D.seeds.live i) (D.seeds.unit i)

theorem seed (ε : ι → Bool) : Seeds (D.branch ε) D.o where
  anchor := by rw [branch_anchor]; exact D.seeds.anchor
  live i := by
    rcases D.branch_cases ε i with h|h <;> rw [h]
    · exact D.seeds.live i
    exact inv_ne_zero (D.seeds.live i)
  unit i := by
    rcases D.branch_cases ε i with h|h <;> rw [h]
    · exact D.seeds.unit i
    exact sub_ne_zero.mpr (inv_ne_one.mpr (sub_ne_zero.mp (D.seeds.unit i)).symm).symm
  neg i := by
    rcases D.branch_cases ε i with h|h <;> rw [h]
    · exact D.seeds.neg i
    intro he
    have hh := congrArg (fun t => D.z i * t) he
    rw [mul_add,mul_one,mul_inv_cancel₀ (D.seeds.live i),mul_zero,add_comm] at hh
    exact D.seeds.neg i hh
  sep i j hij := by
    rw [branch_x,branch_x]
    exact D.seeds.sep _ _ hij

def x₀ (i : ι) := nodalX (D.z i) - nodalX (D.z D.o)

def path (ε : ι → Bool) : Path (D.branch ε) D.o where
  a := line (a₀ (D.z D.o)) D.F.a
  r := line (r₀ (D.z D.o)) D.F.r
  s := line (s₀ (D.z D.o)) D.F.s
  ξ i := line (D.x₀ i) (D.x i)
  ha := by rw [line_at_zero,branch_anchor]
  hr := by rw [line_at_zero,branch_anchor]
  hs := by rw [line_at_zero,branch_anchor]
  hξ i := by rw [line_at_zero,branch_x,branch_x,x₀]
  origin := by simp [x₀,D.x0,line]

variable [Fintype ι]

/-- The formal ordinate of a point on its two possible branches.
At the anchor the extra variable has the auxiliary roots zero and one. -/
def Y (i : ι) (b : Bool) : K⟦X⟧ :=
  if hi : i = D.o then (if b then 1 else 0)
  else (D.path (fun _ => b)).ordinate (D.seed (fun _ => b)) hi

def y₀ (i : ι) : K := if i = D.o then 0 else D.y i

theorem Y_start {i : ι} (hi : i ≠ D.o) (b : Bool) :
    constantCoeff (D.Y i b) =
      nodalOrd (D.z D.o) (if b then D.z i else (D.z i)⁻¹) := by
  rw [Y,dif_neg hi,start_ordinate,branch_anchor]
  simp only [branch,if_neg hi]

theorem unit_Y (i : ι) : IsUnit (D.Y i true - D.Y i false) := by
  by_cases hi : i = D.o
  · simp [Y,hi]
  rw [isUnit_iff_constantCoeff,map_sub,D.Y_start hi,D.Y_start hi]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (opposite_ord D.seeds.anchor (D.seeds.live i)
    (D.seeds.unit i) (D.seeds.neg i) (D.seeds.sep _ _ hi)))

theorem Y_equation {i : ι} (hi : i ≠ D.o) (b : Bool) :
    cubic (line (a₀ (D.z D.o)) D.F.a) (line (r₀ (D.z D.o)) D.F.r)
      (line (s₀ (D.z D.o)) D.F.s) (line (D.x₀ i) (D.x i)) (D.Y i b) = 0 := by
  rw [Y,dif_neg hi]
  exact (D.path _).equation (D.seed _) hi

theorem mark_branch (ε : ι → Bool) {i : ι} (hi : i ≠ D.o) :
    ((D.path ε).frame (D.seed ε)).Mark (axis i)
      (line (D.x₀ i) (D.x i)) (D.Y i (ε i)) := by
  apply (D.path ε).specified (D.seed ε) hi
  · rw [← (D.path ε).start_ordinate (D.seed ε) hi,D.Y_start hi,start_ordinate,branch_anchor]
    simp only [branch,if_neg hi]
  exact D.Y_equation hi (ε i)

theorem ordinate (ε : ι → Bool) {i : ι} (hi : i ≠ D.o) :
    (D.path ε).ordinate (D.seed ε) hi = D.Y i (ε i) := by
  have hh := (D.path ε).mark (D.seed ε) hi
  apply mul_left_cancel₀ ((D.path ε).unit_a (D.seed ε)).ne_zero
  exact hh.2.2.2.symm.trans (D.mark_branch ε hi).2.2.2

end Data
end ECSolve.Family
