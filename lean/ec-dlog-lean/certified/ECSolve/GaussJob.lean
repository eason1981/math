import ECSolve.GaussOuter
import ECSolve.GaussNodes
import ECSolve.Integral

/-!
# The finite box program

The numeric path uses natural and signed integers, rationals and
finite arrays. One measurement counts reduced-basis calls and visited
shortest-vector nodes. Two further measurements count ellipsoid nodes
and complete sites. The latter are exactly the sites charged for
tensor quadrature.
-/

namespace ECSolve.Gauss
open ECSolve.Scalar BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix
open BinaryEC.Smoothing (Plan Indices depth)

variable {d : ℕ}

def rowMass (P : Phase d) (i : Fin d) : ℕ :=
  (P.lo i).natAbs + (P.L i).natAbs + ∑ j, (P.Q i j).natAbs

def mass (P : Phase d) : ℕ := 1 + P.m + P.c.natAbs + ∑ i, rowMass P i

def height (P : Phase d) : ℕ := Nat.clog 2 (mass P + mass P)

theorem mass_bound (P : Phase d) :
    1 ≤ mass P ∧ P.m ≤ mass P ∧ P.c.natAbs ≤ mass P ∧
      ∀ i, (P.lo i).natAbs ≤ mass P ∧ (P.L i).natAbs ≤ mass P ∧
        ∀ j, (P.Q i j).natAbs ≤ mass P := by
  unfold mass
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i
  have hi := Finset.single_le_sum (f:=rowMass P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [rowMass] at hi
  refine ⟨by omega,by omega,?_⟩
  intro j
  have hj := Finset.single_le_sum (f:=fun j => (P.Q i j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

theorem height_bound (P : Phase d) : mass P + mass P ≤ 2^height P :=
  Nat.le_pow_clog (by decide) _

theorem bounded (P : Phase d) (hm : 0 < P.m) :
    BoundedInput (numerator P) (lower P) (lift (linear P)) (height P) P.m := by
  obtain ⟨hpos,hmod,_,hrow⟩ := mass_bound P
  have hpow := height_bound P
  have hint (z : ℤ) (hz : z.natAbs ≤ 2^height P) : |(z:ℝ)| ≤ (2:ℝ)^height P := by
    have hi : |z| ≤ (2:ℤ)^height P := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    exact_mod_cast hi
  have hl (i : Fin d) : |(P.L i:ℝ)| ≤ (2:ℝ)^height P :=
    hint _ ((hrow i).2.1.trans (by omega))
  refine ⟨hm,by omega,?_,?_,?_,?_⟩
  · intro i j
    apply hint
    rcases i with _|i <;> rcases j with _|j
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (Int.natAbs_add_le _ _).trans
        ((Nat.add_le_add ((hrow i).2.2 j) ((hrow j).2.2 i)).trans hpow)
  · intro i
    apply hint
    cases i with
    | inl => exact le_trans (show (-1:ℤ).natAbs ≤ 1 by decide) (by omega)
    | inr i =>
      change (P.lo i - 1).natAbs ≤ _
      rw [sub_eq_add_neg]
      exact (Int.natAbs_add_le _ _).trans
        ((Nat.add_le_add (hrow i).1 (show (-1:ℤ).natAbs ≤ mass P from hpos)).trans hpow)
  · rintro (_|i)
    · simp only [lift,linear,pair,Sum.elim_inl,Rat.cast_zero]
      exact Grid.zero _
    · simp only [lift,linear,pair,Sum.elim_inr,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
      exact Grid.divide _ hm
  · rintro (_|i)
    · simp [lift,linear,pair]
    · simp only [lift,linear,pair,Sum.elim_inr,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
        abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P.m)]
      exact (div_le_self (abs_nonneg _) (by exact_mod_cast hm : (1:ℝ) ≤ P.m)).trans (hl i)

structure Job (d : ℕ) where
  A : ZMat d
  m : ℕ
  a : Ax d → ℤ
  b : Ax d → ℕ
  l : Ax d → ℚ
  off : ℚ
  P : ℕ
  I : ℕ

def job (P : Phase d) (b : ℕ) : Job d :=
  ⟨numerator P,P.m,lower P,widths P,linear P,constant P,working P b,height P⟩

namespace Job

variable (J : Job d) {K : Ax d → ℕ}

structure Valid (p B : ℕ) : Prop where
  budget : Budget 1 p (Fintype.card (Ax d)) B J.m J.P
  symm : J.Aᵀ = J.A
  pos : ∀ i, 0 < J.b i
  sides : ∀ i, J.b i ≤ B
  small : BoundedInput J.A J.a (lift J.l) J.I J.m

abbrev Plans (J : Job d) := Plan (depth J.P J.b)

def step := delta J.P (Fintype.card (Ax d))

def costHeight := J.P + periodBits (Fintype.card (Ax d)) J.P J.I

def trace (R : Measured) (c : Plan K) := prepare R J.A J.m J.b J.P c

def point (t : Trace d) (c : Plan K) (v : Indices (Ax d)) :=
  params J.A J.m J.a J.b J.l t.path J.step c v

def function (t : Trace d) (c : Plan K) (v : Indices (Ax d)) :=
  integrand t.table (J.point t c v) J.step c v

def integral (t : Trace d) (c : Plan K) (v : Indices (Ax d)) (y : Ax d → ℤ) :=
  ECSolve.Integral.eval J.P (J.function t c v y)

def coeff (t : Trace d) (c : Plan K) (v : Indices (Ax d)) (y : Ax d → ℤ) :=
  factor J.P J.costHeight c t.poles (J.off + QPoint.angleAt t.table (J.point t c v 0) y)

def probes (t : Trace d) (c : Plan K) (v : Indices (Ax d)) :=
  search t.table (J.point t c v 0) J.P

def tile (t : Trace d) (c : Plan K) (v : Indices (Ax d)) : GaussianInt × ℕ × ℕ :=
  let sites := J.probes t c v
  (∑ y ∈ sites.1, Cq.term (J.coeff t c v y) (J.integral t c v y),
    sites.2,sites.1.card)

abbrev Report := (GaussianInt × ℕ × ℕ) × ℕ

def block (R : Measured) (c : Plan K) : Report :=
  let prep := J.trace R c
  (∑ v ∈ tiles J.P c, J.tile prep.1 c v,prep.2)

def run (R : Measured) : Report :=
  ∑ c : Plan (depths J.P J.b), J.block R c

theorem run_eq (R : Measured) : J.run R = ∑ c : J.Plans, J.block R c := by
  rw [run,depths_eq]

end Job

theorem job_valid (P : Phase d) (b : ℕ) (hm : 0 < P.m) (hp : ∀ i, 0 < P.len i) :
    (job P b).Valid (b+1) (sideBound P) :=
  ⟨working_spec P b hm,numerator_symm P,widths_pos P hp,widths_le P,bounded P hm⟩

def measured (R : Measured) (P : Phase d) (b : ℕ) : Job.Report :=
  if ∀ i, 0 < P.len i then (job P b).run R else 0

def solveWith (R : Measured) : Solver := fun P b =>
  output b (working P b) (measured R P b).1.1

end ECSolve.Gauss
