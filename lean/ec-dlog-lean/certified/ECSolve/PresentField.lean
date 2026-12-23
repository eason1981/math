import ECSolve.PrimaryInput
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Finite fields admit the explicit quotient presentation

Starting from a power basis, list the coefficients of the generator's
minimal polynomial in ascending order. Evaluation in that generator
identifies the stored coefficient vectors with the original field.
The existence argument chooses a power basis only to describe which
fields the input model covers. This choice is external to the solver.
-/

noncomputable section
namespace ECSolve.Present
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryCircle ECSolve.TraceCRT.BinaryTwo.Synthetic
  ECSolve.Primary Polynomial

section Basis
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

def coefficients (f : k[X]) : List k :=
  List.ofFn fun i : Fin (f.natDegree+1) => f.coeff i.val

theorem recover (f : k[X]) : poly (coefficients f) = f := by
  ext i
  rw [coeff_poly,coefficients,List.getElem?_ofFn]
  split
  · rfl
  · rename_i h
    exact (coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega)).symm

variable (b : PowerBasis k L)

/-- The degree and the length are the ones used by the concrete vector representation. -/
def modulus : Rabin.Modulus k b.dim where
  cs := coefficients (minpoly k b.gen)
  monic := by rw [recover]; exact minpoly.monic b.isIntegral_gen
  irreducible := by rw [recover]; exact minpoly.irreducible b.isIntegral_gen
  degree := by rw [recover,b.natDegree_minpoly]
  length := by rw [coefficients,List.length_ofFn,b.natDegree_minpoly]

theorem polynomial : poly (modulus b).cs = minpoly k b.gen := recover _

def quotient : AdjoinRoot (poly (modulus b).cs) ≃ₐ[k] L :=
  AdjoinRoot.equiv' _ b
    (by rw [AdjoinRoot.aeval_eq,← polynomial b,AdjoinRoot.mk_self])
    (by rw [polynomial b,minpoly.aeval])

variable [DecidableEq k] [Fintype k]

def interpret : (modulus b).Extension ≃ₐ[k] L :=
  (VectorField.equivalence (modulus b).cs b.dim).trans (quotient b)

theorem interpret_gen : interpret b (modulus b).gen = b.gen := by
  change quotient b (VectorField.value (VectorField.gen (modulus b).cs b.dim)) = _
  rw [VectorField.value_gen,quotient,AdjoinRoot.equiv'_apply]; apply AdjoinRoot.liftAlgHom_root

theorem interpret_vector (x : (modulus b).Extension) :
    interpret b x = aeval b.gen (poly (List.ofFn x.coeffs)) := by
  have he := congrArg (fun f : k[X] →ₐ[k] L => f (poly (List.ofFn x.coeffs)))
    (aeval_algHom (interpret b).toAlgHom (modulus b).gen)
  change aeval (interpret b (modulus b).gen) (poly (List.ofFn x.coeffs)) =
    interpret b (aeval (modulus b).gen (poly (List.ofFn x.coeffs))) at he
  rw [interpret_gen,(modulus b).power_basis] at he
  exact he.symm

end Basis

/-- Any finite field, including a field in a higher universe, admits a
presentation by an actual monic irreducible polynomial over ZMod p. -/
theorem presentation (K : Type*) [Field K] [Finite K] :
    ∃ F : Presentation, CharP K F.p ∧ Nonempty (F.K ≃+* K) := by
  obtain ⟨p,hp⟩ := CharP.exists K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod p) K
  let F : Presentation := { p := p, degree := b.dim, modulus := modulus b }
  exact ⟨F,hp,⟨(interpret b).toRingEquiv⟩⟩

theorem cardinality {K : Type*} [Field K] [Fintype K] {F : Presentation}
    (e : F.K ≃+* K) : F.q = Fintype.card K :=
  F.card.symm.trans (Fintype.card_congr e.toEquiv)

theorem exists_field (K : Type*) [Field K] [Fintype K] :
    ∃ F : Presentation, F.q = Fintype.card K ∧ CharP K F.p ∧ Nonempty (F.K ≃+* K) := by
  obtain ⟨F,hp,⟨e⟩⟩ := presentation K
  exact ⟨F,cardinality e,hp,⟨e⟩⟩

end ECSolve.Present
