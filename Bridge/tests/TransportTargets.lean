import LeanFormalizations.CompleteSegalSpaces.Finality
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

universe u

-- Constant finality concerns incoming mapping spaces in the functor object.
example (Y X : CompleteSegalSpace.{u}) (z : Vertex X.obj) :
    IsFinalConstant Y X z ↔
      ∀ x : Vertex (functorObject Y X),
        IsContractible (orderedMappingSpace (functorObject Y X) x (constantFunctorVertex Y X z)) :=
  Iff.rfl

-- Evaluation lands in the strict fiber of the object map over the given vertex.
noncomputable example {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    verticalSliceMappingSpace p (covariantRepresentableProjection X a) ⟶
      pullback (p.app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)) :=
  covariantYonedaEvaluation p a

example (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableIdentitySection X a ≫
        covariantYonedaEvaluation (covariantRepresentableProjection X a) a ≫
          pullback.fst ((covariantRepresentableProjection X a).app (op ⦋0⦌))
            (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌)) =
      verticalPoint (covariantRepresentableIdentityMap X a) :=
  covariantYonedaEvaluation_identity X a

#print axioms IsFinalConstant
#print axioms covariantYonedaEvaluation
#print axioms covariantYonedaEvaluation_identity
