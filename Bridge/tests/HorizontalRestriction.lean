import RzkBridge.HorizontalRestriction
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

noncomputable section

private abbrev zero : Degree := op ⦋0⦌
private abbrev one : Degree := op ⦋1⦌
private abbrev vertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ 1
private abbrev edge : (Δ[1] : SSet.{0}).obj one := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private theorem edge_not_in_vertex (x : (Δ[0] : SSet.{0}).obj one) :
    vertex.app one x ≠ edge := by
  intro h
  have e := congrArg (fun y : Δ[1] _⦋1⦌ => y (1 : Fin 2)) h
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x (1 : Fin 2)) = 1 at e
  rw [Fin.eq_zero (x (1 : Fin 2))] at e
  exact (by decide : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 ≠ 1) e

namespace Horizontal

private abbrev S := verticallyDiscrete.obj (Δ[0] : SSet.{0})
private abbrev Γ := verticallyDiscrete.obj (Δ[1] : SSet.{0})
private abbrev j : S ⟶ Γ := verticallyDiscrete.map vertex

private theorem square : IsPullback (𝟙 S) j (verticallyDiscrete.map vertex) (𝟙 Γ) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

example : ReflectsVertical j := ReflectsVertical.horizontal square

-- The horizontal edge lies outside the face.
example : ¬ Nonempty (Fiber j (m := one) (n := zero) edge) := by
  rintro ⟨⟨x, hx⟩⟩
  exact edge_not_in_vertex x hx

private abbrev boolProjection : constantDiscrete Bool ⟶ pointContext.{0} :=
  pointContextIsTerminal.from _

private theorem boolReedy : IsReedyFibration boolProjection :=
  (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1

private def boolFiber {m n : Degree} (x : (pointContext.{0}.obj m).obj n) :
    Fiber boolProjection x ≃ Bool := by
  have : Subsingleton ((pointContext.{0}.obj m).obj n) := by
    change Subsingleton PUnit
    infer_instance
  exact ⟨Subtype.val, fun b => ⟨b, Subsingleton.elim _ _⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩

private abbrev toPoint : Γ ⟶ pointContext.{0} := pointContextIsTerminal.from _

private def display : SmallReedyDisplay Γ ℵ₀ where
  total := pullback toPoint boolProjection
  proj := pullback.fst _ _
  reedy := isReedyFibration_of_isPullback
    (IsPullback.of_hasPullback toPoint boolProjection).flip boolReedy
  small x := by
    let e := (fiberEquiv (IsPullback.of_hasPullback toPoint boolProjection).flip x).trans (boolFiber _)
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr e, Cardinal.mk_bool]
    exact Cardinal.ofNat_lt_aleph0

private def falseChoice : S ⟶ constantDiscrete Bool :=
  pointContextIsTerminal.from _ ≫
    (Functor.const Degree).map ((Functor.const Degree).map (↾fun (_ : PUnit) => false))

private def boundary : TypedBoundary j display.proj :=
  ⟨pullback.lift j falseChoice (pointContextIsTerminal.hom_ext _ _), pullback.lift_fst _ _ _⟩

-- Prescribe false on the horizontal vertex in the display with two-element fibers.
example : IsReedyFibration boundary.proj ∧ HasSmallFibers boundary.proj Cardinal.aleph0.{0} :=
  ⟨boundary.horizontal_reedy square display.reedy,
    (boundary.horizontalDisplay square display.reedy display.small).small⟩

end Horizontal

namespace Vertical

private abbrev constHorizontal : SSet.{0} ⥤ BisimplicialSet.{0} := Functor.const Degree
private abbrev j := constHorizontal.map vertex

example : Mono j := inferInstance

-- The vertical edge misses the vertex, but one of its faces belongs to it.
example : ¬ ReflectsVertical j := by
  intro reflects
  have face : Nonempty (Fiber j (m := zero) ((Δ[1] : SSet.{0}).map
      (SimplexCategory.δ (1 : Fin 2)).op edge)) :=
    ⟨⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), rfl⟩⟩
  obtain ⟨⟨x, hx⟩⟩ := reflects (m := zero) (SimplexCategory.δ (1 : Fin 2)).op edge face
  exact edge_not_in_vertex x hx

end Vertical

#print axioms TypedBoundary.horizontal_reedy
