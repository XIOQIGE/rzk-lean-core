import RzkBridge.GuardClosure
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

namespace GuardClosureExample

noncomputable section

private abbrev triangle : SSet.{0} := Δ[2]
private abbrev leftFace : triangle.Subcomplex := SSet.stdSimplex.face {0, 1}
private abbrev rightFace : triangle.Subcomplex := SSet.stdSimplex.face {1, 2}
private abbrev twoEdges : triangle.Subcomplex := leftFace ⊔ rightFace

private abbrev Γ := verticallyDiscrete.obj triangle
private abbrev A := verticallyDiscrete.obj (leftFace : SSet.{0})
private abbrev B := verticallyDiscrete.obj (rightFace : SSet.{0})
private abbrev U := verticallyDiscrete.obj (twoEdges : SSet.{0})
private abbrev l : A ⟶ U := verticallyDiscrete.map (SSet.Subcomplex.homOfLE le_sup_left)
private abbrev r : B ⟶ U := verticallyDiscrete.map (SSet.Subcomplex.homOfLE le_sup_right)
private abbrev guard : U ⟶ Γ := verticallyDiscrete.map twoEdges.ι

private theorem cover : Covers l r := by
  intro m n x
  have hx : x.val ∈ leftFace.obj m ∪ rightFace.obj m := x.property
  exact hx.elim (fun hl => Or.inl ⟨⟨⟨x.val, hl⟩, rfl⟩⟩)
    (fun hr => Or.inr ⟨⟨⟨x.val, hr⟩, rfl⟩⟩)

private theorem leftReflects : ReflectsVertical (l ≫ guard) :=
  (ReflectsVertical.of_verticallyDiscrete (SSet.Subcomplex.homOfLE le_sup_left)).comp
    (ReflectsVertical.of_verticallyDiscrete twoEdges.ι)

private theorem rightReflects : ReflectsVertical (r ≫ guard) :=
  (ReflectsVertical.of_verticallyDiscrete (SSet.Subcomplex.homOfLE le_sup_right)).comp
    (ReflectsVertical.of_verticallyDiscrete twoEdges.ι)

private abbrev corner (i : Fin 3) : triangle.obj (op ⦋0⦌) := SSet.stdSimplex.obj₀Equiv.symm i

-- Each piece misses a cell of the other piece.
example : Nonempty (Fiber (l ≫ guard) (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 0)) ∧
    ¬ Nonempty (Fiber (r ≫ guard) (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 0)) := by
  refine ⟨⟨⟨⟨corner 0, (SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mpr (by decide)⟩,
    rfl⟩⟩, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  change x.val = corner 0 at hx
  have h := x.property
  rw [hx] at h
  exact (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
    ((SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mp h)

example : Nonempty (Fiber (r ≫ guard) (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 2)) ∧
    ¬ Nonempty (Fiber (l ≫ guard) (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 2)) := by
  refine ⟨⟨⟨⟨corner 2, (SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mpr (by decide)⟩,
    rfl⟩⟩, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  change x.val = corner 2 at hx
  have h := x.property
  rw [hx] at h
  exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
    ((SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mp h)

-- The common corner gives an actual point of the ambient intersection.
example : Nonempty (Fiber (pullback.fst (l ≫ guard) (r ≫ guard) ≫ l ≫ guard)
    (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 1)) := by
  let x : Fiber (l ≫ guard) (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 1) :=
    ⟨⟨corner 1, (SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mpr (by decide)⟩, rfl⟩
  let y : Fiber (r ≫ guard) (m := op ⦋0⦌) (n := op ⦋0⦌) (corner 1) :=
    ⟨⟨corner 1, (SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff _ _).mpr (by decide)⟩, rfl⟩
  let h := (IsPullback.of_hasPullback (l ≫ guard) (r ≫ guard)).flip
  let w := (fiberEquiv h x.val).symm (y.transport x.property.symm)
  exact ⟨⟨w.val, (congrArg (((l ≫ guard).app _).app _) w.property).trans x.property⟩⟩

example : ReflectsVertical (pullback.fst (l ≫ guard) (r ≫ guard) ≫ l ≫ guard) :=
  leftReflects.intersection rightReflects (IsPullback.of_hasPullback (l ≫ guard) (r ≫ guard))

private abbrev boolProjection : constantDiscrete Bool ⟶ pointContext.{0} :=
  pointContextIsTerminal.from _
private abbrev toPoint : Γ ⟶ pointContext.{0} := pointContextIsTerminal.from _
private abbrev q : pullback toPoint boolProjection ⟶ Γ := pullback.fst _ _

private theorem qReedy : IsReedyFibration q :=
  isReedyFibration_of_isPullback (IsPullback.of_hasPullback toPoint boolProjection).flip
    ((isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
      (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1)

private def falseValue : U ⟶ constantDiscrete Bool :=
  pointContextIsTerminal.from _ ≫
    (Functor.const Degree).map ((Functor.const Degree).map (↾fun (_ : PUnit) => false))

private def prescription : TypedBoundary guard q :=
  ⟨pullback.lift guard falseValue (pointContextIsTerminal.hom_ext _ _), pullback.lift_fst _ _ _⟩

-- The union of the two horizontal edges constrains the two-color display.
example : IsReedyFibration prescription.proj :=
  prescription.covered_reedy cover leftReflects rightReflects qReedy

private abbrev top : triangle.obj (op ⦋2⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
private def σ : bisimplex 2 1 ⟶ Γ := bisimplexMap (m := 2) (n := 1) top

-- The union is a proper subobject of the triangle.
example : ¬ Nonempty (Fiber guard (m := op ⦋2⦌) (n := op ⦋1⦌) top) := by
  rintro ⟨⟨x, hx⟩⟩
  change x.val = top at hx
  have h : x.val ∈ leftFace.obj (op ⦋2⦌) ∪ rightFace.obj (op ⦋2⦌) := x.property
  rw [hx] at h
  rcases h with h | h
  · exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
      ((SSet.stdSimplex.mem_face_iff _ _).mp h 2)
  · exact (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
      ((SSet.stdSimplex.mem_face_iff _ _).mp h 0)

-- Pull back along the representing bisimplex with vertical degree one.
example : ReflectsVertical (pullback.snd guard σ) :=
  ReflectsVertical.coveredUnion_pull cover leftReflects rightReflects
    (IsPullback.of_hasPullback guard σ)

example : IsReedyFibration (prescription.pull (IsPullback.of_hasPullback guard σ)
    (IsPullback.of_hasPullback q σ)).proj :=
  prescription.covered_pull_reedy cover leftReflects rightReflects qReedy _ _

#print axioms ReflectsVertical.comp
#print axioms ReflectsVertical.coveredUnion
#print axioms ReflectsVertical.coveredUnion_pull
#print axioms ReflectsVertical.intersection
#print axioms TypedBoundary.covered_reedy
#print axioms TypedBoundary.covered_pull_reedy

end

end GuardClosureExample
