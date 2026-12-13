import RzkBridge.VerticalLifting
import RzkBridge.ReedyLifting

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (snd)
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev twoPoints := discrete.obj Bool
private abbrev onePoint := discrete.obj PUnit
private abbrev emptySpace := discrete.obj PEmpty
private abbrev zero : Degree := op ⦋0⦌

private noncomputable def emptyIsInitial : IsInitial emptySpace :=
  Functor.isInitialConst _ (Functor.isInitialConst _ Types.isInitialPEmpty)

private noncomputable def emptyInclusion : emptySpace ⟶ twoPoints := emptyIsInitial.to _

private instance : Mono emptyInclusion := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m =>
    (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 ?_
  intro x _ _
  exact (x : PEmpty).elim

private def oneInclusion : onePoint ⟶ twoPoints := discrete.map (↾fun _ => false)

private instance : Mono oneInclusion := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m =>
    (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 ?_
  intro x y _
  change (x : PUnit) = (y : PUnit)
  exact Subsingleton.elim (α := PUnit) x y

-- The prescribed cylinder has a vertex, and the other component is omitted.
example : Nonempty ((onePoint.obj zero).obj zero) ∧
    true ∉ Set.range ((oneInclusion.app zero).app zero) := by
  refine ⟨⟨PUnit.unit⟩, ?_⟩
  rintro ⟨_, h⟩
  exact Bool.noConfusion h

private abbrev groupoidInterval := ordinalGroupoidNerve.{0}.obj ⦋1⦌
private abbrev fiber := coherentNerve.obj groupoidInterval

private theorem fiberReedy : IsReedyFibrant fiber := by
  let : SSet.Quasicategory groupoidInterval := by
    change SSet.Quasicategory (nerve (Codiscrete (ULift.{0} (Fin 2))))
    infer_instance
  exact coherentNerve_isReedyFibrant_of_quasicategory _

private noncomputable abbrev total := verticalInterval.{0} ⨯ fiber

private noncomputable abbrev projection : total ⟶ verticalInterval.{0} := Limits.prod.fst

private theorem projectionReedy : IsReedyFibration projection :=
  isReedyFibration_of_isPullback (IsPullback.of_hasBinaryProduct' verticalInterval fiber).flip
    ((isReedyFibrant_iff_of_isTerminal (terminal.from fiber) terminalIsTerminal).1 fiberReedy)

-- Use the walking isomorphism in the fiber and extend it along the maps [m] → [0].
private noncomputable def fiberPathAtZero : (Δ[1] : SSet.{0}) ⟶ fiber.obj zero :=
  SSet.yonedaEquiv.symm ((coherentNerveSimplexEquiv groupoidInterval ⦋0⦌ ⦋1⦌).symm (snd _ _))

private noncomputable def fiberPath : verticalInterval.{0} ⟶ fiber where
  app m := fiberPathAtZero ≫ fiber.map (SimplexCategory.const m.unop ⦋0⦌ 0).op
  naturality m n f := by
    change 𝟙 _ ≫ _ = (fiberPathAtZero ≫ fiber.map _) ≫ fiber.map f
    rw [Category.id_comp, Category.assoc, ← fiber.map_comp]
    exact congrArg (fun θ : zero ⟶ n => fiberPathAtZero ≫ fiber.map θ)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private noncomputable def basePath (B : BisimplicialSet.{0}) :
    B ⊗ verticalInterval ⟶ verticalInterval := snd B verticalInterval

private noncomputable def prescribed (A : BisimplicialSet.{0}) : A ⊗ verticalInterval ⟶ total :=
  Limits.prod.lift (basePath A) (basePath A ≫ fiberPath)

private noncomputable def endpointValue (e : Fin 2) : twoPoints ⟶ total :=
  verticalEndpoint twoPoints e ≫ prescribed twoPoints

private def vertexValue (f : twoPoints ⟶ verticalInterval) : Fin 2 :=
  SSet.stdSimplex.obj₀Equiv ((f.app zero).app zero true)

private theorem endpointVertex (e : Fin 2) :
    vertexValue (verticalEndpoint twoPoints e ≫ basePath twoPoints) = e :=
  SSet.stdSimplex.obj₀Equiv.{0}.apply_symm_apply e

private theorem liftConcrete {A : BisimplicialSet.{0}} (i : A ⟶ twoPoints) [Mono i] (e : Fin 2) :
    ∃ k : twoPoints ⊗ verticalInterval ⟶ total,
      verticalEndpoint twoPoints e ≫ k = endpointValue e ∧
      (i ▷ verticalInterval) ≫ k = prescribed A ∧ k ≫ projection = basePath twoPoints ∧
      vertexValue (verticalEndpoint twoPoints 0 ≫ k ≫ projection) = 0 ∧
      vertexValue (verticalEndpoint twoPoints 1 ≫ k ≫ projection) = 1 := by
  obtain ⟨k, he, hi, hp⟩ := exists_relativeVerticalHomotopyLift i e projectionReedy
    (endpointValue e) (prescribed A) (basePath twoPoints)
    (by simp [endpointValue, prescribed, basePath, ← verticalEndpoint_whiskerRight_assoc])
    (by simp [endpointValue, prescribed])
    (by simp [prescribed, basePath])
  exact ⟨k, he, hi, hp, by rw [hp]; exact endpointVertex 0, by rw [hp]; exact endpointVertex 1⟩

-- The initial inclusion gives an absolute lift, retaining either chosen endpoint.
example (e : Fin 2) : ∃ k : twoPoints ⊗ verticalInterval ⟶ total,
    verticalEndpoint twoPoints e ≫ k = endpointValue e ∧
    (emptyInclusion ▷ verticalInterval) ≫ k = prescribed emptySpace ∧
    k ≫ projection = basePath twoPoints := by
  obtain ⟨k, he, hi, hp, _, _⟩ := liftConcrete emptyInclusion e
  exact ⟨k, he, hi, hp⟩

-- The lift retains the prescribed homotopy on one component. The projection of
-- the other component takes distinct values at the two vertices of the interval.
example (e : Fin 2) : ∃ k : twoPoints ⊗ verticalInterval ⟶ total,
    verticalEndpoint twoPoints e ≫ k = endpointValue e ∧
    (oneInclusion ▷ verticalInterval) ≫ k = prescribed onePoint ∧
    k ≫ projection = basePath twoPoints ∧
    vertexValue (verticalEndpoint twoPoints 0 ≫ k ≫ projection) = 0 ∧
    vertexValue (verticalEndpoint twoPoints 1 ≫ k ≫ projection) = 1 :=
  liftConcrete oneInclusion e

#print axioms verticalEndpoint_zero_app
#print axioms verticalEndpoint_one_app
#print axioms verticalEndpoint_fst
#print axioms verticalEndpoint_whiskerRight
#print axioms hasLiftingProperty_verticalPushoutProduct
#print axioms hasLiftingProperty_verticalEndpointPushoutProduct
#print axioms exists_relativeVerticalHomotopyLift
