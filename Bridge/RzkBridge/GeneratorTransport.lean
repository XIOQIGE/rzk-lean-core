module

public import RzkBridge.GeneratorHomotopy
public import RzkBridge.VerticalLifting
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces

/-!
# Transport into the preliminary display over a Reedy generator

Given the vertical zigzag on the domain of a boundary–horn generator,
lift its first leg from the identity, then lift its second leg from the
common endpoint. This constructs a comparison to the pullback display
over the bisimplex. It need not identify the old display with the
restriction of the new one.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u v

variable {X Y E : BisimplicialSet.{u}} {j : X ⟶ Y} {p : E ⟶ X}

/-- The two lifted legs agree at vertex one and start at the identity
and the transported endomorphism, respectively. -/
structure GeneratorTransport (g : GeneratorHomotopy j) (p : E ⟶ X) where
  first : E ⊗ verticalInterval ⟶ E
  second : E ⊗ verticalInterval ⟶ E
  start : verticalEndpoint E 0 ≫ first = 𝟙 E
  meet : verticalEndpoint E 1 ≫ first = verticalEndpoint E 1 ≫ second
  first_proj : first ≫ p = (p ▷ verticalInterval) ≫ g.first
  second_proj : second ≫ p = (p ▷ verticalInterval) ≫ g.second

private theorem liftFromEndpoint (hp : IsReedyFibration p) (e : Fin 2)
    (f : E ⟶ E) (H : E ⊗ verticalInterval ⟶ X)
    (hf : f ≫ p = verticalEndpoint E e ≫ H) :
    ∃ h : E ⊗ verticalInterval ⟶ E, verticalEndpoint E e ≫ h = f ∧ h ≫ p = H := by
  let I := ⊥_ BisimplicialSet.{u}
  have empty : IsInitial (I ⊗ verticalInterval) :=
    initialIsInitial.isInitialObj (tensorRight verticalInterval) I
  obtain ⟨h, start, _, proj⟩ := exists_relativeVerticalHomotopyLift (initial.to E)
    e hp f (empty.to E) H (initialIsInitial.hom_ext _ _) hf (empty.hom_ext _ _)
  exact ⟨h, start, proj⟩

theorem GeneratorHomotopy.transport (g : GeneratorHomotopy j) (hp : IsReedyFibration p) :
    Nonempty (GeneratorTransport g p) := by
  obtain ⟨a, start, proj⟩ := liftFromEndpoint hp 0 (𝟙 E) ((p ▷ verticalInterval) ≫ g.first)
    (by rw [verticalEndpoint_whiskerRight_assoc, g.start, Category.comp_id, Category.id_comp])
  obtain ⟨b, meet, proj'⟩ := liftFromEndpoint hp 1 (verticalEndpoint E 1 ≫ a)
    ((p ▷ verticalInterval) ≫ g.second)
    (by rw [Category.assoc, proj, verticalEndpoint_whiskerRight_assoc,
      verticalEndpoint_whiskerRight_assoc, g.meet])
  exact ⟨⟨a, b, start, meet.symm, proj, proj'⟩⟩

namespace GeneratorTransport

variable {g : GeneratorHomotopy j} (t : GeneratorTransport g p)

/-- Transport from the original point to the reset point. -/
noncomputable def endpoint : E ⟶ E := verticalEndpoint E 0 ≫ t.second

@[reassoc (attr := simp)]
theorem endpoint_proj : t.endpoint ≫ p = p ≫ j ≫ g.reset := by
  rw [endpoint, Category.assoc, t.second_proj, verticalEndpoint_whiskerRight_assoc, g.finish]

/-- The comparison lies over the original inclusion. -/
noncomputable def comparison : E ⟶ pullback p g.reset :=
  pullback.lift t.endpoint (p ≫ j) (by rw [t.endpoint_proj, Category.assoc])

@[reassoc (attr := simp)]
theorem comparison_fst : t.comparison ≫ pullback.fst p g.reset = t.endpoint :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd : t.comparison ≫ pullback.snd p g.reset = p ≫ j :=
  pullback.lift_snd _ _ _

end GeneratorTransport

/-- Base change retains the original strict size bound without a size
assumption on the domain or codomain of the generator. -/
noncomputable def GeneratorHomotopy.preliminary (g : GeneratorHomotopy j)
    {κ : Cardinal.{v}} (A : SmallReedyDisplay X κ) : CartesianDisplay A g.reset :=
  A.baseChange (IsPullback.of_hasPullback A.proj g.reset)

/-- Transport exists for each actual generator and every Reedy fibration. -/
theorem exists_generatorTransport (hj : reedyGeneratingTrivialCofibrations j)
    (hp : IsReedyFibration p) : ∃ g : GeneratorHomotopy j, Nonempty (GeneratorTransport g p) := by
  obtain ⟨g⟩ := exists_generatorHomotopy hj
  exact ⟨g, g.transport hp⟩

/-- The old total space maps over the generator into a small Reedy
display on the new base. The cartesian square here is over the reset
map. Recovery by pullback along the generator is a separate step. -/
theorem SmallReedyDisplay.exists_preliminaryTransport {κ : Cardinal.{v}}
    (A : SmallReedyDisplay X κ) (hj : reedyGeneratingTrivialCofibrations j) :
    ∃ (g : GeneratorHomotopy j) (t : GeneratorTransport g A.proj)
      (F : CartesianDisplay A g.reset) (c : A.total ⟶ F.display.total),
      c ≫ F.original = t.endpoint ∧ c ≫ F.display.proj = A.proj ≫ j := by
  obtain ⟨g, ⟨t⟩⟩ := exists_generatorTransport hj A.reedy
  exact ⟨g, t, g.preliminary A, t.comparison, t.comparison_fst, t.comparison_snd⟩

end RzkBridge
