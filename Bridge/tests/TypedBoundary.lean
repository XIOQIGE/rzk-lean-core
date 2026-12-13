import RzkBridge.TypedBoundary
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.SmallReedyDisplay
open scoped Simplicial

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ (Functor.const Degree : SSet.{0} ⥤ _)

private abbrev zero : Degree := op ⦋0⦌
private abbrev S := constantDiscrete PUnit
private abbrev Γ := constantDiscrete Bool
private abbrev E := constantDiscrete (Bool × Bool)

private def j : S ⟶ Γ := discrete.map (↾fun _ => true)
private def q : E ⟶ Γ := discrete.map (↾Prod.fst)
private def back : Γ ⟶ S := discrete.map (↾fun _ => PUnit.unit)
private instance : IsSplitMono j := IsSplitMono.mk' ⟨back, rfl⟩

private def boundary : TypedBoundary j q := ⟨discrete.map (↾fun _ => (true, false)), rfl⟩

private def sectionWith (label : Bool → Bool) : Over q (𝟙 Γ) :=
  ⟨discrete.map (↾fun b => (b, label b)), rfl⟩

private theorem agrees {z : Over q (𝟙 Γ)} (h : j ≫ z.val = boundary.val) :
    boundary.Agrees z := by
  intro D i x hx
  rw [Category.comp_id] at hx
  rw [hx, Category.assoc, h]

-- Both sections realize the prescribed value at true, and their values differ at false.
example : ∃ z₀ z₁ : Over boundary.proj (𝟙 Γ),
    z₀.val ≫ boundary.forget = (sectionWith (fun _ => false)).val ∧
    z₁.val ≫ boundary.forget = (sectionWith Bool.not).val ∧ z₀ ≠ z₁ := by
  let equiv := boundary.sections (𝟙 Γ)
  let first : {z : Over q (𝟙 Γ) // boundary.Agrees z} :=
    ⟨sectionWith (fun _ => false), agrees rfl⟩
  let second : {z : Over q (𝟙 Γ) // boundary.Agrees z} :=
    ⟨sectionWith Bool.not, agrees rfl⟩
  have projected (z : {z : Over q (𝟙 Γ) // boundary.Agrees z}) :
      (equiv.symm z).val ≫ boundary.forget = z.val.val := by
    rw [← boundary.sections_val]
    exact congrArg (fun s => s.val.val) (equiv.apply_symm_apply z)
  refine ⟨equiv.symm first, equiv.symm second, projected first, projected second, ?_⟩
  intro same
  have h := congrArg (fun z => z.val ≫ boundary.forget) same
  rw [projected first, projected second] at h
  exact Bool.false_ne_true (congrArg (fun f : Γ ⟶ E => ((f.app zero).app zero false).2) h)

-- The third section still has the required base projection. At true its second
-- coordinate is true, so it cannot be the underlying map of a restricted section.
example (z : Over boundary.proj (𝟙 Γ)) :
    z.val ≫ boundary.forget ≠ (sectionWith id).val := by
  intro projected
  have h : j ≫ (sectionWith id).val = boundary.val := by
    simpa only [boundary.sections_val, projected, Category.id_comp] using
      (boundary.sections (𝟙 Γ) z).property j (𝟙 S) (by simp)
  exact Bool.noConfusion (congrArg (fun f : S ⟶ E => ((f.app zero).app zero PUnit.unit).2) h)

#print axioms TypedBoundary.sections
#print axioms TypedBoundary.sections_val

-- The same inclusion as a substitution leaves just the prescribed value.
example (z : Over boundary.proj (𝟙 Γ)) :
    (boundary.sections (j ≫ 𝟙 Γ) (precompose z j)).val.val = boundary.val := by
  rw [boundary.sections_precompose]
  change j ≫ (boundary.sections (𝟙 Γ) z).val.val = boundary.val
  simpa only [Category.id_comp] using
    (boundary.sections (𝟙 Γ) z).property j (𝟙 S) (by simp)
