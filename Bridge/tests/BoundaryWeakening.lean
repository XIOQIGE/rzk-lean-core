import RzkBridge.BoundaryWeakening

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.SmallReedyDisplay

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev S := discrete.obj PUnit
private abbrev Γ := discrete.obj Bool
private abbrev E := discrete.obj (Bool × Bool)
private abbrev zero : Degree := Opposite.op (SimplexCategory.mk 0)

private def j : S ⟶ Γ := discrete.map (↾fun _ => true)
private def q : E ⟶ Γ := discrete.map (↾Prod.fst)

private instance : IsSplitMono j :=
  IsSplitMono.mk' ⟨discrete.map (↾fun _ => PUnit.unit), rfl⟩

private def sectionWith (label : Bool → Bool) : Over q (𝟙 Γ) :=
  ⟨discrete.map (↾fun b => (b, label b)), rfl⟩

private def strong : TypedBoundary (𝟙 Γ) q :=
  ⟨(sectionWith fun _ => false).val, (sectionWith fun _ => false).property⟩

private def weak : TypedBoundary j q :=
  ⟨discrete.map (↾fun _ => (true, false)), rfl⟩

private def weakening : strong.Weakening weak :=
  ⟨j, Category.comp_id _, rfl⟩

private theorem agrees {X : BisimplicialSet.{0}} {i : X ⟶ Γ}
    (a : TypedBoundary i q) (z : Over q (𝟙 Γ)) (h : i ≫ z.val = a.val) : a.Agrees z := by
  intro D p x eq
  rw [Category.comp_id] at eq
  rw [eq, Category.assoc, h]

-- The fixed section gives a section of the stronger total and weakens over the same ambient map.
example : ∃ z : Over strong.proj (𝟙 Γ),
    (weakening.mapSection z).val ≫ weak.forget = (sectionWith fun _ => false).val := by
  let datum := (sectionWith fun _ => false)
  let fixed : {z : Over q (𝟙 Γ) // strong.Agrees z} :=
    ⟨datum, agrees strong datum (Category.id_comp _)⟩
  let z := (strong.sections (𝟙 Γ)).symm fixed
  refine ⟨z, ?_⟩
  rw [← weak.sections_val, weakening.sections_mapSection, Equiv.apply_symm_apply]

-- A section with a different label at false satisfies the weaker prescription only.
example : ∃ z : Over weak.proj (𝟙 Γ),
    z.val ≫ weak.forget = (sectionWith Bool.not).val ∧
      ∀ x : Over strong.proj (𝟙 Γ), weakening.mapSection x ≠ z := by
  let datum := sectionWith Bool.not
  let compatible : {z : Over q (𝟙 Γ) // weak.Agrees z} := ⟨datum, agrees weak datum rfl⟩
  let z := (weak.sections (𝟙 Γ)).symm compatible
  have projected : z.val ≫ weak.forget = datum.val := by
    rw [← weak.sections_val, Equiv.apply_symm_apply]
  refine ⟨z, projected, ?_⟩
  intro x h
  have projectedStrong : ((strong.sections (𝟙 Γ)) x).val.val = datum.val := by
    rw [strong.sections_val, ← weakening.hom_forget, ← Category.assoc]
    change (weakening.mapSection x).val ≫ weak.forget = datum.val
    rw [h, projected]
  have eq : datum.val = strong.val := by
    simpa only [Category.id_comp, projectedStrong] using
      ((strong.sections (𝟙 Γ)) x).property (𝟙 Γ) (𝟙 Γ) rfl
  exact Bool.noConfusion (congrArg (fun f : Γ ⟶ E => ((f.app zero).app zero false).2) eq)

#print axioms TypedBoundary.Weakening.hom_forget
#print axioms TypedBoundary.Weakening.hom_unique
#print axioms TypedBoundary.Weakening.sections_mapSection
#print axioms TypedBoundary.Weakening.mapSection_precompose
#print axioms TypedBoundary.Weakening.hom_comp
#print axioms TypedBoundary.Weakening.pull_agrees
#print axioms TypedBoundary.Weakening.hom_pull_eq_lift
#print axioms TypedBoundary.Weakening.hom_pull
