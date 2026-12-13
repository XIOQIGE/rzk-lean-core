import RzkBridge.BoundaryCover

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev W := discrete.obj PUnit
private abbrev Face := discrete.obj Bool
private abbrev U := discrete.obj (Fin 3)
private abbrev E := discrete.obj (Fin 3 × Bool)

-- The left face covers {0, 1} and the right face covers {0, 2}.
private def leftPoint : Bool ⟶ Fin 3 := ↾fun b => if b then 1 else 0
private def rightPoint : Bool ⟶ Fin 3 := ↾fun b => if b then 2 else 0
private def commonPoint : PUnit ⟶ Bool := ↾fun _ => false

private def l : Face ⟶ U := discrete.map leftPoint
private def r : Face ⟶ U := discrete.map rightPoint
private def overlap : W ⟶ Face := discrete.map commonPoint
private def q : E ⟶ U := discrete.map (↾Prod.fst)

private instance : Mono leftPoint := (mono_iff_injective _).mpr (by
  intro a b
  cases a <;> cases b <;> decide)

private instance : Mono rightPoint := (mono_iff_injective _).mpr (by
  intro a b
  cases a <;> cases b <;> decide)

private instance : Mono l := by unfold l; infer_instance
private instance : Mono r := by unfold r; infer_instance

private theorem meet : IsPullback overlap overlap l r := by
  have square : IsPullback commonPoint commonPoint leftPoint rightPoint := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl, fun a b _ => Subsingleton.elim a b, ?_⟩
    intro a b h
    cases a <;> cases b
    · exact ⟨PUnit.unit, rfl, rfl⟩
    all_goals
      revert h
      decide
  exact square.map discrete

private theorem cover : Covers l r := by
  intro m n x
  change Fin 3 at x
  fin_cases x
  · exact Or.inl ⟨⟨false, rfl⟩⟩
  · exact Or.inl ⟨⟨true, rfl⟩⟩
  · exact Or.inr ⟨⟨true, rfl⟩⟩

private def leftBoundary : TypedBoundary (l ≫ 𝟙 U) q :=
  ⟨discrete.map (↾fun b => (leftPoint b, b)), rfl⟩

private def rightBoundary (atOverlap : Bool) : TypedBoundary (r ≫ 𝟙 U) q :=
  ⟨discrete.map (↾fun b => (rightPoint b, if b then false else atOverlap)), rfl⟩

private abbrev zero : Degree := Opposite.op (SimplexCategory.mk 0)

-- Both boundaries assign false at 0, with independent values at 1 and 2.
example : ∃! c : TypedBoundary (𝟙 U) q,
    l ≫ c.val = leftBoundary.val ∧ r ≫ c.val = (rightBoundary false).val :=
  (TypedBoundary.glue_iff meet cover leftBoundary (rightBoundary false)).mpr rfl

-- Changing the value at the common point gives two typed boundaries with no extension.
example : ¬ ∃ c : TypedBoundary (𝟙 U) q,
    l ≫ c.val = leftBoundary.val ∧ r ≫ c.val = (rightBoundary true).val := by
  rintro ⟨c, hl, hr⟩
  have h := TypedBoundary.agree_of_glue leftBoundary (rightBoundary true) meet c hl hr
  exact Bool.false_ne_true (congrArg (fun k : W ⟶ E => ((k.app zero).app zero PUnit.unit).2) h)

-- Pulling back to one piece checks both prescriptions on that test,
-- including compatibility where the other piece meets it.
private noncomputable abbrev glued := TypedBoundary.glue meet cover leftBoundary (rightBoundary false) rfl

example (z : SmallReedyDisplay.Over glued.proj (𝟙 U)) :
    let localSection := SmallReedyDisplay.precompose (glued.underlying z) r
    leftBoundary.Agrees localSection ∧ (rightBoundary false).Agrees localSection := by
  have h := (TypedBoundary.coveredSections meet cover leftBoundary (rightBoundary false)
    rfl (r ≫ 𝟙 U) (SmallReedyDisplay.precompose z r)).property
  rw [TypedBoundary.coveredSections_precompose meet cover leftBoundary (rightBoundary false) rfl z r] at h
  exact h

example : Nonempty (SmallReedyDisplay.Over glued.proj (𝟙 U)) :=
  ⟨⟨glued.boundary, glued.cartesian.w.trans (Category.id_comp _)⟩⟩
