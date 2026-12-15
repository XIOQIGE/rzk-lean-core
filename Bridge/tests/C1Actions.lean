import RzkBridge.C1Actions
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen
open RzkBridge.C1Actions

-- Test instance search at both the abstract mode and the reduced indices.
universe u

example (m : Mode) : (displays.{u} m).IsStableUnderBaseChange := inferInstance

example {X Y : Context.{u} .flat} (A : Table X) (f : Y ⟶ X)
    (h : displays .flat A.proj) : displays .flat (A.reindex f).proj :=
  MorphismProperty.of_isPullback (A.lift_isPullback f) h

example {X Y : Context.{u} .directed} (A : Table X) (f : Y ⟶ X)
    (h : displays .directed A.proj) : displays .directed (A.reindex f).proj :=
  MorphismProperty.of_isPullback (A.lift_isPullback f) h

private def d0 : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ 0).op
private def d1 : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.δ 1).op

example : Letter.C.indices.map (d0 ×ₘ d1) = d1 := rfl

example : Letter.H.indices.map d1 = 𝟙 (op ⦋0⦌) ×ₘ d1 := rfl

example : Letter.Q.indices.map d1 = d1 ×ₘ d1 := rfl

example : Letter.R.indices.map (d0 ×ₘ d0) = d1 ×ₘ d0 := by
  change (SimplexCategory.rev.map (SimplexCategory.δ 0)).op ×ₘ d0 = d1 ×ₘ d0
  rw [SimplexCategory.rev_map_δ]
  rfl

-- A horizontal face is reversed but the vertical face with the same label
-- still restricts along the original face.
example : Letter.R.indices.map (d0 ×ₘ d0) ≠ d0 ×ₘ d1 := by
  intro h
  have e := congrArg (fun f => f.2.unop.toOrderHom (0 : Fin 1)) h
  change (1 : Fin 2) = 0 at e
  contradiction

-- Reversal followed by diagonal reads two different faces on the two axes.
example : (Letter.Q.indices ⋙ Letter.R.indices).map d0 = d1 ×ₘ d0 := by
  change (SimplexCategory.rev.map (SimplexCategory.δ 0)).op ×ₘ d0 = d1 ×ₘ d0
  rw [SimplexCategory.rev_map_δ]
  rfl

example {X Y Z : Context.{0} .directed} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Letter.Q.act.map (Letter.R.act.map (f ≫ g)) =
      Letter.Q.act.map (Letter.R.act.map f) ≫ Letter.Q.act.map (Letter.R.act.map g) :=
  Letter.act_pair_map_comp .R .Q f g

private abbrev flat : Context.{0} .flat := (Functor.const _).obj Bool

private abbrev directed := Letter.C.act.obj flat

private def swapBool : directed ⟶ directed where
  app _ := ↾Bool.not
  naturality _ _ _ := rfl

private abbrev base := Letter.H.act.obj directed

-- This fiber has one entry at false and two at true.
private abbrev first : Table base where
  obj e := Fin (if (show Bool from e.val) then 2 else 1)
  map f := ↾fun a => Fin.cast (congrArg (fun b : Bool => if b then 2 else 1) f.map_val) a
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Fin.ext rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Fin.ext rfl

-- The second fiber has one or two entries according to the *chosen first
-- entry*, even with the base simplex held at true.
private abbrev second : Table first.total where
  obj e := Fin (e.val.2.val + 1)
  map f := ↾fun a =>
    Fin.cast (congrArg (fun b => b.2.val + 1) f.map_val) a
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Fin.ext rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Fin.ext rfl

private def degree : Index .flat := op ⦋1⦌
private def point : (freshTotal .H swapBool first second).obj degree :=
  ⟨⟨false, (1 : Fin 2)⟩, (1 : Fin 2)⟩

example : (freshLift .H swapBool first second).app degree point = ⟨⟨true, 1⟩, 1⟩ := rfl

example : (freshProj .H swapBool first second).app degree point = false := rfl

-- The actual comparison recovers both maps on this point.
example :
    let compared := (freshBlockComparison .H swapBool first second).hom.app degree point
    (pullback.fst (second.proj ≫ first.proj) (Letter.H.act.map swapBool)).app degree compared =
        ⟨⟨true, 1⟩, 1⟩ ∧
      (pullback.snd (second.proj ≫ first.proj) (Letter.H.act.map swapBool)).app degree compared =
        false := by
  change ((freshBlockComparison .H swapBool first second).hom ≫ pullback.fst _ _).app
    degree point = ⟨⟨true, 1⟩, 1⟩ ∧
      ((freshBlockComparison .H swapBool first second).hom ≫ pullback.snd _ _).app
        degree point = false
  rw [freshBlockComparison_hom_fst, freshBlockComparison_hom_snd]
  exact ⟨rfl, rfl⟩

-- Using the unsubstituted false simplex loses the first entry 1.
example (a : first.obj (base.elementsMk degree false)) : a.val ≠ 1 := by
  have ha : a.val < 1 := a.isLt
  omega

-- Replacing the first entry by 0 also loses the second entry 1, even at true.
example (a : second.obj (first.total.elementsMk degree ⟨true, 0⟩)) : a.val ≠ 1 := by
  have ha : a.val < 1 := a.isLt
  omega


-- Both original projections are Kan displays: they are maps of constant
-- simplicial sets, even though the fibers over their entries vary.
example :
    displays .flat (first.reindex (Letter.H.act.map swapBool)).proj ∧
      displays .flat (second.reindex (first.lift (Letter.H.act.map swapBool))).proj := by
  apply freshBlock_displays .H swapBool
  · exact (SSet.modelCategoryQuillen.fibration_iff _).mp
      (SSet.fibration_of_const (A := first.total.obj degree) (B := base.obj degree) first.proj)
  · exact (SSet.modelCategoryQuillen.fibration_iff _).mp
      (SSet.fibration_of_const (A := second.total.obj degree) (B := first.total.obj degree) second.proj)
