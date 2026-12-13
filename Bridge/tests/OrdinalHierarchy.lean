import RzkBridge.OrdinalHierarchy
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private abbrev ambient := OrdinalHierarchy.bound.{0} 2
private abbrev stack := OrdinalHierarchy.standard.{0} 2
private theorem lt : (0 : Fin 2) < 1 := by decide

variable {X B : BisimplicialSet.{0}}

-- Actual codes are sections, and lifting acts by a type morphism.
example (a : stack.Code B 0) :
    stack.decode 1 (stack.lift lt.le a) = stack.decode 0 a :=
  stack.decode_lift lt.le a

-- Start with the identity display and give it actual coordinates.
private theorem small : (1 : Cardinal.{0}) < ℵ₀ := one_lt_aleph0
private abbrev unitTable (B : BisimplicialSet.{0}) :=
  RealizedTable.ofCharts (identityDisplay B small)
    ((identityDisplay B small).ordinalCharts (stack.le 0))

example (g : X ⟶ B) :
    let T := (unitTable B).raiseBound (stack.le 0)
    let a := stack.name 0 T (unitTable B).display.small
    stack.decode 1 (stack.subst g (stack.lift lt.le a)) = T.reindex g := by
  intro T a
  rw [stack.decode_subst, stack.decode_lift]
  exact congrArg (fun S => RealizedTable.reindex S g) (stack.decode_name T _)

-- The two-stage test of Hub #552 uses the discrete Boolean family over the point.
private def boolProjection : constantDiscrete Bool ⟶ pointContext.{0} :=
  pointContextIsTerminal.from _

private theorem boolFiberCard {m n : Degree} (x : (pointContext.{0}.obj m).obj n) :
    Cardinal.mk (Fiber boolProjection x) = 2 := by
  have : Subsingleton ((pointContext.{0}.obj m).obj n) := by
    change Subsingleton PUnit
    infer_instance
  let e : Fiber boolProjection x ≃ Bool :=
    ⟨Subtype.val, fun b => ⟨b, Subsingleton.elim _ _⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_bool]

private def boolDisplay : SmallReedyDisplay pointContext.{0} (stack.size 0) where
  total := constantDiscrete Bool
  proj := boolProjection
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small x := Cardinal.lift_lt.mpr (by
    rw [boolFiberCard]
    change (2 : Cardinal.{0}) < ℵ₀
    simpa only [Cardinal.mk_bool] using (Cardinal.mk_lt_aleph0 (α := Bool)))

private abbrev boolCharts := boolDisplay.ordinalCharts (stack.le 0)
private abbrev boolTable := RealizedTable.ofCharts boolDisplay boolCharts
private abbrev boolType := boolTable.raiseBound (stack.le 0)
private theorem boolType_small : boolType.Small (stack.size 0) := boolTable.display.small
private abbrev boolCode := stack.name 0 boolType boolType_small
private abbrev liftMap := ordinalInclusion ambient (stack.mono lt.le)

-- The Boolean code classifies the original display by a cartesian square.
private theorem bool_classifies :
    ∃ a : constantDiscrete Bool ⟶ (ordinalGeneric (stack.size 0) ambient).total,
    IsPullback a boolProjection (ordinalGeneric (stack.size 0) ambient).proj
      ((stack.family 0).sections pointContext boolCode) := by
  have read : (stack.family 0).sections pointContext boolCode = boolTable.code :=
    Equiv.apply_symm_apply _ _
  rw [read]
  exact OrdinalCharts.classifies (A := boolDisplay) boolCharts

-- The same inclusion classifies the lower generic display at the upper level.
private theorem lift_classifies : ∃ a : (ordinalGeneric (stack.size 0) ambient).total ⟶
      (ordinalGeneric (stack.size 1) ambient).total,
    IsPullback a (ordinalGeneric (stack.size 0) ambient).proj
      (ordinalGeneric (stack.size 1) ambient).proj liftMap :=
  ordinalInclusion_isPullback ambient (stack.mono lt.le)

example : ∃ a : constantDiscrete Bool ⟶ (ordinalGeneric (stack.size 1) ambient).total,
    IsPullback a boolProjection (ordinalGeneric (stack.size 1) ambient).proj
      ((stack.family 1).sections pointContext (stack.lift lt.le boolCode)) := by
  obtain ⟨_, h⟩ := bool_classifies
  obtain ⟨_, k⟩ := lift_classifies
  rw [stack.read_lift]
  exact ⟨_, h.paste_horiz k⟩

example (σ : X ⟶ pointContext.{0}) :
    stack.subst σ (stack.lift lt.le boolCode) = stack.lift lt.le (stack.subst σ boolCode) :=
  stack.subst_lift σ lt.le boolCode

example (σ : X ⟶ pointContext.{0}) :
    let D := stack.decode 1 (stack.subst σ (stack.lift lt.le boolCode))
    ∃ a : D.display.total ⟶ constantDiscrete Bool, IsPullback a D.display.proj boolProjection σ := by
  dsimp only
  rw [stack.decode_subst, stack.decode_lift,
    show stack.decode 0 boolCode = boolType from stack.decode_name boolType boolType_small]
  exact ⟨_, (boolType.display_reindex σ).of_right' boolCharts.comparison_isPullback⟩

-- The lower classifier is Reedy fibrant and its projection is strictly upper-small.
private abbrev lower := ordinalCodes (stack.size 0) ambient
private abbrev lowerProjection : lower ⟶ pointContext.{0} := pointContextIsTerminal.from _

example : IsReedyFibrant lower := (stack.classifier 0).1

example : HasSmallFibers lowerProjection (stack.size 1) :=
  (lowerDisplay (stack.infinite 0) (stack.gap lt) (stack.le 1) (stack.extension 0)).small

-- The lower-universe code classifies the lower classifier itself over the point.
example : ∃ a : lower ⟶ (ordinalGeneric (stack.size 1) ambient).total,
    IsPullback a lowerProjection (ordinalGeneric (stack.size 1) ambient).proj
      ((stack.family 1).sections pointContext (stack.lower lt pointContext)) :=
  stack.lower_isPullback lt

example (g : X ⟶ B) :
    stack.decode 1 (stack.subst g (stack.lower lt B)) = (stack.family 0).U X := by
  rw [stack.subst_lower, stack.decode_lower]

example (M : Semantics.CCTTWithShapes.{1,0,0})
    (s : M.toSplitComprehensionCat = ordinalSplit ambient) :
    Semantics.DecodedUniverses M (s.symm ▸ ordinalComprehension ambient) 2 :=
  stack.decoded M s

example : 2 ^ stack.size 1 < ambient := stack.outer 1

example : ¬ (2 ^ stack.size 1 < stack.size 1) :=
  not_lt_of_ge (cantor (stack.size 1)).le

example : ¬ ∃ j : Fin 2, (1 : Fin 2) < j := by
  rintro ⟨j, hj⟩
  exact Semantics.DecodedUniverses.noLevelAboveTop (i := (1 : Fin 2)) rfl j hj

#print axioms ordinalSplit
#print axioms RealizedTable.comprehensionSquare
#print axioms ordinalComprehension
#print axioms OrdinalFamily.sections
#print axioms OrdinalFamily.sections_reindex
#print axioms OrdinalFamily.sections_lift
#print axioms OrdinalFamily.ofCharts
#print axioms OrdinalHierarchy.standard
#print axioms OrdinalHierarchy.classifier
#print axioms OrdinalHierarchy.family
#print axioms OrdinalHierarchy.decode_name
#print axioms OrdinalHierarchy.lower_isPullback
#print axioms OrdinalHierarchy.decode_lower
#print axioms OrdinalHierarchy.subst_lower
#print axioms OrdinalHierarchy.lift_id
#print axioms OrdinalHierarchy.lift_comp
#print axioms OrdinalHierarchy.decode_lift
#print axioms OrdinalHierarchy.decode_subst
#print axioms OrdinalHierarchy.subst_lift
#print axioms OrdinalHierarchy.decoded
