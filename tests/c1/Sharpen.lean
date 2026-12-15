import RzkCore.DiagramCalculus.Sharpen

namespace RzkCore.DiagramCalculus.Tests

open C1 C1.Judgment C1.Verify

private abbrev signature : Signature := ⟨1⟩
private abbrev first : signature.Symbol := 0
private abbrev second : signature.Symbol := 1

-- The original probe has x ≤ y. The section is defined where j ≤ x.
private abbrev base : Probe signature 2 0 := ⟨.le (.coord 0) (.coord 1), .nil⟩
private abbrev firstDisplay : Display signature 2 := .atom first
private abbrev sectionGuard : Tope 3 := .le (.coord 2) (.coord 0)
private abbrev sectionDisplay : Display signature 2 := .relative 1 sectionGuard second
private abbrev source := (base.snoc firstDisplay).snoc sectionDisplay

private def projection := Proof.projection base firstDisplay
private def projectedSection := Proof.projection (base.snoc firstDisplay) sectionDisplay

#guard (signature.verifyDecoding (k := 2) .top second).isSome
#guard (signature.verifyDecoding (k := 2) .top first).isSome
#guard projection.verify.isSome
#guard projectedSection.verify.isSome

-- The level-one prefix has the two different code declarations; the first ordinary
-- coordinate has the actual decoding of the first code.
private abbrev frame : Block 2 2 :=
  ((Block.empty base.guard).snoc (.universe 0)).snoc (.universe 0)
private abbrev decoded : Block 2 3 := frame.snoc (.el 0 (.var (0 : Fin 2)))

example : (base.snoc firstDisplay).sharpen = decoded := rfl

example : CheckedTyping decoded (.var (2 : Fin 3)) (.el 0 (.var (0 : Fin 3))) :=
  (Proof.sharpen_sound (proof := projection) rfl).2.2

-- Pull the section back along (x,y) = (t,1). The same guard test rejects (1,t).
private def along : ShapeTuple 1 2 := Fin.lastCases .one (fun _ => .coord 0)
private def badAlong : ShapeTuple 1 2 := Fin.lastCases (.coord 0) (fun _ => .one)
private abbrev pull := source.onShapes along .top
private def pulledSection := projectedSection.reindex along .top

#guard (source.verifyShapeMap along .top).isSome
#guard pulledSection.verify.isSome
#guard (source.verifyShapeMap badAlong .top).isNone
#guard (projectedSection.reindex badAlong .top).verify.isNone

example :
    TypedMap source.sharpen pull.sharpen (shapeMap along 4) :=
  ((source.verifyShapeMap along .top).get rfl).down

example : TypedMap source.sharpen pull.sharpen (shapeMap along 4) :=
  projectedSection.reindex_map along .top rfl

example : (source.shapeSubstitution along).shapeTuple (1 : Fin 2) = .one := rfl

example : (source.shapeSubstitution along).variables (0 : Fin 4) = .var (0 : Fin 4) ∧
    (source.shapeSubstitution along).variables (1 : Fin 4) = .var (1 : Fin 4) :=
  ⟨source.shapeSubstitution_fixesFrame along first, source.shapeSubstitution_fixesFrame along second⟩

private abbrev pulledGuard : Tope 2 := .le (.coord 1) (.coord 0)
private abbrev label : Label 1 4 1 0 := .mk 1 pulledGuard (.el 0 (.var (1 : Fin 4))) .nil .plain

example : CheckedTyping pull.sharpen (.var (3 : Fin 4)) (.extension label) :=
  (Proof.sharpen_sound (proof := pulledSection) rfl).2.2

-- The actual identity tuple sends j to t, so the pulled-back test is t ≤ t.
-- Changing just that tuple to j = 1 makes the same evaluation rule fail at t = 0.
private def atIdentity := pulledSection.evaluate (ShapeTuple.id 1)
private def ones : ShapeTuple 1 1 := fun _ => .one
private def atOne := pulledSection.evaluate ones

#guard (Tope.top : Tope 1).checkEntails (pulledGuard.subst (ShapeTuple.id 1).insert)
#guard !(Tope.top : Tope 1).checkEntails (pulledGuard.subst ones.insert)
#guard atIdentity.verify.isSome
#guard atOne.verify.isNone

example : pull.params.Negative ∧ Polarized .positive (Display.atom (k := 1) second) ∧
    CheckedTyping pull.sharpen (.eval label (.var (3 : Fin 4)) (ShapeTuple.id 1)) (.el 0 (.var (1 : Fin 4))) :=
  Proof.sharpen_sound (proof := atIdentity) rfl

-- Inspect the generated roots and the four evaluation premises in order.
private def ruleName : Rule premises goal → String
  | .snoc => "snoc"
  | .lookup _ => "lookup"
  | .eval => "eval"
  | .extension => "extension"
  | .entails => "entails"
  | .elForm => "elForm"
  | _ => "other"

private def roots : {goals : List Goal} → Forest goals → List String
  | _, .nil => []
  | _, .cons rule _ rest => ruleName rule :: roots rest

private def evaluationPremises : Forest goals → List String
  | .cons _ _ (.cons .eval children .nil) => roots children
  | _ => []

#guard (projection.sharpenForest.map roots).getD [] == ["snoc", "lookup"]
#guard (pulledSection.sharpenForest.map roots).getD [] == ["snoc", "lookup"]
#guard (atIdentity.sharpenForest.map roots).getD [] == ["snoc", "eval"]
#guard (atIdentity.sharpenForest.map evaluationPremises).getD [] ==
  ["extension", "lookup", "entails", "elForm"]
#guard (atIdentity.sharpenForest.bind Verify.verifyTyping).isSome
#guard atOne.sharpenForest.isNone

-- Reindex an existing evaluation. Its written tuple becomes the identity at the target.
private def sourceTuple : ShapeTuple 2 1 := fun _ => .coord 0
private def evaluatedThenPulled := (projectedSection.evaluate sourceTuple).reindex along .top

#guard (evaluatedThenPulled.sharpenForest.map evaluationPremises).getD [] ==
  ["extension", "lookup", "entails", "elForm"]
#guard (evaluatedThenPulled.sharpenForest.bind Verify.verifyTyping).isSome

example :
    CheckedTyping pull.sharpen (.eval label (.var (3 : Fin 4)) (ShapeTuple.id 1)) (.el 0 (.var (1 : Fin 4))) := by
  have tuple : along.comp sourceTuple = ShapeTuple.id 1 := by
    funext i
    have indexZero : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [indexZero]
    rfl
  have typed := (Proof.sharpen_sound (proof := evaluatedThenPulled) rfl).2.2
  change CheckedTyping pull.sharpen (.eval label (.var (3 : Fin 4)) (along.comp sourceTuple))
    (.el 0 (.var (1 : Fin 4))) at typed
  rwa [tuple] at typed

-- A stronger target guard admits j = 1. The source evaluation still has
-- to be admitted if it is written before the reindexing.
private abbrev stronger : Tope 1 := .le .one (.coord 0)

#guard ((pulledSection.reindex (ShapeTuple.id 1) stronger).evaluate ones).verify.isSome
#guard (atOne.reindex (ShapeTuple.id 1) stronger).verify.isNone

private theorem identityAdmitted : atIdentity.Admitted :=
  ⟨⟨trivial, (Tope.checkEntails_eq_true_iff _ _).mp rfl⟩,
    (Tope.checkEntails_eq_true_iff _ _).mp rfl⟩

example : atIdentity.verify.isSome = true :=
  Proof.sharpen_complete identityAdmitted

example : Polarized .negative (Display.relative 1 pulledGuard second : Display signature 1) :=
  .relative (.atom .negative second)

namespace TwoCoordinates

-- The domain requires j₀ ≤ x and j₁ ≤ y. Check each bound independently.
private abbrev sig : Signature := ⟨2⟩
private abbrev rootProbe : Probe sig 2 0 := ⟨.top, .nil⟩
private abbrev bounds : Tope 4 :=
  .and (.le (.coord 2) (.coord 0)) (.le (.coord 3) (.coord 1))
private abbrev overPair : Display sig 2 := .relative 2 bounds 2

private def generic := Proof.projection rootProbe overPair
private def swap : ShapeTuple 2 2 := Fin.cases (.coord 1) (fun _ => .coord 0)
private def diagonal : ShapeTuple 1 2 := fun _ => .coord 0
private def atPair := generic.evaluate (ShapeTuple.id 2)
private def atSwap := generic.evaluate swap

#guard (atPair.sharpenForest.bind verifyTyping).isSome
#guard atSwap.sharpenForest.isNone
#guard (generic.evaluate (Fin.cases (.coord 1) (fun _ => .coord 1))).sharpenForest.isNone
#guard (generic.evaluate (Fin.cases (.coord 0) (fun _ => .coord 0))).sharpenForest.isNone

-- Pulling back the valid deduction swaps both the guard and the tuple.
-- A pullback to the diagonal cannot repair a previously inadmissible evaluation.
#guard ((atPair.reindex swap .top).sharpenForest.bind verifyTyping).isSome
#guard (atSwap.reindex diagonal .top).sharpenForest.isNone
private def afterDiagonal := (generic.reindex diagonal .top).evaluate (diagonal.comp swap)
#guard (afterDiagonal.sharpenForest.bind verifyTyping).isSome

example : CheckedTyping (rootProbe.snoc overPair).sharpen
    (.eval (.mk 2 bounds (.el 0 (.var (2 : Fin 4))) .nil .plain) (.var (3 : Fin 4)) (ShapeTuple.id 2))
    (.el 0 (.var (2 : Fin 4))) :=
  (Proof.sharpen_sound (proof := atPair) rfl).2.2

end TwoCoordinates

#print axioms Proof.decideAdmitted
#print axioms Proof.sharpenForest
#print axioms Proof.verify
#print axioms Proof.sharpen_sound
#print axioms Proof.sharpen_complete
#print axioms Proof.verify_iff_admitted
#print axioms Proof.reindex_map
#print axioms Display.sharpen_onShapes
#print axioms Coordinate.sharpen_onShapes
#print axioms Signature.verifyDecoding_complete
#print axioms Probe.verifyShapeMap
#print axioms Probe.sharpen_onShapes
#print axioms Probe.shapeSubstitution_fixesFrame
#print axioms Signature.verifyDecoding

end RzkCore.DiagramCalculus.Tests
