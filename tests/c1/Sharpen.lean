import RzkCore.DiagramCalculus.Sharpen

namespace RzkCore.DiagramCalculus.Tests

open C1 C1.Judgment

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

example : Polarized .negative (Display.relative 1 pulledGuard second : Display signature 1) :=
  .relative (.atom .negative second)

#print axioms Proof.sharpen_sound
#print axioms Probe.verifyShapeMap
#print axioms Probe.sharpen_onShapes
#print axioms Probe.shapeSubstitution_fixesFrame
#print axioms Signature.verifyDecoding

end RzkCore.DiagramCalculus.Tests
