import RzkCore.C1.Quotation
import RzkCore.C1.Footprint

namespace RzkCore.C1.Quotation.Tests

open Judgment Verify

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def observed {Γ : Block k n} {code : Term k n} : Result Γ code → Option (TypeAt k n 0)
  | .read reading => some reading.type
  | _ => none

private abbrev origin : Block 0 0 := .empty .top
private abbrev frame : Block 0 1 := origin.snoc (.universe 0)
private abbrev code : Term 0 1 := .var (Fin.last 0)
private abbrev quoteUnit : Term 0 0 := .quote (.unit : TypeAt 0 0 0)

private def frameProof : Forest [.valid frame] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def neutral := readback code frameProof (.cons (.lookup (Fin.last 0)) frameProof .nil)

example : observed neutral = some (.el 0 code) := rfl

private theorem replaceCode : TypedMap frame origin (Substitution.single quoteUnit) :=
  .single .empty (.quote .unit .universe)

private abbrev replacedCode := code.subst (Substitution.single quoteUnit)

example : replacedCode = quoteUnit := rfl

-- A genuine cut transports formation of the neutral decoding to the new code.
example : CheckedForm origin (.el 0 replacedCode) :=
  let valid := replaceCode.codomainValid
  let formed : CheckedForm frame (.el 0 code) := ⟨valid, .el (valid.variable (Fin.last 0))⟩
  formed.subst replaceCode

private def recomputed := readback replacedCode (leaf (.empty (φ := (.top : Tope 0)))) (leaf .unit)

example : observed recomputed = some .unit := rfl

private def recomputedCertificate : Forest [.valid origin, .typeEq origin (.el 0 replacedCode) .unit] :=
  let typed : Forest [.typing origin replacedCode (.universe 0)] :=
    .cons .quote (leaf .unit ::ᶠ leaf .universeForm) .nil
  let decoded := Forest.cons .elForm typed .nil
  leaf .empty ::ᶠ .cons .elQuote (decoded ::ᶠ leaf .unit) .nil

private theorem checkedComputation : CheckedTypeEq origin (.el 0 replacedCode) .unit :=
  verifyTypeEq_sound (proof := recomputedCertificate) rfl

example : recomputed = .read ⟨.unit, recomputedCertificate, checkedComputation, rfl⟩ := rfl

example : CheckedForm origin (.el 0 replacedCode) ∧ CheckedForm origin .unit :=
  checkedComputation.formations

example : ∃ decoration, Decorated.erase decoration = recomputedCertificate :=
  (verifyTypeEq_iff_decorated recomputedCertificate).mp rfl

-- The argument formation appears in both written branches. The U₀ typing
-- and the decoded code both contribute a written level of one.
private def quotationReport := Footprint.inspect recomputedCertificate

#guard quotationReport.nodes.map Footprint.Occurrence.address ==
  [[0], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0], [1, 0], [1, 1], [1]]
#guard quotationReport.targetLevel == 1 && quotationReport.proofLevel == 1

private abbrev shapeBlock : Block 1 0 := .empty .top
private abbrev genericFamily : TypeAt 1 0 0 := .family (.line (.coord (0 : Fin 1)))
private abbrev zeroFamily : TypeAt 0 0 0 := .family (.line .zero)

private def genericFormation : Forest [.form shapeBlock genericFamily] :=
  .cons .family (.cons .line (leaf .marked) .nil) .nil

private def zeroFormation : Forest [.form origin zeroFamily] :=
  .cons .family (.cons .line (leaf .marked) .nil) .nil

private def generic := readback (.quote genericFamily) (leaf .empty) genericFormation

example : observed generic = some genericFamily := rfl

private abbrev collapse : ShapeTuple 0 1 := fun _ => .zero

private theorem specialize : TypedMap shapeBlock origin (shapeMap collapse 0) :=
  .onShapes .empty collapse .top (by intro _ _ _; rfl)

private abbrev specializedQuote := (Tm.quote genericFamily).subst (shapeMap collapse 0)

example : observed (readback specializedQuote (leaf .empty) zeroFormation) = some zeroFamily := rfl

private theorem genericTyping : CheckedTyping shapeBlock (.quote genericFamily) (.universe 0) :=
  ⟨.empty, .quote (.family (.line .marked)) .universe⟩

example : CheckedTyping origin specializedQuote (.universe 0) := genericTyping.subst specialize

example : CheckedTypeEq origin (.el 0 specializedQuote) zeroFamily := by
  have genericEq : CheckedTypeEq shapeBlock (.el 0 (.quote genericFamily)) genericFamily :=
    ⟨genericTyping.valid, .elQuote (.el genericTyping.derives) (.family (.line .marked))⟩
  exact genericEq.subst specialize

private abbrev universeLabel (n : Nat) : Label 0 n 0 1 :=
  .mk 0 .top (.universe 0) .nil .plain
private abbrev sectionBlock : Block 0 1 := origin.snoc (.extension (universeLabel 0))
private abbrev evalCode : Term 0 1 := .eval (universeLabel 1) code Fin.elim0

private def sectionFormation (Γ : Block 0 n) : Forest [.form Γ (.extension (universeLabel n))] :=
  .cons .extension (leaf .universeForm ::ᶠ leaf .typesNil ::ᶠ leaf .overlapsNil ::ᶠ leaf .plain) .nil

private def sectionProof : Forest [.valid sectionBlock] :=
  .cons .snoc (leaf .empty ::ᶠ sectionFormation origin) .nil

private def evalDecoding : Forest [.valid sectionBlock, .form sectionBlock (.el 0 evalCode)] :=
  let typed : Forest [.typing sectionBlock evalCode (.universe 0)] := .cons .eval
    (sectionFormation sectionBlock ::ᶠ .cons (.lookup (Fin.last 0)) sectionProof .nil ::ᶠ
      leaf .entails ::ᶠ leaf .universeForm) .nil
  sectionProof ::ᶠ .cons .elForm typed .nil

-- The verifier can form the decoding of an evaluation at `U₀`.
#guard (verifyDecoding evalDecoding).isSome
#guard match readback evalCode sectionProof () with
  | .unsupported => true
  | _ => false

#guard match readback (.quote (.universe 0 : TypeAt 0 0 1))
    (leaf (.empty (φ := (.top : Tope 0)))) () with
  | .unsupported => true
  | _ => false

private abbrev dead := frame.restrict .bot
private def deadProof : Forest [.valid dead] := .cons .restrict frameProof .nil

#guard match readback code deadProof (.cons (.lookup (Fin.last 0)) deadProof .nil) with
  | .unsupported => true
  | _ => false

private abbrev patches : PatchList 0 0 :=
  .cons .top (.line .zero) (.cons .top (.line .zero) .nil)
private abbrev extendedType : TypeAt 0 0 0 := .extension (.mk 0 .top .marked patches .plain)
private abbrev patchDomain : Block 0 0 := origin.domain 0 .top
private abbrev overlap := (patchDomain.restrict .top).restrict .top
private abbrev overlapGoal : Goal := .termEq overlap (.line .zero) (.line .zero) .marked

private def lineTyping (Γ : Block 0 0) : Forest [.typing Γ (.line .zero) .marked] :=
  .cons .line (leaf .marked) .nil

private def extensionFormation (agreement : Forest [overlapGoal]) : Forest [.form origin extendedType] :=
  let onFace := lineTyping (patchDomain.restrict .top)
  let types := .cons .typesCons (onFace ::ᶠ .cons .typesCons (onFace ::ᶠ leaf .typesNil) .nil) .nil
  let overlaps := .cons .overlapsCons
    (.cons .rowCons (agreement ::ᶠ leaf .rowNil) .nil ::ᶠ
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil
  .cons .extension (leaf .marked ::ᶠ types ::ᶠ overlaps ::ᶠ leaf .plain) .nil

private def goodFormation := extensionFormation (.cons .reflTerm (lineTyping overlap) .nil)
private def badFormation := extensionFormation
  (.cons .falseTermEq (lineTyping overlap ::ᶠ lineTyping overlap ::ᶠ leaf .entails) .nil)

-- Changing only the proof of the live overlap changes the replay outcome.
#guard !(overlap.guard.checkEntails .bot)
example : observed (readback (.quote extendedType) (leaf .empty) goodFormation) = some extendedType := rfl
#guard match readback (.quote extendedType) (leaf .empty) badFormation with
  | .invalidEvidence => true
  | _ => false

private def ambient (formed : Forest [.form origin extendedType]) :
    Forest [.valid (origin.snoc extendedType)] :=
  .cons .snoc (leaf .empty ::ᶠ formed) .nil

example : observed (readback (.quote (.unit : TypeAt 0 1 0))
    (ambient goodFormation) (leaf .unit)) = some .unit := rfl

#guard match readback (.quote (.unit : TypeAt 0 1 0)) (ambient badFormation) (leaf .unit) with
  | .invalidEvidence => true
  | _ => false

-- An altered right endpoint cannot be expressed by the computation rule.
example : True := by
  fail_if_success
    have _ := (Rule.elQuote :
      Rule [.form origin (.el 0 quoteUnit), .form origin .marked]
        (.typeEq origin (.el 0 quoteUnit) .marked))
  trivial

end RzkCore.C1.Quotation.Tests
