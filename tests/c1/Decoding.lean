import RzkCore.C1.Verify

namespace RzkCore.C1.Verify.DecodingTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def decode {Γ : Block k n} {code : Term k n} (valid : Forest [.valid Γ])
    (typed : Forest [.typing Γ code (.universe 0)]) :
    Forest [.valid Γ, .form Γ (.el 0 code)] :=
  valid ::ᶠ .cons .elForm typed .nil

private abbrev empty : Block 0 0 := .empty .top
private abbrev frame : Block 0 1 := empty.snoc (.universe 0)
private abbrev weakened : Block 1 1 := frame.domain 1 .top
private abbrev code : Term 1 1 := .var (Fin.last 0)
private abbrev display : TypeAt 1 1 0 := .el 0 code

private def frameProof : Forest [.valid frame] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def weakenedProof : Forest [.valid weakened] :=
  .cons .domain frameProof .nil

private def displayProof : Forest [.valid weakened, .form weakened display] :=
  decode weakenedProof (.cons (.lookup (Fin.last 0)) weakenedProof .nil)

#guard (verifyDecoding displayProof).isSome

private theorem checkedDisplay : CheckedForm weakened display :=
  verifyDecoding_sound (proof := displayProof) rfl

example : HasType weakened code (.universe 0) := by
  cases checkedDisplay.derives with
  | el typed => exact typed

example : ∃ d, Decorated.erase d = displayProof :=
  (verifyDecoding_iff_decorated displayProof).mp rfl

-- The map keeps the code position and adds a shape coordinate to the source.
private theorem frameWeakening :
    TypedMap frame weakened (shapeMap (ShapeTuple.weaken 0 1) 1) :=
  TypedMap.onShapes (.snoc .empty .universe) (ShapeTuple.weaken 0 1) weakened.guard (by
    intro _ _ _
    rfl)

example : CheckedForm weakened display := by
  have valid : Valid frame := frameWeakening.codomainValid
  have formed : CheckedForm frame (.el 0 (.var (Fin.last 0))) :=
    ⟨valid, .el (valid.variable (Fin.last 0))⟩
  exact formed.subst frameWeakening

private abbrev extended : Block 1 2 := weakened.snoc display
private abbrev earlierCode : Term 1 2 := .var ((Fin.last 0).castSucc)

private def extendedProof : Forest [.valid extended] :=
  .cons .snoc displayProof .nil

private def extendedRequest : Forest [.valid extended, .form extended (.el 0 earlierCode)] :=
  decode extendedProof (.cons (.lookup ((Fin.last 0).castSucc)) extendedProof .nil)

#guard (verifyDecoding extendedRequest).isSome

-- The last projection has the decoded type with the original code weakened into the extension.
example : CheckedTyping extended (.var (Fin.last 1)) (.el 0 earlierCode) := by
  have valid := (verifyDecoding_sound (proof := extendedRequest) rfl).valid
  exact ⟨valid, valid.variable (Fin.last 1)⟩

-- Replacing a second code variable by the first changes the code under El₀.
example : CheckedForm weakened display := by
  let twoCodes := weakened.snoc (.universe 0)
  have replace : TypedMap twoCodes weakened (Substitution.single code) :=
    TypedMap.single checkedDisplay.valid (checkedDisplay.valid.variable (Fin.last 0))
  have formed : CheckedForm twoCodes (.el 0 (.var (Fin.last 1))) :=
    ⟨replace.codomainValid, .el (replace.codomainValid.variable (Fin.last 1))⟩
  exact formed.subst replace

private abbrev patches : PatchList 1 1 :=
  .cons .top (.line .zero) (.cons .top (.line .zero) .nil)
private abbrev patchDomain : Block 1 1 := weakened.domain 0 .top
private abbrev overlapContext : Block 1 1 := (patchDomain.restrict .top).restrict .top
private abbrev overlapGoal : Goal := .termEq overlapContext (.line .zero) (.line .zero) .marked
private abbrev withPatches : Block 1 2 :=
  weakened.snoc (.extension (.mk 0 .top .marked patches .plain))

private def lineTyping (Γ : Block 1 1) : Forest [.typing Γ (.line .zero) .marked] :=
  .cons .line (leaf .marked) .nil

private def patchValidity (overlap : Forest [overlapGoal]) : Forest [.valid withPatches] :=
  let onFace := lineTyping (patchDomain.restrict .top)
  let tails : Forest [.patchTypes patchDomain .marked patches] :=
    .cons .typesCons (onFace ::ᶠ .cons .typesCons (onFace ::ᶠ leaf .typesNil) .nil) .nil
  let overlaps : Forest [.overlaps patchDomain .marked patches] :=
    .cons .overlapsCons
      (.cons .rowCons (overlap ::ᶠ leaf .rowNil) .nil ::ᶠ
        .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil
  .cons .snoc (weakenedProof ::ᶠ
    .cons .extension (leaf .marked ::ᶠ tails ::ᶠ overlaps ::ᶠ leaf .plain) .nil) .nil

private def validOverlap : Forest [overlapGoal] :=
  .cons .reflTerm (lineTyping overlapContext) .nil

private def invalidOverlap : Forest [overlapGoal] :=
  let typed := lineTyping overlapContext
  .cons .falseTermEq (typed ::ᶠ typed ::ᶠ leaf .entails) .nil

-- The requests share the checked ambient prefix and the exact decoding rule.
-- The code lookup's derivation changes only at an overlap in its validity premise.
private def patchRequest (overlap : Forest [overlapGoal]) :
    Forest [.valid withPatches, .form withPatches (.el 0 earlierCode)] :=
  decode (patchValidity validOverlap)
    (.cons (.lookup ((Fin.last 0).castSucc)) (patchValidity overlap) .nil)

-- The intersection has a chain, so the proposed entailment of false fails in replay.
#guard !(overlapContext.guard.checkEntails .bot)
#guard (verifyDecoding (patchRequest validOverlap)).isSome
#guard (verifyDecoding (patchRequest invalidOverlap)).isNone
#guard (verifyDecoding (decode (patchValidity invalidOverlap)
  (.cons (.lookup ((Fin.last 0).castSucc)) (patchValidity validOverlap) .nil))).isNone

example : ¬ ∃ d, Decorated.erase d = patchRequest invalidOverlap := by
  intro decorated
  have accepted := (verifyDecoding_iff_decorated _).mpr decorated
  exact Bool.noConfusion (show false = true from accepted)

-- A wrong universe or a different code at the typing premise is excluded by
-- the rule indices before any replay takes place.
example : True := by
  fail_if_success
    have _ := (Rule.elForm : Rule [.typing weakened code (.universe 1)] (.form weakened display))
  fail_if_success
    have _ := (Rule.elForm : Rule [.typing weakened .star (.universe 0)] (.form weakened display))
  trivial

end RzkCore.C1.Verify.DecodingTests
