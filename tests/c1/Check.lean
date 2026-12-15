import RzkCore.C1.Check

namespace RzkCore.C1.Check.Tests

open Judgment Verify

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev i : IntervalExpr 1 := .coord 0

private abbrev familyStack (guard : Tope 1) :
    StackRequest ((Block.empty guard).snoc (.family (.line .zero))) :=
  .snoc (.empty guard) (.literal (.family (.line .zero)))

private def atFamily (guard : Tope 1) :
    Except Failure (Certificate
      [.typing ((Block.empty guard).snoc (.family (.line .zero))) (.var (0 : Fin 1)) (.family (.line i))]) := do
  let context ← stack (familyStack guard)
  atType context (.var (0 : Fin 1)) (.family (.line i))

-- Independently formed line-family types compare across the whole nonempty guard.
example : CheckedTyping ((Block.empty (.le i .zero)).snoc (.family (.line .zero)))
    (.var (0 : Fin 1)) (.family (.line i)) := by
  let result := (atFamily (.le i .zero)).toOption.get (by rfl)
  let valid := (stack (familyStack (.le i .zero))).toOption.get (by rfl)
  exact atType_sound valid (expected := .family (.line i)) (result := result) rfl

#guard match atFamily .top with
  | .error .noComparison => true
  | _ => false

private abbrev origin : Block 0 0 := .empty .top
private abbrev restriction : Tope 1 := .le i .zero
private abbrev domain : Block 1 0 := origin.domain 1 restriction
private abbrev entries (n : Nat) : PatchList 1 n :=
  .cons .top (.line i) (.cons .top (.line .zero) .nil)
private def line (Γ : Block k n) (point : IntervalExpr k) : Forest [.typing Γ (.line point) .marked] :=
  .cons .line (leaf .marked) .nil

private def patchPremises (Y : Block 1 n) (incorrect : Bool) :
    ProblemPremises Y .marked (entries n) (.moving (.line i)) :=
  let patch := Y.restrict .top
  let overlap := patch.restrict .top
  let typings : Forest [.patchTypes Y .marked (entries n)] :=
    .cons .typesCons
      (line patch i ::ᶠ .cons .typesCons (line patch .zero ::ᶠ leaf .typesNil) .nil) .nil
  let equation : Forest [.termEq overlap (.line i) (.line .zero) .marked] :=
    if incorrect then
      .cons .falseTermEq (line overlap i ::ᶠ line overlap .zero ::ᶠ leaf .entails) .nil
    else
      .cons .lineEq (line overlap i ::ᶠ line overlap .zero ::ᶠ
        leaf .entails ::ᶠ leaf .entails) .nil
  let overlaps : Forest [.overlaps Y .marked (entries n)] :=
    .cons .overlapsCons
      (.cons .rowCons (equation ::ᶠ leaf .rowNil) .nil ::ᶠ
       .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil
  ⟨typings, overlaps, .cons .moving (leaf .marked ::ᶠ line (Y.snoc .marked) i) .nil⟩

private abbrev sectionType : TypeAt 0 0 0 :=
  .extension (.mk 1 restriction .marked (entries 0) (.moving (.line i)))

private def sectionRequest (premises : Option (ProblemPremises domain .marked
    (entries 0) (.moving (.line i)))) : FormRequest origin sectionType :=
  .extension (.literal .marked) premises

private def checkStack (premises : Option (ProblemPremises domain .marked (entries 0)
    (.moving (.line i)))) : Except Failure (Certificate [.valid (origin.snoc sectionType)]) :=
  stack (.snoc (.empty .top) (sectionRequest premises))

private def valid : Certificate [.valid (origin.snoc sectionType)] :=
  (checkStack (some (patchPremises domain false))).toOption.get (by rfl)

-- The same overlap rule premise fails by attempted use of absurdity at a live guard.
#guard match checkStack (some (patchPremises domain true)) with
  | .error .invalidDecoration => true
  | _ => false

#guard match checkStack none with
  | .error .missingAnnotation => true
  | _ => false

private def app (point : IntervalExpr 0) : Conversion.Application (origin.snoc sectionType) 1 :=
  ⟨restriction, .marked, entries 1, .moving (.line i), 0, fun _ => point⟩

private def applicationPremises :=
  patchPremises ((origin.snoc sectionType).domain 1 restriction) false

private def compare (fuel : Nat) (point result : IntervalExpr 0) :=
  compareForced valid fuel (app point) (.extension (.literal .marked) (some applicationPremises))
    (some (.cons (.lookup 0) valid.forest .nil)) (.line result) .marked

-- Only the lower-level conversion is supplied here. Completeness constructs
-- the independent endpoints and the result of the annotated checker.
example : ∃ result, compare 2 .zero .zero = .ok result := by
  let head : Decorated [.typing (origin.snoc sectionType) (.var (0 : Fin 1))
      (.extension (app .zero).label)] := .cons (.lookup 0) trivial valid.decoration .nil
  have decorate {goals : List Goal} (proof : Forest goals)
      (h : proof.replay.isSome = true) : ∃ d, Decorated.erase d = proof :=
    ⟨(proof.decorate h).val, (proof.decorate h).property⟩
  have label : applicationPremises.WellDecorated :=
    ⟨decorate _ (by rfl), decorate _ (by rfl), decorate _ (by rfl)⟩
  have admitted : (app .zero).Admitted := (Tope.checkEntails_eq_true_iff _ _).mp rfl
  refine compareForced_complete valid 2 (app .zero)
    (.extension (.literal .marked) (some applicationPremises))
    (.cons (.lookup 0) valid.forest .nil) (.line .zero) .marked
    ⟨True.intro, label⟩ head ?_ True.intro rfl admitted rfl (.literal rfl) ?_
  · show Forest.cons _ valid.decoration.erase .nil = _
    rw [valid.erase_decoration]
    rfl
  · let search := Conversion.compare (app := app .zero) 2
      ⟨valid.decoration, head⟩ (.line .zero) .marked
    exact ⟨search.toOption.get (by rfl), rfl⟩

example : CheckedTermEq (origin.snoc sectionType) (app .zero).term (.line .zero) .marked :=
  let result := (compare 2 .zero .zero).toOption.get (by rfl)
  compareForced_sound valid 2 (app .zero) (.extension (.literal .marked) (some applicationPremises))
    (some (.cons (.lookup 0) valid.forest .nil)) (.line .zero) .marked (result := result) rfl

#guard match compare 2 .zero .zero with
  | .ok result => result.selected == 0 && (verify result.replay.certificate).isSome
  | _ => false

#guard match compare 0 .zero .zero with
  | .error .exhausted => true
  | _ => false

#guard match compare 2 .one .zero with
  | .error .inadmissibleTuple => true
  | _ => false

#guard match compare 2 .zero .one with
  | .error .noComparison => true
  | _ => false

-- The ill-typed right endpoint fails even when the search has no fuel.
#guard match compareForced valid 0 (app .zero)
    (.extension (.literal .marked) (some applicationPremises))
    (some (.cons (.lookup 0) valid.forest .nil)) .star .marked with
  | .error .noComparison => true
  | _ => false

private def universeLevelCheck := do
  let context ← stack (.snoc (.empty (k := 0) .top) (.universe 0))
  atType context (.var (0 : Fin 1)) .marked

#guard match universeLevelCheck with
  | .error .differentLevels => true
  | _ => false

private def compareFamilies (right : IntervalExpr 0) :=
  (compare 2 .zero right).map ForcedResult.familyCertificate

example : CheckedTypeEq (origin.snoc sectionType) (.family (app .zero).term) (.family (.line .zero)) :=
  let result := (compareFamilies .zero).toOption.get (by rfl)
  ⟨valid.checked.down.1, result.checked.down.1⟩

#guard match compareFamilies .zero with
  | .ok result => (verifyTypeEq (valid.typeEqForest result)).isSome
  | _ => false
#guard match compareFamilies .one with
  | .error .noComparison => true
  | _ => false

#guard match synth valid (.quote .unit) with
  | .error .unsupported => true
  | _ => false

private def validOrigin : Certificate [.valid origin] :=
  (stack (.empty .top)).toOption.get (by rfl)

private abbrev lineDomain : Block 1 0 := origin.domain 1 .top
private abbrev pointPatch : Tope 1 := .le i .zero
private abbrev observer : Term 1 1 := .var (0 : Fin 1)

private def problem : LineProblem 0 0 1 :=
  ⟨.top, .cons pointPatch .zero .nil, .moving observer⟩

private def markedAnnotation : FormRequest origin (.extension problem.label) :=
  let typed : Forest [.typing (lineDomain.snoc (.marked : TypeAt 1 0 0)) observer .marked] :=
    .cons (.lookup (Γ := lineDomain.snoc (.marked : TypeAt 1 0 0)) 0)
      (.cons .snoc (.cons .domain validOrigin.forest .nil ::ᶠ leaf .marked) .nil) .nil
  .extension (.literal .marked) (some
    ⟨.cons .typesCons (line (lineDomain.restrict pointPatch) .zero ::ᶠ leaf .typesNil) .nil,
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil,
      .cons .moving (leaf .marked ::ᶠ typed) .nil⟩)

private def introduce := synthLineSection validOrigin problem markedAnnotation
private def applyAtOne := synthLineApplication validOrigin problem markedAnnotation i (some i)
  (fun _ => .one)

example : CheckedTyping origin
    (.eval problem.label (.abs problem.label (.line i)) (fun _ => .one)) .marked :=
  let result := applyAtOne.toOption.get (by rfl)
  synthLineApplication_sound validOrigin problem markedAnnotation i (some i) _ (result := result) rfl

#guard (introduce i (some i)).toOption.isSome
#guard match applyAtOne with
  | .ok result => (verifyTyping (validOrigin.typingForest result)).isSome
  | _ => false

-- The constant choice agrees on the patch but fails on the complete domain.
#guard (lineDomain.restrict pointPatch).guard.checkEntails (.le i .zero)
#guard !(lineDomain.guard.checkEntails (.le i .zero))
#guard match introduce i (some .zero) with
  | .error .invalidDecoration => true
  | _ => false

-- This whole-domain safety choice is valid, but the body fails patch agreement.
#guard match introduce .one (some .one) with
  | .error .invalidDecoration => true
  | _ => false

#guard match introduce i none with
  | .error .missingAnnotation => true
  | _ => false

#print axioms stack_complete
#print axioms form_complete
#print axioms synth_complete
#print axioms atType_complete
#print axioms compareForced_complete
#print axioms stack_sound
#print axioms form_sound
#print axioms synth_sound
#print axioms atType_sound
#print axioms compareForced_sound
#print axioms ForcedResult.equalityCertificate
#print axioms ForcedResult.familyCertificate
#print axioms synthLineSection_sound
#print axioms synthLineSection_complete
#print axioms synthLineApplication_sound
#print axioms synthLineApplication_complete

end RzkCore.C1.Check.Tests
