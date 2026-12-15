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

namespace NeutralApplication

-- The #1716 fixture. The first inserted coordinate indexes the dependent
-- fiber and the second is tested for admission.
private abbrev r : IntervalExpr 1 := .coord 0
private abbrev first : IntervalExpr 3 := .coord 1
private abbrev second : IntervalExpr 3 := .coord 2
private abbrev domainGuard : Tope 3 := .le second .zero
private abbrev patchFace : Tope 3 := .le first .zero
private abbrev familyAt (point : IntervalExpr k) : TypeAt k n 0 := .family (.line point)

private abbrev base : Block 1 1 := (Block.empty .top).snoc (familyAt .zero)
private abbrev label (x : Fin n) : Label 1 n 2 0 :=
  .mk 2 domainGuard (familyAt first) (.cons patchFace (.var x) .nil) (.moving (.line first))
private abbrev ambient : Block 1 2 := base.snoc (.extension (label (0 : Fin 1)))

private def patchBlock (Γ : Block 1 n) : Block 3 n := (Γ.domain 2 domainGuard).restrict patchFace

private def patchValidity (Γ : Block 1 n) (proof : Forest [.valid Γ]) :
    Forest [.valid (patchBlock Γ)] :=
  .cons .restrict (.cons .domain proof .nil) .nil

private def problemAnnotation (Γ : Block 1 n) (x : Fin n)
    (patch : Certificate [.typing (patchBlock Γ) (.var x) (familyAt first)]) :
    FormRequest Γ (.extension (label x)) :=
  let Y := Γ.domain 2 domainGuard
  let fiber : Forest [.form Y (familyAt first)] := .cons .family (line Y first) .nil
  .extension (.literal (.family (.line first))) (some
    ⟨.cons .typesCons (patch.forest ::ᶠ leaf .typesNil) .nil,
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil,
      .cons .moving (fiber ::ᶠ line (Y.snoc (familyAt first)) first) .nil⟩)

private def validBase : Certificate [.valid base] :=
  (stack (familyStack .top)).toOption.get (by rfl)

private def basePatch : Certificate [.typing (patchBlock base) (.var (0 : Fin 1)) (familyAt first)] :=
  let guarded := (⟨patchValidity base validBase.forest, by rfl⟩ : Certificate [.valid (patchBlock base)])
  (atType guarded (.var (0 : Fin 1)) (.family (.line first))).toOption.get (by rfl)

private def validAmbient : Certificate [.valid ambient] :=
  (stack (.snoc (familyStack .top) (problemAnnotation base 0 basePatch))).toOption.get (by rfl)

private def ambientPatch :
    Certificate [.typing (patchBlock ambient) (.var (0 : Fin 2)) (familyAt first)] :=
  let guarded :=
    (⟨patchValidity ambient validAmbient.forest, by rfl⟩ : Certificate [.valid (patchBlock ambient)])
  (atType guarded (.var (0 : Fin 2)) (.family (.line first))).toOption.get (by rfl)

private def application (point : IntervalExpr 1) : Conversion.Application ambient 2 :=
  ⟨domainGuard, familyAt first, .cons patchFace (.var (0 : Fin 2)) .nil, .moving (.line first),
    Fin.last 1, Fin.cases r (fun _ => point)⟩

private def annotation := problemAnnotation ambient 0 ambientPatch

private def head : Forest [.typing ambient (.var (Fin.last 1)) (.extension (label (0 : Fin 2)))] :=
  .cons (.lookup (Fin.last 1)) validAmbient.forest .nil

private def synthesize (point : IntervalExpr 1) :=
  synthApplication validAmbient (application point) annotation (some head)

private def atExpected (point : IntervalExpr 1) (expected : LiteralType 1 2) :=
  atApplication validAmbient (application point) annotation (some head) expected

#guard !(ambient.guard.checkEntails .bot)
#guard ambient.guard.checkEntails (domainGuard.subst (application .zero).tuple.insert)
#guard !(ambient.guard.checkEntails (patchFace.subst (application .zero).tuple.insert))
#guard match synthesize .zero with
  | .ok result => (verifyTyping (validAmbient.typingForest result.typing)).isSome
  | _ => false
#guard match atExpected .zero (.family (.line r)) with
  | .ok result => (verifyTyping (validAmbient.typingForest result)).isSome
  | _ => false

example : CheckedTyping ambient (application .zero).term (familyAt r) :=
  let result := (synthesize .zero).toOption.get (by rfl)
  synthApplication_sound validAmbient (application .zero) annotation (some head) (result := result) rfl

-- The expectation has different syntax but agrees with the actual fiber
-- at every chain in the live ambient block.
example : CheckedTyping ambient (application .zero).term (familyAt (.join r .zero)) :=
  let result := (atExpected .zero (.family (.line (.join r .zero)))).toOption.get (by rfl)
  atApplication_sound validAmbient (application .zero) annotation (some head)
    (.family (.line (.join r .zero))) (result := result) rfl

-- Only the admission coordinate changes. The same label and result fiber
-- are used, so this fails the domain test in both entry points.
example : (application .zero).type = (application .one).type := rfl
#guard match synthesize .one with
  | .error .inadmissibleTuple => true
  | _ => false
#guard match atExpected .one (.family (.line r)) with
  | .error .inadmissibleTuple => true
  | _ => false

-- This expectation forms successfully, but the live open coordinate
-- cannot be compared to zero at the requested type.
#guard match atExpected .zero (.family (.line .zero)) with
  | .error .noComparison => true
  | _ => false

end NeutralApplication

#print axioms synthApplication_sound
#print axioms synthApplication_complete
#print axioms atApplication_sound
#print axioms atApplication_complete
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

-- Extend the telescope by a value of P(s@0), keeping s as the first variable.
-- Its use at P(w(0)) needs the actual forced equality in a conversion node.
private abbrev extended := (origin.snoc sectionType).snoc (.family (app .zero).term)

private def extendedValid : Certificate [.valid extended] :=
  let label : Forest [.form (origin.snoc sectionType) (.extension (app .zero).label)] :=
    .cons .extension (leaf .marked ::ᶠ applicationPremises.typings ::ᶠ
      applicationPremises.overlaps ::ᶠ applicationPremises.observer) .nil
  let applied : Forest [.typing (origin.snoc sectionType) (app .zero).term .marked] :=
    .cons .eval (label ::ᶠ .cons (.lookup 0) valid.forest .nil ::ᶠ leaf .entails ::ᶠ
      leaf .marked) .nil
  ⟨.cons .snoc (valid.forest ::ᶠ .cons .family applied .nil) .nil, by rfl⟩

private def familyUse (right : IntervalExpr 0) (fuel : Nat) :=
  let request : Conversion.Application extended 1 :=
    ⟨restriction, .marked, entries 2, .moving (.line i), 0, fun _ => .zero⟩
  atForcedFamily extendedValid fuel request
    (.extension (.literal .marked) (some (patchPremises (extended.domain 1 restriction) false)))
    (some (.cons (.lookup 0) extendedValid.forest .nil)) (.line right) (.var (1 : Fin 2))
    (some (.cons (.lookup 1) extendedValid.forest .nil))

#guard match familyUse .zero 2 with
  | .ok result => (verifyTyping (extendedValid.typingForest result)).isSome
  | _ => false
#guard match familyUse .one 2 with
  | .error .noComparison => true
  | _ => false
#guard match familyUse .zero 0 with
  | .error .exhausted => true
  | _ => false

#print axioms atForcedFamily_sound
#print axioms atForcedFamily_complete


end RzkCore.C1.Check.Tests
