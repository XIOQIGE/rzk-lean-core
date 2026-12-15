import RzkCore.C1.Footprint

namespace RzkCore.C1.Verify.IntroductionTests

open Judgment Footprint

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev rootBlock : Block 0 0 := .empty .top
private abbrev domain := rootBlock.domain 1 .top
private abbrev x : IntervalExpr 1 := .coord 0
private abbrev atZero : Tope 1 := .le x .zero
private abbrev observer : Term 1 1 := .var (0 : Fin 1)
private abbrev moving : Mark 1 0 := .moving observer
private abbrev fixed : Mark 1 0 := .fixed observer
private abbrev patches : PatchList 1 0 := .cons atZero (.line .zero) .nil
private abbrev label (tag : Mark 1 0) : Label 0 0 1 0 :=
  .mk 1 .top .marked patches tag

private def line (Γ : Block k n) (r : IntervalExpr k) : Forest [.typing Γ (.line r) .marked] :=
  .cons .line (leaf .marked) .nil

private def equal (Γ : Block k n) (r s : IntervalExpr k) :
    Forest [.termEq Γ (.line r) (.line s) .marked] :=
  .cons .lineEq (line Γ r ::ᶠ line Γ s ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil

private def observe : Forest [.typing (domain.snoc (.marked : TypeAt 1 0 0)) observer .marked] :=
  .cons (.lookup (Γ := domain.snoc (.marked : TypeAt 1 0 0)) 0)
    (.cons .snoc (.cons (.domain (Γ := rootBlock) (arity := 1) (ψ := .top)) (leaf .empty) .nil ::ᶠ leaf .marked) .nil) .nil

private def formed {tag : Mark 1 0} (marked : Forest [.mark domain .marked tag]) :
    Forest [.form rootBlock (.extension (label tag))] :=
  .cons .extension
    (leaf .marked ::ᶠ
      .cons .typesCons (line (domain.restrict atZero) .zero ::ᶠ leaf .typesNil) .nil ::ᶠ
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil ::ᶠ marked) .nil

private def introduce {tag : Mark 1 0} (marked : Forest [.mark domain .marked tag])
    (r : IntervalExpr 1)
    (intro : Forest [.markIntro rootBlock 1 .top tag (.line r)]) :
    Forest [.valid rootBlock,
      .typing rootBlock (.abs (label tag) (.line r)) (.extension (label tag))] :=
  leaf .empty ::ᶠ .cons .abs (formed marked ::ᶠ line domain r ::ᶠ
    .cons .agreementsCons (equal (domain.restrict atZero) r .zero ::ᶠ leaf .agreementsNil) .nil ::ᶠ
      intro) .nil

private def transfer (generator r : IntervalExpr 1) : Forest [.safe domain (.line r)] :=
  .cons .safeEq (line domain r ::ᶠ .cons .safeLine (line domain generator) .nil ::ᶠ
    equal domain generator r) .nil

private def markedIntro (generator r : IntervalExpr 1) :=
  introduce (tag := moving) (.cons .moving (leaf .marked ::ᶠ observe) .nil) r
    (.cons .introMoving (transfer generator r) .nil)

-- At x = 0, both the body and the constant generator agree with the patch.
-- The generator must agree with the observation on the entire interval.
#guard (verifyTyping (markedIntro x x)).isSome
#guard !(verifyTyping (markedIntro .zero x)).isSome
-- The line is safe, but it disagrees with the prescribed value at zero.
#guard !(verifyTyping (markedIntro .one .one)).isSome

private def constantIntro (r : IntervalExpr 1) :=
  introduce (tag := fixed) (.cons .fixed (leaf .marked ::ᶠ observe) .nil) r
    (.cons .introFixedConstant (line rootBlock .zero ::ᶠ equal domain r .zero) .nil)

#guard (verifyTyping (constantIntro .zero)).isSome
#guard !(verifyTyping (constantIntro x)).isSome

private def abstraction : Forest [.typing rootBlock
    (.abs (label moving) (.line x)) (.extension (label moving))] :=
  match markedIntro x x with
  | .cons _ _ rest => rest

private abbrev tuple : ShapeTuple 0 1 := fun _ => .one
private abbrev application : Term 0 0 :=
  .eval (label moving) (.abs (label moving) (.line x)) tuple

private def applicationProof : Forest [.typing rootBlock application .marked] :=
  .cons .eval
    (formed (tag := moving) (.cons .moving (leaf .marked ::ᶠ observe) .nil) ::ᶠ
      abstraction ::ᶠ leaf .entails ::ᶠ leaf .marked) .nil

private def observed : Forest [.safe rootBlock application] :=
  .cons (.safeMoving (ψ := .top) (B := .marked) (patches := patches)
      (observer := observer) (s := .abs (label moving) (.line x)) (tuple := tuple))
    (applicationProof ::ᶠ applicationProof ::ᶠ abstraction ::ᶠ leaf .entails) .nil

#guard (verifyTyping (leaf .empty ::ᶠ applicationProof)).isSome
#guard observed.replay.isSome
example : Safe rootBlock application :=
  (observed.replay.get (by rfl)).down.1
example : (observed.decorate (by rfl)).val.erase = observed :=
  (observed.decorate (by rfl)).property

#guard (inspect (markedIntro x x)).nodes.any fun node =>
  match node.goal with
  | .safe .. => true
  | _ => false

#guard (inspect (markedIntro x x)).nodes.any fun node =>
  match node.goal with
  | .agreements .. => true
  | _ => false

private abbrev endpoint : ShapeTuple 0 1 := fun _ => .zero
private def selected (index : Nat) :
    Forest [.forced rootBlock (label moving) (.abs (label moving) (.line x))
      endpoint index (.line .zero) .marked] :=
  .cons (.force (face := atZero) (value := .line .zero) 0)
    (leaf .empty ::ᶠ abstraction ::ᶠ leaf .entails ::ᶠ leaf .patchFirst ::ᶠ leaf .entails ::ᶠ
      leaf .index ::ᶠ leaf .termLiteral ::ᶠ leaf .typeLiteral) .nil

private def equation (index : Nat) : Forest [.termEq rootBlock
    (.eval (label moving) (.abs (label moving) (.line x)) endpoint) (.line .zero) .marked] :=
  .cons .forcedEquation (selected index) .nil

-- Project only the actual replayed equation. An altered index fails in the inner tree.
#guard (equation 0).replay.isSome
#guard !(equation 1).replay.isSome
#guard (audit (selected 0)).isSome
#guard !(audit (selected 1)).isSome

private def fixedSafe :=
  introduce (tag := fixed) (.cons .fixed (leaf .marked ::ᶠ observe) .nil) x
    (.cons .introFixedSafe (transfer x x) .nil)

private def plainIntro :=
  introduce (tag := .plain) (leaf .plain) x (leaf .introPlain)

#guard (verifyTyping fixedSafe).isSome
#guard (verifyTyping plainIntro).isSome

-- A later occurrence has its own restricted obligation, even when the
-- preceding one already succeeded.
private abbrev atOne : Tope 1 := .le .one x

private def agreements (last : IntervalExpr 1) : Forest [.agreements domain (.line x) .marked
    (.cons atZero (.line .zero) (.cons atOne (.line last) .nil))] :=
  .cons .agreementsCons
    (equal (domain.restrict atZero) x .zero ::ᶠ
      .cons .agreementsCons
        (equal (domain.restrict atOne) x last ::ᶠ leaf .agreementsNil) .nil) .nil

#guard (agreements .one).replay.isSome
#guard !(agreements .zero).replay.isSome

-- The empty list is a local obligation. Its written type still contributes
-- to the footprint, independently of any surrounding introduction.
private def high : Forest [.agreements domain .star (.universe 29) .nil] :=
  leaf .agreementsNil

#guard (inspect high).targetLevel == 30
#guard (inspect high).reserve == 31

private def markOnly : Forest [.markIntro rootBlock 1 .top moving (.line x)] :=
  .cons .introMoving (transfer x x) .nil

#guard (inspect markOnly).nodes.any fun node =>
  match node.goal with
  | .markIntro .. => node.scopes.any fun scope =>
    scope.coords == 1 && scope.seeds.isEmpty && scope.fields.variables.length == 1 &&
      scope.fields.symbols == [.line]
  | _ => false

-- Here the observation is a typed constant, so the domain of the evaluation
-- must still be checked even though the observer ignores the section value.
private abbrev constantLabel (n : Nat) : Label 0 n 1 0 :=
  .mk 1 atZero .marked .nil (.moving (.line .one))

private abbrev restrictedBlock := rootBlock.snoc (.extension (constantLabel 0))

private def constantFormation (Γ : Block 0 n) :
    Forest [.form Γ (.extension (constantLabel n))] :=
  .cons .extension
    (leaf .marked ::ᶠ leaf .typesNil ::ᶠ leaf .overlapsNil ::ᶠ
      .cons .moving (leaf .marked ::ᶠ
        line ((Γ.domain 1 atZero).snoc (.marked : TypeAt 1 n 0)) .one) .nil) .nil

private def restrictedValid : Forest [.valid restrictedBlock] :=
  .cons .snoc (leaf .empty ::ᶠ constantFormation rootBlock) .nil

private def restrictedSection :
    Forest [.typing restrictedBlock (.var (0 : Fin 1)) (.extension (constantLabel 1))] :=
  .cons (.lookup 0) restrictedValid .nil

private def observedConstant (q : ShapeTuple 0 1) :
    Forest [.safe restrictedBlock (.line .one)] :=
  let applied : Forest [.typing restrictedBlock
      (.eval (constantLabel 1) (.var (0 : Fin 1)) q) .marked] :=
    .cons .eval
      (constantFormation restrictedBlock ::ᶠ restrictedSection ::ᶠ leaf .entails ::ᶠ leaf .marked) .nil
  .cons (.safeMoving (Γ := restrictedBlock) (arity := 1) (ψ := atZero) (B := .marked) (patches := .nil)
      (observer := .line .one) (s := .var (0 : Fin 1)) (tuple := q))
    (line restrictedBlock .one ::ᶠ applied ::ᶠ restrictedSection ::ᶠ leaf .entails) .nil

#guard (observedConstant endpoint).replay.isSome
#guard !(observedConstant tuple).replay.isSome

end RzkCore.C1.Verify.IntroductionTests
