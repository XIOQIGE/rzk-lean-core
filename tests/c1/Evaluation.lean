import RzkCore.C1.Verify

namespace RzkCore.C1.Verify.Tests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev origin : Block 1 0 := .empty .top
private abbrev r : IntervalExpr 1 := .coord 0
private abbrev i : IntervalExpr 3 := .coord 1
private abbrev j : IntervalExpr 3 := .coord 2
private abbrev domainGuard : Tope 3 := .le j .zero
private abbrev patchFace : Tope 3 := .le i .zero

private abbrev familyAt (a : IntervalExpr k) : TypeAt k n 0 := .family (.line a)

private abbrev label (x : Term 3 n) : Label 1 n 2 0 :=
  .mk 2 domainGuard (familyAt i) (.cons patchFace x .nil) (.moving (.line i))

private abbrev base : Block 1 1 := origin.snoc (familyAt .zero)
private abbrev sectionLabel : Label 1 2 2 0 := label (.var (0 : Fin 2))
private abbrev context : Block 1 2 := base.snoc (.extension (label (.var (0 : Fin 1))))
private abbrev sectionVar : Term 1 2 := .var (Fin.last 1)

private def line (Γ : Block k n) (a : IntervalExpr k) :
    Forest [.typing Γ (.line a) .marked] :=
  .cons .line (leaf .marked) .nil

private def family (Γ : Block k n) (a : IntervalExpr k) : Forest [.form Γ (familyAt a)] :=
  .cons .family (line Γ a) .nil

private def patchTyping (Γ : Block 3 n) (x : Term 3 n)
    (atZero : Forest [.typing Γ x (familyAt .zero)]) :
    Forest [.typing Γ x (familyAt i)] :=
  let sameLine : Forest [.termEq Γ (.line .zero) (.line i) .marked] :=
    .cons .lineEq (line Γ .zero ::ᶠ line Γ i ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil
  let sameFamily : Forest [.typeEq Γ (familyAt .zero) (familyAt i)] :=
    .cons .familyEq (family Γ .zero ::ᶠ family Γ i ::ᶠ sameLine) .nil
  .cons .convert (atZero ::ᶠ sameFamily ::ᶠ family Γ i) .nil

private def extensionForm (Γ : Block 1 n) (x : Term 3 n)
    (atZero : Forest [.typing ((Γ.domain 2 domainGuard).restrict patchFace) x (familyAt .zero)]) :
    Forest [.form Γ (.extension (label x))] :=
  let Δ := Γ.domain 2 domainGuard
  let fiber := family Δ i
  .cons .extension
    (fiber ::ᶠ .cons .typesCons (patchTyping _ x atZero ::ᶠ leaf .typesNil) .nil ::ᶠ
      .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil ::ᶠ
      .cons .moving (fiber ::ᶠ line (Δ.snoc (familyAt i)) i) .nil) .nil

private def patchValid {Γ : Block 1 n} (valid : Forest [.valid Γ]) :
    Forest [.valid ((Γ.domain 2 domainGuard).restrict patchFace)] :=
  .cons .restrict (.cons .domain valid .nil) .nil

private def validBase : Forest [.valid base] :=
  .cons .snoc (leaf .empty ::ᶠ family origin .zero) .nil

private def validContext : Forest [.valid context] :=
  .cons .snoc (validBase ::ᶠ extensionForm base (.var (0 : Fin 1))
    (.cons (.lookup 0) (patchValid validBase) .nil)) .nil

-- The first inserted coordinate controls the fiber and the second controls admission.
private abbrev tuple (second : IntervalExpr 1) : ShapeTuple 1 2 :=
  Fin.cases r (fun _ => second)

private def application (second : IntervalExpr 1) : Forest [.valid context,
    .typing context (.eval sectionLabel sectionVar (tuple second)) (familyAt r)] :=
  let formed := extensionForm context (.var (0 : Fin 2))
    (.cons (.lookup 0) (patchValid validContext) .nil)
  let sectionType : Forest [.typing context sectionVar (.extension sectionLabel)] :=
    .cons (.lookup (Fin.last 1)) validContext .nil
  validContext ::ᶠ .cons .eval
    (formed ::ᶠ sectionType ::ᶠ leaf .entails ::ᶠ family context r) .nil

-- The open tuple is admitted in a live block and the sole patch is unforced.
#guard !(context.guard.checkEntails .bot)
#guard context.guard.checkEntails (domainGuard.subst (tuple .zero).insert)
#guard !(context.guard.checkEntails (patchFace.subst (tuple .zero).insert))
#guard (verifyTyping (application .zero)).isSome

example : CheckedTyping context (.eval sectionLabel sectionVar (tuple .zero)) (familyAt r) :=
  verifyTyping_sound (proof := application .zero) rfl

example : ∃ d, Decorated.erase d = application .zero :=
  (verifyTyping_iff_decorated _).mp rfl

-- Changing only the second tuple entry fails the domain test with the same rule,
-- the same section label and the same instantiated fiber.
#guard !(context.guard.checkEntails (domainGuard.subst (tuple .one).insert))
#guard (verifyTyping (application .one)).isNone

end RzkCore.C1.Verify.Tests
