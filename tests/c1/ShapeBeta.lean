import RzkCore.C1.Levels

/-!
# Directed β with a varying type and a restricted domain
-/

namespace RzkCore.C1.Verify.ShapeBetaTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev base : Block 0 0 := .empty .top
private abbrev ambient := base.domain 1 .top
private abbrev i : IntervalExpr 1 := .coord 0
private abbrev j : IntervalExpr 2 := .coord 1
private abbrev restrictTo (r : IntervalExpr k) : Tope k := .le r .zero
private abbrev path (r : IntervalExpr k) : TypeAt k 0 0 :=
  .identity .marked (.line r) (.line r)
private abbrev point (r : IntervalExpr k) : Term k 0 := .refl .marked (.line r)
private abbrev before : Label 0 0 1 0 := .mk 1 (restrictTo i) (path i) .nil .plain
private abbrev after : Label 1 0 1 0 := .mk 1 (restrictTo j) (path j) .nil .plain
private abbrev original := base.domain 1 (restrictTo i)
private abbrev extended := ambient.domain 1 (restrictTo j)

private def typed : Forest [.typing original (point i) (path i)] :=
  .cons .identityRefl (.cons .line (leaf .marked) .nil) .nil

private def formed : Forest [.form base (.extension before)] :=
  let bound : Forest [.typing original (.line i) .marked] := .cons .line (leaf .marked) .nil
  let B : Forest [.form original (path i)] :=
    .cons .identity (leaf .marked ::ᶠ bound ::ᶠ bound) .nil
  .cons .extension (B ::ᶠ leaf .typesNil ::ᶠ leaf .overlapsNil ::ᶠ leaf .plain) .nil

private def introduced :
    Forest [.typing base (.abs before (point i)) (.extension before)] :=
  .cons .abs (formed ::ᶠ typed ::ᶠ leaf .agreementsNil ::ᶠ leaf .introPlain) .nil

-- A fresh coordinate goes before the old one, in the guard and in
-- each of the three occurrences in the term and its type.
private def shifted :
    Forest [.typing ambient (.abs after (point j)) (.extension after)] :=
  .cons (.weakenShapes (Γ := base) (A := .extension before)
    (t := .abs before (point i)) 1 .top) introduced .nil

private def inner : Forest [.typing extended (point j) (path j)] :=
  .cons (.weakenBeforeShapes (Γ := base) (arity := 1) (ψ := restrictTo i)
    (B := path i) (t := point i) 1 .top) typed .nil

private abbrev atTuple (r : IntervalExpr 1) : Term 1 0 :=
  .eval after (.abs after (point j)) (fun _ => r)

private abbrev valid : Forest [.valid ambient] :=
  .cons (.domain (Γ := base) (arity := 1) (ψ := .top)) (leaf .empty) .nil

private def certificate (r : IntervalExpr 1) :
    Forest [.valid ambient, .termEq ambient (atTuple r) (point r) (path r)] :=
  valid ::ᶠ .cons (.shapeBeta (Γ := ambient) (arity := 1) (ψ := restrictTo j) (B := path j)
    (patches := .nil) (tag := .plain) (body := point j) (fun _ => r))
    (shifted ::ᶠ inner ::ᶠ valid ::ᶠ leaf .entails) .nil

#guard (verifyTyping (valid ::ᶠ shifted)).isSome
private def domainValid : Forest [.valid extended] :=
  .cons (.domain (Γ := ambient) (arity := 1) (ψ := restrictTo j)) valid .nil

#guard (verifyTyping (domainValid ::ᶠ inner)).isSome
#guard (verifyTermEq (certificate .zero)).isSome
#guard (verifyTermEq (certificate .one)).isNone
#guard (verifyTermEq (certificate i)).isNone
#guard !ambient.guard.checkEntails (restrictTo i)
#guard !ambient.guard.checkEntails .bot
#guard !extended.guard.checkEntails .bot
#guard extended.guard.checkEntails (restrictTo j)
#guard !extended.guard.checkEntails (restrictTo (.coord 0))

private theorem exampleChecked :
    CheckedTermEq ambient (atTuple .zero) (point .zero) (path .zero) :=
  verifyTermEq_sound (proof := certificate .zero) (by decide +kernel)

-- Vary exactly one slot at a time before instantiating j. In particular,
-- taking the diagonal afterwards would conceal a captured coordinate.
example : True := by
  have _ : Forest [.typing extended (point j) (path j)] := inner
  fail_if_success
    have _ : Forest [.typing extended (point (.coord 0)) (path j)] := inner
  fail_if_success
    have _ : Forest [.typing extended (point j) (path (.coord 0))] := inner
  fail_if_success
    have _ : Forest [.typing (ambient.domain 1 (restrictTo (.coord 0)))
        (point j) (path j)] := inner
  fail_if_success
    have _ : Forest [.valid ambient,
        .termEq ambient (atTuple i) (point .zero) (path .zero)] := certificate .zero
  fail_if_success
    have _ : Forest [.valid ambient,
        .termEq ambient (atTuple .zero) (point .zero) (path i)] := certificate .zero
  fail_if_success
    have _ : atTuple .zero = Tm.eval
        (.mk 1 (restrictTo j) (path j) .nil (.moving (.line j)))
        (.abs after (point j)) (fun _ => .zero) := rfl
  trivial

-- The same point and guard do not turn a variable into an introduction.
private abbrev withVar := ambient.snoc (.extension after)
private abbrev lifted : Label 1 1 1 0 :=
  .mk 1 (restrictTo j) (.identity .marked (.line j) (.line j)) .nil .plain

example : True := by
  let r : ShapeTuple 1 1 := fun _ => .zero
  let t : Term 2 1 := .refl .marked (.line j)
  let A : TypeAt 1 1 0 := .identity .marked (.line .zero) (.line .zero)
  let β := Rule.shapeBeta (Γ := withVar) (arity := 1) (ψ := restrictTo j)
    (B := .identity .marked (.line j) (.line j)) (body := t)
    (patches := .nil) (tag := .plain) r
  have _ : Rule _ (.termEq withVar (.eval lifted (.abs lifted t) r)
      (.refl .marked (.line .zero)) A) := β
  fail_if_success
    have _ : Rule _ (.termEq withVar (.eval lifted (.var (0 : Fin 1)) r)
        (.refl .marked (.line .zero)) A) := β
  trivial

#print axioms HasType.weakenBeforeShapes
#print axioms TermEq.computeAbs
#print axioms Rule.sound
#print axioms verifyTermEq_sound
#print axioms exampleChecked

end RzkCore.C1.Verify.ShapeBetaTests
