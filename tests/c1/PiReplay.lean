import RzkCore.C1.Footprint

namespace RzkCore.C1.Verify.PiReplayTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev Γ : Block 0 0 := .empty .top
private abbrev unitBinder : Binder IntervalExpr Tope (root 0 0) 0 0 := .mk .unit .unit

private def unitTyping (block : Block k n) : Forest [.typing block .star .unit] :=
  .cons .star (leaf .unit) .nil

private def unitProduct : Forest [.form Γ (.pi unitBinder)] :=
  .cons .pi (leaf .unit ::ᶠ leaf .unit) .nil

private def constant : Forest [.typing Γ (.lam unitBinder .star) (.pi unitBinder)] :=
  .cons .lam (unitProduct ::ᶠ unitTyping (Γ.snoc .unit)) .nil

private def unitApply : Forest [.valid Γ, .typing Γ (.app unitBinder (.lam unitBinder .star) .star) .unit] :=
  leaf .empty ::ᶠ .cons .app (leaf .empty ::ᶠ constant ::ᶠ unitTyping Γ) .nil

private def unitBeta : Forest [.valid Γ, .termEq Γ (.app unitBinder (.lam unitBinder .star) .star)
    .star .unit] :=
  leaf .empty ::ᶠ .cons .piBeta
    (unitProduct ::ᶠ unitTyping (Γ.snoc .unit) ::ᶠ leaf .empty ::ᶠ unitTyping Γ) .nil

#guard (verifyTyping (leaf .empty ::ᶠ constant)).isSome
#guard (verifyTyping unitApply).isSome
#guard (verifyTermEq unitBeta).isSome

private abbrev x : Term 0 1 := .var (Fin.last 0)
private abbrev binder : Binder IntervalExpr Tope (root 0 0) 0 0 :=
  .mk .marked (.identity .marked x x)
private abbrev identityBody : Term 0 1 := .refl .marked x
private abbrev abstraction : Term 0 0 := .lam binder identityBody

private def xTyping : Forest [.typing (Γ.snoc .marked) x .marked] :=
  .cons (.lookup (Fin.last 0)) (.cons .snoc (leaf .empty ::ᶠ leaf .marked) .nil) .nil

private def dependentProduct : Forest [.form Γ (.pi binder)] :=
  .cons .pi (leaf .marked ::ᶠ .cons .identity (leaf .marked ::ᶠ xTyping ::ᶠ xTyping) .nil) .nil

private def reflBody : Forest [.typing (Γ.snoc .marked) identityBody (.identity .marked x x)] :=
  .cons .identityRefl xTyping .nil

private def dependentLambda : Forest [.valid Γ, .typing Γ abstraction (.pi binder)] :=
  leaf .empty ::ᶠ .cons .lam (dependentProduct ::ᶠ reflBody) .nil

private def lineTyping (r : IntervalExpr 0) : Forest [.typing Γ (.line r) .marked] :=
  .cons .line (leaf .marked) .nil

private def dependentBeta (r : IntervalExpr 0) : Forest [.valid Γ,
    .termEq Γ (.app binder abstraction (.line r)) (.refl .marked (.line r))
      (.identity .marked (.line r) (.line r))] :=
  leaf .empty ::ᶠ .cons .piBeta
    (dependentProduct ::ᶠ reflBody ::ᶠ leaf .empty ::ᶠ lineTyping r) .nil

#guard (verifyTermEq (dependentBeta .zero)).isSome
#guard (verifyTermEq (dependentBeta .one)).isSome
#guard (verifyTyping dependentLambda).isSome

private def declarationAt (report : Footprint.Report) (address : Footprint.Address) :
    Option Footprint.DeclarationOrigin :=
  (report.nodes.find? (fun node => node.address == address)).bind fun node =>
    report.declarationOrigin node 0

private def betaReport := Footprint.inspect (dependentBeta .one)
private def lambdaReport := Footprint.inspect dependentLambda

-- The product formation and body trees each open their own binder scope.
-- A sibling argument retains the original empty scope.
#guard declarationAt betaReport [1, 0, 1, 1] == some (.root [1, 0, 1] 0)
#guard declarationAt betaReport [1, 1, 0] == some (.root [1, 1] 0)
#guard declarationAt betaReport [1, 3] == none
#guard declarationAt lambdaReport [1, 1, 0] == some (.root [1, 1] 0)
#guard betaReport.openSupport.contains (.root [1, 1] 0)

example : CheckedTermEq Γ (.app binder abstraction (.line .one)) (.refl .marked (.line .one))
    (.identity .marked (.line .one) (.line .one)) :=
  verifyTermEq_sound (proof := dependentBeta .one) rfl

-- The same constant body is typable in the empty block. Its certificate
-- cannot stand in for the body premise under the product binder.
example : True := by
  fail_if_success
    have _ : Forest [.typing Γ (.lam unitBinder .star) (.pi unitBinder)] :=
      .cons .lam (unitProduct ::ᶠ unitTyping Γ) .nil
  trivial

-- The one argument cannot fill the beta forest when both stated right
-- endpoint and common type retain the earlier zero substitution.
example : True := by
  fail_if_success
    have _ : Forest [.valid Γ, .termEq Γ (.app binder abstraction (.line .one))
        (.refl .marked (.line .zero)) (.identity .marked (.line .zero) (.line .zero))] :=
      leaf .empty ::ᶠ .cons .piBeta
        (dependentProduct ::ᶠ reflBody ::ᶠ leaf .empty ::ᶠ lineTyping .one) .nil
  trivial

#print axioms Rule.sound
#print axioms TermEq.computeLam
#print axioms verifyTyping_sound
#print axioms verifyTermEq_sound

end RzkCore.C1.Verify.PiReplayTests
