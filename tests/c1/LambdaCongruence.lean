import RzkCore.C1.Levels

/-!
# Dependent abstraction congruence

In A : U u compare λ x. down (up (refl x)) with λ x. refl x
at Π x : El A, Id (El A) x x. Then replace A by a closed code.
-/

namespace RzkCore.C1.LambdaCongruence

open Judgment Verify

private def leaf (r : Rule [] g) : Forest [g] := .cons r .nil .nil

private def prepend : Forest [g] → Forest gs → Forest (g :: gs)
  | .cons r cs .nil, rest => .cons r cs rest

local infixr:65 " ::ᶠ " => prepend

private abbrev rootBlock : Block 0 0 := Block.empty .top
private abbrev Γ (u : Nat) := rootBlock.snoc (.universe u)
private abbrev A (u : Nat) : TypeAt 0 1 u := .el u (.var (0 : Fin 1))
private abbrev Δ (u : Nat) := (Γ u).snoc (A u)
private abbrev lifted (u : Nat) : TypeAt 0 2 u := .el u (.var (0 : Fin 2))
private abbrev x : Term 0 2 := .var (1 : Fin 2)
private abbrev B (u : Nat) : TypeAt 0 2 u := .identity (lifted u) x x
private abbrev label (u : Nat) : Binder IntervalExpr Tope (root 0 1) u u :=
  .mk (A u) (B u)
private abbrev point (u : Nat) : Term 0 2 := .refl (lifted u) x
private abbrev roundTrip (u : Nat) : Term 0 2 := .down (B u) (.up (B u) (point u))
private abbrev lhs (u : Nat) : Term 0 1 := .lam (label u) (roundTrip u)
private abbrev rhs (u : Nat) : Term 0 1 := .lam (label u) (point u)

private def valid (u : Nat) : Forest [.valid (Γ u)] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def formA (u : Nat) : Forest [.form (Γ u) (A u)] :=
  .cons .elForm (.cons (.lookup 0) (valid u) .nil) .nil

private def extended (u : Nat) : Forest [.valid (Δ u)] :=
  .cons .snoc (valid u ::ᶠ formA u) .nil

private def variableTyping (u : Nat) : Forest [.typing (Δ u) x (lifted u)] :=
  .cons (.lookup 1) (extended u) .nil

private def formB (u : Nat) : Forest [.form (Δ u) (B u)] :=
  let h : Forest [.form (Δ u) (lifted u)] :=
    .cons .elForm (.cons (.lookup 0) (extended u) .nil) .nil
  .cons .identity (h ::ᶠ variableTyping u ::ᶠ variableTyping u) .nil

private def productForm (u : Nat) : Forest [.form (Γ u) (.pi (label u))] :=
  .cons .pi (formA u ::ᶠ formB u) .nil

private def bodyEq (u : Nat) (bad : Bool) :
    Forest [.termEq (Δ u) (roundTrip u) (point u) (B u)] :=
  let h : Forest [.typing (Δ u) (point u) (B u)] := .cons .identityRefl (variableTyping u) .nil
  let liftB : Forest [.form (Δ u) (.lift (B u))] := .cons .liftForm (formB u) .nil
  if bad then
    let other : Forest [.typing (Δ u) (roundTrip u) (B u)] :=
      .cons .down (formB u ::ᶠ .cons .up (liftB ::ᶠ h) .nil) .nil
    .cons .falseTermEq (other ::ᶠ h ::ᶠ leaf .entails) .nil
  else
    .cons .downUp (liftB ::ᶠ h) .nil

private def comparison (u : Nat) (bad : Bool) :
    Forest [.termEq (Γ u) (lhs u) (rhs u) (.pi (label u))] :=
  .cons .lamEq (productForm u ::ᶠ bodyEq u bad) .nil

private def proof (u : Nat) (bad : Bool) := valid u ::ᶠ comparison u bad
private def backwards (u : Nat) (bad : Bool) :=
  valid u ::ᶠ .cons .symmTerm (comparison u bad) .nil

#guard (verifyTermEq (proof 0 false)).isSome
#guard (verifyTermEq (backwards 3 false)).isSome
#guard (verifyTermEq (proof 3 true)).isNone
#guard (verifyTermEq (backwards 0 true)).isNone

-- The body under lamEq and the codomain under pi bind at different addresses.
private def report := Footprint.inspect (proof 2 false)
#guard report.openSupport.contains (.root [1, 1] 1)
#guard report.openSupport.contains (.root [1, 0, 1] 1)
#guard report.openSupport.contains (.root [1] 0)
#guard !report.openSupport.contains (.root [1] 1)
#guard report.proofLevel == 3
#guard Levels.requiredHeight report == 4

private theorem checked : CheckedTermEq (Γ 0) (lhs 0) (rhs 0) (.pi (label 0)) :=
  verifyTermEq_sound (proof := proof 0 false) (by decide +kernel)

private abbrev U : TypeAt 0 0 0 := .el 0 (.quote .unit)
private abbrev V : TypeAt 0 1 0 := .el 0 (.quote .unit)
private abbrev I : TypeAt 0 1 0 := .identity V (.var (0 : Fin 1)) (.var (0 : Fin 1))
private abbrev r : Term 0 1 := .refl V (.var (0 : Fin 1))

/-- A disappears, and x becomes position 0 in both bodies and their annotations. -/
private theorem specialized :
    CheckedTermEq rootBlock (.lam (.mk U I) (.down I (.up I r))) (.lam (.mk U I) r)
      (.pi (.mk U I)) :=
  checked.subst (TypedMap.single (Γ := rootBlock) .empty (.quote .unit .universe))

-- A different codomain annotation cannot be attached to the indexed tree.
example : True := by
  fail_if_success
    have _ : Forest [.termEq (Γ 0) (lhs 0) (rhs 0) (.pi (.mk (A 0) (lifted 0)))] :=
      comparison 0 false
  trivial

#print axioms checked
#print axioms specialized
#print axioms TermEq.abstractCongr
#print axioms TermEq.subst
#print axioms Rule.sound
#print axioms verifyTermEq_sound

end RzkCore.C1.LambdaCongruence
