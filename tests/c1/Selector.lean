import RzkSource.C1.Selector

namespace RzkSource.C1.Selector.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev Γ₁ := empty.snoc (.universe 0)
private abbrev Γ₂ := Γ₁.snoc (decoded 0)
private abbrev Γ₃ := Γ₂.snoc (decoded 1)

private def valid₁ : Forest [.valid Γ₁] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def el₁ : Forest [.form Γ₁ (decoded 0)] :=
  .cons .elForm (.cons (.lookup 0) valid₁ .nil) .nil

private def valid₂ : Forest [.valid Γ₂] :=
  .cons .snoc (valid₁ ::ᶠ el₁) .nil

private def el₂ : Forest [.form Γ₂ (decoded 1)] :=
  .cons .elForm (.cons (.lookup 0) valid₂ .nil) .nil

private def valid₃ : Forest [.valid Γ₃] :=
  .cons .snoc (valid₂ ::ᶠ el₂) .nil

private def el₃ : Forest [.form Γ₃ (decoded 2)] :=
  .cons .elForm (.cons (.lookup 0) valid₃ .nil) .nil

private def replay {body : Term 0 3}
    (typed : Forest [.typing Γ₃ body (decoded 2)]) :
    Forest [.valid empty, .typing empty (close body) selectorType] :=
  let py : Forest [.form Γ₂ (.pi yBinder)] := .cons .pi (el₂ ::ᶠ el₃) .nil
  let px : Forest [.form Γ₁ (.pi xBinder)] := .cons .pi (el₁ ::ᶠ py) .nil
  let pa : Forest [.form empty selectorType] := .cons .pi (leaf .universeForm ::ᶠ px) .nil
  let ly : Forest [.typing Γ₂ (.lam yBinder body) (.pi yBinder)] :=
    .cons .lam (py ::ᶠ typed) .nil
  leaf .empty ::ᶠ .cons .lam (pa ::ᶠ .cons .lam (px ::ᶠ ly) .nil) .nil

-- The earlier x is looked up under y. Both lookups have the same weakened type.
private def leftForest := replay (body := .var (1 : Fin 3)) (.cons (.lookup 1) valid₃ .nil)
private def rightForest := replay (body := .var (2 : Fin 3)) (.cons (.lookup 2) valid₃ .nil)

#guard (verifyTyping leftForest).isSome
#guard (verifyTyping rightForest).isSome

private theorem left : Checked (close (.var (1 : Fin 3))) .left :=
  ⟨verifyTyping_sound (proof := leftForest) rfl, .left⟩

private theorem right : Checked (close (.var (2 : Fin 3))) .right :=
  ⟨verifyTyping_sound (proof := rightForest) rfl, .right⟩

private def codes : Codes := ⟨Bool, fun b => if b then Bool else Nat⟩

private def pick (x y : Bool) : Bool := left.denote codes true x y
private def swapped (x y : Bool) : Bool := right.denote codes true x y

private theorem pick_eq (x y : Bool) : pick x y = x :=
  left.denote_eq codes true x y

private theorem swapped_eq (x y : Bool) : swapped x y = y :=
  right.denote_eq codes true x y

example (x y : Nat) : right.denote codes false x y = y :=
  right.denote_eq codes false x y

#guard pick true false
#guard !swapped true false

-- A valid replay at the common type cannot transfer the old projection claim.
example : ¬ Selects (close (.var (2 : Fin 3))) .left := by
  intro h
  cases h

example : ¬ Selects (close (.var (0 : Fin 3))) side := by
  intro h
  cases h

-- Keeping x at position 1 while changing y's domain also leaves the fragment.
example : ¬ Selects
    (.lam codeBinder (.lam xBinder (.lam (.mk .unit (decoded 2)) (.var (1 : Fin 3))))) .left := by
  intro h
  cases h

example : ¬ (∀ x y, swapped x y = x) := by
  intro old
  have bad := old true false
  rw [swapped_eq] at bad
  contradiction

#print axioms Checked.denote_eq
#print axioms pick_eq
#print axioms swapped_eq

end RzkSource.C1.Selector.Tests
