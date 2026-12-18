import RzkSource.C1.SelectorSource

namespace RzkSource.C1.Selector.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

private def leftForest := Source.forest .left
private def rightForest := Source.forest .right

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
