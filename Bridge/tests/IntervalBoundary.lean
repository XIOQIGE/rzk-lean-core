import RzkBridge.IntervalBoundary

open CategoryTheory Semantics RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.DecodedInterval RzkBridge.IntervalBoundary

noncomputable section

private abbrev stack := OrdinalHierarchy.standard.{0} 3

private def observe (u v : Bool) (k : Pt ⟶ Bit) : Bool :=
  let b := (recOr stack).pull (face_assign stack u v) (ambientSquare stack u v)
  ((((k ≫ b.val) ≫ SelectedBool.read stack 0 H).app zeroDegree).app zeroDegree PUnit.unit)

private theorem read_pair (u v : Bool) :
    (observe u v left, observe u v right) = (u, v) := by
  unfold observe
  dsimp only
  rw [recOr_assign, boundary_left, boundary_right,
    Category.assoc (left ≫ ends), Category.assoc (right ≫ ends),
    SelectedBool.value_read, SelectedBool.value_read, SelectedBool.color_comp,
    SelectedBool.color_comp]
  rfl

example : (observe false true left, observe false true right) = (false, true) :=
  read_pair _ _

example : (observe true false left, observe true false right) = (true, false) :=
  read_pair _ _

example : (observe false false left, observe false false right) = (false, false) :=
  read_pair _ _

example : (observe false true left, observe false true right) ≠ (true, false) := by
  rw [read_pair]
  decide
