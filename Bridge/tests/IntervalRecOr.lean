import RzkBridge.IntervalRecOr

open CategoryTheory RzkCore RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.IntervalBoundary RzkBridge.IntervalRecOr

noncomputable section

private abbrev K := OrdinalHierarchy.standard.{0} 3

private def readZero (e : Expr) : Option Bool :=
  (assigned K false true e).map fun a =>
    ((((left ≫ a.val) ≫ SelectedBool.read K 0 H).app zeroDegree).app zeroDegree PUnit.unit)

example : readZero IntervalObstruction.b = some false := by
  rw [readZero, assigned_original, Option.map_some, DecodedInterval.boundary_left,
    Category.assoc (left ≫ ends), SelectedBool.value_read, SelectedBool.color_comp]
  rfl

example : readZero (branches 0 1) = some true := by
  rw [readZero, assigned_swapped, Option.map_some, DecodedInterval.boundary_left,
    Category.assoc (left ≫ ends), SelectedBool.value_read, SelectedBool.color_comp]
  rfl

example : evaluate K (branches 0 0) =
    some (combine K (IntervalTelescope.newest K) (IntervalTelescope.newest K)) :=
  evaluate_of_lookup K _ _ (element_zero K) (element_zero K)

example : evaluate K (branches 2 0) = none := by
  simp [branches, evaluate, element_out K (le_refl 2)]

example : evaluate K (branches 1 3) = none := by
  simp [branches, evaluate, element_one, element_out K (by decide : 2 ≤ 3)]

example : evaluate K (.recOr IntervalObstruction.right (.var 1)
    IntervalObstruction.left (.var 0)) = none := by
  rw [evaluate, ite_eq_right (by decide)]

example : evaluate K (.recOr IntervalObstruction.left .unit
    IntervalObstruction.right (.var 0)) = none := rfl

-- The test hits both components. Restrict it along either vertex.
example (k : Pt ⟶ Bit) :
    test K IntervalObstruction.b (k ≫ onFace K false true) =
      (test K IntervalObstruction.b (onFace K false true)).map (k ≫ ·) :=
  natural K _ _ _

example : onFace K false true ≫ vertex K = 𝟙 Bit := onFace_vertex K false true
