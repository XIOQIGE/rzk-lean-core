import RzkBridge.IntervalRestriction

open CategoryTheory Semantics RzkBridge
open RzkBridge.HorizontalEnds RzkBridge.IntervalTelescope RzkBridge.IntervalRestriction

noncomputable section

private abbrev stack := OrdinalHierarchy.standard.{0} 3

example : Assigned stack false false := diagonal stack false
example : Assigned stack true true := diagonal stack true

example : IsEmpty (Assigned stack false true) :=
  ⟨fun z => Bool.false_ne_true ((assigned_iff stack _ _).mp ⟨z⟩)⟩

example : IsEmpty (Assigned stack true false) :=
  ⟨fun z => Bool.false_ne_true ((assigned_iff stack _ _).mp ⟨z⟩).symm⟩

example : IsEmpty (Section (ordinalSplit _) (interpreted stack)) := no_section stack

example (b : Bool) :
    (IntervalRestriction.compare stack b b (diagonal stack b)).val.val ≫
      SelectedBool.read stack 0 H = SelectedBool.color H b := by
  rw [diagonal_value, SelectedBool.value_read]

example (u v : Bool) :
    stack.subst (assign stack u v) (name stack) = DecodedInterval.restrictedCode stack u v :=
  name_assign stack u v

example : stack.subst (assign stack false true) (name stack) ≠ SelectedBool.code stack 0 H := by
  intro e
  have h := (stack.decode_subst (assign stack false true) (name stack)).symm.trans
    (congrArg (stack.decode 0) e)
  exact Bool.false_ne_true ((assigned_iff stack false true).mp
    ⟨(SelectedBool.value stack 0 H false).transport h.symm⟩)
