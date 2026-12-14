import RzkBridge.IntervalObstruction

open RzkCore Semantics RzkBridge
open RzkBridge.HorizontalEnds RzkBridge.IntervalObstruction

noncomputable section

private abbrev K := OrdinalHierarchy.standard.{0} 3

example : Derivable Verify.limits (.isType Γ T .zero) := formed

example : (telescope K).depth = 3 := depth K

example : readAt K false true 2 = some ⟨(K.family 0).U H, SelectedBool.code K 0 H⟩ :=
  readAt_A K false true

example : readAt K false true 1 = some ⟨DecodedInterval.ambient K, SelectedBool.value K 0 H false⟩ :=
  readAt_x K false true

example : readAt K false true 0 = some ⟨DecodedInterval.ambient K, SelectedBool.value K 0 H true⟩ :=
  readAt_y K false true

example : readAt K false true 3 = none := by
  unfold readAt
  rw [lookup_missing]
  rfl

example (u : Bool) : IntervalRestriction.Assigned K u u := IntervalRestriction.diagonal K u

example : IsEmpty (IntervalRestriction.Assigned K false true) :=
  ⟨fun z => Bool.false_ne_true ((IntervalRestriction.assigned_iff K false true).mp ⟨z⟩)⟩

example : IsEmpty (Section (ordinalSplit _) (selected K).2) := IntervalRestriction.no_section K
