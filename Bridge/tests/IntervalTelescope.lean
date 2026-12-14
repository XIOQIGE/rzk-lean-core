import RzkBridge.IntervalTelescope

open CategoryTheory Semantics RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.SelectedBool RzkBridge.IntervalTelescope

noncomputable section

private abbrev stack := OrdinalHierarchy.standard.{0} 3

private def observe (u v : Bool) (k : Pt ⟶ H)
    (s : Section (ordinalSplit _) (lookupTy stack)) : Bool :=
  let z := ((ordinalComprehension _).reindex (k ≫ assign stack u v) s).transport
    (lookupTy_test stack u v k)
  (((z.val ≫ read stack 0 Pt).app zeroDegree).app zeroDegree PUnit.unit)

private theorem observe_pair (u v : Bool) (k : Pt ⟶ H) :
    (observe u v k (older stack), observe u v k (newest stack)) = (u, v) := by
  unfold observe
  dsimp only
  rw [older_test, newest_test, value_read, value_read]
  rfl

example : (observe false true (right ≫ ends) (older stack),
    observe false true (right ≫ ends) (newest stack)) = (false, true) :=
  observe_pair _ _ _

example : (observe true false (left ≫ ends) (older stack),
    observe true false (left ≫ ends) (newest stack)) ≠ (false, true) := by
  rw [observe_pair]
  decide

example : (observe true true (left ≫ ends) (older stack),
    observe true true (left ≫ ends) (newest stack)) = (true, true) :=
  observe_pair _ _ _

example : older stack ≠ newest stack := by
  intro e
  have h := observe_pair false true (left ≫ ends)
  rw [e, Prod.mk.injEq] at h
  exact Bool.false_ne_true (h.1.symm.trans h.2)

example : stack.subst (ends ≫ assign stack true false) (lookupCode stack) = code stack 0 Bit :=
  lookupCode_test stack _ _ _
