import RzkSource.C1.FinalityIdentity

/-!
# Replaying the two endpoint insertions and consuming the type comparison
-/

namespace RzkSource.C1.FinalityPostcomposition.Identity.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (context withSection incoming constant arrow f)
local infixr:65 " ::ᶠ " => PlainHom.prepend

-- The original terms on the two patches are retained in the comparison.
private abbrev unchangedLast (u v : Nat) : TypeAt 0 4 (max u v) :=
  .extension (PlainHom.label (.pi (arrow u v 0 2)) (f 0 0)
    (.app (endo u v) (operator u v .identity) (constant u v 0 1)))

example (u v : Nat) :
    Forest [.typeEq (context u v) (D u v 0) (unchangedLast u v)] :=
  firstStep u v
example (u v : Nat) :
    Forest [.typeEq (context u v) (unchangedLast u v) (.extension (incoming u v 0 0))] :=
  lastStep u v

-- Weakening leaves the new standing section at 4, before the anonymous
-- argument at 5. Compare the actual application and the inserted result.
example (u v : Nat) :
    (D u v 2).subst (Substitution.single (.var (4 : Fin 5) : Term 0 5)) =
      .extension (specialized u v .identity) := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (_, _, rhs) := ty.consumeMData.eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

private theorem original (u v : Nat) :
    CheckedTyping (withSection u v)
      (.app (.mk (.extension (incoming u v 0 1)) (D u v 2))
        ((Tm.app (outer u v) (term u v) (operator u v .identity)).subst
          (Substitution.weakenTerm (root 0 4))) (.var (4 : Fin 5)))
      (.extension (incoming u v 0 1)) :=
  imageTyping u v

-- The first insertion alone cannot erase both applications. The
-- comparison does not change patch order or replace identity by L.
example : True := by
  have _ : Forest [.typeEq (context 0 2) (D 0 2 0) (unchangedLast 0 2)] :=
    firstStep 0 2
  fail_if_success
    have _ : Forest [.typeEq (context 0 2) (D 0 2 0) (H 0 2 0)] := firstStep 0 2
  fail_if_success
    have _ : CheckedTypeEq (withSection 0 2)
        (.extension (specialized 0 2 .expansion)) (H 0 2 1) := atPoint 0 2
  fail_if_success
    have _ : CheckedTypeEq (context 0 2) (D 0 2 0)
        (.extension (PlainHom.label (.pi (arrow 0 2 0 2)) (constant 0 2 0 1) (f 0 0))) :=
      checked 0 2
  fail_if_success
    have _ : H 0 2 1 = D 0 2 1 := rfl
  trivial

#guard (verifyTypeEq (certificate 0 0)).isSome
#guard (verifyTypeEq (certificate 0 2)).isSome
#guard (verifyTypeEq (certificate 3 1)).isSome
#guard (verifyTypeEq (FinalityComponents.validContext 0 2 ::ᶠ firstStep 0 2)).isSome
#guard (verifyTypeEq (FinalityComponents.validContext 0 2 ::ᶠ lastStep 0 2)).isSome

private def reserve (u v : Nat) :=
  let r := Footprint.inspect (certificate u v)
  (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard reserve 0 0 == (1,1,2)
#guard reserve 0 2 == (3,3,4)
#guard reserve 3 1 == (4,4,5)

#print replay
#print axioms literal
#print axioms replay
#print axioms checked
#print axioms atPoint
#print axioms imageTyping
#print axioms original
#print axioms verifyTypeEq_sound
#print axioms TypeEq.singleInsertion
#print axioms HasType.apply

end RzkSource.C1.FinalityPostcomposition.Identity.Tests
