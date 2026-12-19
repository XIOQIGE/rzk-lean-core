import RzkSource.C1.FinalityBeta

/-!
# Compare the actual component before and after diagonal substitution
-/

namespace RzkSource.C1.FinalityBeta.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (incoming component argument sectionVar body tuple arrow b f)
open FinalityTranspose (operatorType)

private abbrev expected (u v : Nat) : Label 1 6 1 v :=
  .mk 1 .top (.el v (.var (1 : Fin 6)))
    (.cons (.le (.coord (1 : Fin 2)) .zero)
      (.app (arrow u v 2 4) (.var (3 : Fin 6)) (.var (5 : Fin 6)))
      (.cons (.le .one (.coord (1 : Fin 2))) (.var (2 : Fin 6)) .nil)) .plain

private abbrev underJ (u v : Nat) (r : IntervalExpr 2) : Term 2 6 :=
  .app (arrow u v 2 4) (.eval (incoming u v 2 2) (.var (4 : Fin 6)) (fun _ => r))
    (.var (5 : Fin 6))

-- The body called at j has two possible coordinates. Compare them
-- before applying j ↦ i because the diagonal makes both agree.
example (u v : Nat) : label u v = expected u v := rfl
example (u v : Nat) : inside u v = underJ u v (.coord 1) := rfl
example (u v : Nat) : instanceTerm (underJ u v (.coord 1)) tuple = body u v := rfl
example (u v : Nat) : instanceTerm (underJ u v (.coord 0)) tuple = body u v := rfl

example (u v : Nat) :
    CheckedTermEq (atArg u v)
      (.eval (expected u v) (.abs (expected u v) (underJ u v (.coord 1))) tuple)
      (.app (arrow u v 1 4)
        (.eval (incoming u v 1 2) (.var (4 : Fin 6)) tuple) (.var (5 : Fin 6)))
      (.el v (.var (1 : Fin 6))) := pointChecked u v

example (u v : Nat) :
    CheckedTermEq (interval u v)
      (.lam (arrow u v 1 3)
        (.eval (expected u v) (.abs (expected u v) (underJ u v (.coord 1))) tuple))
      (.app (operatorType u v 1)
        (.lam (operatorType u v 1)
          (.lam (arrow u v 1 4)
            (.app (arrow u v 1 5) (.var (5 : Fin 7)) (.var (6 : Fin 7)))))
        (.eval (incoming u v 1 1) (.var (4 : Fin 5)) (fun _ => .coord (0 : Fin 1))))
      (.pi (arrow u v 1 3)) := checked u v

private abbrev forged (r : IntervalExpr 2) (s : IntervalExpr 1) : Term 1 6 :=
  .eval (expected 0 2) (.abs (expected 0 2) (underJ 0 2 r)) (fun _ => s)

example : True := by
  have _ : redex 0 2 = forged (.coord 1) (.coord 0) := rfl
  fail_if_success
    have _ : redex 0 2 = forged (.coord 0) (.coord 0) := rfl
  fail_if_success
    have _ : redex 0 2 = forged (.coord 1) .zero := rfl
  fail_if_success
    have _ : inside 0 2 =
        Tm.app (arrow 0 2 2 4)
          (.eval (incoming 0 2 2 2) (sectionVar 2) (fun _ => .coord 1)) (f 2 2) := rfl
  fail_if_success
    have _ : right 0 2 = expanded 0 2 := rfl
  fail_if_success
    have _ : right 0 2 = atI 0 2 := rfl
  fail_if_success
    have _ : CheckedTermEq (interval 0 2) (left 0 2) (atI 0 2) (.pi (arrow 0 2 1 3)) :=
      checked 0 2
  trivial

#guard !(interval 0 2).guard.checkEntails (.or (PlainHom.zeroFace 0) (PlainHom.oneFace 0))
#guard !(atArg 0 2).guard.checkEntails (PlainHom.zeroFace 0)
#guard !(atArg 0 2).guard.checkEntails (PlainHom.oneFace 0)
#guard (verifyTermEq (pointCertificate 0 0 0 1)).isSome
#guard (verifyTermEq (pointCertificate 0 2 0 1)).isSome
#guard (verifyTermEq (pointCertificate 3 1 0 1)).isSome
#guard (verifyTermEq (pointCertificate 0 2 1 1)).isNone
#guard (verifyTermEq (pointCertificate 0 2 0 0)).isNone
#guard (verifyTermEq (certificate 0 0 0 1)).isSome
#guard (verifyTermEq (certificate 0 2 0 1)).isSome
#guard (verifyTermEq (certificate 3 1 0 1)).isSome
#guard (verifyTermEq (certificate 0 2 1 1)).isNone
#guard (verifyTermEq (certificate 0 2 0 0)).isNone
#guard (verifyTermEq (certificate 0 2 0 2)).isNone

private def reserve (p : Forest gs) :=
  let r := Footprint.inspect p
  (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard reserve (pointCertificate 0 0 0 1) == (1,1,2)
#guard reserve (pointCertificate 0 2 0 1) == (3,3,4)
#guard reserve (pointCertificate 3 1 0 1) == (4,4,5)
#guard reserve (certificate 0 0 0 1) == (1,1,2)
#guard reserve (certificate 0 2 0 1) == (3,3,4)
#guard reserve (certificate 3 1 0 1) == (4,4,5)

private theorem stale :
    ¬ ∃ d : Decorated (pointGoals 0 0), d.erase = pointCertificate 0 0 1 1 := by
  rw [← verifyTermEq_iff_decorated]
  decide +kernel

#print pointReplay
#print replay
#print axioms argDomain
#print axioms originalSection
#print axioms pointReplay
#print axioms pointChecked
#print axioms replay
#print axioms checked
#print axioms stale
#print axioms verifyTermEq_sound
#print axioms Levels.fits_of_height

end RzkSource.C1.FinalityBeta.Tests
