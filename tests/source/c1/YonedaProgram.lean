import RzkSource.C1.YonedaCheck

/-!
# Literal targets before and after the two ordinary applications
-/

namespace RzkSource.C1.Yoneda.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open YonedaEvaluation (base withMap familyBinder value)

-- Spell the ordered patches independently of PlainHom.label.
private abbrev code (u : Nat) (x y : Fin 3) : Term 0 3 :=
  .quote (.extension (.mk 1 .top (.el u (.var (0 : Fin 3)))
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.var x)
      (.cons (.le .one (.coord (0 : Fin 1))) (.var y) .nil)) .plain))

private abbrev point (u : Nat) : Term 0 2 :=
  .abs (.mk 1 .top (.el u (.var (0 : Fin 2)))
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.var (1 : Fin 2))
      (.cons (.le .one (.coord (0 : Fin 1))) (.var (1 : Fin 2)) .nil)) .plain)
    (.var (1 : Fin 2))

example (u : Nat) : homBody u 0 = code u 1 2 := rfl
example (u : Nat) : idBody u 0 = point u := rfl
example (u : Nat) : (homTerm u 0).subst (weakenTo 2) = homTerm u 2 := rfl
example (u : Nat) : (homTerm u 0).subst (weakenTo 4) = homTerm u 4 := rfl

-- A weakened closed id-hom is applied to A, then to a. The result
-- type after both applications of φ still decodes the variable family.
private abbrev named (u : Nat) : Term 0 4 :=
  .app (idAfterA u 2)
    (.app (idA u 4) ((idTerm u 0).subst (weakenTo 4)) (.var (0 : Fin 4)))
    (.var (1 : Fin 4))

private abbrev written (u v : Nat) : Term 0 4 :=
  .app (YonedaEvaluation.atBase u v)
    (.app (YonedaEvaluation.transform u v 1) (.var (3 : Fin 4)) (.var (1 : Fin 4))) (named u)

private abbrev ca (u v : Nat) : TypeAt 0 4 v :=
  .el v (.app (familyBinder u v 3) (.var (2 : Fin 4)) (.var (1 : Fin 4)))

example (u v : Nat) :
    (value u v 2 (base 0 3)).subst (Substitution.single (named u)) = ca u v := rfl

private theorem actual (u v : Nat) : CheckedTyping (withMap u v) (written u v) (ca u v) :=
  (correct u v).result

example (u v : Nat) : CheckedTermEq empty (evid u v) (expanded u v) (closedType u v) :=
  verifyTermEq_sound (declarationReplay u v)

-- Reversing x and y can only be detected before the diagonal. The
-- original β evidence also fails if z is silently replaced by a.
example : True := by
  have _ : CheckedTermEq (pair 1) (homCall 1 2 (base 0 1) (.var (2 : Fin 3)))
      (code 1 1 2) (.universe 1) := reduces 1
  fail_if_success
    have _ : CheckedTermEq (pair 1) (homCall 1 2 (base 0 1) (.var (2 : Fin 3)))
        (code 1 2 1) (.universe 1) := reduces 1
  fail_if_success
    have _ : HomReduces (beforeSpecialization 0 1) 0 (.var (3 : Fin 4)) (base 0 2) :=
      homAtZ 0 1
  fail_if_success
    have _ : HomReduces (beforeSpecialization 0 1) 0 (base 0 2) (base 0 2) :=
      homAtZ 0 1
  trivial

-- El of the named code, the decoded expansion and the extension
-- are distinct annotations. Both conversions are required.
example : True := by
  have _ : CheckedTyping (pointed 1) (point 1) (.el 1 (homCall 1 1 (base 0 0) (base 0 0))) :=
    idWritten 1
  fail_if_success
    have _ : Forest [.typing (pointed 1) (point 1)
        (.el 1 (homCall 1 1 (base 0 0) (base 0 0)))] := identityBody 1
  fail_if_success
    have _ : Forest [.typing (pointed 1) (point 1) (.extension (idLabel 1 0))] :=
      identityBody 1
  fail_if_success
    have _ : CheckedTermEq (withMap 0 2) (YonedaEvaluation.identity 0)
        (YonedaEvaluation.identity 0) (YonedaEvaluation.decoded 0 1 (base 0 2)) :=
      callChecked 0 2
  fail_if_success
    have _ : CheckedTyping (withMap 0 2) (written 0 2) (ca 0 0) := actual 0 2
  trivial

private def heights (u v : Nat) :=
  (Source.reports u v).map fun r => (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard !(PlainHom.start (pair 0)).guard.checkEntails .bot
#guard !(PlainHom.finish (pair 0)).guard.checkEntails .bot
#guard (PlainHom.overlap (pair 0)).guard.checkEntails .bot
#guard replay 0 0
#guard replay 0 2
#guard replay 2 0
#guard levelOf (value 0 0 1 (base 0 2)) == 0
#guard levelOf (closedType 0 0) == 1
#guard levelOf (closedType 0 2) == 3
#guard levelOf (closedType 2 0) == 3
#guard heights 0 0 == List.replicate 9 (1,1,2)
#guard heights 0 2 == List.replicate 4 (1,1,2) ++ List.replicate 5 (3,3,4)
#guard heights 2 0 == List.replicate 9 (3,3,4)
#guard Source.fits 2
#guard !Source.fits 1

#print homReplay
#print declarationReplay
#print axioms interval
#print axioms initialFace
#print axioms terminalFace
#print axioms reduces
#print axioms idWritten
#print axioms zDecoding
#print axioms aDecoding
#print axioms callChecked
#print axioms bodyReplay
#print axioms declarationReplay
#print axioms replay_ok
#print axioms correct
#print axioms actual
#print axioms levels
#print axioms verifyTyping_sound
#print axioms verifyTermEq_sound
#print axioms Levels.fits_of_height

end RzkSource.C1.Yoneda.Tests
