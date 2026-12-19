import RzkSource.C1.FinalityEvaluation
import RzkSource.C1.FinalityPostcomposition

/-!
# The unreduced applications at free i
-/

namespace RzkSource.C1.FinalityEvaluation.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (incoming inner term dom cod component tuple arrow b f argument)
open FinalityBeta (label atArg interval)

-- Spell out both ordinary application annotations before shape weakening.
private abbrev firstAt (u v : Nat) (i : Fin 5) : Term 0 5 :=
  .app (.mk (.extension (incoming u v 0 1))
      ((Ty.pi (inner u v)).subst (Substitution.weakenTerm (root 0 4)).bind))
    ((term u v).subst (Substitution.weakenTerm (root 0 4))) (.var i)

private abbrev call (u v : Nat) (i : Fin 5) (j : Fin 6) : Term 0 6 :=
  .app (.mk (dom u 0 4)
      ((Ty.extension (component u v)).subst (Substitution.weakenTerm (root 0 5)).bind))
    ((firstAt u v i).subst (Substitution.weakenTerm (root 0 5))) (.var j)

private abbrev actual (u v : Nat) (i : Fin 5) (j : Fin 6) : Term 1 6 :=
  (call u v i j).subst (Substitution.weakenShapes (root 0 6) 1)

example (u v : Nat) :
    CheckedTermEq (atArg u v) (.eval (label u v) (actual u v 4 5) tuple)
      (.app (arrow u v 1 4)
        (.eval (incoming u v 1 2) (.var (4 : Fin 6)) tuple) (argument 1)) (cod v 1 4) :=
  pointChecked u v

example (u v : Nat) :
    CheckedTermEq (interval u v)
      (.lam (arrow u v 1 3) (.eval (label u v) (actual u v 4 5) tuple))
      (FinalityBeta.right u v) (.pi (arrow u v 1 3)) :=
  checked u v

example (u v : Nat) :
    FinalityPostcomposition.specializedTerm u v .expansion =
      .lam (FinalityPostcomposition.result u v .expansion)
        (.abs (FinalityPostcomposition.specialized u v .expansion)
          (FinalityBeta.right u v)) := rfl

private abbrev backwards : Label 1 6 1 2 :=
  PlainHom.label (cod 2 1 4) (b 1 3)
    (.app (arrow 0 2 1 4) (f 1 2) (argument 1))

example : True := by
  have _ : point 0 2 = Tm.eval (label 0 2) (actual 0 2 4 5) tuple := rfl
  fail_if_success
    have _ : point 0 2 = FinalityBeta.redex 0 2 := rfl
  fail_if_success
    have _ : point 0 2 = FinalityComponents.body 0 2 := rfl
  fail_if_success
    have _ : point 0 2 = Tm.eval (label 0 2) (actual 0 2 3 5) tuple := rfl
  fail_if_success
    have _ : point 0 2 = Tm.eval (label 0 2) (actual 0 2 4 4) tuple := rfl
  fail_if_success
    have _ : point 0 2 = Tm.eval (label 0 2) (actual 0 2 4 5) (fun _ => .zero) := rfl
  fail_if_success
    have _ : point 0 2 = Tm.eval backwards (actual 0 2 4 5) tuple := rfl
  fail_if_success
    have _ : CheckedTermEq (interval 0 2) (FinalityBeta.left 0 2)
        (FinalityBeta.right 0 2) (.pi (arrow 0 2 1 3)) := checked 0 2
  trivial

#guard FinalityApplication.accept 0 0 0 1
#guard FinalityApplication.accept 0 2 0 1
#guard FinalityApplication.accept 3 1 0 1
#guard !(FinalityApplication.accept 0 2 1 0)
#guard (verifyTermEq (FinalityBeta.pointCertificate 0 2 0 1)).isSome
#guard (verifyTermEq (FinalityBeta.pointCertificate 0 2 1 0)).isNone
#guard (verifyTermEq (FinalityBeta.certificate 3 1 0 1)).isSome
#guard (verifyTermEq (FinalityBeta.certificate 3 1 1 0)).isNone

#print axioms compareAt
#print axioms pointChecked
#print axioms checked
#print axioms HasType.evaluate
#print axioms TermEq.computeLam
#print axioms TermEq.applyCongr
#print axioms TermEq.abstractCongr

end RzkSource.C1.FinalityEvaluation.Tests
