import RzkSource.C1.FinalityApplication
import RzkSource.C1.FinalityBeta
import RzkSource.C1.FinalityPostcomposition

/-!
# Dependent cancellation and the two unreduced applications
-/

namespace RzkSource.C1.FinalityApplication.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (dom cod incoming arrow outer inner term withSection withArgument
  component body f b)

namespace Dependent

-- Older y and standing x have the same type. The body depends on x.
private abbrev Γ : Block 1 1 :=
  (Block.empty (.top : Tope 1)).snoc (.marked : TypeAt 1 0 0)
private abbrev A : TypeAt 1 1 0 := .marked
private abbrev x : Term 1 2 := .var (1 : Fin 2)
private abbrev B : TypeAt 1 2 0 := .identity .marked x x
private abbrev t : Term 1 2 := .refl .marked x
private abbrev absT : Term 1 1 := .lam (.mk A B) t

private theorem dependent :
    CheckedTermEq (Γ.snoc A) (applyLast A B absT) t B := by
  have h : Valid Γ := .snoc .empty .marked
  have h' : Valid (Γ.snoc A) := h.snoc .marked
  have hx : HasType (Γ.snoc A) x .marked := h'.variable 1
  have hb : Form (Γ.snoc A) B := .identity .marked hx hx
  have ht : HasType (Γ.snoc A) t B := .identityRefl hb
  have fn : HasType Γ absT (.pi (.mk A B)) := .lam (.pi .marked hb) ht
  exact compute ⟨h, .refl fn⟩ ⟨h', ht⟩

private abbrev indexAt (i : Fin 3) : TypeAt 1 3 0 :=
  .identity .marked (.var i) (.var i)

-- Lifting the projection must preserve the new binder at position 2.
-- A plain weakening uses position 1 and can still pass a diagonal test.
example : B.subst (projection 1 1).bind = indexAt 2 := rfl
example : B.subst (projection 1 2) = indexAt 1 := rfl
example : (indexAt 2).subst (Substitution.single x) = B := rfl
example : (indexAt 1).subst (Substitution.single x) = B := rfl

example : True := by
  have _ : CheckedTermEq (Γ.snoc A)
      (.app (.mk .marked (indexAt 2)) (absT.subst (projection 1 1)) x) t B := dependent
  fail_if_success
    have _ : B.subst (projection 1 1).bind = indexAt 1 := rfl
  fail_if_success
    have _ : t.subst (projection 1 1).bind = Tm.refl .marked (.var (1 : Fin 3)) := rfl
  fail_if_success
    have _ : CheckedTermEq (Γ.snoc A)
        (.app (.mk .marked (indexAt 1)) (absT.subst (projection 1 1)) x) t B := dependent
  fail_if_success
    have _ : CheckedTermEq (Γ.snoc A)
        (.app (.mk .marked (indexAt 2)) (absT.subst (projection 1 1)) (.var (0 : Fin 2))) t B :=
      dependent
  trivial

end Dependent

-- Spell out the written left sides and the order of the hom patches
-- independently of applyLast and exposed.
private abbrev firstAt (u v : Nat) (i : Fin 5) : Term 0 5 :=
  .app (.mk (.extension (incoming u v 0 1))
      ((Ty.pi (inner u v)).subst (Substitution.weakenTerm (root 0 4)).bind))
    ((term u v).subst (Substitution.weakenTerm (root 0 4))) (.var i)

private abbrev call (u v : Nat) (i : Fin 5) (j : Fin 6) : Term 0 6 :=
  .app (.mk (dom u 0 4)
      ((Ty.extension (component u v)).subst (Substitution.weakenTerm (root 0 5)).bind))
    ((firstAt u v i).subst (Substitution.weakenTerm (root 0 5))) (.var j)

private abbrev expected (u v : Nat) : Label 0 6 1 v :=
  .mk 1 .top (cod v 1 4)
    (.cons (.le (.coord (0 : Fin 1)) .zero)
      (.app (arrow u v 1 4) (f 1 2) (.var (5 : Fin 6)))
      (.cons (.le .one (.coord (0 : Fin 1))) (b 1 3) .nil)) .plain

example (u v : Nat) :
    CheckedTermEq (withSection u v) (firstAt u v 4)
      (.lam (inner u v) (.abs (expected u v) (body u v))) (.pi (inner u v)) :=
  (checked u v).applied

example (u v : Nat) :
    CheckedTermEq (withArgument u v) (call u v 4 5)
      (.abs (expected u v) (.app (arrow u v 1 4)
        (.eval (incoming u v 1 2) (.var (4 : Fin 6)) (fun _ => .coord (0 : Fin 1)))
        (.var (5 : Fin 6)))) (.extension (expected u v)) :=
  (checked u v).componentAt

example : True := by
  have _ : second 0 2 = call 0 2 4 5 := rfl
  fail_if_success
    have _ : second 0 2 = call 0 2 3 5 := rfl
  fail_if_success
    have _ : second 0 2 = call 0 2 4 4 := rfl
  fail_if_success
    have _ : second 0 2 = exposed 0 2 := rfl
  fail_if_success
    have _ : first 0 2 = Tm.lam (inner 0 2) (exposed 0 2) := rfl
  fail_if_success
    have _ : expected 0 2 = PlainHom.label (cod 2 0 4) (b 0 3)
      (Tm.app (arrow 0 2 0 4) (f 0 2) (.var (5 : Fin 6))) := rfl
  trivial

#guard accept 0 0 0 1
#guard accept 0 2 0 1
#guard accept 3 1 0 1
#guard !(accept 0 2 1 1)
#guard !(accept 0 2 0 0)
#guard !(accept 0 2 1 0)
#guard !(accept 0 2 0 2)
#guard (verifyTyping (bodyProof 0 2 0 1)).isSome
#guard (verifyTyping (bodyProof 0 2 1 0)).isNone
#guard (verifyTyping (FinalityComponents.certificate 0 2 1 0)).isNone
#guard Levels.requiredHeight (Footprint.inspect (bodyProof 0 2 0 1)) == 4
#guard Levels.requiredHeight (Footprint.inspect (bodyProof 3 1 0 1)) == 5

#print replay
#print axioms cancel
#print axioms cancelTerm
#print axioms cancelType
#print axioms compute
#print axioms sound
#print axioms replay
#print axioms checked
#print axioms Dependent.dependent
#print axioms TermEq.applyCongr
#print axioms TermEq.computeLam
#print axioms verifyTyping_sound

end RzkSource.C1.FinalityApplication.Tests

namespace RzkSource.C1
open RzkCore.C1 RzkCore.C1.Judgment
open FinalityComponents (withArgument component)
open FinalityApplication (second exposed)
open FinalityBeta (label inside)

-- The precise right endpoint supplied by the two ordinary computations,
-- now weakened under the free i of the directed computation.
private theorem underShape (u v : Nat) :
    CheckedTermEq (FinalityBeta.atArg u v)
      ((second u v).subst (Substitution.weakenShapes (root 0 6) 1))
      (.abs (label u v) (inside u v)) (.extension (label u v)) := by
  let q := (FinalityApplication.checked u v).componentAt
  have p : TypedMap (withArgument u v) (FinalityBeta.atArg u v)
      (Substitution.weakenShapes (root 0 6) 1) :=
    TypedMap.onShapes q.valid (ShapeTuple.weaken 0 1)
      (FinalityBeta.atArg u v).guard (fun _ _ _ => rfl)
  exact q.subst p

private theorem matchingOperator (u v : Nat) :
    FinalityPostcomposition.specializedTerm u v .expansion =
      .lam (FinalityPostcomposition.result u v .expansion)
        (.abs (FinalityPostcomposition.specialized u v .expansion)
          (FinalityBeta.right u v)) := rfl

#print axioms underShape
#print axioms matchingOperator

end RzkSource.C1
