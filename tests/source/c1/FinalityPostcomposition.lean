import RzkSource.C1.FinalityPostcomposition

/-!
# Postcomposition at a variable operator and at the two ends of the proposed path
-/

namespace RzkSource.C1.FinalityPostcomposition.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open PlainHom (domain start finish overlap zeroFace oneFace)
open FinalityComponents (incoming context)
local infixr:65 " ::ᶠ " => PlainHom.prepend

namespace Expected

-- Reconstruct the neutral target without the implementation's builders.
private abbrev arr (u v s n : Nat) :
    Binder IntervalExpr Tope (root s (n + 2)) u v :=
  .mk (.el u (.var (0 : Fin (n + 2)))) (.el v (.var (⟨1, by omega⟩ : Fin (n + 3))))

private abbrev K (u v s n : Nat) :
    Binder IntervalExpr Tope (root s (n + 2)) (max u v) (max u v) :=
  .mk (.pi (arr u v s n)) (.pi (arr u v s (n + 1)))

private abbrev H (u v s n : Nat) : Label s (n + 4) 1 (max u v) :=
  .mk 1 .top (.pi (arr u v (s+1) (n+2)))
    (.cons (.le (.coord (Fin.last s)) .zero) (.var (⟨3, by omega⟩ : Fin (n+4)))
      (.cons (.le .one (.coord (Fin.last s)))
        (.lam (arr u v (s+1) (n+2)) (.var (⟨2, by omega⟩ : Fin (n+5)))) .nil)) .plain

private abbrev left (u v : Nat) : Term 1 6 :=
  .app (K u v 1 4) (.var (4 : Fin 6)) (.var (3 : Fin 6))

private abbrev right (u v : Nat) : Term 1 6 :=
  .app (K u v 1 4) (.var (4 : Fin 6)) (.lam (arr u v 1 4) (.var (2 : Fin 7)))

private abbrev D (u v : Nat) (x y : Term 1 6) : Label 0 6 1 (max u v) :=
  .mk 1 .top (.pi (arr u v 1 4))
    (.cons (.le (.coord (0 : Fin 1)) .zero) x (.cons (.le .one (.coord (0 : Fin 1))) y .nil)) .plain

private abbrev arrowH (u v : Nat) :
    Binder IntervalExpr Tope (root 0 5) (max u v) (max u v) :=
  .mk (.extension (H u v 0 1)) (.extension (D u v (left u v) (right u v)))

private abbrev product (u v : Nat) :
    Binder IntervalExpr Tope (root 0 4) (max (max u v) (max u v)) (max (max u v) (max u v)) :=
  .mk (.pi (K u v 0 2)) (.pi (arrowH u v))

private abbrev inside (u v : Nat) (k h : Fin 6) (i : IntervalExpr 1) : Term 1 6 :=
  .app (K u v 1 4) (.var k) (.eval (H u v 1 2) (.var h) (fun _ => i))

private abbrev expression (u v : Nat) : Term 0 4 :=
  .lam (product u v) (.lam (arrowH u v)
    (.abs (D u v (left u v) (right u v)) (inside u v 4 5 (.coord (0 : Fin 1)))))

example (u v : Nat) : term u v = expression u v := rfl
example (u v : Nat) : outer u v = product u v := rfl
example (u v : Nat) : CheckedTyping (context u v) (expression u v) (.pi (product u v)) :=
  checked u v

-- The operator is still an actual argument to the outer lambda, and h
-- has moved to slot 4. The label for the identity retains id f and id g.
example (u v : Nat) :
    specializedTerm u v .identity =
      .lam (result u v .identity) (.abs (specialized u v .identity)
        (.app (K u v 1 3) (.lam (K u v 1 3) (.var (5 : Fin 6)))
          (.eval (H u v 1 1) (.var (4 : Fin 5)) (fun _ => .coord (0 : Fin 1))))) := rfl

example (u v : Nat) :
    specializedTerm u v .expansion =
      .lam (result u v .expansion) (.abs (FinalityTranspose.target u v .applied)
        (.app (K u v 1 3)
          (.lam (K u v 1 3) (.lam (arr u v 1 4)
            (.app (arr u v 1 5) (.var (5 : Fin 7)) (.var (6 : Fin 7)))))
          (.eval (H u v 1 1) (.var (4 : Fin 5)) (fun _ => .coord (0 : Fin 1))))) := rfl

example : True := by
  have _ : target 0 2 = D 0 2 (left 0 2) (right 0 2) := rfl
  have _ : body 0 2 = inside 0 2 4 5 (.coord (0 : Fin 1)) := rfl
  fail_if_success
    have _ : target 0 2 = D 0 2 (right 0 2) (left 0 2) := rfl
  fail_if_success
    have _ : body 0 2 = inside 0 2 5 4 (.coord (0 : Fin 1)) := rfl
  fail_if_success
    have _ : body 0 2 = inside 0 2 4 3 (.coord (0 : Fin 1)) := rfl
  fail_if_success
    have _ : body 0 2 = inside 0 2 4 5 .zero := rfl
  fail_if_success
    have _ : specialized 0 2 .identity = H 0 2 0 1 := rfl
  fail_if_success
    have _ : specialized 0 2 .expansion = FinalityTranspose.target 0 2 .expanded := rfl
  trivial

end Expected

private abbrev Γ := underH 0 2
private abbrev h := validH 0 2
private abbrev whole : Forest [.valid (scope 0 2 (domain Γ).guard)] := PlainHom.validDomain h
private abbrev zero : Forest [.valid (scope 0 2 (start Γ).guard)] := PlainHom.validStart h
private abbrev one : Forest [.valid (scope 0 2 (finish Γ).guard)] := PlainHom.validFinish h

#guard !(domain Γ).guard.checkEntails (.or (zeroFace 0) (oneFace 0))
#guard !(start Γ).guard.checkEntails .bot
#guard !(finish Γ).guard.checkEntails .bot
#guard (overlap Γ).guard.checkEntails .bot
#guard (verifyTyping (whole ::ᶠ bodyTyping whole)).isSome
#guard (verifyTermEq (zero ::ᶠ leftAgreement zero 0)).isSome
#guard (verifyTermEq (one ::ᶠ rightAgreement one 1)).isSome
#guard (verifyTermEq (one ::ᶠ leftAgreement one 0)).isNone
#guard (verifyTermEq (zero ::ᶠ rightAgreement zero 1)).isNone
#guard (verifyTermEq (whole ::ᶠ leftAgreement whole 0)).isNone
#guard (verifyTermEq (whole ::ᶠ rightAgreement whole 1)).isNone

#guard (verifyTyping (certificate 0 0 0 1)).isSome
#guard (verifyTyping (certificate 0 2 0 1)).isSome
#guard (verifyTyping (certificate 3 1 0 1)).isSome
#guard (verifyTyping (certificate 0 2 1 1)).isNone
#guard (verifyTyping (certificate 0 2 0 0)).isNone
#guard (verifyTyping (certificate 0 2 0 2)).isNone
#guard (verifyTermEq (appliedCertificate 0 2 .identity)).isSome
#guard (verifyTermEq (appliedCertificate 0 2 .expansion)).isSome
#guard (verifyTermEq (appliedCertificate 3 1 .identity)).isSome
#guard (verifyTermEq (appliedCertificate 3 1 .expansion)).isSome

private def levels (proof : Forest gs) :=
  let r := Footprint.inspect proof
  (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard levels (certificate 0 0 0 1) == (1,1,2)
#guard levels (certificate 0 2 0 1) == (3,3,4)
#guard levels (certificate 3 1 0 1) == (4,4,5)
#guard levels (appliedCertificate 0 2 .expansion) == (3,3,4)
#guard levels (appliedCertificate 3 1 .identity) == (4,4,5)

private theorem noStaleDecoration :
    ¬ ∃ d : Decorated (goals 0 0), d.erase = certificate 0 0 1 1 := by
  rw [← verifyTyping_iff_decorated]
  decide +kernel

#print replay
#print appliedReplay
#print axioms insert
#print axioms atL
#print axioms replay
#print axioms checked
#print axioms appliedReplay
#print axioms applied
#print axioms atExpansion
#print axioms noStaleDecoration
#print axioms verifyTyping_sound
#print axioms verifyTermEq_sound
#print axioms Levels.fits_of_height

end RzkSource.C1.FinalityPostcomposition.Tests
