import RzkSource.C1.FinalityComponents

/-!
# The incoming hom and its components (#2365)

Compare the expanded map with a separate spelling of the ordered labels.
No helpers from the implementation construct this expected syntax.
-/

namespace RzkSource.C1.FinalityComponents.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

namespace Expected

private abbrev A (k n u : Nat) : TypeAt k (n + 1) u :=
  .el u (.var (0 : Fin (n + 1)))
private abbrev B (k n v : Nat) : TypeAt k (n + 2) v :=
  .el v (.var (⟨1, by omega⟩ : Fin (n + 2)))
private abbrev T (k n u v : Nat) : Binder IntervalExpr Tope (root k (n + 2)) u v :=
  .mk (A k (n + 1) u) (B k (n + 1) v)
private abbrev rootCtx (u v : Nat) : Block 0 4 :=
  ((((Block.empty .top).snoc (.universe u)).snoc (.universe v)).snoc
    (B 0 0 v)).snoc (.pi (T 0 1 u v))

private abbrev source (u v : Nat) : Label 0 4 1 (max u v) :=
  .mk 1 .top (.pi (T 1 2 u v))
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.var (3 : Fin 4))
      (.cons (.le .one (.coord (0 : Fin 1))) (.lam (T 1 2 u v) (.var (2 : Fin 5))) .nil)) .plain

-- Under i, the incoming section's own bound coordinate is j (slot 1).
private abbrev weakened (u v : Nat) : Label 1 6 1 (max u v) :=
  .mk 1 .top (.pi (T 2 4 u v))
    (.cons (.le (.coord (1 : Fin 2)) .zero) (.var (3 : Fin 6))
      (.cons (.le .one (.coord (1 : Fin 2))) (.lam (T 2 4 u v) (.var (2 : Fin 7))) .nil)) .plain

private abbrev target (u v : Nat) : Label 0 6 1 v :=
  .mk 1 .top (B 1 4 v)
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.app (T 1 4 u v) (.var (3 : Fin 6)) (.var (5 : Fin 6)))
      (.cons (.le .one (.coord (0 : Fin 1))) (.var (2 : Fin 6)) .nil)) .plain

private abbrev result (u v : Nat) : Binder IntervalExpr Tope (root 0 5) u v :=
  .mk (A 0 4 u) (.extension (target u v))

private abbrev mapType (u v : Nat) :
    Binder IntervalExpr Tope (root 0 4) (max u v) (max u v) :=
  .mk (.extension (source u v)) (.pi (result u v))

private abbrev observed (u v : Nat) (r : IntervalExpr 1) : Term 1 6 :=
  .app (T 1 4 u v)
    (.eval (weakened u v) (.var (4 : Fin 6)) (fun _ => r)) (.var (5 : Fin 6))

private abbrev mapTerm (u v : Nat) (r : IntervalExpr 1) : Term 0 4 :=
  .lam (mapType u v) (.lam (result u v) (.abs (target u v) (observed u v r)))

example (u v : Nat) : incoming u v 0 0 = source u v := rfl
example (u v : Nat) : incoming u v 1 2 = weakened u v := rfl
example (u v : Nat) : component u v = target u v := rfl
example (u v : Nat) : term u v = mapTerm u v (.coord (0 : Fin 1)) := rfl
example (u v : Nat) : type u v = .pi (mapType u v) := rfl

private theorem actualMap (u v : Nat) :
    CheckedTyping (rootCtx u v) (mapTerm u v (.coord (0 : Fin 1))) (.pi (mapType u v)) :=
  checked u v

private abbrev reversed (u v : Nat) : Label 0 6 1 v :=
  .mk 1 .top (B 1 4 v)
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.var (2 : Fin 6))
      (.cons (.le .one (.coord (0 : Fin 1)))
        (.app (T 1 4 u v) (.var (3 : Fin 6)) (.var (5 : Fin 6))) .nil)) .plain

-- Keeping the coordinate fixed to an endpoint changes the annotated map.
example : True := by
  fail_if_success
    have _ : Forest [.valid (rootCtx 0 2),
        .typing (rootCtx 0 2) (mapTerm 0 2 .zero) (.pi (mapType 0 2))] :=
      certificate 0 2 0 1
  fail_if_success
    have _ : Forest [.form (withArgument 0 2) (.extension (reversed 0 2))] :=
      componentForm 0 2
  trivial

#print axioms actualMap

end Expected


open PlainHom (domain start finish overlap zeroFace oneFace)
local infixr:65 " ::ᶠ " => PlainHom.prepend

#guard (verifyTyping (certificate 0 0 0 1)).isSome
#guard (verifyTyping (certificate 0 2 0 1)).isSome
#guard (verifyTyping (certificate 2 0 0 1)).isSome
#guard (verifyTyping (certificate 0 2 1 1)).isNone
#guard (verifyTyping (certificate 0 2 0 0)).isNone
#guard (verifyTyping (certificate 2 0 1 0)).isNone

-- Each universe code itself needs level one higher than its decoding.
private def levels (u v : Nat) :=
  let r := Footprint.inspect (certificate u v 0 1)
  (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard levels 0 0 == (1, 1, 2)
#guard levels 0 2 == (3, 3, 4)
#guard levels 2 0 == (3, 3, 4)

private abbrev Γ := withArgument 0 2
private abbrev h := validArgument 0 2
private abbrev whole : Forest [.valid (scope 0 2 (domain Γ).guard)] := PlainHom.validDomain h
private abbrev left : Forest [.valid (scope 0 2 (start Γ).guard)] := PlainHom.validStart h
private abbrev right : Forest [.valid (scope 0 2 (finish Γ).guard)] := PlainHom.validFinish h

-- The whole interval is not covered by the union of the two endpoints.
#guard !(domain Γ).guard.checkEntails (.or (zeroFace 0) (oneFace 0))
#guard !(start Γ).guard.checkEntails .bot
#guard !(finish Γ).guard.checkEntails .bot
#guard (overlap Γ).guard.checkEntails .bot
#guard (verifyTyping (whole ::ᶠ bodyTyping whole)).isSome
#guard (verifyTermEq (left ::ᶠ leftAgreement left 0)).isSome
#guard (verifyTermEq (right ::ᶠ rightAgreement right 1)).isSome
#guard (verifyTermEq (whole ::ᶠ leftAgreement whole 0)).isNone
#guard (verifyTermEq (whole ::ᶠ rightAgreement whole 1)).isNone
#guard (verifyTermEq (right ::ᶠ leftAgreement right 0)).isNone
#guard (verifyTermEq (left ::ᶠ rightAgreement left 1)).isNone

-- Both sides typecheck on the terminal face. That face is live, so a
-- false-guard derivation cannot stand in for forced application and β.
private def badRight :
    Forest [.termEq (finish Γ) (body 0 2) (b 1 3) (cod 2 1 4)] :=
  .cons .falseTermEq
    (bodyTyping right ::ᶠ .cons (.lookup (2 : Fin 6)) right .nil ::ᶠ PlainHom.leaf .entails) .nil

private def badSection :=
  PlainHom.intro (componentForm 0 2) (bodyTyping whole) (leftAgreement left 0) badRight

#guard (verifyTermEq (right ::ᶠ badRight)).isNone
#guard (verifyTyping (h ::ᶠ sectionCertificate 0 2 0 1)).isSome
#guard (verifyTyping (h ::ᶠ badSection)).isNone

-- This particular forest cannot be decorated. The same term and type
-- admit the canonical witness using positions zero and one.
private theorem noStaleDecoration :
    ¬ ∃ d : Decorated (goals 0 0), d.erase = certificate 0 0 1 1 := by
  rw [← verifyTyping_iff_decorated]
  decide +kernel

private theorem mixed : (verifyTyping (certificate 0 2 0 1)).isSome = true := by
  decide +kernel

#print replay
#print axioms replay
#print axioms checked
#print axioms checked_of_replay
#print axioms mixed
#print axioms noStaleDecoration
#print axioms verifyTyping_sound
#print axioms verifyTyping_iff_decorated
#print axioms verifyTermEq_sound
#print axioms Levels.fits_of_height

end RzkSource.C1.FinalityComponents.Tests
