import RzkSource.C1.FinalityTranspose

/-!
# The pointwise family lands at the two expansions, including literal D(L)

The expected syntax below uses explicit slots, faces, binder annotations
and tuples. It does not call the certificate builder.
-/

namespace RzkSource.C1.FinalityTranspose.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

namespace Expected

private abbrev A (k n u : Nat) : TypeAt k (n + 1) u :=
  .el u (.var (0 : Fin (n + 1)))

private abbrev B (k n v : Nat) : TypeAt k (n + 2) v :=
  .el v (.var (⟨1, by omega⟩ : Fin (n + 2)))

private abbrev F (k n u v : Nat) : Binder IntervalExpr Tope (root k (n + 2)) u v :=
  .mk (A k (n + 1) u) (B k (n + 1) v)

private abbrev ctx (u v : Nat) : Block 0 4 :=
  ((((Block.empty .top).snoc (.universe u)).snoc (.universe v)).snoc
    (B 0 0 v)).snoc (.pi (F 0 1 u v))

private abbrev P (u v : Nat) : Binder IntervalExpr Tope (root 0 4) u v :=
  .mk (A 0 3 u) (.extension (.mk 1 .top (B 1 3 v)
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.app (F 1 3 u v) (.var (3 : Fin 5)) (.var (4 : Fin 5)))
      (.cons (.le .one (.coord (0 : Fin 1))) (.var (2 : Fin 5)) .nil)) .plain))

-- In the scope of i and a the *next* shape coordinate of a pointwise
-- arrow is j at slot 1. Its first face sees a at slot 5 after insertion.
private abbrev familyLabel (u v : Nat) : Binder IntervalExpr Tope (root 1 6) u v :=
  .mk (A 1 5 u) (.extension (.mk 1 .top (B 2 5 v)
    (.cons (.le (.coord (1 : Fin 2)) .zero) (.app (F 2 5 u v) (.var (3 : Fin 7)) (.var (6 : Fin 7)))
      (.cons (.le .one (.coord (1 : Fin 2))) (.var (2 : Fin 7)) .nil)) .plain))

private abbrev fiberLabel (u v : Nat) : Label 1 6 1 v :=
  .mk 1 .top (B 2 4 v)
    (.cons (.le (.coord (1 : Fin 2)) .zero) (.app (F 2 4 u v) (.var (3 : Fin 6)) (.var (5 : Fin 6)))
      (.cons (.le .one (.coord (1 : Fin 2))) (.var (2 : Fin 6)) .nil)) .plain

private abbrev transpose (u v : Nat) (i : IntervalExpr 1) : Term 1 5 :=
  .lam (F 1 3 u v) (.eval (fiberLabel u v)
    (.app (familyLabel u v) (.var (4 : Fin 6)) (.var (5 : Fin 6))) (fun _ => i))

private abbrev op (u v : Nat) :
    Binder IntervalExpr Tope (root 1 5) (max u v) (max u v) :=
  .mk (.pi (F 1 3 u v)) (.pi (F 1 4 u v))

private abbrev applyL (u v : Nat) (w : Term 1 5) : Term 1 5 :=
  .app (op u v) (.lam (op u v)
    (.lam (F 1 4 u v) (.app (F 1 5 u v) (.var (5 : Fin 7)) (.var (6 : Fin 7))))) w

private abbrev source (u v : Nat) : Term 1 5 :=
  applyL u v (.var (3 : Fin 5))

private abbrev dest (u v : Nat) : Term 1 5 :=
  applyL u v (.lam (F 1 3 u v) (.var (2 : Fin 6)))

private abbrev unfoldedSource (u v : Nat) : Term 1 5 :=
  .lam (F 1 3 u v) (.app (F 1 4 u v) (.var (3 : Fin 6)) (.var (5 : Fin 6)))

private abbrev unfoldedDest (u v : Nat) : Term 1 5 :=
  .lam (F 1 3 u v) (.app (F 1 4 u v) (.lam (F 1 4 u v) (.var (2 : Fin 7))) (.var (5 : Fin 6)))

private abbrev hom (u v : Nat) (s t : Term 1 5) : Label 0 5 1 (max u v) :=
  .mk 1 .top (.pi (F 1 3 u v))
    (.cons (.le (.coord (0 : Fin 1)) .zero) s
      (.cons (.le .one (.coord (0 : Fin 1))) t .nil)) .plain

private abbrev mapLabel (u v : Nat) (s t : Term 1 5) :
    Binder IntervalExpr Tope (root 0 4) (max u v) (max u v) :=
  .mk (.pi (P u v)) (.extension (hom u v s t))

private abbrev mapTerm (u v : Nat) (s t : Term 1 5) (i : IntervalExpr 1) : Term 0 4 :=
  .lam (mapLabel u v s t) (.abs (hom u v s t) (transpose u v i))

private abbrev statement (u v : Nat) (s t : Term 1 5) :=
  CheckedTyping (ctx u v) (mapTerm u v s t (.coord 0)) (.pi (mapLabel u v s t))

private theorem literal (u v : Nat) : statement u v (source u v) (dest u v) :=
  checked u v .applied

private theorem expanded (u v : Nat) :
    statement u v (unfoldedSource u v) (unfoldedDest u v) :=
  checked u v .expanded

-- Index mismatches. The neutral f and the constant g cannot replace
-- either endpoint of D(L) in this certificate by definitional equality.
private abbrev attempted (s t : Term 1 5) (i : IntervalExpr 1) :=
  Forest [.valid (ctx 2 0), .typing (ctx 2 0) (mapTerm 2 0 s t i) (.pi (mapLabel 2 0 s t))]

example : True := by
  fail_if_success
    have _ : attempted (.var (3 : Fin 5)) (dest 2 0) (.coord 0) := certificate 2 0 .applied 0 1
  fail_if_success
    have _ : attempted (source 2 0) (.lam (F 1 3 2 0) (.var (2 : Fin 6))) (.coord 0) :=
      certificate 2 0 .applied 0 1
  fail_if_success
    have _ : attempted (dest 2 0) (source 2 0) (.coord 0) := certificate 2 0 .applied 0 1
  fail_if_success
    have _ : attempted (source 2 0) (dest 2 0) .zero := certificate 2 0 .applied 0 1
  fail_if_success
    have _ : attempted (source 2 0) (dest 2 0) (.coord 0) := certificate 2 0 .expanded 0 1
  trivial

#print axioms literal
#print axioms expanded

end Expected

open PlainHom (domain start finish overlap zeroFace oneFace)
local infixr:65 " ::ᶠ " => PlainHom.prepend

#guard (verifyTyping (certificate 0 0 .applied 0 1)).isSome
#guard (verifyTyping (certificate 0 2 .applied 0 1)).isSome
#guard (verifyTyping (certificate 3 0 .applied 0 1)).isSome
#guard (verifyTyping (certificate 2 3 .expanded 0 1)).isSome
#guard (verifyTyping (certificate 0 2 .expanded 1 1)).isNone
#guard (verifyTyping (certificate 2 0 .expanded 0 0)).isNone
#guard (verifyTyping (certificate 2 0 .applied 1 1)).isNone
#guard (verifyTyping (certificate 0 2 .applied 0 0)).isNone

private def levels (u v : Nat) (p : Presentation) :=
  let r := Footprint.inspect (certificate u v p 0 1)
  (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard levels 0 0 .expanded == (1, 1, 2)
#guard levels 0 2 .applied == (3, 3, 4)
#guard levels 3 1 .applied == (4, 4, 5)

private abbrev Γ := withComponents 0 2
private abbrev h := validComponents 0 2
private abbrev whole : Forest [.valid (scope 0 2 (domain Γ).guard)] := PlainHom.validDomain h
private abbrev first : Forest [.valid (scope 0 2 (start Γ).guard)] := PlainHom.validStart h
private abbrev last : Forest [.valid (scope 0 2 (finish Γ).guard)] := PlainHom.validFinish h

#guard !(domain Γ).guard.checkEntails (.or (zeroFace 0) (oneFace 0))
#guard !(start Γ).guard.checkEntails .bot
#guard !(finish Γ).guard.checkEntails .bot
#guard (overlap Γ).guard.checkEntails .bot
#guard (verifyTyping (whole ::ᶠ bodyTyping whole)).isSome
#guard (verifyTermEq (whole ::ᶠ leftBeta whole)).isSome
#guard (verifyTermEq (whole ::ᶠ rightBeta whole)).isSome
#guard (verifyTermEq (first ::ᶠ leftAgreement first .applied 0)).isSome
#guard (verifyTermEq (last ::ᶠ rightAgreement last .applied 1)).isSome
#guard (verifyTermEq (last ::ᶠ leftAgreement last .applied 0)).isNone
#guard (verifyTermEq (first ::ᶠ rightAgreement first .applied 1)).isNone
#guard (verifyTermEq (whole ::ᶠ leftExpanded whole 0)).isNone
#guard (verifyTermEq (whole ::ᶠ rightExpanded whole 1)).isNone

-- Corrupt only the terminal request, keeping the body, label and left proof.
private def badSection :=
  PlainHom.intro (targetForm 0 2 .applied) (bodyTyping whole)
    (leftAgreement first .applied 0) (rightAgreement last .applied 2)

#guard (verifyTyping (h ::ᶠ badSection)).isNone
#guard (verifyTyping (h ::ᶠ sectionCertificate 0 2 .applied 0 1)).isSome

private theorem noStaleDecoration :
    ¬ ∃ d : Decorated (goals 0 0 .applied), d.erase = certificate 0 0 .applied 0 0 := by
  rw [← verifyTyping_iff_decorated]
  decide +kernel

#print replay
#print axioms replay
#print axioms checked
#print axioms checked_of_replay
#print axioms components_weaken
#print axioms noStaleDecoration
#print axioms verifyTermEq_sound
#print axioms verifyTyping_sound
#print axioms verifyTyping_iff_decorated
#print axioms Levels.fits_of_height

end RzkSource.C1.FinalityTranspose.Tests
