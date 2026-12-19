import RzkSource.C1.YonedaEvaluation

/-!
# Independent expansion of evaluation at the identity
The two points in the type of φ must be tested before z := a.
-/

namespace RzkSource.C1.YonedaEvaluation.Tests

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

namespace Expected

private abbrev A (u k n : Nat) : TypeAt k (n + 1) u :=
  .el u (.var (0 : Fin (n + 1)))

private abbrev C (u v n : Nat) : Binder IntervalExpr Tope (root 0 (n + 1)) u (v + 1) :=
  .mk (A u 0 n) (.universe v)

private abbrev Γ (u v : Nat) : Block 0 3 :=
  (((Block.empty .top).snoc (.universe u)).snoc (A u 0 0)).snoc (.pi (C u v 1))

private abbrev H (u n : Nat) (x y : Fin (n + 1)) : Label 0 (n + 1) 1 u :=
  .mk 1 .top (A u 1 n)
    (.cons (.le (.coord (0 : Fin 1)) .zero) (.var x)
      (.cons (.le .one (.coord (0 : Fin 1))) (.var y) .nil)) .plain

private abbrev D (u n : Nat) (x y : Fin (n + 1)) : TypeAt 0 (n + 1) u :=
  .el u (.quote (.extension (H u n x y)))

private abbrev Cz (u v n : Nat) (z : Fin (n + 3)) : TypeAt 0 (n + 3) v :=
  .el v (.app (C u v (n + 2)) (.var (⟨2, by omega⟩ : Fin (n + 3))) (.var z))

private abbrev product (u v : Nat) (src dst : Fin 4) (out : Fin 5) :
    Binder IntervalExpr Tope (root 0 3) u (max u v) :=
  .mk (A u 0 2) (.pi (.mk (D u 3 src dst) (Cz u v 2 out)))

private abbrev weakened (u v : Nat) :
    Binder IntervalExpr Tope (root 0 4) u (max u v) :=
  .mk (A u 0 3) (.pi (.mk (D u 4 1 4) (Cz u v 3 4)))

private abbrev map (u v : Nat) :
    Binder IntervalExpr Tope (root 0 3) (max u (max u v)) v :=
  .mk (.pi (product u v 1 3 3)) (Cz u v 1 1)

private abbrev specializedType (u v : Nat) :
    Binder IntervalExpr Tope (root 0 4) u v :=
  .mk (D u 3 1 1) (Cz u v 2 1)

private abbrev expression (u v : Nat) : Term 0 3 :=
  .lam (map u v)
    (.app (specializedType u v)
      (.app (weakened u v) (.var (3 : Fin 4)) (.var (1 : Fin 4)))
      (.abs (H u 3 1 1) (.var (1 : Fin 4))))

example (u v : Nat) : transform u v 0 = product u v 1 3 3 := rfl
example (u v : Nat) : transform u v 1 = weakened u v := rfl
example (u v : Nat) : term u v = expression u v := rfl
example (u v : Nat) : type u v = .pi (map u v) := rfl

-- First insertion changes both arguments of the inner product.
example (u v : Nat) :
    (Ty.pi (arrow u v 1)).subst (Substitution.single (.var (1 : Fin 4) : Term 0 4)) =
      .pi (specializedType u v) := rfl

-- The second insertion leaves C a in the block with the transformation.
example (u v : Nat) :
    (Cz u v 2 1).subst (Substitution.single (identity u)) = Cz u v 1 1 := rfl

private theorem expectedMap (u v : Nat) :
    CheckedTyping (Γ u v) (expression u v) (.pi (map u v)) :=
  checked u v

-- These indexed forests fail to attach even though at z := a the two
-- homs coincide. The stale value family C a is also wrong under z.
example : True := by
  have _ : Forest [.form (Γ 0 2) (.pi (product 0 2 1 3 3))] := transformForm 0 2
  fail_if_success
    have _ : Forest [.form (Γ 0 2) (.pi (product 0 2 3 1 3))] := transformForm 0 2
  fail_if_success
    have _ : Forest [.form (Γ 0 2) (.pi (product 0 2 1 3 1))] := transformForm 0 2
  fail_if_success
    have _ : Forest [.form (Γ 0 2) (.pi (product 0 2 1 3 4))] := transformForm 0 2
  trivial

-- A section has the extension type. Its conversion to El(quote _) is
-- a C1 rule, so the raw typing cannot replace the converted typing.
example : True := by
  have _ : Forest [.typing (withMap 2 0) (identity 2) (D 2 3 1 1)] :=
    identityTyping 2 0 false
  fail_if_success
    have _ : Forest [.typing (withMap 2 0) (identity 2) (D 2 3 1 1)] :=
      identitySection 2 0 false
  trivial

#print axioms expectedMap

end Expected

local infixr:65 " ::ᶠ " => PlainHom.prepend

private abbrev Δ := withMap 0 2
private abbrev h := validMap 0 2

#guard !(PlainHom.start Δ).guard.checkEntails .bot
#guard !(PlainHom.finish Δ).guard.checkEntails .bot
#guard (PlainHom.overlap Δ).guard.checkEntails .bot
#guard (verifyTyping (h ::ᶠ specialize 0 2)).isSome
#guard (verifyTyping (h ::ᶠ identitySection 0 2 false)).isSome
#guard (verifyTyping (h ::ᶠ identitySection 0 2 true)).isNone
#guard (verifyTyping (h ::ᶠ identityTyping 0 2 false)).isSome
#guard (verifyTyping (h ::ᶠ identityTyping 0 2 true)).isNone
#guard (verifyTyping (h ::ᶠ evaluate 0 2 false)).isSome
#guard (verifyTyping (h ::ᶠ evaluate 0 2 true)).isNone
#guard (verifyTyping (certificate 0 0 false)).isSome
#guard (verifyTyping (certificate 0 0 true)).isNone
#guard (verifyTyping (certificate 0 2 false)).isSome
#guard (verifyTyping (certificate 0 2 true)).isNone
#guard (verifyTyping (certificate 2 0 false)).isSome
#guard (verifyTyping (certificate 2 0 true)).isNone

private def levels (u v : Nat) :=
  let r := Footprint.inspect (certificate u v false)
  (r.targetLevel, r.proofLevel, Levels.requiredHeight r)

#guard levels 0 0 == (1, 1, 2)
#guard levels 0 2 == (3, 3, 4)
#guard levels 2 0 == (3, 3, 4)

private theorem mixed : (verifyTyping (certificate 0 2 false)).isSome = true := by
  decide +kernel

private theorem noBadDecoration :
    ¬ ∃ d : Decorated (goals 2 0), d.erase = certificate 2 0 true := by
  rw [← verifyTyping_iff_decorated]
  decide +kernel

#print replay
#print axioms replay
#print axioms checked
#print axioms checked_of_replay
#print axioms mixed
#print axioms noBadDecoration
#print axioms verifyTyping_sound
#print axioms verifyTyping_iff_decorated
#print axioms Rule.sound
#print axioms Levels.fits_of_height

end RzkSource.C1.YonedaEvaluation.Tests
