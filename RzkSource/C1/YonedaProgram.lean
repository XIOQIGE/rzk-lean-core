import RzkSource.C1.YonedaIdentity

/-!
# The named evaluation program

Use the hom expansion while forming the type of φ. The call to the
earlier id-hom remains in the term. Its two β steps are replayed inside
the second application, then lifted through every declaration binder.
-/

namespace RzkSource.C1.Yoneda

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open YonedaEvaluation (obj base context withMap value familyBinder)
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

/-- Δ¹ uses the full guard at every dimension. -/
theorem interval (c : Chain (k + 1) n) : (Tope.top.eval c) = true := rfl

/-- Interpret i ≡ 0 as the canonical initial face before constructing
the label. At every vertex this states both endpoint inequalities. -/
theorem initialFace (c : Chain (k + 1) n) :
    (PlainHom.zeroFace k).eval c = true ↔ ∀ i, c.vertex i (Fin.last k) = false := by
  rw [PlainHom.zeroFace, Tope.eval_le_eq_true_iff]
  exact forall_congr' fun i =>
    (show ∀ x : Bool, x ≤ false ↔ x = false from by decide) (c.vertex i (Fin.last k))

theorem terminalFace (c : Chain (k + 1) n) :
    (PlainHom.oneFace k).eval c = true ↔ ∀ i, c.vertex i (Fin.last k) = true := by
  rw [PlainHom.oneFace, Tope.eval_le_eq_true_iff]
  exact forall_congr' fun i =>
    (show ∀ x : Bool, true ≤ x ↔ x = true from by decide) (c.vertex i (Fin.last k))

theorem zDecoding (u v : Nat) :
    TypeEq (beforeSpecialization u v)
      (.el u (homCall u 3 (base 0 2) (.var (3 : Fin 4))))
      (YonedaEvaluation.decoded u 1 (.var (3 : Fin 4))) :=
  (homAtZ u v).el

theorem aDecoding (u v : Nat) :
    TypeEq (withMap u v) (.el u (homCall u 3 (base 0 2) (base 0 2)))
      (YonedaEvaluation.decoded u 1 (base 0 2)) :=
  (homAtBase u v).el

theorem specialization (u v : Nat) :
    (verifyTyping (YonedaEvaluation.validMap u v ::ᶠ
      YonedaEvaluation.specialize u v)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

/-- The second application is ordinary even though the argument is
a directed section. Its input uses the same decoded type on both sides. -/
def bodyEq (u v : Nat) :
    Forest [.termEq (withMap u v) (argument u v) (YonedaEvaluation.body u v)
      (value u v 1 (base 0 2))] :=
  .cons .appEq (YonedaEvaluation.validMap u v ::ᶠ
    .cons .reflTerm (YonedaEvaluation.specialize u v) .nil ::ᶠ callEq u v) .nil

def evaluationForm (u v : Nat) : Forest [.form (context u v) (YonedaEvaluation.type u v)] :=
  let h := YonedaEvaluation.validMap u v
  let result : Forest [.form (withMap u v) (value u v 1 (base 0 2))] :=
    .cons .elForm (.cons .app (h ::ᶠ lookupAt h 2 ::ᶠ lookupAt h 1) .nil) .nil
  .cons .pi (YonedaEvaluation.transformForm u v ::ᶠ result) .nil

def mapEq (u v : Nat) :
    Forest [.termEq (context u v) (evaluation u v) (YonedaEvaluation.term u v)
      (YonedaEvaluation.type u v)] :=
  .cons .lamEq (evaluationForm u v ::ᶠ bodyEq u v) .nil

def expanded (u v : Nat) : Term 0 0 :=
  .lam (binderCode u v) (.lam (binderPoint u v)
    (.lam (binderC u v) (YonedaEvaluation.term u v)))

def declaration (u v : Nat) :
    Forest [.valid empty, .termEq empty (evid u v) (expanded u v) (closedType u v)] :=
  let C : Forest [.form (pointed u) (.pi (familyBinder u v 1))] :=
    .cons .pi (pointForm u ::ᶠ leaf .universeForm) .nil
  let pc : Forest [.form (pointed u) (.pi (binderC u v))] :=
    .cons .pi (C ::ᶠ evaluationForm u v) .nil
  let pp : Forest [.form (codes u) (.pi (binderPoint u v))] :=
    .cons .pi (codeForm u ::ᶠ pc) .nil
  let pa : Forest [.form empty (closedType u v)] := .cons .pi (leaf .universeForm ::ᶠ pp) .nil
  leaf .empty ::ᶠ .cons .lamEq (pa ::ᶠ .cons .lamEq
    (pp ::ᶠ .cons .lamEq (pc ::ᶠ mapEq u v) .nil) .nil) .nil

theorem bodyReplay (u v : Nat) :
    (verifyTermEq (YonedaEvaluation.validMap u v ::ᶠ bodyEq u v)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem mapReplay (u v : Nat) :
    (verifyTermEq (YonedaEvaluation.validContext u v ::ᶠ mapEq u v)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem declarationReplay (u v : Nat) :
    (verifyTermEq (declaration u v)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

private theorem lhs {Γ : Block k n} {A : TypeAt k n level} {t t' : Term k n}
    (h : CheckedTermEq Γ t t' A) : CheckedTyping Γ t A :=
  ⟨h.valid, h.derives.typings.1⟩

theorem correct (u v : Nat) : Correct u v where
  homDecl := verifyTyping_sound (homReplay u)
  general := reduces u
  idResult := homAtPoint u
  atZ := homAtZ u v
  atA := homAtBase u v
  idWritten := idWritten u
  idDecl := verifyTyping_sound (idReplay u)
  identity := callChecked u v
  first := verifyTyping_sound (specialization u v)
  result := lhs (verifyTermEq_sound (bodyReplay u v))
  map := lhs (verifyTermEq_sound (mapReplay u v))
  agrees := verifyTermEq_sound (mapReplay u v)
  declaration := lhs (verifyTermEq_sound (declarationReplay u v))

/-- Replay each closed export and both transparent reductions. The body,
the open map and the closed term are available separately to consumers. -/
def replay (u v : Nat) : Bool :=
  (verifyTyping (homCertificate u)).isSome &&
  (verifyTermEq (reduction u)).isSome &&
  (verifyTyping (validPoint u ::ᶠ identityBody u)).isSome &&
  (verifyTyping (idCertificate u)).isSome &&
  (verifyTermEq (YonedaEvaluation.validMap u v ::ᶠ callEq u v)).isSome &&
  (verifyTyping (YonedaEvaluation.validMap u v ::ᶠ YonedaEvaluation.specialize u v)).isSome &&
  (verifyTermEq (YonedaEvaluation.validMap u v ::ᶠ bodyEq u v)).isSome &&
  (verifyTermEq (YonedaEvaluation.validContext u v ::ᶠ mapEq u v)).isSome &&
  (verifyTermEq (declaration u v)).isSome

theorem replay_ok (u v : Nat) : replay u v = true := by
  simp only [replay, homReplay, reductionReplay, identityBodyReplay, idReplay, callReplay,
    specialization, bodyReplay, mapReplay, declarationReplay, Bool.and_self]

/-- Level of the actual type annotation, read before simplifying maxima. -/
def levelOf {level : Nat} (_ : TypeAt k n level) := level

theorem levels (u v : Nat) :
    levelOf (value u v 1 (base 0 2)) = v ∧
    levelOf (Ty.pi (YonedaEvaluation.transform u v 0)) = max u v ∧
    levelOf (YonedaEvaluation.type u v) = max u v ∧
    levelOf (closedType u v) = max (u + 1) (v + 1) := by
  unfold levelOf mapLevel
  omega

end RzkSource.C1.Yoneda
