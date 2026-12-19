import RzkSource.C1.FinalityTranspose

/-!
# Directed β inside the constant-finality composite

After the ordinary arguments of the forward map have been inserted,
the component is λ [j]. (h @ j) a. Evaluate this at a fresh i. The
newest coordinate under the abstraction is j, independently of i.
Compare under λ a with the application of L to h @ i.
-/

namespace RzkSource.C1.FinalityBeta

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (dom cod arrow f b constant argument sectionVar incoming component
  tuple body withArgument withSection varAt extend)
open FinalityTranspose (operatorType operatorBody L)
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

abbrev interval (u v : Nat) := PlainHom.domain (withSection u v)
abbrev atArg (u v : Nat) := (interval u v).snoc (dom u 1 3)

def label (u v : Nat) : Label 1 6 1 v :=
  PlainHom.label (cod v 1 4) (.app (arrow u v 1 4) (f 1 2) (argument 1)) (b 1 3)

def inside (u v : Nat) : Term 2 6 :=
  .app (arrow u v 2 4)
    (.eval (incoming u v 2 2) (sectionVar 2) (fun _ => .coord (1 : Fin 2))) (argument 2)

def redex (u v : Nat) : Term 1 6 :=
  .eval (label u v) (.abs (label u v) (inside u v)) tuple

def atI (u v : Nat) : Term 1 5 :=
  .eval (incoming u v 1 1) (.var (4 : Fin 5)) tuple

def left (u v : Nat) : Term 1 5 :=
  .lam (arrow u v 1 3) (redex u v)

def right (u v : Nat) : Term 1 5 :=
  .app (operatorType u v 1) (L u v 1) (atI u v)

abbrev pointGoals (u v : Nat) : List Goal :=
  [.valid (atArg u v), .termEq (atArg u v) (redex u v) (body u v) (cod v 1 4)]

abbrev goals (u v : Nat) : List Goal :=
  [.valid (interval u v), .termEq (interval u v) (left u v) (right u v) (.pi (arrow u v 1 3))]

theorem argDomain (u v : Nat) : atArg u v = PlainHom.domain (withArgument u v) := rfl

theorem originalSection (u v : Nat) :
    (Tm.abs (component u v) (body u v)).subst (Substitution.weakenShapes (root 0 6) 1) =
      .abs (label u v) (inside u v) := rfl

/-- The ambient i is inserted before the bound j of the component body.
The original section typing includes both ordered agreement checks. -/
def atPoint (u v first last : Nat) :
    Forest [.termEq (atArg u v) (redex u v) (body u v) (cod v 1 4)] :=
  let h := FinalityComponents.validArgument u v
  let ih := PlainHom.validDomain h
  let c := FinalityComponents.sectionCertificate u v first last
  let t := FinalityComponents.bodyTyping (u := u) (v := v)
    (φ := (PlainHom.domain (withArgument u v)).guard) ih
  let sec : Forest [.typing (atArg u v) (.abs (label u v) (inside u v))
      (.extension (label u v))] :=
    .cons (.weakenShapes (Γ := withArgument u v) (A := .extension (component u v))
      (t := .abs (component u v) (body u v)) 1 .top) c .nil
  let ins : Forest [.typing (PlainHom.domain (atArg u v)) (inside u v) (cod v 2 4)] :=
    .cons (.weakenBeforeShapes (Γ := withArgument u v) (arity := 1) (ψ := .top)
      (B := cod v 1 4) (t := body u v) 1 .top) t .nil
  .cons (.shapeBeta (B := cod v 2 4) tuple) (sec ::ᶠ ins ::ᶠ ih ::ᶠ leaf .entails) .nil

def pointCertificate (u v first last : Nat) : Forest (pointGoals u v) :=
  PlainHom.validDomain (FinalityComponents.validArgument u v) ::ᶠ atPoint u v first last

theorem pointReplay (u v : Nat) :
    (verifyTermEq (pointCertificate u v 0 1)).isSome = true := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem pointChecked (u v : Nat) :
    CheckedTermEq (atArg u v) (redex u v) (body u v) (cod v 1 4) :=
  verifyTermEq_sound (pointReplay u v)

variable {u v : Nat}

private abbrev plane (u v : Nat) (χ : Tope 2) : Block 2 5 :=
  { PlainHom.domain (interval u v) with guard := χ }

private def functionOnPlane {χ : Tope 2} (h : Forest [.valid (plane u v χ)]) :
    Forest [.form (plane u v χ) (.pi (arrow u v 2 3))] :=
  let A : Forest [.form (plane u v χ) (dom u 2 3)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def constantOnPlane {χ : Tope 2} (h : Forest [.valid (plane u v χ)]) :
    Forest [.typing (plane u v χ) (constant u v 2 2) (.pi (arrow u v 2 3))] :=
  let A : Forest [.form (plane u v χ) (dom u 2 3)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (functionOnPlane h ::ᶠ varAt (extend h A) 2) .nil

private def validInterval (u v : Nat) : Forest [.valid (interval u v)] :=
  PlainHom.validDomain (extend (FinalityComponents.validContext u v)
    (FinalityComponents.incomingForm u v))

private def formF (u v : Nat) : Forest [.form (interval u v) (.pi (arrow u v 1 3))] :=
  let h := validInterval u v
  let A : Forest [.form (interval u v) (dom u 1 3)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

/-- The last coordinate of the hom over i has its own two faces.
Evaluating this neutral h needs no forcing request. -/
def atITyping (u v : Nat) :
    Forest [.typing (interval u v) (atI u v) (.pi (arrow u v 1 3))] :=
  let h := validInterval u v
  let both := PlainHom.validOverlap h
  let H : Forest [.form (interval u v) (.extension (incoming u v 1 1))] :=
    PlainHom.form (functionOnPlane (PlainHom.validDomain h))
      (varAt (PlainHom.validStart h) 3) (constantOnPlane (PlainHom.validFinish h))
      (varAt both 3) (constantOnPlane both)
  .cons .eval (H ::ᶠ varAt h 4 ::ᶠ leaf .entails ::ᶠ formF u v) .nil

private abbrev withFunction (u v : Nat) := (interval u v).snoc (.pi (arrow u v 1 3))

/-- The intermediate expansion explicitly binds a. -/
def expanded (u v : Nat) : Term 1 5 := .lam (arrow u v 1 3) (body u v)

/-- Ordinary β for L at the neutral value h @ i. -/
def expandAtI (u v : Nat) :
    Forest [.termEq (interval u v) (right u v) (expanded u v) (.pi (arrow u v 1 3))] :=
  let h := validInterval u v
  let hf := extend h (formF u v)
  let A : Forest [.form (withFunction u v) (dom u 1 4)] := .cons .elForm (varAt hf 0) .nil
  let ha := extend hf A
  let p : Forest [.form (withFunction u v) (.pi (arrow u v 1 4))] :=
    .cons .pi (A ::ᶠ .cons .elForm (varAt ha 1) .nil) .nil
  let k : Forest [.form (interval u v) (.pi (operatorType u v 1))] :=
    .cons .pi (formF u v ::ᶠ p) .nil
  let t : Forest [.typing (withFunction u v) (operatorBody u v 1) (.pi (arrow u v 1 4))] :=
    .cons .lam (p ::ᶠ .cons .app (ha ::ᶠ varAt ha 5 ::ᶠ varAt ha 6) .nil) .nil
  .cons .piBeta (k ::ᶠ t ::ᶠ h ::ᶠ atITyping u v) .nil

def certificate (u v first last : Nat) : Forest (goals u v) :=
  let lifted : Forest [.termEq (interval u v) (left u v) (expanded u v)
      (.pi (arrow u v 1 3))] :=
    .cons .lamEq (formF u v ::ᶠ atPoint u v first last) .nil
  validInterval u v ::ᶠ
    .cons .transTerm (lifted ::ᶠ .cons .symmTerm (expandAtI u v) .nil) .nil

theorem replay (u v : Nat) :
    (verifyTermEq (certificate u v 0 1)).isSome = true := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) :
    CheckedTermEq (interval u v) (left u v) (right u v) (.pi (arrow u v 1 3)) :=
  verifyTermEq_sound (replay u v)

end RzkSource.C1.FinalityBeta
