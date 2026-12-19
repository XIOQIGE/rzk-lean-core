import RzkSource.C1.FinalityComponents
import Lean.Elab.Tactic.Basic

/-!
# Transposing pointwise arrows with the two expanded endpoints

For a point b and a neutral f : F = El A → El B, put g = λ _. b and
L = λ w. λ a. w a. A family z : Π a, hom (El B) (f a) b gives
λ [i]. λ a. (z a) @ i in hom F (L f) (L g). This is the argument of
the map v in Hub #707. The section law for v remains a separate obligation.
Both presentations are checked directly, without judgmental η.
-/

namespace RzkSource.C1.FinalityTranspose

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (dom cod arrow b f constant context tuple sectionVar argument
  varAt extend validContext)

inductive Presentation where
  | expanded
  | applied

/-- P under the four standing declarations. Its weakening under one
ordinary variable is exactly the codomain of the forward map. -/
abbrev components (u v : Nat) : Binder IntervalExpr Tope (root 0 4) u v :=
  .mk (dom u 0 2) (.extension (PlainHom.label (cod v 0 3)
    (.app (arrow u v 0 3) (f 0 1) (.var (4 : Fin 5))) (b 0 2)))

abbrev withComponents (u v : Nat) := (context u v).snoc (.pi (components u v))

abbrev operatorType (u v k : Nat) :
    Binder IntervalExpr Tope (root k 5) (max u v) (max u v) :=
  .mk (.pi (arrow u v k 3)) (.pi (arrow u v k 4))

abbrev operatorBody (u v k : Nat) : Term k 6 :=
  .lam (arrow u v k 4)
    (.app (arrow u v k 5) (.var (5 : Fin 7)) (.var (6 : Fin 7)))

abbrev L (u v k : Nat) : Term k 5 :=
  .lam (operatorType u v k) (operatorBody u v k)

abbrev expand (u v k : Nat) (w : Term k 6) : Term k 5 :=
  .lam (arrow u v k 3) (.app (arrow u v k 4) w (argument k))

def left (u v k : Nat) : Presentation → Term k 5
  | .expanded => expand u v k (f k 2)
  | .applied => .app (operatorType u v k) (L u v k) (f k 1)

def right (u v k : Nat) : Presentation → Term k 5
  | .expanded => expand u v k (constant u v k 3)
  | .applied => .app (operatorType u v k) (L u v k) (constant u v k 2)

def target (u v : Nat) (p : Presentation) : Label 0 5 1 (max u v) :=
  PlainHom.label (.pi (arrow u v 0 3)) (left u v 0 p) (right u v 0 p)

abbrev outer (u v : Nat) (p : Presentation) :
    Binder IntervalExpr Tope (root 0 4) (max u v) (max u v) :=
  .mk (.pi (components u v)) (.extension (target u v p))

abbrev component (u v : Nat) : Label 1 6 1 v :=
  PlainHom.label (cod v 1 4) (.app (arrow u v 1 4) (f 1 2) (argument 1)) (b 1 3)

abbrev family (u v : Nat) : Binder IntervalExpr Tope (root 1 6) u v :=
  .mk (dom u 1 4) (.extension (PlainHom.label (cod v 1 5)
    (.app (arrow u v 1 5) (f 1 3) (.var (6 : Fin 7))) (b 1 4)))

abbrev atArg (u v : Nat) : Term 1 6 :=
  .app (family u v) (sectionVar 1) (argument 1)

def body (u v : Nat) : Term 1 5 :=
  .lam (arrow u v 1 3) (.eval (component u v) (atArg u v) tuple)

def term (u v : Nat) (p : Presentation) : Term 0 4 :=
  .lam (outer u v p) (.abs (target u v p) (body u v))

def type (u v : Nat) (p : Presentation) : TypeAt 0 4 (max (max u v) (max u v)) :=
  .pi (outer u v p)

abbrev goals (u v : Nat) (p : Presentation) : List Goal :=
  [.valid (context u v), .typing (context u v) (term u v p) (type u v p)]

open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

variable {u v : Nat}

-- Form P before there is a z. Under the hom coordinate the ordinary
-- argument occupies position 4.
private abbrev input (u v : Nat) := (context u v).snoc (dom u 0 2)

private abbrev initial (u v : Nat) (φ : Tope 1) : Block 1 5 :=
  { PlainHom.domain (input u v) with guard := φ }

private def initialPoint {φ : Tope 1} (h : Forest [.valid (initial u v φ)]) :
    Forest [.typing (initial u v φ)
      (.app (arrow u v 1 3) (f 1 1) (.var (4 : Fin 5))) (cod v 1 3)] :=
  .cons .app (h ::ᶠ varAt h 3 ::ᶠ varAt h 4) .nil

def componentsForm (u v : Nat) :
    Forest [.form (context u v) (.pi (components u v))] :=
  let ctx := validContext u v
  let A : Forest [.form (context u v) (dom u 0 2)] := .cons .elForm (varAt ctx 0) .nil
  let h := extend ctx A
  let B : Forest [.form (PlainHom.domain (input u v)) (cod v 1 3)] :=
    .cons .elForm (varAt (PlainHom.validDomain h) 1) .nil
  let both := PlainHom.validOverlap h
  .cons .pi (A ::ᶠ PlainHom.form B (initialPoint (PlainHom.validStart h))
    (varAt (PlainHom.validFinish h) 2) (initialPoint both) (varAt both 2)) .nil

def validComponents (u v : Nat) : Forest [.valid (withComponents u v)] :=
  extend (validContext u v) (componentsForm u v)

-- The fresh i is now ambient. Position 4 is z. Under the ordinary
-- abstraction a is in position 5. Its type only depends on A.
abbrev scope (u v : Nat) (φ : Tope 1) : Block 1 5 :=
  { PlainHom.domain (withComponents u v) with guard := φ }

abbrev underArg (u v : Nat) (φ : Tope 1) := (scope u v φ).snoc (dom u 1 3)
private abbrev underFun (u v : Nat) (φ : Tope 1) := (scope u v φ).snoc (.pi (arrow u v 1 3))

variable {φ : Tope 1}

private def inArg (h : Forest [.valid (scope u v φ)]) :
    Forest [.valid (underArg u v φ)] :=
  extend h (.cons .elForm (varAt h 0) .nil)

private def functionForm (h : Forest [.valid (scope u v φ)]) :
    Forest [.form (scope u v φ) (.pi (arrow u v 1 3))] :=
  let A : Forest [.form (scope u v φ) (dom u 1 3)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (inArg h) 1) .nil) .nil

private def constantTyping (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (constant u v 1 2) (.pi (arrow u v 1 3))] :=
  .cons .lam (functionForm h ::ᶠ varAt (inArg h) 2) .nil

private def extendedProduct {D : TypeAt 1 5 level}
    (h : Forest [.valid ((scope u v φ).snoc D)]) :
    Forest [.form ((scope u v φ).snoc D) (.pi (arrow u v 1 4))] :=
  let A : Forest [.form ((scope u v φ).snoc D) (dom u 1 4)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def argumentConstant (h : Forest [.valid (underArg u v φ)]) :
    Forest [.typing (underArg u v φ) (constant u v 1 3) (.pi (arrow u v 1 4))] :=
  let A : Forest [.form (underArg u v φ) (dom u 1 4)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (extendedProduct h ::ᶠ varAt (extend h A) 2) .nil

private def inFun (h : Forest [.valid (scope u v φ)]) :
    Forest [.valid (underFun u v φ)] :=
  extend h (functionForm h)

private def funBody (h : Forest [.valid (underFun u v φ)]) :
    Forest [.typing (underFun u v φ) (operatorBody u v 1) (.pi (arrow u v 1 4))] :=
  let A : Forest [.form (underFun u v φ) (dom u 1 4)] := .cons .elForm (varAt h 0) .nil
  let ext := extend h A
  .cons .lam (extendedProduct h ::ᶠ .cons .app (ext ::ᶠ varAt ext 5 ::ᶠ varAt ext 6) .nil) .nil

private def LForm (h : Forest [.valid (scope u v φ)]) :
    Forest [.form (scope u v φ) (.pi (operatorType u v 1))] :=
  .cons .pi (functionForm h ::ᶠ extendedProduct (inFun h)) .nil

private def LTyping (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (L u v 1) (.pi (operatorType u v 1))] :=
  .cons .lam (LForm h ::ᶠ funBody (inFun h)) .nil

private def leftTyping (h : Forest [.valid (scope u v φ)]) (p : Presentation) :
    Forest [.typing (scope u v φ) (PlainHom.point (left u v 0 p)) (.pi (arrow u v 1 3))] :=
  match p with
  | .expanded =>
    let ha := inArg h
    .cons .lam (functionForm h ::ᶠ .cons .app (ha ::ᶠ varAt ha 3 ::ᶠ varAt ha 5) .nil) .nil
  | .applied =>
    .cons .app (h ::ᶠ LTyping h ::ᶠ varAt h 3) .nil

private def rightTyping (h : Forest [.valid (scope u v φ)]) (p : Presentation) :
    Forest [.typing (scope u v φ) (PlainHom.point (right u v 0 p)) (.pi (arrow u v 1 3))] :=
  match p with
  | .expanded =>
    let ha := inArg h
    .cons .lam
      (functionForm h ::ᶠ .cons .app (ha ::ᶠ argumentConstant ha ::ᶠ varAt ha 5) .nil) .nil
  | .applied =>
    .cons .app (h ::ᶠ LTyping h ::ᶠ constantTyping h) .nil

def targetForm (u v : Nat) (p : Presentation) :
    Forest [.form (withComponents u v) (.extension (target u v p))] :=
  let h := validComponents u v
  let both := PlainHom.validOverlap h
  PlainHom.form
    (functionForm (u := u) (v := v) (φ := (PlainHom.domain (withComponents u v)).guard)
      (PlainHom.validDomain h))
    (leftTyping (PlainHom.validStart h) p) (rightTyping (PlainHom.validFinish h) p)
    (leftTyping both p) (rightTyping both p)

-- z is applied with its actual dependent product label. Substitution for
-- position 6 leaves the application f a in the first face, not f z.
def atArgTyping (h : Forest [.valid (underArg u v φ)]) :
    Forest [.typing (underArg u v φ) (atArg u v) (.extension (component u v))] :=
  .cons .app (h ::ᶠ varAt h 4 ::ᶠ varAt h 5) .nil

-- To evaluate z a at i, recheck its own label over an independent j.
private abbrev nested (u v : Nat) (χ : Tope 2) : Block 2 6 :=
  { PlainHom.domain (underArg u v .top) with guard := χ }

private def nestedPoint {χ : Tope 2} (h : Forest [.valid (nested u v χ)]) :
    Forest [.typing (nested u v χ) (.app (arrow u v 2 4) (f 2 2) (argument 2)) (cod v 2 4)] :=
  .cons .app (h ::ᶠ varAt h 3 ::ᶠ varAt h 5) .nil

private def nestedForm (h : Forest [.valid (underArg u v φ)]) :
    Forest [.form (underArg u v φ) (.extension (component u v))] :=
  let B : Forest [.form (PlainHom.domain (underArg u v φ)) (cod v 2 4)] :=
    .cons .elForm (varAt (PlainHom.validDomain h) 1) .nil
  let both := PlainHom.validOverlap h
  PlainHom.form B (nestedPoint (PlainHom.validStart h)) (varAt (PlainHom.validFinish h) 2)
    (nestedPoint both) (varAt both 2)

/-- The term is well typed on the full interval, before checking either patch. -/
def bodyTyping (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (body u v) (.pi (arrow u v 1 3))] :=
  let ha := inArg h
  let B : Forest [.form (underArg u v φ) (cod v 1 4)] := .cons .elForm (varAt ha 1) .nil
  let ev : Forest [.typing (underArg u v φ)
      (.eval (component u v) (atArg u v) tuple) (cod v 1 4)] :=
    .cons .eval (nestedForm ha ::ᶠ atArgTyping ha ::ᶠ leaf .entails ::ᶠ B) .nil
  .cons .lam (functionForm h ::ᶠ ev) .nil

/-- Force the source patch under the ordinary binder. -/
def leftExpanded (h : Forest [.valid (scope u v φ)]) (first : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (left u v 1 .expanded) (.pi (arrow u v 1 3))] :=
  let ha := inArg h
  let atZero := PlainHom.fromStart tuple first ha (atArgTyping ha)
  .cons .lamEq (functionForm h ::ᶠ atZero) .nil

/-- At one, z a returns b. Before lifting the equation under λ, reverse
the computation of (λ _. b) a to reach the actual second endpoint. -/
def rightExpanded (h : Forest [.valid (scope u v φ)]) (last : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (right u v 1 .expanded) (.pi (arrow u v 1 3))] :=
  let ha := inArg h
  let atOne := PlainHom.fromFinish tuple last ha (atArgTyping ha)
  let A : Forest [.form (underArg u v φ) (dom u 1 4)] := .cons .elForm (varAt ha 0) .nil
  let ga := Tm.app (arrow u v 1 4) (constant u v 1 3) (argument 1)
  let beta : Forest [.termEq (underArg u v φ) ga (b 1 3) (cod v 1 4)] :=
    .cons .piBeta (extendedProduct ha ::ᶠ varAt (extend ha A) 2 ::ᶠ ha ::ᶠ varAt ha 5) .nil
  let inner : Forest [.termEq (underArg u v φ)
      (.eval (component u v) (atArg u v) tuple) ga (cod v 1 4)] :=
    .cons .transTerm (atOne ::ᶠ .cons .symmTerm beta .nil) .nil
  .cons .lamEq (functionForm h ::ᶠ inner) .nil

/-- β for the expansion operator on f. Its result still contains a lambda. -/
def leftBeta (h : Forest [.valid (scope u v φ)]) :
    Forest [.termEq (scope u v φ) (left u v 1 .applied) (left u v 1 .expanded)
      (.pi (arrow u v 1 3))] :=
  .cons .piBeta (LForm h ::ᶠ funBody (inFun h) ::ᶠ h ::ᶠ varAt h 3) .nil

/-- β for L on g preserves the application of g to the bound variable. -/
def rightBeta (h : Forest [.valid (scope u v φ)]) :
    Forest [.termEq (scope u v φ) (right u v 1 .applied) (right u v 1 .expanded)
      (.pi (arrow u v 1 3))] :=
  .cons .piBeta (LForm h ::ᶠ funBody (inFun h) ::ᶠ h ::ᶠ constantTyping h) .nil

def leftAgreement (h : Forest [.valid (scope u v φ)]) (p : Presentation) (first : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (PlainHom.point (left u v 0 p))
      (.pi (arrow u v 1 3))] :=
  match p with
  | .expanded => leftExpanded h first
  | .applied =>
    .cons .transTerm (leftExpanded h first ::ᶠ .cons .symmTerm (leftBeta h) .nil) .nil

def rightAgreement (h : Forest [.valid (scope u v φ)]) (p : Presentation) (last : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (PlainHom.point (right u v 0 p))
      (.pi (arrow u v 1 3))] :=
  match p with
  | .expanded => rightExpanded h last
  | .applied =>
    .cons .transTerm (rightExpanded h last ::ᶠ .cons .symmTerm (rightBeta h) .nil) .nil

def sectionCertificate (u v : Nat) (p : Presentation) (first last : Nat) :
    Forest [.typing (withComponents u v) (.abs (target u v p) (body u v))
      (.extension (target u v p))] :=
  let h := validComponents u v
  PlainHom.intro (targetForm u v p)
    (bodyTyping (u := u) (v := v) (φ := (PlainHom.domain (withComponents u v)).guard)
      (PlainHom.validDomain h))
    (leftAgreement (u := u) (v := v) (φ := (PlainHom.start (withComponents u v)).guard)
      (PlainHom.validStart h) p first)
    (rightAgreement (u := u) (v := v) (φ := (PlainHom.finish (withComponents u v)).guard)
      (PlainHom.validFinish h) p last)

def certificate (u v : Nat) (p : Presentation) (first last : Nat) : Forest (goals u v p) :=
  let product : Forest [.form (context u v) (type u v p)] :=
    .cons .pi (componentsForm u v ::ᶠ targetForm u v p) .nil
  validContext u v ::ᶠ .cons .lam (product ::ᶠ sectionCertificate u v p first last) .nil

/-- After weakening under the incoming section, P is literally the type
returned by the forward map. This says nothing about the two composites. -/
theorem components_weaken (u v : Nat) :
    (Ty.pi (components u v)).subst (Substitution.weakenTerm (root 0 4)) =
      .pi (FinalityComponents.inner u v) := rfl

theorem checked_of_replay (u v : Nat) (p : Presentation) (proof : Forest (goals u v p))
    (ok : (verifyTyping proof).isSome = true) :
    CheckedTyping (context u v) (term u v p) (type u v p) :=
  verifyTyping_sound ok

/-- For either presentation, replay at arbitrary supplied natural levels. -/
theorem replay (u v : Nat) (p : Presentation) :
    (verifyTyping (certificate u v p 0 1)).isSome = true := by
  -- As in FinalityComponents.replay, the kernel checks Eq.refl true
  -- on the open levels. Split only on the syntax of the two endpoints.
  cases p <;> run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) (p : Presentation) :
    CheckedTyping (context u v) (term u v p) (type u v p) :=
  checked_of_replay u v p _ (replay u v p)

end RzkSource.C1.FinalityTranspose
