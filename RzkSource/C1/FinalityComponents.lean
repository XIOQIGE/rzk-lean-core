import RzkSource.C1.PlainHom
import RzkCore.C1.Levels
import Lean.Elab.Tactic.Basic

/-!
# The forward components map into a constant function

For supplied natural levels u and v, the standing block contains
A : U u, B : U v, b : El B and f : El A → El B. Components of a section
η from f to the constant function at b are directed arrows from f a to b.
The template is the constant-family case of ev-components-nat-trans used
in the proof of constant finality (#1799, #2365). The proof uses no η rule,
FunExt or contraction hypothesis. Inverse laws and source matching are open.
-/

namespace RzkSource.C1.FinalityComponents

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

abbrev dom (u k n : Nat) : TypeAt k (n + 2) u :=
  .el u (.var (⟨0, by omega⟩ : Fin (n + 2)))
abbrev cod (v k n : Nat) : TypeAt k (n + 2) v :=
  .el v (.var (⟨1, by omega⟩ : Fin (n + 2)))
abbrev arrow (u v k n : Nat) : Binder IntervalExpr Tope (root k (n + 2)) u v :=
  .mk (dom u k n) (cod v k (n + 1))

abbrev b (k n : Nat) : Term k (n + 3) := .var (⟨2, by omega⟩ : Fin (n + 3))
abbrev f (k n : Nat) : Term k (n + 4) := .var (⟨3, by omega⟩ : Fin (n + 4))
abbrev constant (u v k n : Nat) : Term k (n + 3) :=
  .lam (arrow u v k (n + 1)) (b k (n + 1))

private abbrev codes (u v : Nat) : Block 0 2 :=
  ((Block.empty .top).snoc (.universe u)).snoc (.universe v)
private abbrev pointed (u v : Nat) := (codes u v).snoc (cod v 0 0)

def context (u v : Nat) : Block 0 4 :=
  (pointed u v).snoc (.pi (arrow u v 0 1))

/-- The source is hom T f (λ _. b) in T = El A → El B, weakened as needed. -/
def incoming (u v k n : Nat) : Label k (n + 4) 1 (max u v) :=
  PlainHom.label (.pi (arrow u v k (n + 2))) (f k n) (constant u v k (n + 1))

abbrev sectionVar (k : Nat) : Term k 6 := .var (4 : Fin 6)
abbrev argument (k : Nat) : Term k 6 := .var (5 : Fin 6)

def component (u v : Nat) : Label 0 6 1 v :=
  PlainHom.label (cod v 0 4) (.app (arrow u v 0 4) (f 0 2) (argument 0)) (b 0 3)

def inner (u v : Nat) : Binder IntervalExpr Tope (root 0 5) u v :=
  .mk (dom u 0 3) (.extension (component u v))

def outer (u v : Nat) : Binder IntervalExpr Tope (root 0 4) (max u v) (max u v) :=
  .mk (.extension (incoming u v 0 0)) (.pi (inner u v))

abbrev coord : IntervalExpr 1 := .coord 0
abbrev tuple : ShapeTuple 1 1 := fun _ => coord

/-- In the fresh i-scope first evaluate the section at i, then apply to a. -/
def body (u v : Nat) : Term 1 6 :=
  .app (arrow u v 1 4) (.eval (incoming u v 1 2) (sectionVar 1) tuple) (argument 1)

def term (u v : Nat) : Term 0 4 :=
  .lam (outer u v) (.lam (inner u v) (.abs (component u v) (body u v)))

def type (u v : Nat) : TypeAt 0 4 (max (max u v) (max u v)) := .pi (outer u v)

abbrev goals (u v : Nat) : List Goal :=
  [.valid (context u v), .typing (context u v) (term u v) (type u v)]

open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

variable {u v : Nat}

private def varAt {Γ : Block k n} (h : Forest [.valid Γ]) (i : Fin n) :
    Forest [.typing Γ (.var i) (Γ.lookup i).type] :=
  .cons (.lookup i) h .nil

private def extend {Γ : Block k n} {A : TypeAt k n level}
    (h : Forest [.valid Γ]) (hA : Forest [.form Γ A]) : Forest [.valid (Γ.snoc A)] :=
  .cons .snoc (h ::ᶠ hA) .nil

private def validContext (u v : Nat) : Forest [.valid (context u v)] :=
  let h : Forest [.valid (codes u v)] :=
    extend (extend (leaf .empty) (leaf .universeForm)) (leaf .universeForm)
  let hb : Forest [.valid (pointed u v)] := extend h (.cons .elForm (varAt h 1) .nil)
  let A : Forest [.form (pointed u v) (dom u 0 1)] := .cons .elForm (varAt hb 0) .nil
  let B : Forest [.form ((pointed u v).snoc (dom u 0 1)) (cod v 0 2)] :=
    .cons .elForm (varAt (extend hb A) 1) .nil
  extend hb (.cons .pi (A ::ᶠ B) .nil)

-- Check the incoming hom before opening η and a.
private abbrev incomingScope (u v : Nat) (φ : Tope 1) : Block 1 4 :=
  { PlainHom.domain (context u v) with guard := φ }

private def functionForm {φ : Tope 1} (h : Forest [.valid (incomingScope u v φ)]) :
    Forest [.form (incomingScope u v φ) (.pi (arrow u v 1 2))] :=
  let A : Forest [.form (incomingScope u v φ) (dom u 1 2)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def constantTyping {φ : Tope 1} (h : Forest [.valid (incomingScope u v φ)]) :
    Forest [.typing (incomingScope u v φ) (constant u v 1 1) (.pi (arrow u v 1 2))] :=
  let A : Forest [.form (incomingScope u v φ) (dom u 1 2)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (functionForm h ::ᶠ varAt (extend h A) 2) .nil

def incomingForm (u v : Nat) :
    Forest [.form (context u v) (.extension (incoming u v 0 0))] :=
  let h := validContext u v
  let both := PlainHom.validOverlap h
  PlainHom.form (functionForm (PlainHom.validDomain h))
    (varAt (PlainHom.validStart h) 3) (constantTyping (PlainHom.validFinish h))
    (varAt both 3) (constantTyping both)

abbrev withSection (u v : Nat) := (context u v).snoc (.extension (incoming u v 0 0))
abbrev withArgument (u v : Nat) := (withSection u v).snoc (dom u 0 3)

private def validSection (u v : Nat) : Forest [.valid (withSection u v)] :=
  extend (validContext u v) (incomingForm u v)

private def argumentForm (u v : Nat) : Forest [.form (withSection u v) (dom u 0 3)] :=
  .cons .elForm (varAt (validSection u v) 0) .nil

def validArgument (u v : Nat) : Forest [.valid (withArgument u v)] :=
  extend (validSection u v) (argumentForm u v)

-- The fresh coordinate i is ambient here. The weakened section retains
-- its own coordinate at position 1. Its evaluation tuple selects position 0.
abbrev scope (u v : Nat) (φ : Tope 1) : Block 1 6 :=
  { PlainHom.domain (withArgument u v) with guard := φ }

def sectionTyping {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (sectionVar 1) (.extension (incoming u v 1 2))] :=
  varAt h 4

private def atArgument {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (.app (arrow u v 1 4) (f 1 2) (argument 1)) (cod v 1 4)] :=
  .cons .app (h ::ᶠ varAt h 3 ::ᶠ varAt h 5) .nil

def componentForm (u v : Nat) :
    Forest [.form (withArgument u v) (.extension (component u v))] :=
  let h := validArgument u v
  let Δ := PlainHom.validDomain h
  let B : Forest [.form (PlainHom.domain (withArgument u v)) (cod v 1 4)] :=
    .cons .elForm (varAt Δ 1) .nil
  let both := PlainHom.validOverlap h
  PlainHom.form B (atArgument (PlainHom.validStart h)) (varAt (PlainHom.validFinish h) 2)
    (atArgument both) (varAt both 2)

-- The evaluation rule rechecks the label in the larger block. Its own
-- endpoint agreements live over j (position 1), independently of i.
private abbrev nested (u v : Nat) (χ : Tope 2) : Block 2 6 :=
  { PlainHom.domain (scope u v .top) with guard := χ }

private def nestedProduct {χ : Tope 2} (h : Forest [.valid (nested u v χ)]) :
    Forest [.form (nested u v χ) (.pi (arrow u v 2 4))] :=
  let A : Forest [.form (nested u v χ) (dom u 2 4)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def nestedConstant {χ : Tope 2} (h : Forest [.valid (nested u v χ)]) :
    Forest [.typing (nested u v χ) (constant u v 2 3) (.pi (arrow u v 2 4))] :=
  let A : Forest [.form (nested u v χ) (dom u 2 4)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (nestedProduct h ::ᶠ varAt (extend h A) 2) .nil

private def nestedForm {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.form (scope u v φ) (.extension (incoming u v 1 2))] :=
  let Δ := PlainHom.validDomain h
  let last := PlainHom.validFinish h
  let both := PlainHom.validOverlap h
  PlainHom.form (nestedProduct (u := u) (v := v) (χ := (PlainHom.domain (scope u v φ)).guard) Δ)
    (varAt (PlainHom.validStart h) 3) (nestedConstant last)
    (varAt both 3) (nestedConstant both)

private def resultProduct {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.form (scope u v φ) (.pi (arrow u v 1 4))] :=
  let A : Forest [.form (scope u v φ) (dom u 1 4)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

/-- Check the application everywhere on the given scope, without forcing a patch. -/
def bodyTyping {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (body u v) (cod v 1 4)] :=
  let ev : Forest [.typing (scope u v φ)
      (.eval (incoming u v 1 2) (sectionVar 1) tuple) (.pi (arrow u v 1 4))] :=
    .cons .eval (nestedForm h ::ᶠ sectionTyping h ::ᶠ leaf .entails ::ᶠ resultProduct h) .nil
  .cons .app (h ::ᶠ ev ::ᶠ varAt h 5) .nil

private def sameArgument {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.termEq (scope u v φ) (argument 1) (argument 1) (dom u 1 4)] :=
  .cons .reflTerm (varAt h 5) .nil

/-- Replay tests that the current guard forces the initial endpoint. -/
def leftAgreement {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) (first : Nat) :
    Forest [.termEq (scope u v φ) (body u v)
      (.app (arrow u v 1 4) (f 1 2) (argument 1)) (cod v 1 4)] :=
  let atZero := PlainHom.fromStart tuple first h (sectionTyping h)
  .cons .appEq (h ::ᶠ atZero ::ᶠ sameArgument h) .nil

/-- The terminal patch gives a constant function. Use typed β after application. -/
def rightAgreement {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) (last : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (b 1 3) (cod v 1 4)] :=
  let atOne := PlainHom.fromFinish tuple last h (sectionTyping h)
  let rhs := Tm.app (arrow u v 1 4) (constant u v 1 3) (argument 1)
  let applied : Forest [.termEq (scope u v φ) (body u v) rhs (cod v 1 4)] :=
    .cons .appEq (h ::ᶠ atOne ::ᶠ sameArgument h) .nil
  let A : Forest [.form (scope u v φ) (dom u 1 4)] := .cons .elForm (varAt h 0) .nil
  let beta : Forest [.termEq (scope u v φ) rhs (b 1 3) (cod v 1 4)] :=
    .cons .piBeta (resultProduct h ::ᶠ varAt (extend h A) 2 ::ᶠ h ::ᶠ varAt h 5) .nil
  .cons .transTerm (applied ::ᶠ beta) .nil

/-- The first and last requests are checked separately. No endpoint-only
argument can replace the body typing on the full interval. -/
def sectionCertificate (u v first last : Nat) :
    Forest [.typing (withArgument u v) (.abs (component u v) (body u v))
      (.extension (component u v))] :=
  let h := validArgument u v
  let whole := PlainHom.validDomain h
  let left := PlainHom.validStart h
  let right := PlainHom.validFinish h
  PlainHom.intro (componentForm u v)
    (bodyTyping (u := u) (v := v) (φ := (PlainHom.domain (withArgument u v)).guard) whole)
    (leftAgreement (u := u) (v := v) (φ := (PlainHom.start (withArgument u v)).guard) left first)
    (rightAgreement (u := u) (v := v) (φ := (PlainHom.finish (withArgument u v)).guard) right last)

/-- Close the ordinary argument, then the section. Both original codes,
the chosen point and the incoming function remain in the context. -/
def certificate (u v first last : Nat) : Forest (goals u v) :=
  let pi : Forest [.form (withSection u v) (.pi (inner u v))] :=
    .cons .pi (argumentForm u v ::ᶠ componentForm u v) .nil
  let outerPi : Forest [.form (context u v) (type u v)] :=
    .cons .pi (incomingForm u v ::ᶠ pi) .nil
  validContext u v ::ᶠ .cons .lam
    (outerPi ::ᶠ .cons .lam (pi ::ᶠ sectionCertificate u v first last) .nil) .nil

theorem checked_of_replay (u v : Nat) (proof : Forest (goals u v))
    (ok : (verifyTyping proof).isSome = true) :
    CheckedTyping (context u v) (term u v) (type u v) :=
  verifyTyping_sound ok
/-- Replay the canonical certificate for any supplied pair of levels. -/
theorem replay (u v : Nat) :
    (verifyTyping (certificate u v 0 1)).isSome = true := by
  -- Supply exactly Eq.refl true to Lean's kernel. As with decide +kernel
  -- for closed examples, this avoids normalizing the large forest twice.
  -- Here the goal also has two free natural parameters.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) : CheckedTyping (context u v) (term u v) (type u v) :=
  checked_of_replay u v _ (replay u v)

end RzkSource.C1.FinalityComponents
