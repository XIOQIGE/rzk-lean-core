import RzkSource.C1.PlainHom
import RzkCore.C1.Levels
import Lean.Elab.Tactic.Basic

/-!
# Evaluation at the identity

The annotated C1 map for Examples 0.1 Y (#2370), after expanding the
definition of hom. A, a and C remain free. The transformation is abstracted
last. Its codomain is the decoding of an application of the variable C.
This uses neither covariance nor Segal structure. Recovering the expansion
from source and proving the equivalence remain separate obligations.
-/

namespace RzkSource.C1.YonedaEvaluation

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

abbrev obj (u k n : Nat) : TypeAt k (n + 1) u :=
  .el u (.var (0 : Fin (n + 1)))

abbrev base (k n : Nat) : Term k (n + 2) :=
  .var (⟨1, by omega⟩ : Fin (n + 2))

abbrev family (n : Nat) : Term 0 (n + 3) :=
  .var (⟨2, by omega⟩ : Fin (n + 3))

abbrev familyBinder (u v n : Nat) : Binder IntervalExpr Tope (root 0 (n + 1)) u (v + 1) :=
  .mk (obj u 0 n) (.universe v)

abbrev value (u v n : Nat) (z : Term 0 (n + 3)) : TypeAt 0 (n + 3) v :=
  .el v (.app (familyBinder u v (n + 2)) (family n) z)

private abbrev pointed (u : Nat) : Block 0 2 :=
  ((Block.empty .top).snoc (.universe u)).snoc (obj u 0 0)

def context (u v : Nat) : Block 0 3 :=
  (pointed u).snoc (.pi (familyBinder u v 1))

/-- Quoting the plain extension and decoding that code are explicit. -/
def hom (u n : Nat) (z : Term 0 (n + 3)) : Label 0 (n + 3) 1 u :=
  PlainHom.label (obj u 0 (n + 2)) (base 0 (n + 1)) z

abbrev decoded (u n : Nat) (z : Term 0 (n + 3)) : TypeAt 0 (n + 3) u :=
  .el u (.quote (.extension (hom u n z)))

/-- In the codomain of the arrow z keeps its slot across the arrow argument. -/
def arrow (u v n : Nat) : Binder IntervalExpr Tope (root 0 (n + 4)) u v :=
  .mk (decoded u (n + 1) (.var (Fin.last (n + 3))))
    (value u v (n + 2) (.var (Fin.last (n + 3)).castSucc))

def transform (u v n : Nat) : Binder IntervalExpr Tope (root 0 (n + 3)) u (max u v) :=
  .mk (obj u 0 (n + 2)) (.pi (arrow u v n))

def result (u v : Nat) :
    Binder IntervalExpr Tope (root 0 3) (max u (max u v)) v :=
  .mk (.pi (transform u v 0)) (value u v 1 (base 0 2))

abbrev withMap (u v : Nat) := (context u v).snoc (.pi (transform u v 0))

def atBase (u v : Nat) : Binder IntervalExpr Tope (root 0 4) u v :=
  .mk (decoded u 1 (base 0 2)) (value u v 2 (base 0 3))

def identity (u : Nat) : Term 0 4 := .abs (hom u 1 (base 0 2)) (base 1 2)

def specialized (u v : Nat) : Term 0 4 :=
  .app (transform u v 1) (.var (3 : Fin 4)) (base 0 2)

def body (u v : Nat) : Term 0 4 :=
  .app (atBase u v) (specialized u v) (identity u)

def term (u v : Nat) : Term 0 3 := .lam (result u v) (body u v)
def type (u v : Nat) : TypeAt 0 3 (max (max u (max u v)) v) := .pi (result u v)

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

def validContext (u v : Nat) : Forest [.valid (context u v)] :=
  let h : Forest [.valid ((Block.empty .top).snoc (.universe u))] :=
    extend (leaf .empty) (leaf .universeForm)
  let ha : Forest [.valid (pointed u)] := extend h (.cons .elForm (varAt h 0) .nil)
  let A : Forest [.form (pointed u) (obj u 0 1)] := .cons .elForm (varAt ha 0) .nil
  extend ha (.cons .pi (A ::ᶠ leaf .universeForm) .nil)

private def decode {Γ : Block k n} {A : TypeAt k n level} (ha : Forest [.form Γ A]) :
    Forest [.form Γ (.el level (.quote A))] :=
  .cons .elForm (.cons .quote (ha ::ᶠ leaf .universeForm) .nil) .nil

private abbrev withZ (u v : Nat) := (context u v).snoc (obj u 0 2)

private def objectForm (u v : Nat) : Forest [.form (context u v) (obj u 0 2)] :=
  .cons .elForm (varAt (validContext u v) 0) .nil

/-- Before substituting a for z, the two endpoints are distinct variables. -/
def homForm (u v : Nat) :
    Forest [.form (withZ u v) (.extension (hom u 1 (.var (3 : Fin 4))))] :=
  let h := extend (validContext u v) (objectForm u v)
  let both := PlainHom.validOverlap h
  PlainHom.form (.cons .elForm (varAt (PlainHom.validDomain h) 0) .nil)
    (varAt (PlainHom.validStart h) 1) (varAt (PlainHom.validFinish h) 3)
    (varAt both 1) (varAt both 3)

def transformForm (u v : Nat) :
    Forest [.form (context u v) (.pi (transform u v 0))] :=
  let h := extend (validContext u v) (objectForm u v)
  let D := decode (homForm u v)
  let Δ := extend h D
  let val : Forest [.form ((withZ u v).snoc (decoded u 1 (.var (3 : Fin 4))))
      (value u v 2 (.var (3 : Fin 5)))] :=
    .cons .elForm (.cons .app (Δ ::ᶠ varAt Δ 2 ::ᶠ varAt Δ 3) .nil) .nil
  .cons .pi (objectForm u v ::ᶠ .cons .pi (D ::ᶠ val) .nil) .nil

def validMap (u v : Nat) : Forest [.valid (withMap u v)] :=
  extend (validContext u v) (transformForm u v)

private def diagonal (u v : Nat) :
    Forest [.form (withMap u v) (.extension (hom u 1 (base 0 2)))] :=
  let h := validMap u v
  let atBoth := varAt (PlainHom.validOverlap h) 1
  PlainHom.form (.cons .elForm (varAt (PlainHom.validDomain h) 0) .nil)
    (varAt (PlainHom.validStart h) 1) (varAt (PlainHom.validFinish h) 1)
    atBoth atBoth

/-- Introduce the constant section. The negative control attempts to use
contradiction on a live face, leaving both typings and the judgment intact. -/
def identitySection (u v : Nat) (badFace : Bool) :
    Forest [.typing (withMap u v) (identity u) (.extension (hom u 1 (base 0 2)))] :=
  let h := validMap u v
  let ht := varAt (PlainHom.validDomain h) 1
  let h₀ := varAt (PlainHom.validStart h) 1
  let h₁ := varAt (PlainHom.validFinish h) 1
  let agree : Forest [.termEq (PlainHom.finish (withMap u v))
      (base 1 2) (base 1 2) (obj u 1 3)] :=
    if badFace then .cons .falseTermEq (h₁ ::ᶠ h₁ ::ᶠ leaf .entails) .nil
    else .cons .reflTerm h₁ .nil
  PlainHom.intro (diagonal u v) ht (.cons .reflTerm h₀ .nil) agree

/-- Convert from the extension to the actual decoded hom expected by φ a. -/
def identityTyping (u v : Nat) (badFace : Bool) :
    Forest [.typing (withMap u v) (identity u) (decoded u 1 (base 0 2))] :=
  let ext := diagonal u v
  let D := decode ext
  let eq : Forest [.typeEq (withMap u v) (decoded u 1 (base 0 2))
      (.extension (hom u 1 (base 0 2)))] := .cons .elQuote (D ::ᶠ ext) .nil
  .cons .convert (identitySection u v badFace ::ᶠ .cons .symmType eq .nil ::ᶠ D) .nil

/-- z := a acts on both the code of the hom and the value family under
the remaining binder. This step has not yet used the identity section. -/
def specialize (u v : Nat) :
    Forest [.typing (withMap u v) (specialized u v) (.pi (atBase u v))] :=
  let h := validMap u v
  .cons .app (h ::ᶠ varAt h 3 ::ᶠ varAt h 1) .nil

def evaluate (u v : Nat) (badFace : Bool) :
    Forest [.typing (withMap u v) (body u v) (value u v 1 (base 0 2))] :=
  .cons .app (validMap u v ::ᶠ specialize u v ::ᶠ identityTyping u v badFace) .nil

def certificate (u v : Nat) (badFace : Bool) : Forest (goals u v) :=
  let h := validMap u v
  let val : Forest [.form (withMap u v) (value u v 1 (base 0 2))] :=
    .cons .elForm (.cons .app (h ::ᶠ varAt h 2 ::ᶠ varAt h 1) .nil) .nil
  let formed : Forest [.form (context u v) (type u v)] :=
    .cons .pi (transformForm u v ::ᶠ val) .nil
  validContext u v ::ᶠ .cons .lam (formed ::ᶠ evaluate u v badFace) .nil

theorem checked_of_replay (u v : Nat) (p : Forest (goals u v))
    (ok : (verifyTyping p).isSome = true) :
    CheckedTyping (context u v) (term u v) (type u v) :=
  verifyTyping_sound ok

/-- Check the canonical forest, using reflexivity on both live faces. -/
theorem replay (u v : Nat) :
    (verifyTyping (certificate u v false)).isSome = true := by
  -- As in FinalityComponents, let the kernel compare the full forest
  -- against true once, with u and v still free.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) : CheckedTyping (context u v) (term u v) (type u v) :=
  checked_of_replay u v _ (replay u v)

end RzkSource.C1.YonedaEvaluation
