import RzkSource.C1.FinalityTranspose

/-!
# Postcomposition on the hom into a constant function

Work over A, B, b and f as in FinalityComponents. Write F = El A → El B,
g = λ _. b and H = hom F f g. For neutral k : F → F, the codomain D(k)
is hom F (k f) (k g). This is θ in the proposed induction motive of Hub
#707. Even for the identity operator, keep the two endpoint applications.
-/

namespace RzkSource.C1.FinalityPostcomposition

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (dom cod arrow b f constant context incoming tuple varAt extend validContext)
open FinalityTranspose (operatorType L)
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

abbrev endo (u v : Nat) :
    Binder IntervalExpr Tope (root 0 4) (max u v) (max u v) :=
  .mk (.pi (arrow u v 0 2)) (.pi (arrow u v 0 3))

abbrev underK (u v : Nat) := (context u v).snoc (.pi (endo u v))
abbrev underH (u v : Nat) := (underK u v).snoc (.extension (incoming u v 0 1))

abbrev op (u v s : Nat) :
    Binder IntervalExpr Tope (root s 6) (max u v) (max u v) :=
  .mk (.pi (arrow u v s 4)) (.pi (arrow u v s 5))

abbrev act (u v s : Nat) (w : Term s 6) : Term s 6 :=
  .app (op u v s) (.var (4 : Fin 6)) w

def target (u v : Nat) : Label 0 6 1 (max u v) :=
  PlainHom.label (.pi (arrow u v 0 4)) (act u v 0 (f 0 2)) (act u v 0 (constant u v 0 3))

abbrev inner (u v : Nat) :
    Binder IntervalExpr Tope (root 0 5) (max u v) (max u v) :=
  .mk (.extension (incoming u v 0 1)) (.extension (target u v))

abbrev outer (u v : Nat) :
    Binder IntervalExpr Tope (root 0 4) (max (max u v) (max u v)) (max (max u v) (max u v)) :=
  .mk (.pi (endo u v)) (.pi (inner u v))

def body (u v : Nat) : Term 1 6 :=
  act u v 1 (.eval (incoming u v 1 2) (.var (5 : Fin 6)) tuple)

def theta (u v : Nat) : Term 0 5 :=
  .lam (inner u v) (.abs (target u v) (body u v))

def term (u v : Nat) : Term 0 4 := .lam (outer u v) (theta u v)

abbrev goals (u v : Nat) : List Goal :=
  [.valid (context u v), .typing (context u v) (term u v) (.pi (outer u v))]

/-- The two ends of the proposed path. No path or η rule is assumed. -/
inductive Choice where
  | identity
  | expansion

def operator (u v : Nat) : Choice → Term 0 4
  | .identity => .lam (endo u v) (.var (4 : Fin 5))
  | .expansion => .lam (endo u v)
      (.lam (arrow u v 0 3) (.app (arrow u v 0 4) (.var (4 : Fin 6)) (.var (5 : Fin 6))))

def under (u v s : Nat) : Choice → Term s 5
  | .identity => .lam (operatorType u v s) (.var (5 : Fin 6))
  | .expansion => L u v s

def specialized (u v : Nat) (p : Choice) : Label 0 5 1 (max u v) :=
  PlainHom.label (.pi (arrow u v 0 3))
    (.app (operatorType u v 0) (under u v 0 p) (f 0 1))
    (.app (operatorType u v 0) (under u v 0 p) (constant u v 0 2))

abbrev result (u v : Nat) (p : Choice) :
    Binder IntervalExpr Tope (root 0 4) (max u v) (max u v) :=
  .mk (.extension (incoming u v 0 0)) (.extension (specialized u v p))

def specializedTerm (u v : Nat) (p : Choice) : Term 0 4 :=
  .lam (result u v p) (.abs (specialized u v p)
    (.app (operatorType u v 1) (under u v 1 p)
      (.eval (incoming u v 1 1) (.var (4 : Fin 5)) tuple)))

abbrev appliedGoals (u v : Nat) (p : Choice) : List Goal :=
  [.valid (context u v), .termEq (context u v)
    (.app (outer u v) (term u v) (operator u v p)) (specializedTerm u v p) (.pi (result u v p))]

theorem atL (u v : Nat) :
    specialized u v .expansion = FinalityTranspose.target u v .applied := rfl

theorem insert (u v : Nat) (p : Choice) :
    (Ty.pi (inner u v)).subst (Substitution.single (operator u v p)) =
      .pi (result u v p) ∧
    (theta u v).subst (Substitution.single (operator u v p)) =
      specializedTerm u v p := by
  -- Check definitional equality by kernel reflexivity in each branch.
  cases p <;> constructor <;> run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (_, _, rhs) := ty.consumeMData.eq? | throwError "expected equality: {ty}"
    g.assign (← Lean.Meta.mkEqRefl rhs)

variable {u v : Nat}

-- Form the endomorphism type and type the two operators in the
-- unextended block. The fresh argument of L comes after its function.
private def formF (u v : Nat) :
    Forest [.form (context u v) (.pi (arrow u v 0 2))] :=
  let h := validContext u v
  let A : Forest [.form (context u v) (dom u 0 2)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private abbrev withFun (u v : Nat) := (context u v).snoc (.pi (arrow u v 0 2))

private def extendedF (u v : Nat) :
    Forest [.form (withFun u v) (.pi (arrow u v 0 3))] :=
  let h := extend (validContext u v) (formF u v)
  let A : Forest [.form (withFun u v) (dom u 0 3)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

def endoForm (u v : Nat) : Forest [.form (context u v) (.pi (endo u v))] :=
  .cons .pi (formF u v ::ᶠ extendedF u v) .nil

def operatorTyping (u v : Nat) (p : Choice) :
    Forest [.typing (context u v) (operator u v p) (.pi (endo u v))] :=
  let h := extend (validContext u v) (formF u v)
  match p with
  | .identity => .cons .lam (endoForm u v ::ᶠ varAt h 4) .nil
  | .expansion =>
    let A : Forest [.form (withFun u v) (dom u 0 3)] := .cons .elForm (varAt h 0) .nil
    let hx := extend h A
    .cons .lam (endoForm u v ::ᶠ .cons .lam
      (extendedF u v ::ᶠ .cons .app (hx ::ᶠ varAt hx 4 ::ᶠ varAt hx 5) .nil) .nil) .nil

def validK (u v : Nat) : Forest [.valid (underK u v)] :=
  extend (validContext u v) (endoForm u v)

private abbrev input (u v : Nat) (φ : Tope 1) : Block 1 5 :=
  { PlainHom.domain (underK u v) with guard := φ }

private def inputF {φ : Tope 1} (h : Forest [.valid (input u v φ)]) :
    Forest [.form (input u v φ) (.pi (arrow u v 1 3))] :=
  let A : Forest [.form (input u v φ) (dom u 1 3)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def inputConstant {φ : Tope 1} (h : Forest [.valid (input u v φ)]) :
    Forest [.typing (input u v φ) (constant u v 1 2) (.pi (arrow u v 1 3))] :=
  let A : Forest [.form (input u v φ) (dom u 1 3)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (inputF h ::ᶠ varAt (extend h A) 2) .nil

def inputForm (u v : Nat) :
    Forest [.form (underK u v) (.extension (incoming u v 0 1))] :=
  let h := validK u v
  let both := PlainHom.validOverlap h
  PlainHom.form (inputF (PlainHom.validDomain h))
    (varAt (PlainHom.validStart h) 3) (inputConstant (PlainHom.validFinish h))
    (varAt both 3) (inputConstant both)

def validH (u v : Nat) : Forest [.valid (underH u v)] :=
  extend (validK u v) (inputForm u v)

/-- The same telescope serves in two shape scopes. First it has the
outer coordinate i. While checking the type of h it also has a fresh j.
Keep the actual guard of each caller, including the two restrictions. -/
abbrev scope (u v : Nat) {s : Nat} (φ : Tope s) : Block s 6 :=
  let Γ := (((Block.empty φ).snoc (.universe u)).snoc (.universe v)).snoc (cod v s 0)
  let Δ := Γ.snoc (.pi (arrow u v s 1))
  let k := Δ.snoc (.pi (.mk (.pi (arrow u v s 2)) (.pi (arrow u v s 3))))
  k.snoc (.extension (incoming u v s 1))

private def resultF {φ : Tope s} (h : Forest [.valid (scope u v φ)]) :
    Forest [.form (scope u v φ) (.pi (arrow u v s 4))] :=
  let A : Forest [.form (scope u v φ) (dom u s 4)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def resultConstant {φ : Tope s} (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (constant u v s 3) (.pi (arrow u v s 4))] :=
  let A : Forest [.form (scope u v φ) (dom u s 4)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (resultF h ::ᶠ varAt (extend h A) 2) .nil

private def leftTyping {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (act u v 1 (f 1 2)) (.pi (arrow u v 1 4))] :=
  .cons .app (h ::ᶠ varAt h 4 ::ᶠ varAt h 3) .nil

private def rightTyping {φ : Tope 1} (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (act u v 1 (constant u v 1 3)) (.pi (arrow u v 1 4))] :=
  .cons .app (h ::ᶠ varAt h 4 ::ᶠ resultConstant h) .nil

def targetForm (u v : Nat) :
    Forest [.form (underH u v) (.extension (target u v))] :=
  let h := validH u v
  let both := PlainHom.validOverlap h
  PlainHom.form (resultF (u := u) (v := v) (φ := (PlainHom.domain (underH u v)).guard)
      (PlainHom.validDomain h))
    (leftTyping (PlainHom.validStart h)) (rightTyping (PlainHom.validFinish h))
    (leftTyping both) (rightTyping both)

variable {φ : Tope 1}

/-- In the evaluation rule distinguish the bound j of the incoming
extension from the ambient i used to instantiate it. -/
private def nestedForm (h : Forest [.valid (scope u v φ)]) :
    Forest [.form (scope u v φ) (.extension (incoming u v 1 2))] :=
  let both := PlainHom.validOverlap h
  PlainHom.form (resultF (u := u) (v := v) (φ := (PlainHom.domain (scope u v φ)).guard)
      (PlainHom.validDomain h))
    (varAt (PlainHom.validStart h) 3) (resultConstant (PlainHom.validFinish h))
    (varAt both 3) (resultConstant both)

def sectionTyping (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (.var (5 : Fin 6)) (.extension (incoming u v 1 2))] :=
  varAt h 5

def bodyTyping (h : Forest [.valid (scope u v φ)]) :
    Forest [.typing (scope u v φ) (body u v) (.pi (arrow u v 1 4))] :=
  let ev : Forest [.typing (scope u v φ)
      (.eval (incoming u v 1 2) (.var (5 : Fin 6)) tuple) (.pi (arrow u v 1 4))] :=
    .cons .eval (nestedForm h ::ᶠ sectionTyping h ::ᶠ leaf .entails ::ᶠ resultF h) .nil
  .cons .app (h ::ᶠ varAt h 4 ::ᶠ ev) .nil

private def sameOperator (h : Forest [.valid (scope u v φ)]) :
    Forest [.termEq (scope u v φ) (.var (4 : Fin 6)) (.var (4 : Fin 6)) (.pi (op u v 1))] :=
  .cons .reflTerm (varAt h 4) .nil

-- Here the forced equation varies the argument of a neutral k.
def leftAgreement (h : Forest [.valid (scope u v φ)]) (first : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (act u v 1 (f 1 2)) (.pi (arrow u v 1 4))] :=
  let eq := PlainHom.fromStart tuple first h (sectionTyping h)
  .cons .appEq (h ::ᶠ sameOperator h ::ᶠ eq) .nil

def rightAgreement (h : Forest [.valid (scope u v φ)]) (last : Nat) :
    Forest [.termEq (scope u v φ) (body u v) (act u v 1 (constant u v 1 3))
      (.pi (arrow u v 1 4))] :=
  let eq := PlainHom.fromFinish tuple last h (sectionTyping h)
  .cons .appEq (h ::ᶠ sameOperator h ::ᶠ eq) .nil

def sectionCertificate (u v first last : Nat) :
    Forest [.typing (underH u v) (.abs (target u v) (body u v)) (.extension (target u v))] :=
  let h := validH u v
  PlainHom.intro (targetForm u v)
    (bodyTyping (u := u) (v := v) (φ := (PlainHom.domain (underH u v)).guard)
      (PlainHom.validDomain h))
    (leftAgreement (u := u) (v := v) (φ := (PlainHom.start (underH u v)).guard)
      (PlainHom.validStart h) first)
    (rightAgreement (u := u) (v := v) (φ := (PlainHom.finish (underH u v)).guard)
      (PlainHom.validFinish h) last)

def innerForm (u v : Nat) : Forest [.form (underK u v) (.pi (inner u v))] :=
  .cons .pi (inputForm u v ::ᶠ targetForm u v) .nil

def outerForm (u v : Nat) : Forest [.form (context u v) (.pi (outer u v))] :=
  .cons .pi (endoForm u v ::ᶠ innerForm u v) .nil

def thetaTyping (u v first last : Nat) :
    Forest [.typing (underK u v) (theta u v) (.pi (inner u v))] :=
  .cons .lam (innerForm u v ::ᶠ sectionCertificate u v first last) .nil

def certificate (u v first last : Nat) : Forest (goals u v) :=
  validContext u v ::ᶠ .cons .lam (outerForm u v ::ᶠ thetaTyping u v first last) .nil

/-- Replay the outer β at the chosen operator. The equalities from
insert identify the typed substitution with the displayed term and
codomain, including the references under the shape binder. -/
def appliedCertificate (u v : Nat) (p : Choice) : Forest (appliedGoals u v p) := by
  unfold appliedGoals
  rw [← (insert u v p).2, ← (insert u v p).1]
  let h := validContext u v
  exact h ::ᶠ .cons .piBeta
    (outerForm u v ::ᶠ thetaTyping u v 0 1 ::ᶠ h ::ᶠ operatorTyping u v p) .nil

theorem replay (u v : Nat) :
    (verifyTyping (certificate u v 0 1)).isSome = true := by
  -- Check reflexivity in the kernel at open levels.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) :
    CheckedTyping (context u v) (term u v) (.pi (outer u v)) :=
  verifyTyping_sound (replay u v)

theorem appliedReplay (u v : Nat) (p : Choice) :
    (verifyTermEq (appliedCertificate u v p)).isSome = true := by
  cases p <;> run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem applied (u v : Nat) (p : Choice) :
    CheckedTermEq (context u v) (.app (outer u v) (term u v) (operator u v p))
      (specializedTerm u v p) (.pi (result u v p)) :=
  verifyTermEq_sound (appliedReplay u v p)

/-- D(L) is the exact label in the checked transpose, now under h : H.
This is an equality of targets only. The section law needs a path. -/
theorem atExpansion (u v : Nat) :
    CheckedTyping (context u v) (specializedTerm u v .expansion)
      (.pi (.mk (.extension (incoming u v 0 0))
        (.extension (FinalityTranspose.target u v .applied)))) :=
  let h := applied u v .expansion
  ⟨h.valid, h.derives.typings.2⟩

end RzkSource.C1.FinalityPostcomposition
