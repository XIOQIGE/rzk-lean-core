import RzkSource.C1.FinalityPostcomposition

/-!
# The identity operator and the original incoming hom

The literal label D(id) retains both endpoint applications. Convert
the two endpoints separately with ordinary β and one-entry functionality.
No rule on extension labels, guards or η is added here. The remaining
shape equation is an identity between inhabitants of the same H.
-/

namespace RzkSource.C1.FinalityPostcomposition.Identity

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open FinalityComponents (dom cod arrow b f constant context incoming withSection
  validContext varAt extend)
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

abbrev idAt (u v s n : Nat) (t : Term s (n + 4)) : Term s (n + 4) :=
  let p : Binder IntervalExpr Tope (root s (n + 4)) (max u v) (max u v) :=
    .mk (.pi (arrow u v s (n+2))) (.pi (arrow u v s (n+3)))
  .app p (.lam p (.var (Fin.last (n+4)))) t

abbrev D (u v n : Nat) : TypeAt 0 (n + 4) (max u v) :=
  .extension (PlainHom.label (.pi (arrow u v 0 (n+2)))
    (idAt u v 0 n (f 0 n)) (idAt u v 0 n (constant u v 0 (n+1))))

abbrev H (u v n : Nat) : TypeAt 0 (n + 4) (max u v) :=
  .extension (incoming u v 0 n)

theorem literal (u v : Nat) :
    D u v 1 = .extension (specialized u v .identity) := rfl

abbrev comparison (u v : Nat) : List Goal :=
  [.valid (context u v), .typeEq (context u v) (D u v 0) (H u v 0)]

/-- Apply the actual map at the identity to the standing h : H. -/
def image (u v : Nat) : Term 0 5 :=
  let m := Tm.app (outer u v) (term u v) (operator u v .identity)
  .app (.mk (H u v 1) (D u v 2)) (m.subst (Substitution.weakenTerm (root 0 4))) (.var (4 : Fin 5))

variable {u v : Nat}

-- The four standing variables, with an arbitrary ambient shape guard.
private abbrev base (u v : Nat) (φ : Tope s) : Block s 4 :=
  ((((Block.empty φ).snoc (.universe u)).snoc (.universe v)).snoc (cod v s 0)).snoc
    (.pi (arrow u v s 1))

private abbrev fresh (u v : Nat) (φ : Tope s) : Block s 5 :=
  (base u v φ).snoc (.pi (arrow u v s 2))

private def product {φ : Tope s} (h : Forest [.valid (base u v φ)]) :
    Forest [.form (base u v φ) (.pi (arrow u v s 2))] :=
  let A : Forest [.form (base u v φ) (dom u s 2)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def extended {φ : Tope s} (h : Forest [.valid (fresh u v φ)]) :
    Forest [.form (fresh u v φ) (.pi (arrow u v s 3))] :=
  let A : Forest [.form (fresh u v φ) (dom u s 3)] := .cons .elForm (varAt h 0) .nil
  .cons .pi (A ::ᶠ .cons .elForm (varAt (extend h A) 1) .nil) .nil

private def constantAt {φ : Tope s} (h : Forest [.valid (base u v φ)]) :
    Forest [.typing (base u v φ) (constant u v s 1) (.pi (arrow u v s 2))] :=
  let A : Forest [.form (base u v φ) (dom u s 2)] := .cons .elForm (varAt h 0) .nil
  .cons .lam (product h ::ᶠ varAt (extend h A) 2) .nil

private def idTyping {φ : Tope s} {x : Term s 4} (h : Forest [.valid (base u v φ)])
    (hx : Forest [.typing (base u v φ) x (.pi (arrow u v s 2))]) :
    Forest [.typing (base u v φ) (idAt u v s 0 x) (.pi (arrow u v s 2))] :=
  let p := product h
  let h' := extend h p
  let k : TypeAt s 4 (max (max u v) (max u v)) :=
    .pi (.mk (.pi (arrow u v s 2)) (.pi (arrow u v s 3)))
  let a : Forest [.form (base u v φ) k] := .cons .pi (p ::ᶠ extended h') .nil
  .cons .app (h ::ᶠ .cons .lam (a ::ᶠ varAt h' 4) .nil ::ᶠ hx) .nil

private def idConstant {φ : Tope s} (h : Forest [.valid (base u v φ)]) :
    Forest [.typing (base u v φ) (idAt u v s 0 (constant u v s 1)) (.pi (arrow u v s 2))] :=
  idTyping h (constantAt h)

private def idConstantFresh {φ : Tope s} (h : Forest [.valid (fresh u v φ)]) :
    Forest [.typing (fresh u v φ) (idAt u v s 1 (constant u v s 2)) (.pi (arrow u v s 3))] :=
  let p := extended h
  let h' := extend h p
  let A : Forest [.form (fresh u v φ) (dom u s 3)] := .cons .elForm (varAt h 0) .nil
  let B : Forest [.form ((fresh u v φ).snoc (.pi (arrow u v s 3))) (dom u s 4)] :=
    .cons .elForm (varAt h' 0) .nil
  let k : Forest [.form (fresh u v φ) (.pi (FinalityTranspose.operatorType u v s))] :=
    .cons .pi (p ::ᶠ .cons .pi (B ::ᶠ .cons .elForm (varAt (extend h' B) 1) .nil) .nil) .nil
  .cons .app (h ::ᶠ .cons .lam (k ::ᶠ varAt h' 5) .nil ::ᶠ
    .cons .lam (p ::ᶠ varAt (extend h A) 2) .nil) .nil

private abbrev old (u v : Nat) : Forest [.valid (base u v (.top : Tope 0))] := validContext u v

private abbrev mid (u v : Nat) : TypeAt 0 4 (max u v) :=
  .extension (PlainHom.label (.pi (arrow u v 0 2)) (f 0 0)
    (idAt u v 0 0 (constant u v 0 1)))

private abbrev varyFirst (u v : Nat) : TypeAt 0 5 (max u v) :=
  .extension (PlainHom.label (.pi (arrow u v 0 3)) (.var (4 : Fin 5))
    (idAt u v 0 1 (constant u v 0 2)))

private abbrev varyLast (u v : Nat) : TypeAt 0 5 (max u v) :=
  .extension (PlainHom.label (.pi (arrow u v 0 3)) (f 0 1) (.var (4 : Fin 5)))

private def dForm (u v : Nat) : Forest [.form (context u v) (D u v 0)] :=
  let h := old u v
  let first := PlainHom.validStart h
  let both := PlainHom.validOverlap h
  PlainHom.form (product (PlainHom.validDomain h))
    (idTyping first (varAt first 3)) (idConstant (PlainHom.validFinish h))
    (idTyping both (varAt both 3)) (idConstant both)

private def midForm (u v : Nat) : Forest [.form (context u v) (mid u v)] :=
  let h := old u v
  let both := PlainHom.validOverlap h
  PlainHom.form (product (PlainHom.validDomain h))
    (varAt (PlainHom.validStart h) 3) (idConstant (PlainHom.validFinish h))
    (varAt both 3) (idConstant both)

private def firstForm (u v : Nat) :
    Forest [.form ((context u v).snoc (.pi (arrow u v 0 2))) (varyFirst u v)] :=
  let h := extend (old u v) (product (old u v))
  let both := PlainHom.validOverlap h
  PlainHom.form (extended (PlainHom.validDomain h))
    (varAt (PlainHom.validStart h) 4) (idConstantFresh (PlainHom.validFinish h))
    (varAt both 4) (idConstantFresh both)

private def lastForm (u v : Nat) :
    Forest [.form ((context u v).snoc (.pi (arrow u v 0 2))) (varyLast u v)] :=
  let h := extend (old u v) (product (old u v))
  let both := PlainHom.validOverlap h
  PlainHom.form (extended (PlainHom.validDomain h))
    (varAt (PlainHom.validStart h) 3) (varAt (PlainHom.validFinish h) 4)
    (varAt both 3) (varAt both 4)

private def beta {x : Term 0 4} (hx : Forest [.typing (context u v) x (.pi (arrow u v 0 2))]) :
    Forest [.termEq (context u v) (idAt u v 0 0 x) x (.pi (arrow u v 0 2))] :=
  let h := old u v
  .cons .piBeta (endoForm u v ::ᶠ varAt (extend h (product h)) 4 ::ᶠ h ::ᶠ hx) .nil

-- These equations change only the presentation of an indexed goal.
-- Kernel reflexivity checks the substitutions through both labels.
private theorem firstInstances (u v : Nat) :
    (varyFirst u v).subst (Substitution.single (idAt u v 0 0 (f 0 0))) = D u v 0 ∧
    (varyFirst u v).subst (Substitution.single (f 0 0)) = mid u v := by
  constructor <;> run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (_, _, rhs) := ty.consumeMData.eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

/-- Present singleInsertion with independently checked names X,Y for
the two substituted types. No extra rule is needed for this notation. -/
private def present {Γ : Block 0 4} {A X Y : TypeAt 0 4 l} {B : TypeAt 0 5 l}
    {a b : Term 0 4}
    (hX : B.subst (Substitution.single a) = X)
    (hY : B.subst (Substitution.single b) = Y)
    (hA : Forest [.form Γ A]) (hB : Forest [.form (Γ.snoc A) B])
    (e : Forest [.termEq Γ a b A]) (x : Forest [.form Γ X]) (y : Forest [.form Γ Y]) :
    Forest [.typeEq Γ X Y] := by
  cases hX
  cases hY
  exact .cons (.singleInsertion (B := B)) (hA ::ᶠ hB ::ᶠ e ::ᶠ x ::ᶠ y) .nil

/-- Only the first ordinary point varies. The terminal patch still
contains the application of the identity to g. -/
def firstStep (u v : Nat) :
    Forest [.typeEq (context u v) (D u v 0) (mid u v)] :=
  let h := old u v
  let e := beta (u := u) (v := v) (x := f 0 0) (varAt h 3)
  present (firstInstances u v).1 (firstInstances u v).2
    (product h) (firstForm u v) e (dForm u v) (midForm u v)

/-- Now keep f and change the terminal value at its original face. -/
def lastStep (u v : Nat) :
    Forest [.typeEq (context u v) (mid u v) (H u v 0)] :=
  let h := old u v
  let e := beta (u := u) (v := v) (x := constant u v 0 1) (constantAt h)
  .cons (.singleInsertion (A := .pi (arrow u v 0 2)) (B := varyLast u v)
      (a := idAt u v 0 0 (constant u v 0 1)) (b := constant u v 0 1))
    (product h ::ᶠ lastForm u v ::ᶠ e ::ᶠ midForm u v ::ᶠ
      FinalityComponents.incomingForm u v) .nil

def certificate (u v : Nat) : Forest (comparison u v) :=
  old u v ::ᶠ .cons .transType
    (dForm u v ::ᶠ FinalityComponents.incomingForm u v ::ᶠ
      firstStep u v ::ᶠ lastStep u v) .nil

theorem replay (u v : Nat) : (verifyTypeEq (certificate u v)).isSome = true := by
  -- The kernel checks all decisions on the two open levels.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem checked (u v : Nat) :
    CheckedTypeEq (context u v) (D u v 0) (H u v 0) :=
  verifyTypeEq_sound (replay u v)

-- Reindex the type comparison under the standing h : H.
private theorem projection (u v : Nat) :
    TypedMap (context u v) (withSection u v) (Substitution.weakenTerm (root 0 4)) := by
  let q := checked u v
  let h := q.valid
  let A := H u v 0
  refine ⟨h, h.snoc q.derives.formations.2, ?_, fun i => (h.lookup i).weakenTerm A,
    fun i => (h.variable i).weakenTerm A⟩
  change (context u v).guard.Entails ((context u v).guard.subst (ShapeTuple.id 0))
  rw [Tope.subst_id]
  exact fun _ _ hc => hc

theorem atPoint (u v : Nat) :
    CheckedTypeEq (withSection u v) (.extension (specialized u v .identity)) (H u v 1) :=
  (checked u v).subst (projection u v)

private theorem underSection (u v : Nat) :
    (Ty.pi (result u v .identity)).subst (Substitution.weakenTerm (root 0 4)) =
      .pi (.mk (H u v 1) (D u v 2)) ∧
    (D u v 2).subst (Substitution.single (.var (4 : Fin 5) : Term 0 5)) = D u v 1 := by
  constructor <;> run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    let ty ← Lean.instantiateMVars (← g.getType)
    let some (_, _, rhs) := ty.consumeMData.eq? | throwError "expected equality"
    g.assign (← Lean.Meta.mkEqRefl rhs)

/-- θ(id)(h) now has the type of h. The path to h is still required. -/
theorem imageTyping (u v : Nat) :
    CheckedTyping (withSection u v) (image u v) (H u v 1) := by
  let q := atPoint u v
  have fn := (applied u v .identity).derives.typings.1.weakenTerm (H u v 0)
  let op := (Tm.app (outer u v) (term u v) (operator u v .identity)).subst
    (Substitution.weakenTerm (root 0 4))
  have current : HasType (withSection u v) op (.pi (.mk (H u v 1) (D u v 2))) :=
    Eq.mp (congrArg (fun T => HasType (withSection u v) op T) (underSection u v).1) fn
  have before := current.apply q.valid (q.valid.variable 4)
  have literalImage : HasType (withSection u v) (image u v) (D u v 1) :=
    Eq.mp (congrArg (fun T => HasType (withSection u v) (image u v) T)
      (underSection u v).2) before
  exact ⟨q.valid, .convert literalImage q.derives q.derives.formations.2⟩

end RzkSource.C1.FinalityPostcomposition.Identity
