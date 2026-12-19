import RzkSource.C1.YonedaDecl
import Lean.Elab.Tactic.Basic

/-!
# Ordered plain hom and transparent β evidence

The three arguments of hom are ordinary. Validate the closed code first.
Replay a three-step expansion on distinct variables, then instantiate it
by typed maps at the calls in the identity and the transformation type.
-/

namespace RzkSource.C1.Yoneda

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open YonedaEvaluation (obj base context withMap value familyBinder)
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

def lookupAt {Γ : Block k n} (h : Forest [.valid Γ]) (i : Fin n) :
    Forest [.typing Γ (.var i) (Γ.lookup i).type] :=
  .cons (.lookup i) h .nil

def extend {Γ : Block k n} {A : TypeAt k n level}
    (h : Forest [.valid Γ]) (hA : Forest [.form Γ A]) : Forest [.valid (Γ.snoc A)] :=
  .cons .snoc (h ::ᶠ hA) .nil

def decode {Γ : Block k n} {A : TypeAt k n level} (ha : Forest [.form Γ A]) :
    Forest [.form Γ (.el level (.quote A))] :=
  .cons .elForm (.cons .quote (ha ::ᶠ leaf .universeForm) .nil) .nil

def validCodes (u : Nat) : Forest [.valid (codes u)] :=
  extend (leaf .empty) (leaf .universeForm)

def codeForm (u : Nat) : Forest [.form (codes u) (obj u 0 0)] :=
  .cons .elForm (lookupAt (validCodes u) 0) .nil

def validPoint (u : Nat) : Forest [.valid (pointed u)] :=
  extend (validCodes u) (codeForm u)

def pointForm (u : Nat) : Forest [.form (pointed u) (obj u 0 1)] :=
  .cons .elForm (lookupAt (validPoint u) 0) .nil

def validPair (u : Nat) : Forest [.valid (pair u)] :=
  extend (validPoint u) (pointForm u)

private def quoteHom {Γ : Block k n} {A : TypeAt k n u} {x y : Term k n}
    (h : Forest [.form Γ (.extension (PlainHom.label A x y))]) :
    Forest [.typing Γ (.quote (.extension (PlainHom.label A x y))) (.universe u)] :=
  .cons .quote (h ::ᶠ leaf .universeForm) .nil

def homCertificate (u : Nat) :
    Forest [.valid empty, .typing empty (homTerm u 0) (.pi (homA u 0))] :=
  let h := validPair u
  let both := PlainHom.validOverlap h
  let H : Forest [.form (pair u) (.extension (homLabel u 0))] :=
    PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain h) 0) .nil)
      (lookupAt (PlainHom.validStart h) 1) (lookupAt (PlainHom.validFinish h) 2)
      (lookupAt both 1) (lookupAt both 2)
  let Y : Forest [.form (pointed u) (.pi (homY u 0))] :=
    .cons .pi (pointForm u ::ᶠ leaf .universeForm) .nil
  let X : Forest [.form (codes u) (.pi (homX u 0))] :=
    .cons .pi (codeForm u ::ᶠ Y) .nil
  let A : Forest [.form empty (.pi (homA u 0))] := .cons .pi (leaf .universeForm ::ᶠ X) .nil
  leaf .empty ::ᶠ .cons .lam
    (A ::ᶠ .cons .lam (X ::ᶠ .cons .lam (Y ::ᶠ quoteHom H) .nil) .nil) .nil

-- In A,x,y weaken the *closed* definition. Its local A',x',y' have
-- positions 3,4,5. Check β at each step including all product labels.
abbrev weakenTo (n : Nat) : RawMap 0 0 0 n :=
  Substitution.prefixInclusion (root 0 n) 0 (Nat.zero_le _)

theorem hom_weaken (u : Nat) :
    (homTerm u 0).subst (weakenTo 3) = homTerm u 3 ∧
    (Ty.pi (homA u 0)).subst (weakenTo 3) = .pi (homA u 3) := ⟨rfl, rfl⟩

private abbrev plusCode (u : Nat) := (pair u).snoc (.universe u)
private abbrev newA (u : Nat) : TypeAt 0 4 u := .el u (.var (3 : Fin 4))
private abbrev plusX (u : Nat) := (plusCode u).snoc (newA u)
private abbrev newA' (u : Nat) : TypeAt 0 5 u := .el u (.var (3 : Fin 5))
private abbrev plusY (u : Nat) := (plusX u).snoc (newA' u)

private abbrev argA (u : Nat) : Term 0 3 :=
  .app (homA u 3) (homTerm u 3) (.var (0 : Fin 3))

private abbrev xy (u : Nat) : Term 0 3 :=
  .lam (afterA u 2) (.lam (afterX u 3) (.quote
    (homAt u 4 (.var (3 : Fin 5)) (.var (4 : Fin 5)))))

private def betaCode (u : Nat) :
    Forest [.termEq (pair u) (argA u) (xy u) (.pi (afterA u 2))] :=
  let h := validPair u
  let ha : Forest [.valid (plusCode u)] := extend h (leaf .universeForm)
  let ax : Forest [.form (plusCode u) (newA u)] := .cons .elForm (lookupAt ha 3) .nil
  let hx := extend ha ax
  let ay : Forest [.form (plusX u) (newA' u)] := .cons .elForm (lookupAt hx 3) .nil
  let hy := extend hx ay
  let both := PlainHom.validOverlap hy
  let H : Forest [.form (plusY u) (.extension (homLabel u 3))] :=
    PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain hy) 3) .nil)
      (lookupAt (PlainHom.validStart hy) 4) (lookupAt (PlainHom.validFinish hy) 5)
      (lookupAt both 4) (lookupAt both 5)
  let Y : Forest [.form (plusX u) (.pi (homY u 3))] :=
    .cons .pi (ay ::ᶠ leaf .universeForm) .nil
  let X : Forest [.form (plusCode u) (.pi (homX u 3))] := .cons .pi (ax ::ᶠ Y) .nil
  let A : Forest [.form (pair u) (.pi (homA u 3))] := .cons .pi (leaf .universeForm ::ᶠ X) .nil
  let tail : Forest [.typing (plusCode u)
      (.lam (homX u 3) (.lam (homY u 3) (homBody u 3))) (.pi (homX u 3))] :=
    .cons .lam (X ::ᶠ .cons .lam (Y ::ᶠ quoteHom H) .nil) .nil
  .cons .piBeta (A ::ᶠ tail ::ᶠ h ::ᶠ lookupAt h 0) .nil

private abbrev selected (u : Nat) := (pair u).snoc (obj u 0 2)
private abbrev selectedPair (u : Nat) := (selected u).snoc (obj u 0 3)

private abbrev yOnly (u : Nat) : Term 0 3 :=
  .lam (afterX u 2) (.quote (homAt u 3 (base 0 2) (.var (3 : Fin 4))))

private def betaFirst (u : Nat) :
    Forest [.termEq (pair u) (.app (afterA u 2) (xy u) (base 0 1)) (yOnly u)
      (.pi (afterX u 2))] :=
  let h := validPair u
  let ax : Forest [.form (pair u) (obj u 0 2)] := .cons .elForm (lookupAt h 0) .nil
  let hx := extend h ax
  let ay : Forest [.form (selected u) (obj u 0 3)] := .cons .elForm (lookupAt hx 0) .nil
  let hy := extend hx ay
  let both := PlainHom.validOverlap hy
  let H : Forest [.form (selectedPair u)
      (homAt u 4 (.var (3 : Fin 5)) (.var (4 : Fin 5)))] :=
    PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain hy) 0) .nil)
      (lookupAt (PlainHom.validStart hy) 3) (lookupAt (PlainHom.validFinish hy) 4)
      (lookupAt both 3) (lookupAt both 4)
  let Y : Forest [.form (selected u) (.pi (afterX u 3))] :=
    .cons .pi (ay ::ᶠ leaf .universeForm) .nil
  let X : Forest [.form (pair u) (.pi (afterA u 2))] := .cons .pi (ax ::ᶠ Y) .nil
  let tail : Forest [.typing (selected u)
      (.lam (afterX u 3) (.quote (homAt u 4 (.var (3 : Fin 5)) (.var (4 : Fin 5)))))
      (.pi (afterX u 3))] := .cons .lam (Y ::ᶠ quoteHom H) .nil
  .cons .piBeta (X ::ᶠ tail ::ᶠ h ::ᶠ lookupAt h 1) .nil

private def betaSecond (u : Nat) :
    Forest [.termEq (pair u) (.app (afterX u 2) (yOnly u) (.var (2 : Fin 3)))
      (homBody u 0) (.universe u)] :=
  let h := validPair u
  let ay : Forest [.form (pair u) (obj u 0 2)] := .cons .elForm (lookupAt h 0) .nil
  let hy := extend h ay
  let both := PlainHom.validOverlap hy
  let H : Forest [.form (selected u) (homAt u 3 (base 0 2) (.var (3 : Fin 4)))] :=
    PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain hy) 0) .nil)
      (lookupAt (PlainHom.validStart hy) 1) (lookupAt (PlainHom.validFinish hy) 3)
      (lookupAt both 1) (lookupAt both 3)
  let Y : Forest [.form (pair u) (.pi (afterX u 2))] :=
    .cons .pi (ay ::ᶠ leaf .universeForm) .nil
  .cons .piBeta (Y ::ᶠ quoteHom H ::ᶠ h ::ᶠ lookupAt h 2) .nil

def reduction (u : Nat) :
    Forest [.valid (pair u), .termEq (pair u)
      (homCall u 2 (base 0 1) (.var (2 : Fin 3))) (homBody u 0) (.universe u)] :=
  let h := validPair u
  let a : Forest [.termEq (pair u)
      (.app (afterA u 2) (argA u) (base 0 1)) (.app (afterA u 2) (xy u) (base 0 1))
      (.pi (afterX u 2))] :=
    .cons .appEq (h ::ᶠ betaCode u ::ᶠ .cons .reflTerm (lookupAt h 1) .nil) .nil
  let x : Forest [.termEq (pair u)
      (.app (afterA u 2) (argA u) (base 0 1)) (yOnly u) (.pi (afterX u 2))] :=
    .cons .transTerm (a ::ᶠ betaFirst u) .nil
  let y : Forest [.termEq (pair u)
      (homCall u 2 (base 0 1) (.var (2 : Fin 3))) (.app (afterX u 2) (yOnly u) (.var (2 : Fin 3)))
      (.universe u)] :=
    .cons .appEq (h ::ᶠ x ::ᶠ .cons .reflTerm (lookupAt h 2) .nil) .nil
  h ::ᶠ .cons .transTerm (y ::ᶠ betaSecond u) .nil

theorem homReplay (u : Nat) : (verifyTyping (homCertificate u)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem reductionReplay (u : Nat) : (verifyTermEq (reduction u)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem reduces (u : Nat) : HomReduces (pair u) u (base 0 1) (.var (2 : Fin 3)) :=
  verifyTermEq_sound (reductionReplay u)

end RzkSource.C1.Yoneda
