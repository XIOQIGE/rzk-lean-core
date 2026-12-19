import RzkSource.C1.YonedaHom

/-!
# Transparent uses, the two diagonal occurrences and id-hom

Read hom in the signature before normalizing the binder annotation.
The pointwise identity is the constant section. Its application uses
the earlier declaration weakened into the block containing φ.
-/

namespace RzkSource.C1.Yoneda

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open YonedaEvaluation (obj base context withMap value familyBinder)
open PlainHom (leaf prepend)
local infixr:65 " ::ᶠ " => prepend

/-- A typed projection, used only for syntax internal to this directed block. -/
private theorem project {Γ : Block k n} {A : TypeAt k n level} (h : Valid Γ) (ha : Form Γ A) :
    TypedMap Γ (Γ.snoc A) (Substitution.weakenTerm (root k n)) := by
  refine ⟨h, h.snoc ha, ?_, fun i => (h.lookup i).weakenTerm A,
    fun i => (h.variable i).weakenTerm A⟩
  change Γ.guard.Entails (Γ.guard.subst (ShapeTuple.id k))
  rw [Tope.subst_id]
  exact fun _ _ hc => hc

private theorem pointValid (u : Nat) : Valid (pointed u) :=
  let h : Valid (codes u) := .snoc .empty .universe
  h.snoc (.el (h.variable 0))

private theorem objAtPoint (u : Nat) : Form (pointed u) (obj u 0 1) :=
  .el ((pointValid u).variable 0)

private theorem familyForm (u v : Nat) : Form (pointed u) (.pi (familyBinder u v 1)) :=
  .pi (objAtPoint u) .universe

theorem homAtPoint (u : Nat) : HomReduces (pointed u) u (base 0 0) (base 0 0) :=
  let h := pointValid u
  CheckedTermEq.subst (reduces u) (.single h (h.variable 1))

/-- Extend the projection which forgets C under the final binder.
The old endpoints x,y become a,z in positions 1 and 3 respectively. -/
theorem homAtZ (u v : Nat) :
    HomReduces (beforeSpecialization u v) u (base 0 2) (.var (3 : Fin 4)) :=
  CheckedTermEq.subst (reduces u)
    ((project (pointValid u) (familyForm u v)).bind (objAtPoint u))

theorem homUnderMap (u v : Nat) :
    HomReduces ((withMap u v).snoc (obj u 0 3)) u (base 0 3) (.var (4 : Fin 5)) := by
  let hc : Valid (context u v) := (pointValid u).snoc (familyForm u v)
  have hT := (YonedaEvaluation.checked u v).derives.formation.piPremises.1
  exact CheckedTermEq.subst (homAtZ u v)
    ((project hc hT).bind (.el (hc.variable 0)))

/-- Substitute a for z only after checking the ordered non-diagonal use. -/
theorem homAtBase (u v : Nat) :
    HomReduces (withMap u v) u (base 0 2) (base 0 2) := by
  have h := YonedaEvaluation.checked u v
  have valid : Valid (withMap u v) := h.valid.snoc h.derives.formation.piPremises.1
  exact CheckedTermEq.subst (homUnderMap u v) (.single valid (valid.variable 1))

theorem HomReduces.el {Γ : Block 0 (n + 1)} {x y : Term 0 (n + 1)}
    (h : HomReduces Γ u x y) :
    TypeEq Γ (.el u (homCall u n x y)) (.el u (.quote (homAt u n x y))) :=
  let e := CheckedTermEq.derives h
  .el (.el e.typings.1) (.el e.typings.2) e

-- Convert the constant section to the decoding. Both end agreements
-- still come from reflexivity in the live restricted blocks.
private def identityProof {Γ : Block 0 n} {T : TypeAt 0 n u} {x : Term 0 n}
    (ext : Forest [.form Γ (.extension (PlainHom.label T x x))])
    (inside : Forest [.typing (PlainHom.domain Γ) (PlainHom.point x) (PlainHom.fiber T)])
    (first : Forest [.typing (PlainHom.start Γ) (PlainHom.point x) (PlainHom.fiber T)])
    (last : Forest [.typing (PlainHom.finish Γ) (PlainHom.point x) (PlainHom.fiber T)]) :
    Forest [.typing Γ (.abs (PlainHom.label T x x) (PlainHom.point x))
      (.el u (.quote (.extension (PlainHom.label T x x))))] :=
  let s := PlainHom.intro ext inside (.cons .reflTerm first .nil) (.cons .reflTerm last .nil)
  let D := decode ext
  let e : Forest [.typeEq Γ (.el u (.quote (.extension (PlainHom.label T x x))))
      (.extension (PlainHom.label T x x))] := .cons .elQuote (D ::ᶠ ext) .nil
  .cons .convert (s ::ᶠ .cons .symmType e .nil ::ᶠ D) .nil

private def idForm (u : Nat) :
    Forest [.form (pointed u) (.extension (idLabel u 0))] :=
  let h := validPoint u
  let both := lookupAt (PlainHom.validOverlap h) 1
  PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain h) 0) .nil)
    (lookupAt (PlainHom.validStart h) 1) (lookupAt (PlainHom.validFinish h) 1) both both

def identityBody (u : Nat) :
    Forest [.typing (pointed u) (idBody u 0) (.el u (.quote (.extension (idLabel u 0))))] :=
  let h := validPoint u
  identityProof (idForm u) (lookupAt (PlainHom.validDomain h) 1)
    (lookupAt (PlainHom.validStart h) 1) (lookupAt (PlainHom.validFinish h) 1)

def idCertificate (u : Nat) :
    Forest [.valid empty, .typing empty (idTerm u 0) (.pi (idA u 0))] :=
  let X : Forest [.form (codes u) (.pi (idX u 0))] :=
    .cons .pi (codeForm u ::ᶠ decode (idForm u)) .nil
  let A : Forest [.form empty (.pi (idA u 0))] := .cons .pi (leaf .universeForm ::ᶠ X) .nil
  leaf .empty ::ᶠ .cons .lam (A ::ᶠ .cons .lam (X ::ᶠ identityBody u) .nil) .nil

theorem identityBodyReplay (u : Nat) :
    (verifyTyping (validPoint u ::ᶠ identityBody u)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem idReplay (u : Nat) : (verifyTyping (idCertificate u)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

/-- Recover the written return type, with the earlier hom still applied. -/
theorem idWritten (u : Nat) :
    CheckedTyping (pointed u) (idBody u 0) (.el u (homCall u 1 (base 0 0) (base 0 0))) := by
  have typ := verifyTyping_sound (identityBodyReplay u)
  have e := (homAtPoint u).el
  exact ⟨typ.valid, .convert typ.derives (.symm e.formations.2 e.formations.1 e) e.formations.1⟩

theorem id_weaken (u : Nat) :
    (idTerm u 0).subst (weakenTo 4) = idTerm u 4 ∧
    (Ty.pi (idA u 0)).subst (weakenTo 4) = .pi (idA u 4) := ⟨rfl, rfl⟩

-- In the block of the final body, the earlier A',x' are freshly bound
-- at 4,5. After the first β, x' has position 4.
private abbrev withCode (u v : Nat) := (withMap u v).snoc (.universe u)
private abbrev ty (u : Nat) : TypeAt 0 5 u := .el u (.var (4 : Fin 5))
private abbrev withPoint (u v : Nat) := (withCode u v).snoc (ty u)

private abbrev fresh (u : Nat) : Term 0 4 :=
  .app (idA u 4) (idTerm u 4) (.var (0 : Fin 4))

private abbrev lastLabel (u : Nat) : Label 0 5 1 u :=
  PlainHom.label (obj u 0 4) (.var (4 : Fin 5)) (.var (4 : Fin 5))

private abbrev specializedId (u : Nat) : Term 0 4 :=
  .lam (idAfterA u 2) (.abs (lastLabel u) (.var (4 : Fin 5)))

private def betaA (u v : Nat) :
    Forest [.termEq (withMap u v) (fresh u) (specializedId u) (.pi (idAfterA u 2))] :=
  let h := YonedaEvaluation.validMap u v
  let hc : Forest [.valid (withCode u v)] := extend h (leaf .universeForm)
  let ax : Forest [.form (withCode u v) (ty u)] := .cons .elForm (lookupAt hc 4) .nil
  let hx := extend hc ax
  let both := lookupAt (PlainHom.validOverlap hx) 5
  let H : Forest [.form (withPoint u v) (.extension (idLabel u 4))] :=
    PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain hx) 4) .nil)
      (lookupAt (PlainHom.validStart hx) 5) (lookupAt (PlainHom.validFinish hx) 5) both both
  let X : Forest [.form (withCode u v) (.pi (idX u 4))] :=
    .cons .pi (ax ::ᶠ decode H) .nil
  let A : Forest [.form (withMap u v) (.pi (idA u 4))] :=
    .cons .pi (leaf .universeForm ::ᶠ X) .nil
  let b := identityProof H (lookupAt (PlainHom.validDomain hx) 5)
    (lookupAt (PlainHom.validStart hx) 5) (lookupAt (PlainHom.validFinish hx) 5)
  .cons .piBeta (A ::ᶠ .cons .lam (X ::ᶠ b) .nil ::ᶠ h ::ᶠ lookupAt h 0) .nil

private def betaX (u v : Nat) :
    Forest [.termEq (withMap u v) (.app (idAfterA u 2) (specializedId u) (base 0 2))
      (YonedaEvaluation.identity u) (YonedaEvaluation.decoded u 1 (base 0 2))] :=
  let h := YonedaEvaluation.validMap u v
  let ax : Forest [.form (withMap u v) (obj u 0 3)] := .cons .elForm (lookupAt h 0) .nil
  let hx := extend h ax
  let both := lookupAt (PlainHom.validOverlap hx) 4
  let H : Forest [.form ((withMap u v).snoc (obj u 0 3)) (.extension (lastLabel u))] :=
    PlainHom.form (.cons .elForm (lookupAt (PlainHom.validDomain hx) 0) .nil)
      (lookupAt (PlainHom.validStart hx) 4) (lookupAt (PlainHom.validFinish hx) 4) both both
  let X : Forest [.form (withMap u v) (.pi (idAfterA u 2))] := .cons .pi (ax ::ᶠ decode H) .nil
  let b := identityProof H (lookupAt (PlainHom.validDomain hx) 4)
    (lookupAt (PlainHom.validStart hx) 4) (lookupAt (PlainHom.validFinish hx) 4)
  .cons .piBeta (X ::ᶠ b ::ᶠ h ::ᶠ lookupAt h 1) .nil

def callEq (u v : Nat) :
    Forest [.termEq (withMap u v) (idCall u 2) (YonedaEvaluation.identity u)
      (YonedaEvaluation.decoded u 1 (base 0 2))] :=
  let h := YonedaEvaluation.validMap u v
  let ap : Forest [.termEq (withMap u v) (idCall u 2)
      (.app (idAfterA u 2) (specializedId u) (base 0 2))
      (YonedaEvaluation.decoded u 1 (base 0 2))] :=
    .cons .appEq (h ::ᶠ betaA u v ::ᶠ .cons .reflTerm (lookupAt h 1) .nil) .nil
  .cons .transTerm (ap ::ᶠ betaX u v) .nil

theorem callReplay (u v : Nat) :
    (verifyTermEq (YonedaEvaluation.validMap u v ::ᶠ callEq u v)).isSome = true := by
  -- The kernel checks reflexivity with the levels still open.
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``true))

theorem callChecked (u v : Nat) :
    CheckedTermEq (withMap u v) (idCall u 2) (YonedaEvaluation.identity u)
      (YonedaEvaluation.decoded u 1 (base 0 2)) :=
  verifyTermEq_sound (callReplay u v)

end RzkSource.C1.Yoneda
