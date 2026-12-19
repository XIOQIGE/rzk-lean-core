import RzkSource.C1.SectionTarget

/-!
# Replay the explicit section

Every expression lives in its actual block. Identity application uses
the weakened closed identity at the written level. The Unit application
converts the argument and the result separately. No inference takes place
in these forests.
-/

namespace RzkSource.C1.Section

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

private def leaf (rule : Rule [] g) : Forest [g] := .cons rule .nil .nil

private def prepend : Forest [g] → Forest gs → Forest (g :: gs)
  | .cons r children .nil, rest => .cons r children rest

local infixr:65 " ::ᶠ " => prepend

private def extend {Γ : Block 0 n} {A : TypeAt 0 n l} (h : Forest [.valid Γ])
    (a : Forest [.form Γ A]) : Forest [.valid (Γ.snoc A)] :=
  .cons .snoc (h ::ᶠ a) .nil

private abbrev Γ₁ (u : Nat) := empty.snoc (.universe u)
private abbrev Γ₂ (u : Nat) := (Γ₁ u).snoc (decoded u 0)
private abbrev Γ₄ (u : Nat) := (ambient u).snoc (decoded u 2)

private def valid₁ (u : Nat) : Forest [.valid (Γ₁ u)] :=
  extend (leaf .empty) (leaf .universeForm)

private def form₁ (u : Nat) : Forest [.form (Γ₁ u) (decoded u 0)] :=
  .cons .elForm (.cons (.lookup 0) (valid₁ u) .nil) .nil

private def valid₂ (u : Nat) : Forest [.valid (Γ₂ u)] :=
  extend (valid₁ u) (form₁ u)

private def form₂ (u : Nat) : Forest [.form (Γ₂ u) (decoded u 1)] :=
  .cons .elForm (.cons (.lookup 0) (valid₂ u) .nil) .nil

private def valid₃ (u : Nat) : Forest [.valid (ambient u)] :=
  extend (valid₂ u) (form₂ u)

private def form₃ (u : Nat) : Forest [.form (ambient u) (decoded u 2)] :=
  .cons .elForm (.cons (.lookup 0) (valid₃ u) .nil) .nil

private def valid₄ (u : Nat) : Forest [.valid (Γ₄ u)] :=
  extend (valid₃ u) (form₃ u)

private def form₄ (u : Nat) : Forest [.form (Γ₄ u) (decoded u 3)] :=
  .cons .elForm (.cons (.lookup 0) (valid₄ u) .nil) .nil

private def valid₅ (u : Nat) : Forest [.valid (localBlock u)] :=
  extend (valid₄ u) (form₄ u)

private def form₅ (u : Nat) : Forest [.form (localBlock u) (decoded u 4)] :=
  .cons .elForm (.cons (.lookup 0) (valid₅ u) .nil) .nil

private def parameter (u : Nat) (p : Projection) :
    Forest [.valid (ambient u), .typing (ambient u) p.term (decoded u 2)] :=
  match p with
  | .first => valid₃ u ::ᶠ .cons (.lookup 1) (valid₃ u) .nil
  | .second => valid₃ u ::ᶠ .cons (.lookup 2) (valid₃ u) .nil

theorem Projection.checked (p : Projection) (u : Nat) :
    CheckedTyping (ambient u) p.term (decoded u 2) :=
  verifyTyping_sound (proof := parameter u p) (by cases p <;> rfl)

private def lookup (u : Nat) (p : Projection) (r : Ref) :
    Forest [.typing (localBlock u) (r.term p) (decoded u 4)] :=
  match r with
  | .first => .cons (.lookup 1) (valid₅ u) .nil
  | .second => .cons (.lookup 2) (valid₅ u) .nil
  | .parameter => match p with
    | .first => .cons (.lookup 1) (valid₅ u) .nil
    | .second => .cons (.lookup 2) (valid₅ u) .nil
  | .x => .cons (.lookup 3) (valid₅ u) .nil
  | .y => .cons (.lookup 4) (valid₅ u) .nil

private def bind {u : Nat} {A : TypeAt 0 5 l} {t : Term 0 5}
    (formed : Forest [.form (localBlock u) A]) (typed : Forest [.typing (localBlock u) t A]) :
    Forest ((close u A t).goals u) :=
  let inside : Forest [.form (Γ₄ u) (.pi (.mk (decoded u 3) A))] :=
    .cons .pi (form₄ u ::ᶠ formed) .nil
  let outside : Forest [.form (ambient u) (.pi (.mk (decoded u 2) (.pi (.mk (decoded u 3) A))))] :=
    .cons .pi (form₃ u ::ᶠ inside) .nil
  valid₃ u ::ᶠ .cons .lam (outside ::ᶠ .cons .lam (inside ::ᶠ typed) .nil) .nil

/-- Type the weakened, fully annotated polymorphic identity before
applying either argument. The imported level need not be the ambient one. -/
private def identityProof (u n : Nat) :
    Forest [.typing (localBlock u) (identityAt n) (.pi (outer n))] :=
  let Γ := (localBlock u).snoc (.universe n)
  let A : TypeAt 0 6 n := .el n (.var (5 : Fin 6))
  let base : Forest [.valid Γ] := extend (valid₅ u) (leaf .universeForm)
  let a : Forest [.form Γ A] := .cons .elForm (.cons (.lookup 5) base .nil) .nil
  let more := extend base a
  let b : Forest [.form (Γ.snoc A) (.el n (.var (5 : Fin 7)))] :=
    .cons .elForm (.cons (.lookup 5) more .nil) .nil
  let innerForm : Forest [.form Γ (.pi (inner n))] := .cons .pi (a ::ᶠ b) .nil
  let outerForm : Forest [.form (localBlock u) (.pi (outer n))] :=
    .cons .pi (leaf .universeForm ::ᶠ innerForm) .nil
  .cons .lam (outerForm ::ᶠ .cons .lam
    (innerForm ::ᶠ .cons (.lookup 6) more .nil) .nil) .nil

private def applyProof (u : Nat) (p : Projection) (r : Ref) :
    Forest [.typing (localBlock u) (applyIdentity u (.var (0 : Fin 5)) (r.term p)) (decoded u 4)] :=
  let code : Forest [.typing (localBlock u) (.var (0 : Fin 5)) (.universe u)] :=
    .cons (.lookup 0) (valid₅ u) .nil
  .cons .app (valid₅ u ::ᶠ .cons .app (valid₅ u ::ᶠ identityProof u u ::ᶠ code) .nil ::ᶠ
    lookup u p r) .nil

private def unitProof (u : Nat) :
    Forest [.typing (localBlock u) (applyIdentity 0 (.quote .unit) .star) .unit] :=
  let Γ := localBlock u
  let code : Forest [.typing Γ (.quote .unit) (.universe 0)] :=
    .cons .quote (leaf .unit ::ᶠ leaf .universeForm) .nil
  let el : Forest [.form Γ (.el 0 (.quote .unit))] := .cons .elForm code .nil
  let eq : Forest [.typeEq Γ (.el 0 (.quote .unit)) .unit] :=
    .cons .elQuote (el ::ᶠ leaf .unit) .nil
  let arg : Forest [.typing Γ .star (.el 0 (.quote .unit))] :=
    .cons .convert (.cons .star (leaf .unit) .nil ::ᶠ .cons .symmType eq .nil ::ᶠ el) .nil
  let result : Forest [.typing Γ (applyIdentity 0 (.quote .unit) .star) (.el 0 (.quote .unit))] :=
    .cons .app (valid₅ u ::ᶠ .cons .app (valid₅ u ::ᶠ identityProof u 0 ::ᶠ code) .nil ::ᶠ arg) .nil
  .cons .convert (result ::ᶠ eq ::ᶠ leaf .unit) .nil

private def lineProof (u : Nat) (p : Projection) : Forest ((Action.line.target u p).goals u) :=
  let form : Forest [.form (ambient u) (.extension segment)] :=
    .cons .extension (leaf .marked ::ᶠ leaf .typesNil ::ᶠ leaf .overlapsNil ::ᶠ leaf .plain) .nil
  let body : Forest [.typing ((ambient u).domain 1 .top) (.line (.coord (0 : Fin 1))) .marked] :=
    .cons .line (leaf .marked) .nil
  valid₃ u ::ᶠ .cons .abs (form ::ᶠ body ::ᶠ leaf .agreementsNil ::ᶠ leaf .introPlain) .nil

def Action.forest (u : Nat) (p : Projection) : (a : Action) → Forest ((a.target u p).goals u)
  | .keep r => bind (form₅ u) (lookup u p r)
  | .applyId r => bind (form₅ u) (applyProof u p r)
  | .raise r =>
    let form : Forest [.form (localBlock u) (.lift (decoded u 4))] :=
      .cons .liftForm (form₅ u) .nil
    bind form (.cons .up (form ::ᶠ lookup u p r) .nil)
  | .star => bind (leaf .unit) (.cons .star (leaf .unit) .nil)
  | .applyUnit => bind (leaf .unit) (unitProof u)
  | .line => lineProof u p

end RzkSource.C1.Section
