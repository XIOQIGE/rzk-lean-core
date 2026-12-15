import RzkCore.C1.Conversion

/-!
# Annotated checking in one directed C1 block

Specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, K §§2–6.
The request indices encode scope. A telescope, a synthesized result type
and the root rule of a formation or typing certificate are reconstructed.
An extension can carry the written proper-premise certificates for its
ordered prescriptions, overlap equations and observer. Comparison uses
separate typing checks for the endpoints before attempting the search. Application
synthesis replays tuple admission and formation of the instantiated fiber
without requiring a forced patch. A separate conversion at a forced family
uses the equation recovered by bounded search. Literal comparison is limited
to reflexivity and line-family congruence even under an inconsistent guard.
The marked fragment constructs line abstractions at the directed signature
type, checking each prescribed agreement and the whole-domain line safety
instruction, then synthesizes their application at an admitted tuple.
-/

namespace RzkCore.C1.Check

open Judgment Verify

/-- A failed conversion search asserts no inequivalence. -/
inductive Failure where
  | missingAnnotation
  | unsupported
  | differentLevels
  | inadmissibleTuple
  | exhausted
  | invalidDecoration
  | noComparison
  deriving DecidableEq, Repr

/-- Retain the exact replayed forest for later inspection. -/
structure Certificate (goals : List Goal) where
  forest : Forest goals
  accepted : forest.replay.isSome = true

def Certificate.checked (certificate : Certificate goals) : PLift (HoldsAll goals) :=
  certificate.forest.replay.get (by simpa using certificate.accepted)

def Certificate.decoration (certificate : Certificate goals) : Decorated goals :=
  (certificate.forest.decorate certificate.accepted).val

@[simp] theorem Certificate.erase_decoration (certificate : Certificate goals) :
    certificate.decoration.erase = certificate.forest :=
  (certificate.forest.decorate certificate.accepted).property

private def certify (forest : Forest goals) (failure : Failure := .invalidDecoration) :
    Except Failure (Certificate goals) :=
  if h : forest.replay.isSome = true then .ok ⟨forest, h⟩ else .error failure

private def leaf (rule : Rule [] goal) : Forest [goal] :=
  .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def prependDecorated : Decorated [goal] → Decorated goals → Decorated (goal :: goals)
  | .cons rule side children .nil, rest => .cons rule side children rest

local infixr:65 " ::ᵈ " => prependDecorated

@[simp] private theorem erase_prepend (head : Decorated [goal]) (tail : Decorated goals) :
    (head ::ᵈ tail).erase = head.erase ::ᶠ tail.erase := by
  cases head with
  | cons rule side children rest => cases rest; rfl

variable {k n arity level : Nat} {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}

/-- Export the supplied validity and typing occurrences as one public request.
The indices require the same ambient block in both inputs. -/
def Certificate.typingForest (valid : Certificate [.valid Γ])
    (typed : Certificate [.typing Γ t A]) : Forest [.valid Γ, .typing Γ t A] :=
  valid.forest ::ᶠ typed.forest

theorem Certificate.verifyTyping_export (valid : Certificate [.valid Γ])
    (typed : Certificate [.typing Γ t A]) :
    (verifyTyping (valid.typingForest typed)).isSome = true := by
  simpa only [typingForest, erase_prepend, Certificate.erase_decoration] using
    verifyTyping_complete (valid.decoration ::ᵈ typed.decoration)

/-- Keep both endpoints of a comparison when exporting it for public replay. -/
def Certificate.typeEqForest {B : TypeAt k n level} (valid : Certificate [.valid Γ])
    (eq : Certificate [.typeEq Γ A B]) : Forest [.valid Γ, .typeEq Γ A B] :=
  valid.forest ::ᶠ eq.forest

theorem Certificate.verifyTypeEq_export {B : TypeAt k n level} (valid : Certificate [.valid Γ])
    (eq : Certificate [.typeEq Γ A B]) :
    (verifyTypeEq (valid.typeEqForest eq)).isSome = true := by
  simpa only [typeEqForest, erase_prepend, Certificate.erase_decoration] using
    verifyTypeEq_complete (valid.decoration ::ᵈ eq.decoration)

/-- The synthesized type belongs to its row, and the original term is unchanged. -/
structure Synthesis (Γ : Block k n) (t : Term k n) where
  level : Nat
  type : TypeAt k n level
  certificate : Certificate [.typing Γ t type]

theorem Synthesis.typing (result : Synthesis Γ t) : HasType Γ t result.type :=
  result.certificate.checked.down.1

theorem Synthesis.formation (result : Synthesis Γ t) : Form Γ result.type :=
  result.typing.formation

/-- The literal introduction rows and lookup determine the result directly. -/
def literalRowType (Γ : Block k n) : LiteralTerm k n → (level : Nat) × TypeAt k n level
  | .var i => ⟨(Γ.lookup i).level, (Γ.lookup i).type⟩
  | .star => ⟨0, .unit⟩
  | .line _ => ⟨0, .marked⟩

private def literalTyping (valid : Certificate [.valid Γ]) :
    (t : LiteralTerm k n) → Forest [.typing Γ t.term (literalRowType Γ t).2]
  | .var i => .cons (.lookup i) valid.forest .nil
  | .star => .cons .star (leaf .unit) .nil
  | .line _ => .cons .line (leaf .marked) .nil

private def synthLiteral (valid : Certificate [.valid Γ]) (t : LiteralTerm k n) :
    Except Failure (Synthesis Γ t.term) :=
  (certify (literalTyping valid t)).map (fun checked =>
    ⟨(literalRowType Γ t).1, (literalRowType Γ t).2, checked⟩)

private theorem certify_complete (forest : Forest goals) (decoration : Decorated goals)
    (same : decoration.erase = forest) (failure : Failure := .invalidDecoration) :
    ∃ candidate, certify forest failure = .ok candidate := by
  subst forest
  exact ⟨⟨decoration.erase, decoration.replays⟩, by simp [certify, decoration.replays]⟩

private theorem certify_forest (forest : Forest goals) (failure : Failure)
    (accepted : certify forest failure = .ok checked) : checked.forest = forest := by
  unfold certify at accepted
  split at accepted
  · cases accepted
    rfl
  · cases accepted

private theorem literalTyping_complete (valid : Certificate [.valid Γ]) (t : LiteralTerm k n) :
    ∃ candidate, certify (literalTyping valid t) = .ok candidate := by
  cases t with
  | var i =>
    let d : Decorated [.typing Γ (.var i) (Γ.lookup i).type] :=
      .cons (.lookup i) True.intro valid.decoration .nil
    exact certify_complete _ d (by simp [d, literalTyping, Decorated.erase, LiteralTerm.term] <;> rfl)
  | star =>
    let d : Decorated [.typing Γ .star .unit] :=
      .cons .star True.intro (.cons .unit True.intro .nil .nil) .nil
    exact certify_complete _ d rfl
  | line r =>
    let d : Decorated [.typing Γ (.line r) .marked] :=
      .cons .line True.intro (.cons .marked True.intro .nil .nil) .nil
    exact certify_complete _ d rfl

private def asLiteral : (t : Term k n) → Except Failure { lit : LiteralTerm k n // lit.term = t }
  | .var i => .ok ⟨.var i, rfl⟩
  | .star => .ok ⟨.star, rfl⟩
  | .line r => .ok ⟨.line r, rfl⟩
  | _ => .error .unsupported

/-- Synthesize variables, star, and lines. Labelled evaluations have their
own annotated entry point, `synthApplication`. -/
def synth (valid : Certificate [.valid Γ]) (t : Term k n) : Except Failure (Synthesis Γ t) := do
  let ⟨lit, h⟩ ← asLiteral t
  h ▸ synthLiteral valid lit

theorem synth_complete (valid : Certificate [.valid Γ]) (t : LiteralTerm k n) :
    ∃ result, synth valid t.term = .ok result ∧
      (⟨result.level, result.type⟩ : (level : Nat) × TypeAt k n level) =
        literalRowType Γ t := by
  obtain ⟨typed, pass⟩ := literalTyping_complete valid t
  refine ⟨⟨_, _, typed⟩, ?_, by cases t <;> rfl⟩
  cases t <;> simp_all [synth, asLiteral, synthLiteral, LiteralTerm.term, Bind.bind, Except.bind, Except.map]

theorem synth_sound (valid : Certificate [.valid Γ]) {result : Synthesis Γ t}
    (_accepted : synth valid t = .ok result) :
    Valid Γ ∧ HasType Γ t result.type ∧ Form Γ result.type :=
  ⟨valid.checked.down.1, result.typing, result.formation⟩

private def agreeLiteral (expected : LiteralType k n) (actual : TypeAt k n 0)
    (failure : Failure) : Except Failure (PLift (expected.type = actual)) :=
  (certify (leaf (.typeLiteral (annotation := expected) (T := actual))) failure).map
    (fun result => ⟨result.checked.down.1⟩)

private theorem agreeLiteral_complete (expected : LiteralType k n) (actual : TypeAt k n 0)
    (same : expected.type = actual) (failure : Failure) :
    ∃ agreement, agreeLiteral expected actual failure = .ok agreement := by
  let decoration : Decorated [.typeLiteral expected actual] :=
    .cons .typeLiteral same .nil .nil
  obtain ⟨_, pass⟩ := certify_complete (leaf .typeLiteral) decoration rfl failure
  exact ⟨⟨same⟩, by simp [agreeLiteral, pass, Except.map]⟩

private def ownType (input : Synthesis Γ t) (expected : LiteralType k n)
    (failure : Failure) : Except Failure (Certificate [.typing Γ t expected.type]) := do
  let ⟨actualLevel, actualType, actualCertificate⟩ := input
  if h : actualLevel = 0 then
    let equal ← agreeLiteral expected (h ▸ actualType) failure
    have cert : Certificate [.typing Γ t (h ▸ actualType)] := by
      cases h
      exact actualCertificate
    return equal.down.symm ▸ cert
  else
    throw .differentLevels

private theorem ownType_complete (raw : Synthesis Γ t) (expected : LiteralType k n)
    (failure : Failure)
    (same : (⟨raw.level, raw.type⟩ : (l : Nat) × TypeAt k n l) = ⟨0, expected.type⟩) :
    ∃ checked, ownType raw expected failure = .ok checked := by
  obtain ⟨actualLevel, actualType, typing⟩ := raw
  have sameLevel := congrArg Sigma.fst same
  dsimp at sameLevel
  subst actualLevel
  have sameType := eq_of_heq (Sigma.mk.inj same).2
  change actualType = expected.type at sameType
  subst actualType
  obtain ⟨agreement, pass⟩ := agreeLiteral_complete expected expected.type rfl failure
  simp [ownType, pass, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def formLiteral (valid : Certificate [.valid Γ]) :
    (written : LiteralType k n) → Except Failure (Certificate [.form Γ written.type])
  | .unit => certify (leaf .unit)
  | .marked => certify (leaf .marked)
  | .family t => do
    let result ← synthLiteral valid t
    let typed ← ownType result .marked .noComparison
    certify (.cons .family typed.forest .nil)

/-- A family argument must synthesize the directed signature type in the
supported literal fragment. -/
def LiteralFormable (Γ : Block k n) : LiteralType k n → Prop
  | .family t => literalRowType Γ t = ⟨0, .marked⟩
  | .unit | .marked => True

private theorem formLiteral_complete (valid : Certificate [.valid Γ])
    (written : LiteralType k n) (admitted : LiteralFormable Γ written) :
    ∃ checked, formLiteral valid written = .ok checked := by
  cases written with
  | unit =>
    let decoration : Decorated [.form Γ .unit] := .cons .unit True.intro .nil .nil
    exact certify_complete _ decoration rfl
  | marked =>
    let decoration : Decorated [.form Γ .marked] := .cons .marked True.intro .nil .nil
    exact certify_complete _ decoration rfl
  | family t =>
    obtain ⟨typing, hTyping⟩ := literalTyping_complete valid t
    let result : Synthesis Γ t.term := ⟨_, _, typing⟩
    have synthPass : synthLiteral valid t = .ok result := by
      simp [synthLiteral, hTyping, Except.map, result]
    obtain ⟨typed, typePass⟩ := ownType_complete result .marked .noComparison admitted
    let decoration : Decorated [.form Γ (.family t.term)] :=
      .cons .family True.intro typed.decoration .nil
    have same : decoration.erase = Forest.cons .family typed.forest .nil := by
      change Forest.cons .family typed.decoration.erase .nil = _
      rw [typed.erase_decoration]
    obtain ⟨formed, formPass⟩ := certify_complete _ decoration same
    refine ⟨formed, ?_⟩
    simp only [formLiteral, synthPass, typePass, Bind.bind, Except.bind]
    exact formPass

private def literalFiber : (actual : TypeAt k n 0) →
    Except Failure { expected : LiteralType k n // expected.type = actual }
  | .unit => .ok ⟨.unit, rfl⟩
  | .marked => .ok ⟨.marked, rfl⟩
  | .family (.var i) => .ok ⟨.family (.var i), rfl⟩
  | .family (.line r) => .ok ⟨.family (.line r), rfl⟩
  | .family .star => .ok ⟨.family .star, rfl⟩
  | _ => .error .unsupported

private def formInstance (valid : Certificate [.valid Γ]) (actual : TypeAt k n 0) :
    Except Failure (Certificate [.form Γ actual]) := do
  let ⟨literal, same⟩ ← literalFiber actual
  let checked ← formLiteral valid literal
  return same ▸ checked

private theorem formInstance_complete (valid : Certificate [.valid Γ]) (expected : LiteralType k n)
    (actual : TypeAt k n 0) (same : expected.type = actual) (formed : LiteralFormable Γ expected) :
    ∃ checked, formInstance valid actual = .ok checked := by
  subst actual
  obtain ⟨checked, pass⟩ := formLiteral_complete valid expected formed
  have reified : literalFiber expected.type = .ok ⟨expected, rfl⟩ := by
    cases expected with
    | unit | marked => rfl
    | family term => cases term <;> rfl
  refine ⟨checked, ?_⟩
  simp only [formInstance, reified, pass, Bind.bind, Except.bind]
  rfl

/-- Proper extension premises in their exact occurrence order. These trees are
untrusted data. Formation reconstructs the root and validates the premises. -/
structure ProblemPremises (Γ : Block k n) (B : TypeAt k n level)
    (patches : PatchList k n) (tag : Mark k n) where
  typings : Forest [.patchTypes Γ B patches]
  overlaps : Forest [.overlaps Γ B patches]
  observer : Forest [.mark Γ B tag]

/-- Mathematical side conditions for the three supplied premise trees. -/
def ProblemPremises.WellDecorated (premises : ProblemPremises Γ A patches tag) : Prop :=
  (∃ d : Decorated _, d.erase = premises.typings) ∧
  (∃ d : Decorated _, d.erase = premises.overlaps) ∧
  (∃ d : Decorated _, d.erase = premises.observer)

/-- Annotation choices are separate from the written type. -/
inductive FormRequest : {k n level : Nat} → (Γ : Block k n) → TypeAt k n level → Type where
  | literal {k n : Nat} {Γ : Block k n} (written : LiteralType k n) : FormRequest Γ written.type
  | universe {k n : Nat} {Γ : Block k n} (u : Nat) : FormRequest Γ (.universe u)
  | unsupported {k n level : Nat} {Γ : Block k n} (written : TypeAt k n level) : FormRequest Γ written
  | extension {k n level arity : Nat} {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      (fiber : FormRequest (Γ.domain arity ψ) B)
      (premises : Option (ProblemPremises (Γ.domain arity ψ) B patches tag)) :
      FormRequest Γ (.extension (.mk arity ψ B patches tag))

/-- Literal families use the row type of the written argument. Extension
annotations supply decorations of the proper premise trees. -/
def FormRequest.WellDecorated : {k n level : Nat} → {Γ : Block k n} →
    {A : TypeAt k n level} → FormRequest Γ A → Prop
  | _, _, _, Γ, _, .literal written => LiteralFormable Γ written
  | _, _, _, _, _, .universe _ => True
  | _, _, _, _, _, .unsupported _ => False
  | _, _, _, _, _, .extension _ none => False
  | _, _, _, _, _, .extension fiber (some premises) =>
    fiber.WellDecorated ∧ premises.WellDecorated

/-- Form the written type using an already checked ambient block. -/
def form : {k n level : Nat} → {Γ : Block k n} → {A : TypeAt k n level} →
    Certificate [.valid Γ] → FormRequest Γ A → Except Failure (Certificate [.form Γ A])
  | _, _, _, _, _, valid, .literal written => formLiteral valid written
  | _, _, _, _, _, _, .universe _ => certify (leaf .universeForm)
  | _, _, _, _, _, _, .unsupported _ => .error .unsupported
  | _, _, _, _, _, valid, .extension fiber premises => do
    let some written := premises | throw .missingAnnotation
    let domain ← certify (.cons .domain valid.forest .nil)
    let formed ← form domain fiber
    certify (.cons .extension
      (formed.forest ::ᶠ written.typings ::ᶠ written.overlaps ::ᶠ written.observer) .nil)

theorem form_complete (request : FormRequest Γ A) (admitted : request.WellDecorated)
    (valid : Certificate [.valid Γ]) : ∃ checked, form valid request = .ok checked := by
  induction request with
  | literal written => exact formLiteral_complete valid written admitted
  | @«universe» _ _ base u =>
    let decoration : Decorated [.form base (.universe u)] :=
      .cons .universeForm True.intro .nil .nil
    exact certify_complete _ decoration rfl
  | unsupported _ => exact False.elim admitted
  | @extension k n level arity base ψ B patches tag fiber premises ih =>
    cases premises with
    | none => exact False.elim admitted
    | some written =>
      obtain ⟨fiberAdmitted, ⟨types, hTypes⟩, ⟨overlaps, hOverlaps⟩, ⟨mark, hMark⟩⟩ :=
        (show fiber.WellDecorated ∧ written.WellDecorated from admitted)
      let domainDecoration : Decorated [.valid (base.domain arity ψ)] :=
        .cons .domain True.intro valid.decoration .nil
      obtain ⟨domain, domainPass⟩ := certify_complete (.cons .domain valid.forest .nil)
        domainDecoration (by simp [domainDecoration, Decorated.erase])
      obtain ⟨formed, fiberPass⟩ := ih fiberAdmitted domain
      let decoration : Decorated [.form base (.extension (.mk arity ψ B patches tag))] :=
        .cons .extension True.intro (formed.decoration ::ᵈ types ::ᵈ overlaps ::ᵈ mark) .nil
      obtain ⟨checked, pass⟩ :=
        certify_complete (.cons .extension
          (formed.forest ::ᶠ written.typings ::ᶠ written.overlaps ::ᶠ written.observer) .nil)
          decoration (by
            change Forest.cons .extension
              (formed.decoration ::ᵈ types ::ᵈ overlaps ::ᵈ mark).erase Forest.nil = _
            rw [erase_prepend, erase_prepend, erase_prepend, formed.erase_decoration,
              hTypes, hOverlaps, hMark])
      refine ⟨checked, ?_⟩
      simp only [form, domainPass, fiberPass, Bind.bind, Except.bind]
      exact pass

theorem form_sound (valid : Certificate [.valid Γ]) (request : FormRequest Γ A)
    {result : Certificate [.form Γ A]} (_accepted : form valid request = .ok result) :
    CheckedForm Γ A :=
  ⟨valid.checked.down.1, result.checked.down.1⟩

/-- Telescope declarations carry their annotations and are formed in the
actual prefix of preceding declarations. -/
inductive StackRequest : {n : Nat} → Block k n → Type where
  | empty (guard : Tope k) : StackRequest (Block.empty guard)
  | snoc {n level : Nat} {Γ : Block k n} {written : TypeAt k n level}
      (earlier : StackRequest Γ) (A : FormRequest Γ written) : StackRequest (Γ.snoc written)

def stack : {n : Nat} → {Γ : Block k n} → StackRequest Γ → Except Failure (Certificate [.valid Γ])
  | _, _, .empty _ => certify (leaf .empty)
  | _, _, .snoc earlier A => do
    let valid ← stack earlier
    let formed ← form valid A
    certify (.cons .snoc (valid.forest ::ᶠ formed.forest) .nil)

def StackRequest.WellDecorated : {n : Nat} → {Γ : Block k n} → StackRequest Γ → Prop
  | _, _, .empty _ => True
  | _, _, .snoc earlier A => earlier.WellDecorated ∧ A.WellDecorated

theorem stack_complete (request : StackRequest Γ) (admitted : request.WellDecorated) :
    ∃ checked, stack request = .ok checked := by
  induction request with
  | empty guard =>
    let decoration : Decorated [.valid (Block.empty guard)] := .cons .empty True.intro .nil .nil
    exact certify_complete _ decoration rfl
  | @snoc n level earlier written prior A ih =>
    obtain ⟨prefixAdmitted, typeAdmitted⟩ :=
      (show prior.WellDecorated ∧ A.WellDecorated from admitted)
    obtain ⟨valid, prefixPass⟩ := ih prefixAdmitted
    obtain ⟨formed, typePass⟩ := form_complete A typeAdmitted valid
    let decoration : Decorated [.valid (earlier.snoc written)] :=
      .cons .snoc True.intro (valid.decoration ::ᵈ formed.decoration) .nil
    obtain ⟨checked, pass⟩ := certify_complete
      (.cons .snoc (valid.forest ::ᶠ formed.forest) .nil) decoration (by
        change Forest.cons .snoc (valid.decoration ::ᵈ formed.decoration).erase Forest.nil = _
        rw [erase_prepend, valid.erase_decoration, formed.erase_decoration])
    refine ⟨checked, ?_⟩
    simp only [stack, prefixPass, typePass, Bind.bind, Except.bind]
    exact pass

theorem stack_sound (request : StackRequest Γ) {result : Certificate [.valid Γ]}
    (_accepted : stack request = .ok result) : Valid Γ :=
  result.checked.down.1



private def lineTyping (Γ : Block k n) (point : IntervalExpr k) :
    Forest [.typing Γ (.line point) .marked] :=
  .cons .line (leaf .marked) .nil

private def lineEquality (Γ : Block k n) (left right : IntervalExpr k) :
    Forest [.termEq Γ (.line left) (.line right) .marked] :=
  .cons .lineEq
    (lineTyping Γ left ::ᶠ lineTyping Γ right ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil

private def decorateLine (Γ : Block k n) (r : IntervalExpr k) :
    Decorated [.typing Γ (.line r) .marked] :=
  .cons .line True.intro (.cons .marked True.intro .nil .nil) .nil

private def decorateLineEq (Γ : Block k n) (left right : IntervalExpr k)
    (equal : ShapeEqual Γ.guard left right) :
    Decorated [.termEq Γ (.line left) (.line right) .marked] :=
  let le : Decorated [.entails Γ.guard (.le left right)] := .cons .entails equal.1 .nil .nil
  let ge : Decorated [.entails Γ.guard (.le right left)] := .cons .entails equal.2 .nil .nil
  .cons .lineEq True.intro (decorateLine Γ left ::ᵈ decorateLine Γ right ::ᵈ le ::ᵈ ge) .nil

private theorem erase_line_eq (Γ : Block k n) (left right : IntervalExpr k)
    (equal : ShapeEqual Γ.guard left right) :
    (decorateLineEq Γ left right equal).erase = lineEquality Γ left right := rfl

private def familyLineComparison (valid : Certificate [.valid Γ])
    (r s : IntervalExpr k) : Except Failure (Certificate
      [.typeEq Γ (.family (.line r)) (.family (.line s))]) := do
  let left ← formLiteral valid (.family (.line r))
  let right ← formLiteral valid (.family (.line s))
  let equation := lineEquality Γ r s
  certify (.cons .familyEq (left.forest ::ᶠ right.forest ::ᶠ equation) .nil) .noComparison

private def compareTypes (valid : Certificate [.valid Γ])
    (actual : TypeAt k n 0) (expected : LiteralType k n)
    (formed : Certificate [.form Γ expected.type]) :
    Except Failure (Certificate [.typeEq Γ actual expected.type]) :=
  match agreeLiteral expected actual .noComparison with
  | .ok agreement =>
    let eq := certify (.cons .reflType formed.forest .nil)
    have h : expected.type = actual := agreement.down
    show Except Failure (Certificate [.typeEq Γ actual expected.type]) from
      Eq.rec (motive := fun A _ => Except Failure (Certificate [.typeEq Γ A expected.type])) eq h
  | .error _ =>
    match actual, expected with
    | .family (.line r), .family (.line s) => familyLineComparison valid r s
    | _, _ => .error .noComparison

/-- Independent premises for the type comparisons implemented by At. -/
inductive LiteralComparison (Γ : Block k n) : TypeAt k n 0 → LiteralType k n → Prop
  | literal (agreement : expected.type = actual) : LiteralComparison Γ actual expected
  | familyLines (agreement : ShapeEqual Γ.guard r s) :
      LiteralComparison Γ (.family (.line r)) (.family (.line s))

private theorem familyLineComparison_complete (valid : Certificate [.valid Γ])
    (r s : IntervalExpr k) (equal : ShapeEqual Γ.guard r s) :
    ∃ checked, familyLineComparison valid r s = .ok checked := by
  obtain ⟨left, leftPass⟩ := formLiteral_complete valid (.family (.line r)) rfl
  obtain ⟨right, rightPass⟩ := formLiteral_complete valid (.family (.line s)) rfl
  let eq := decorateLineEq Γ r s equal
  let decoration : Decorated [.typeEq Γ (.family (.line r)) (.family (.line s))] :=
    .cons .familyEq True.intro (left.decoration ::ᵈ right.decoration ::ᵈ eq) .nil
  obtain ⟨checked, pass⟩ := certify_complete decoration.erase decoration rfl .noComparison
  refine ⟨checked, ?_⟩
  simp only [familyLineComparison, leftPass, rightPass, Bind.bind, Except.bind]
  change certify (Forest.cons .familyEq
    (left.decoration ::ᵈ right.decoration ::ᵈ eq).erase .nil) .noComparison = .ok checked at pass
  rw [erase_prepend, erase_prepend, left.erase_decoration, right.erase_decoration] at pass
  exact pass

private theorem compareTypes_complete (valid : Certificate [.valid Γ])
    (actual : TypeAt k n 0) (expected : LiteralType k n)
    (formed : Certificate [.form Γ expected.type])
    (admitted : LiteralComparison Γ actual expected) :
    ∃ checked, compareTypes valid actual expected formed = .ok checked := by
  let decoration : Decorated [.typeEq Γ expected.type expected.type] :=
    .cons .reflType True.intro formed.decoration .nil
  obtain ⟨refl, reflPass⟩ := certify_complete
    (.cons .reflType formed.forest .nil) decoration (by
      change Forest.cons .reflType formed.decoration.erase Forest.nil = _
      rw [formed.erase_decoration])
  cases ha : agreeLiteral expected actual .noComparison with
  | ok agreement =>
    unfold compareTypes
    rw [ha]
    have h : expected.type = actual := agreement.down
    subst actual
    exact ⟨refl, reflPass⟩
  | error failure =>
    cases admitted with
    | literal same =>
      obtain ⟨checked, pass⟩ := agreeLiteral_complete _ _ same .noComparison
      rw [ha] at pass
      cases pass
    | familyLines equal =>
      unfold compareTypes
      rw [ha]
      exact familyLineComparison_complete valid _ _ equal

private def convertAt (valid : Certificate [.valid Γ]) {actual : TypeAt k n 0}
    (expected : LiteralType k n) (formed : Certificate [.form Γ expected.type])
    (typing : Certificate [.typing Γ t actual]) :
    Except Failure (Certificate [.typing Γ t expected.type]) := do
  let equation ← compareTypes valid actual expected formed
  certify (.cons .convert (typing.forest ::ᶠ equation.forest ::ᶠ formed.forest) .nil)

private theorem convertAt_complete (valid : Certificate [.valid Γ]) {actual : TypeAt k n 0}
    (expected : LiteralType k n) (formed : Certificate [.form Γ expected.type])
    (typing : Certificate [.typing Γ t actual]) (comparison : LiteralComparison Γ actual expected) :
    ∃ checked, convertAt valid expected formed typing = .ok checked := by
  obtain ⟨equation, eqPass⟩ := compareTypes_complete valid actual expected formed comparison
  let decoration : Decorated [.typing Γ t expected.type] :=
    .cons (Rule.convert (Γ := Γ) (A := actual) (t := t)) True.intro
      (typing.decoration ::ᵈ equation.decoration ::ᵈ formed.decoration) .nil
  obtain ⟨checked, pass⟩ := certify_complete
    (.cons .convert (typing.forest ::ᶠ equation.forest ::ᶠ formed.forest) .nil)
    decoration (by
      change Forest.cons .convert
        (typing.decoration ::ᵈ equation.decoration ::ᵈ formed.decoration).erase Forest.nil = _
      rw [erase_prepend, erase_prepend, typing.erase_decoration, equation.erase_decoration,
        formed.erase_decoration])
  refine ⟨checked, ?_⟩
  simp only [convertAt, eqPass, Bind.bind, Except.bind]
  exact pass

/-- Check a variable, star, or line at a written literal type. Form the
expectation before synthesizing the subject and comparing at the common
level. A labelled section evaluation uses `atApplication`. -/
def atType (valid : Certificate [.valid Γ]) (t : Term k n) (expected : LiteralType k n) :
    Except Failure (Certificate [.typing Γ t expected.type]) := do
  let formed ← formLiteral valid expected
  let ⟨actualLevel, actual, typing⟩ ← synth valid t
  if h : actualLevel = 0 then
    have checkedTyping : Certificate [.typing Γ t (h ▸ actual)] := by
      cases h
      exact typing
    convertAt valid expected formed checkedTyping
  else
    throw .differentLevels

private theorem cast_row_type (a b : (l : Nat) × TypeAt k n l)
    (same : a = b) (left : a.1 = 0) (right : b.1 = 0) :
    (left ▸ a.2 : TypeAt k n 0) = right ▸ b.2 := by
  subst b
  rfl

theorem atType_complete (valid : Certificate [.valid Γ]) (t : LiteralTerm k n)
    (expected : LiteralType k n) (expectedFormable : LiteralFormable Γ expected)
    (levelZero : (literalRowType Γ t).1 = 0)
    (comparison : LiteralComparison Γ (levelZero ▸ (literalRowType Γ t).2) expected) :
    ∃ checked, atType valid t.term expected = .ok checked := by
  obtain ⟨formed, formPass⟩ := formLiteral_complete valid expected expectedFormable
  obtain ⟨⟨actualLevel, actual, typing⟩, synthPass, exactType⟩ := synth_complete valid t
  have zero : actualLevel = 0 := (congrArg Sigma.fst exactType).trans levelZero
  cases zero
  have actualMatches :
      actual = (levelZero ▸ (literalRowType Γ t).2 : TypeAt k n 0) :=
    cast_row_type ⟨0, actual⟩ _ exactType rfl levelZero
  obtain ⟨checked, pass⟩ := convertAt_complete valid expected formed typing
    (actualMatches.symm ▸ comparison)
  refine ⟨checked, ?_⟩
  simp only [atType, formPass, synthPass, Bind.bind, Except.bind, dite_true]
  exact pass

theorem atType_sound (valid : Certificate [.valid Γ]) {expected : LiteralType k n}
    {result : Certificate [.typing Γ t expected.type]}
    (_accepted : atType valid t expected = .ok result) : CheckedTyping Γ t expected.type :=
  ⟨valid.checked.down.1, result.checked.down.1⟩

/-- Checked endpoint data prior to the forced search. The left endpoint comes
from admissible insertion and the right from ordinary annotated checking. -/
structure Parallel (app : Conversion.Application Γ arity) (expected : LiteralType k n)
    (right : LiteralTerm k n) where
  label : Certificate [.form Γ (.extension app.label)]
  head : Certificate [.typing Γ (.var app.head) (.extension app.label)]
  expectedForm : Certificate [.form Γ expected.type]
  actualForm : Certificate [.form Γ app.type]
  expectedMatches : expected.type = app.type
  domain : Certificate [.entails Γ.guard (app.domain.subst app.tuple.insert)]
  leftTypingCertificate : Certificate [.typing Γ app.term app.type]
  rightTyping : Certificate [.typing Γ right.term expected.type]

theorem Parallel.leftTyping {app : Conversion.Application Γ arity}
    {expected : LiteralType k n} {right : LiteralTerm k n}
    (parallel : Parallel app expected right) : HasType Γ app.term expected.type := by
  exact parallel.expectedMatches.symm ▸ parallel.leftTypingCertificate.checked.down.1

private def evalRule (app : Conversion.Application Γ arity) :
    Rule [.form Γ (.extension app.label),
      .typing Γ (.var app.head) (.extension app.label),
      .entails Γ.guard (app.domain.subst app.tuple.insert), .form Γ app.type]
      (.typing Γ app.term app.type) :=
  .eval (Γ := Γ) (ψ := app.domain) (fiber := app.fiber) (patches := app.patches)
    (tag := app.mark) (s := .var app.head) (tuple := app.tuple)

/-- Typing a written application retains its actual instantiated fiber and
the evidence for each premise of the evaluation rule. -/
structure ApplicationSynthesis (app : Conversion.Application Γ arity) where
  label : Certificate [.form Γ (.extension app.label)]
  head : Certificate [.typing Γ (.var app.head) (.extension app.label)]
  domain : Certificate [.entails Γ.guard (app.domain.subst app.tuple.insert)]
  fiber : Certificate [.form Γ app.type]
  typing : Certificate [.typing Γ app.term app.type]

/-- Synthesize a variable-headed application at its written label. Admitted
tuples type at the instantiated fiber even when no patch is forced. -/
def synthApplication (valid : Certificate [.valid Γ]) (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)])) :
    Except Failure (ApplicationSynthesis app) := do
  let label ← form valid annotation
  let some headForest := headDecoration | throw .missingAnnotation
  let head ← certify headForest
  let domain ← certify (leaf (.entails (φ := Γ.guard)
    (χ := app.domain.subst app.tuple.insert))) .inadmissibleTuple
  let fiber ← formInstance valid app.type
  let typing ← certify (.cons (evalRule app)
    (label.forest ::ᶠ head.forest ::ᶠ domain.forest ::ᶠ fiber.forest) .nil)
  return ⟨label, head, domain, fiber, typing⟩

theorem synthApplication_sound (valid : Certificate [.valid Γ])
    (app : Conversion.Application Γ arity) (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    {result : ApplicationSynthesis app}
    (_accepted : synthApplication valid app annotation headDecoration = .ok result) :
    CheckedTyping Γ app.term app.type :=
  verifyTyping_sound (valid.verifyTyping_export result.typing)

/-- Formation of the written problem, a decorated head, tuple admission,
and literal formation of the inserted fiber suffice for synthesis. -/
theorem synthApplication_complete (valid : Certificate [.valid Γ])
    (app : Conversion.Application Γ arity) (annotation : FormRequest Γ (.extension app.label))
    (headForest : Forest [.typing Γ (.var app.head) (.extension app.label)])
    (labelFormable : annotation.WellDecorated)
    (headDecoration : Decorated [.typing Γ (.var app.head) (.extension app.label)])
    (originalHead : headDecoration.erase = headForest)
    (admitted : app.Admitted) (fiber : LiteralType k n) (fiberMatches : fiber.type = app.type)
    (fiberFormable : LiteralFormable Γ fiber) :
    ∃ result, synthApplication valid app annotation (some headForest) = .ok result ∧
      result.head.forest = headForest := by
  obtain ⟨label, labelPass⟩ := form_complete annotation labelFormable valid
  obtain ⟨head, headPass⟩ := certify_complete headForest headDecoration originalHead
  let domainDecoration : Decorated [.entails Γ.guard (app.domain.subst app.tuple.insert)] :=
    .cons .entails admitted .nil .nil
  obtain ⟨domain, domainPass⟩ := certify_complete (leaf .entails) domainDecoration rfl .inadmissibleTuple
  obtain ⟨actual, actualPass⟩ := formInstance_complete valid fiber app.type fiberMatches fiberFormable
  let evaluation : Decorated [.typing Γ app.term app.type] :=
    .cons (evalRule app) True.intro
      (label.decoration ::ᵈ head.decoration ::ᵈ domain.decoration ::ᵈ actual.decoration) .nil
  obtain ⟨typing, typingPass⟩ := certify_complete (.cons (evalRule app)
    (label.forest ::ᶠ head.forest ::ᶠ domain.forest ::ᶠ actual.forest) .nil) evaluation (by
      change Forest.cons (evalRule app)
        (label.decoration ::ᵈ head.decoration ::ᵈ domain.decoration ::ᵈ actual.decoration).erase
        Forest.nil = _
      rw [erase_prepend, erase_prepend, erase_prepend, label.erase_decoration, head.erase_decoration,
        domain.erase_decoration, actual.erase_decoration])
  refine ⟨⟨label, head, domain, actual, typing⟩, ?_, certify_forest _ _ headPass⟩
  simp only [synthApplication, labelPass, headPass, domainPass, actualPass, typingPass,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Form the written expectation independently, then synthesize and convert
the application from its instantiated fiber to that expectation. -/
def atApplication (valid : Certificate [.valid Γ]) (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (expected : LiteralType k n) : Except Failure (Certificate [.typing Γ app.term expected.type]) := do
  let formed ← formLiteral valid expected
  let actual ← synthApplication valid app annotation headDecoration
  convertAt valid expected formed actual.typing

theorem atApplication_sound (valid : Certificate [.valid Γ])
    (app : Conversion.Application Γ arity) (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (expected : LiteralType k n) {result : Certificate [.typing Γ app.term expected.type]}
    (_accepted : atApplication valid app annotation headDecoration expected = .ok result) :
    CheckedTyping Γ app.term expected.type :=
  verifyTyping_sound (valid.verifyTyping_export result)

theorem atApplication_complete (valid : Certificate [.valid Γ])
    (app : Conversion.Application Γ arity) (annotation : FormRequest Γ (.extension app.label))
    (headForest : Forest [.typing Γ (.var app.head) (.extension app.label)])
    (labelFormable : annotation.WellDecorated)
    (headDecoration : Decorated [.typing Γ (.var app.head) (.extension app.label)])
    (originalHead : headDecoration.erase = headForest)
    (admitted : app.Admitted) (fiber : LiteralType k n) (fiberMatches : fiber.type = app.type)
    (fiberFormable : LiteralFormable Γ fiber) (expected : LiteralType k n)
    (expectedFormable : LiteralFormable Γ expected)
    (comparison : LiteralComparison Γ app.type expected) :
    ∃ result, atApplication valid app annotation (some headForest) expected = .ok result := by
  obtain ⟨formed, formedPass⟩ := formLiteral_complete valid expected expectedFormable
  obtain ⟨actual, synthPass, _⟩ :=
    synthApplication_complete valid app annotation headForest labelFormable headDecoration originalHead
      admitted fiber fiberMatches fiberFormable
  obtain ⟨result, atPass⟩ := convertAt_complete valid expected formed actual.typing comparison
  refine ⟨result, ?_⟩
  simp only [atApplication, formedPass, synthPass, Bind.bind, Except.bind]
  exact atPass

private def checkParallel (valid : Certificate [.valid Γ])
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (right : LiteralTerm k n) (expected : LiteralType k n) :
    Except Failure (Parallel app expected right) := do
  let left ← synthApplication valid app annotation headDecoration
  let expectedForm ← formLiteral valid expected
  let rightTyping ← atType valid right.term expected
  let expectedMatches ← agreeLiteral expected app.type .noComparison
  return ⟨left.label, left.head, expectedForm, left.fiber, expectedMatches.down, left.domain,
    left.typing, rightTyping⟩

structure ForcedResult (app : Conversion.Application Γ arity) (expected : LiteralType k n)
    (right : LiteralTerm k n) where
  endpoints : Parallel app expected right
  selected : Nat
  replay : Conversion.Replay app selected right expected

/-- The forced comparison can serve as the equality premise of a rule.
Its selected occurrence and all replay premises remain in the forest. -/
def ForcedResult.equalityCertificate {app : Conversion.Application Γ arity}
    {expected : LiteralType k n} {right : LiteralTerm k n}
    (result : ForcedResult app expected right) :
    Certificate [.termEq Γ app.term right.term expected.type] :=
  let proof := result.replay.certificate
  let root : Forest [.termEq Γ app.term right.term expected.type] :=
    .cons .forcedEquation proof .nil
  have checked : proof.replay.isSome = true := by
    have positive := congrArg Option.isSome result.replay.accepted
    simpa [verify, proof] using positive
  ⟨root, by
    cases h : proof.replay with
    | none => simp [h] at checked
    | some _ => simp [root, Forest.replay, h, Rule.condition]⟩

/-- Use a forced term comparison at the directed signature to compare the
actual dependent family endpoints. Both formation premises have their own
typing trees, separate from the projected forcing equation. -/
def ForcedResult.familyCertificate {app : Conversion.Application Γ arity}
    {right : LiteralTerm k n} (result : ForcedResult app .marked right) :
    Certificate [.typeEq Γ (.family app.term) (.family right.term)] :=
  let endpoints := result.endpoints
  let evaluated := endpoints.leftTypingCertificate.decoration
  have matchesMarked : app.type = (.marked : TypeAt k n 0) :=
    endpoints.expectedMatches.symm
  let leftTyped : Decorated [.typing Γ app.term .marked] := matchesMarked ▸ evaluated
  let leftFormed : Decorated [.form Γ (.family app.term)] :=
    .cons .family True.intro leftTyped .nil
  let rightFormed : Decorated [.form Γ (.family right.term)] :=
    .cons .family True.intro endpoints.rightTyping.decoration .nil
  let eq : Decorated [.typeEq Γ (.family app.term) (.family right.term)] :=
    .cons .familyEq True.intro
      (leftFormed ::ᵈ rightFormed ::ᵈ result.equalityCertificate.decoration) .nil
  ⟨eq.erase, eq.replays⟩

/-- Check both endpoints before searching for their forced comparison.
Failure to find a replayable certificate gives no negative equality judgment. -/
def compareForced (valid : Certificate [.valid Γ]) (fuel : Nat)
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (right : LiteralTerm k n) (expected : LiteralType k n) :
    Except Failure (ForcedResult app expected right) := do
  let parallel ← checkParallel valid app annotation headDecoration right expected
  match Conversion.compare fuel ⟨valid.decoration, parallel.head.decoration⟩ right expected with
  | .ok ⟨index, replay⟩ => return ⟨parallel, index, replay⟩
  | .error .exhausted => throw .exhausted
  | .error (.inadmissible _) => throw .inadmissibleTuple
  | .error .unsupportedReadback => throw .unsupported
  | .error .noCertificate => throw .noComparison

/-- Replaying a supplied tree cannot change the choice of a rule or a
premise occurrence. The only fields lost by erasure are proofs. -/
private theorem erase_injective {left right : Decorated goals}
    (same : left.erase = right.erase) : left = right := by
  induction left with
  | nil => cases right; rfl
  | cons rule side children rest childIH restIH =>
    cases right with
    | cons rule' side' children' rest' =>
      simp only [Decorated.erase, Forest.cons.injEq] at same
      obtain ⟨rfl, hr, hc, ht⟩ := same
      cases hr
      cases childIH (eq_of_heq hc)
      cases restIH ht
      rfl

/-- Positive conversion is the only search premise. Endpoint checkability
is stated separately in terms of formation, row types and local evidence. -/
theorem compareForced_complete (valid : Certificate [.valid Γ]) (fuel : Nat)
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (headForest : Forest [.typing Γ (.var app.head) (.extension app.label)])
    (right : LiteralTerm k n) (expected : LiteralType k n)
    (labelFormable : annotation.WellDecorated)
    (headDecoration : Decorated [.typing Γ (.var app.head) (.extension app.label)])
    (originalHead : headDecoration.erase = headForest)
    (expectedFormable : LiteralFormable Γ expected)
    (expectedMatches : expected.type = app.type)
    (admitted : app.Admitted)
    (rightAtZero : (literalRowType Γ right).1 = 0)
    (rightMatches : LiteralComparison Γ (rightAtZero ▸ (literalRowType Γ right).2) expected)
    (conversion : ∃ replay, Conversion.compare (app := app) fuel
      ⟨valid.decoration, headDecoration⟩ right expected = .ok replay) :
    ∃ result, compareForced valid fuel app annotation (some headForest) right expected = .ok result := by
  obtain ⟨left, leftPass, leftHead⟩ :=
    synthApplication_complete valid app annotation headForest labelFormable headDecoration originalHead
      admitted expected expectedMatches expectedFormable
  obtain ⟨formed, formPass⟩ := formLiteral_complete valid expected expectedFormable
  obtain ⟨exactType, exactPass⟩ := agreeLiteral_complete expected app.type expectedMatches .noComparison
  obtain ⟨checkedRight, rightPass⟩ := atType_complete valid right expected expectedFormable
    rightAtZero rightMatches
  let parallel : Parallel app expected right :=
    ⟨left.label, left.head, formed, left.fiber, exactType.down, left.domain, left.typing, checkedRight⟩
  have endpoints : checkParallel valid app annotation (some headForest) right expected = .ok parallel := by
    simp only [checkParallel, leftPass, formPass, exactPass, rightPass, Bind.bind, Except.bind]
    rfl
  have exactHead : left.head.decoration.erase = headForest := left.head.erase_decoration.trans leftHead
  have same : headDecoration = left.head.decoration :=
    erase_injective (originalHead.trans exactHead.symm)
  obtain ⟨⟨index, replay⟩, success⟩ := conversion
  rw [same] at success
  refine ⟨⟨parallel, index, replay⟩, ?_⟩
  simp only [compareForced, endpoints, Bind.bind, Except.bind]
  change (match Conversion.compare fuel ⟨valid.decoration, left.head.decoration⟩ right expected with
    | .ok ⟨i, certificate⟩ => Except.ok (⟨parallel, i, certificate⟩ : ForcedResult app expected right)
    | .error .exhausted => Except.error Failure.exhausted
    | .error (.inadmissible _) => Except.error .inadmissibleTuple
    | .error .unsupportedReadback => Except.error .unsupported
    | .error .noCertificate => Except.error .noComparison) = Except.ok ⟨parallel, index, replay⟩
  rw [success]

theorem compareForced_sound (valid : Certificate [.valid Γ]) (fuel : Nat)
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (headDecoration : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (right : LiteralTerm k n) (expected : LiteralType k n)
    {result : ForcedResult app expected right}
    (_accepted : compareForced valid fuel app annotation headDecoration right expected = .ok result) :
    CheckedTermEq Γ app.term right.term expected.type :=
  ⟨valid.checked.down.1, result.equalityCertificate.checked.down.1⟩


/-- Check at the written family P(right) when the supplied typing row
has family P(s@r). Replay the untrusted row and form the expectation before
search. The conversion must use the returned family equation at those endpoints. -/
def atForcedFamily (valid : Certificate [.valid Γ]) (fuel : Nat)
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (head : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (right : LiteralTerm k n) (subject : Term k n)
    (source : Option (Forest [.typing Γ subject (.family app.term)])) :
    Except Failure (Certificate [.typing Γ subject (.family right.term)]) := do
  let target ← formLiteral valid (.family right)
  let some row := source | throw .missingAnnotation
  let typed ← certify row
  let comparison ← compareForced valid fuel app annotation head right .marked
  certify (.cons .convert
    (typed.forest ::ᶠ comparison.familyCertificate.forest ::ᶠ target.forest) .nil)

theorem atForcedFamily_sound (valid : Certificate [.valid Γ]) (fuel : Nat)
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (head : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (right : LiteralTerm k n) (subject : Term k n)
    (source : Option (Forest [.typing Γ subject (.family app.term)]))
    {result : Certificate [.typing Γ subject (.family right.term)]}
    (_accepted : atForcedFamily valid fuel app annotation head right subject source = .ok result) :
    CheckedTyping Γ subject (.family right.term) :=
  verifyTyping_sound (proof := valid.typingForest result) (valid.verifyTyping_export result)

/-- Relative to the preceding comparison procedure, the proper typing
decoration and independent formation of the written expectation suffice. -/
theorem atForcedFamily_complete (valid : Certificate [.valid Γ]) (fuel : Nat)
    (app : Conversion.Application Γ arity)
    (annotation : FormRequest Γ (.extension app.label))
    (head : Option (Forest [.typing Γ (.var app.head) (.extension app.label)]))
    (right : LiteralTerm k n) (subject : Term k n)
    (source : Forest [.typing Γ subject (.family app.term)])
    (row : Decorated [.typing Γ subject (.family app.term)]) (original : row.erase = source)
    (formable : LiteralFormable Γ (.family right))
    (comparison : ∃ eq, compareForced valid fuel app annotation head right .marked = .ok eq) :
    ∃ result, atForcedFamily valid fuel app annotation head right subject (some source) = .ok result := by
  obtain ⟨target, htarget⟩ := formLiteral_complete valid (.family right) formable
  obtain ⟨typed, htyped⟩ := certify_complete source row original
  obtain ⟨eq, heq⟩ := comparison
  let converted : Decorated [.typing Γ subject (.family right.term)] :=
    .cons (Rule.convert (Γ := Γ) (A := .family app.term) (t := subject)
        (B := .family right.term)) True.intro
      (typed.decoration ::ᵈ eq.familyCertificate.decoration ::ᵈ target.decoration) .nil
  obtain ⟨result, pass⟩ := certify_complete
    (.cons .convert (typed.forest ::ᶠ eq.familyCertificate.forest ::ᶠ target.forest) .nil)
    converted (by
      change Forest.cons (Rule.convert (Γ := Γ) (t := subject) (A := .family app.term))
        (typed.decoration ::ᵈ eq.familyCertificate.decoration ::ᵈ target.decoration).erase .nil = _
      rw [erase_prepend, erase_prepend, typed.erase_decoration,
        eq.familyCertificate.erase_decoration, target.erase_decoration]
      rfl)
  refine ⟨result, ?_⟩
  simp only [atForcedFamily, htarget, htyped, heq, Bind.bind, Except.bind]
  exact pass


/-- The line fragment of the ordered prescriptions on a marked fiber. -/
inductive LinePatches (k : Nat) where
  | nil
  | cons (face : Tope k) (r : IntervalExpr k) (tail : LinePatches k)

def LinePatches.raw (n : Nat) : LinePatches k → PatchList k n
  | .nil => .nil
  | .cons face r tail => .cons face (.line r) (tail.raw n)

/-- The first abstraction fragment has the directed signature as fiber, a
written line body, and a line choice for the whole-domain observation. -/
structure LineProblem (k n arity : Nat) where
  guard : Tope (k + arity)
  patches : LinePatches (k + arity)
  tag : Mark (k + arity) n

def LineProblem.label (problem : LineProblem k n arity) : Label k n arity 0 :=
  .mk arity problem.guard .marked (problem.patches.raw n) problem.tag

private def lineAgreements (Γ : Block k n) (body : IntervalExpr k) :
    (patches : LinePatches k) → Forest [.agreements Γ (.line body) .marked (patches.raw n)]
  | .nil => leaf .agreementsNil
  | .cons face r tail =>
    .cons .agreementsCons
      (lineEquality (Γ.restrict face) body r ::ᶠ lineAgreements Γ body tail) .nil

/-- Both sides of each ordered agreement are tested under that face. -/
def LinePatches.Agrees (Γ : Block k n) (body : IntervalExpr k) : LinePatches k → Prop
  | .nil => True
  | .cons face r tail => ShapeEqual (Γ.restrict face).guard body r ∧ tail.Agrees Γ body

private theorem lineAgreements_complete (Γ : Block k n) (body : IntervalExpr k)
    (patches : LinePatches k) (agreements : patches.Agrees Γ body) :
    ∃ checked, certify (lineAgreements Γ body patches) = .ok checked := by
  induction patches with
  | nil =>
    let decoration : Decorated [.agreements Γ (.line body) .marked .nil] :=
      .cons .agreementsNil True.intro .nil .nil
    exact certify_complete _ decoration rfl
  | cons face r tail ih =>
    obtain ⟨headAgrees, tailAgrees⟩ :=
      (show ShapeEqual (Γ.restrict face).guard body r ∧ tail.Agrees Γ body from agreements)
    obtain ⟨checked, tailPass⟩ := ih tailAgrees
    have tailForest := certify_forest _ _ tailPass
    let head := decorateLineEq (Γ.restrict face) body r headAgrees
    let decoration : Decorated [.agreements Γ (.line body) .marked ((LinePatches.cons face r tail).raw n)] :=
      .cons .agreementsCons True.intro (head ::ᵈ checked.decoration) .nil
    exact certify_complete (lineAgreements Γ body (.cons face r tail)) decoration (by
      change Forest.cons .agreementsCons (head ::ᵈ checked.decoration).erase Forest.nil = _
      rw [erase_prepend, checked.erase_decoration, tailForest]
      rfl)

private def quoteLine : (t : Term k n) → Except Failure { r : IntervalExpr k // Tm.line r = t }
  | .line r => .ok ⟨r, rfl⟩
  | _ => .error .unsupported

private def certifyLineSafety (Γ : Block k n) (observed : Term k n)
    (choice : Option (IntervalExpr k)) : Except Failure (Certificate [.safe Γ observed]) := do
  let some generator := choice | throw .missingAnnotation
  let ⟨subject, actual⟩ ← quoteLine observed
  let typed := lineTyping Γ subject
  let safe := Forest.cons .safeLine (lineTyping Γ generator) .nil
  let equal := lineEquality Γ generator subject
  let checked ← certify (.cons .safeEq (typed ::ᶠ safe ::ᶠ equal) .nil)
  return actual ▸ checked

private def checkMarkIntro (Γ : Block k n) (ψ : Tope (k + arity))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity))) :
    (mark : Mark (k + arity) n) →
    Except Failure (Certificate [.markIntro Γ arity ψ mark (.line body)])
  | .plain =>
    match choice with
    | none => certify (leaf .introPlain)
    | some _ => .error .invalidDecoration
  | .fixed observer => do
    let safety ← certifyLineSafety (Γ.domain arity ψ) (observation observer (.line body)) choice
    certify (.cons .introFixedSafe safety.forest .nil)
  | .moving observer => do
    let safety ← certifyLineSafety (Γ.domain arity ψ) (observation observer (.line body)) choice
    certify (.cons .introMoving safety.forest .nil)

/-- The line generator is compared with the actual substituted observation in
the block where the safety requirement is made. -/
def LineSafetyAdmissible (Γ : Block k n) (observed : Term k n)
    (choice : Option (IntervalExpr k)) : Prop :=
  ∃ generator seen : IntervalExpr k, choice = some generator ∧
    observed = .line seen ∧ ShapeEqual Γ.guard generator seen

/-- A plain abstraction has no safety choice. Each marked abstraction uses
the chosen generator on its whole domain. -/
def LineIntroAdmissible (Γ : Block k n) (ψ : Tope (k + arity))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity))) :
    Mark (k + arity) n → Prop
  | .plain => choice = none
  | .fixed observer | .moving observer =>
    LineSafetyAdmissible (Γ.domain arity ψ) (observation observer (.line body)) choice

private theorem certifyLineSafety_complete (Γ : Block k n) (observed : Term k n)
    (choice : Option (IntervalExpr k)) (admitted : LineSafetyAdmissible Γ observed choice) :
    ∃ checked, certifyLineSafety Γ observed choice = .ok checked := by
  obtain ⟨generator, seen, rfl, rfl, equal⟩ := admitted
  let generatorSafe : Decorated [.safe Γ (.line generator)] :=
    .cons .safeLine True.intro (decorateLine Γ generator) .nil
  let decoration : Decorated [.safe Γ (.line seen)] :=
    .cons (Rule.safeEq (Γ := Γ) (t := .line generator) (u := .line seen)) True.intro
      (decorateLine Γ seen ::ᵈ generatorSafe ::ᵈ decorateLineEq Γ generator seen equal) .nil
  obtain ⟨checked, pass⟩ := certify_complete decoration.erase decoration rfl
  refine ⟨checked, ?_⟩
  simp only [certifyLineSafety, quoteLine, Bind.bind, Except.bind]
  change certify (Forest.cons .safeEq
    (decorateLine Γ seen ::ᵈ generatorSafe ::ᵈ decorateLineEq Γ generator seen equal).erase
    .nil) = .ok checked at pass
  rw [erase_prepend, erase_prepend, erase_line_eq] at pass
  change certify (Forest.cons .safeEq
    (lineTyping Γ seen ::ᶠ Forest.cons .safeLine (lineTyping Γ generator) .nil ::ᶠ
      lineEquality Γ generator seen) .nil) = .ok checked at pass
  rw [pass]
  rfl

private theorem checkMarkIntro_complete (Γ : Block k n) (ψ : Tope (k + arity))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity)))
    (mark : Mark (k + arity) n) (admitted : LineIntroAdmissible Γ ψ body choice mark) :
    ∃ checked, checkMarkIntro Γ ψ body choice mark = .ok checked := by
  cases mark with
  | plain =>
    have absent : choice = none := admitted
    subst choice
    let decoration : Decorated [.markIntro Γ arity ψ .plain (.line body)] :=
      .cons .introPlain True.intro .nil .nil
    exact certify_complete _ decoration rfl
  | fixed observer =>
    obtain ⟨safe, safePass⟩ := certifyLineSafety_complete (Γ.domain arity ψ)
      (observation observer (.line body)) choice admitted
    let decoration : Decorated [.markIntro Γ arity ψ (.fixed observer) (.line body)] :=
      .cons .introFixedSafe True.intro safe.decoration .nil
    obtain ⟨checked, pass⟩ := certify_complete (.cons .introFixedSafe safe.forest .nil)
      decoration (by
        change Forest.cons .introFixedSafe safe.decoration.erase Forest.nil = _
        rw [safe.erase_decoration])
    refine ⟨checked, ?_⟩
    simp only [checkMarkIntro, safePass, Bind.bind, Except.bind]
    exact pass
  | moving observer =>
    obtain ⟨safe, safePass⟩ := certifyLineSafety_complete (Γ.domain arity ψ)
      (observation observer (.line body)) choice admitted
    let decoration : Decorated [.markIntro Γ arity ψ (.moving observer) (.line body)] :=
      .cons .introMoving True.intro safe.decoration .nil
    obtain ⟨checked, pass⟩ := certify_complete (.cons .introMoving safe.forest .nil)
      decoration (by
        change Forest.cons .introMoving safe.decoration.erase Forest.nil = _
        rw [safe.erase_decoration])
    refine ⟨checked, ?_⟩
    simp only [checkMarkIntro, safePass, Bind.bind, Except.bind]
    exact pass

/-- Form the written marked problem, check the body and the ordered patch
agreements, then compare the safety choice on the whole domain. -/
def synthLineSection (valid : Certificate [.valid Γ]) (problem : LineProblem k n arity)
    (annotation : FormRequest Γ (.extension problem.label))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity))) :
    Except Failure (Certificate
      [.form Γ (.extension problem.label),
        .typing Γ (.abs problem.label (.line body)) (.extension problem.label)]) := do
  let formed ← form valid annotation
  let domain ← certify (.cons (.domain (arity := arity) (ψ := problem.guard)) valid.forest .nil)
  let checkedBody ← atType domain (.line body) .marked
  let agreements ← certify (lineAgreements (Γ.domain arity problem.guard) body problem.patches)
  let introduction ← checkMarkIntro Γ problem.guard body choice problem.tag
  let typing := Forest.cons .abs
    (formed.forest ::ᶠ checkedBody.forest ::ᶠ agreements.forest ::ᶠ introduction.forest) .nil
  certify (formed.forest ::ᶠ typing)

theorem synthLineSection_complete (valid : Certificate [.valid Γ])
    (problem : LineProblem k n arity) (annotation : FormRequest Γ (.extension problem.label))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity)))
    (labelFormable : annotation.WellDecorated)
    (patchAgreement : problem.patches.Agrees (Γ.domain arity problem.guard) body)
    (safety : LineIntroAdmissible Γ problem.guard body choice problem.tag) :
    ∃ result, synthLineSection valid problem annotation body choice = .ok result := by
  let Y := Γ.domain arity problem.guard
  obtain ⟨formed, formPass⟩ := form_complete annotation labelFormable valid
  let domainDecoration : Decorated [.valid Y] := .cons .domain True.intro valid.decoration .nil
  obtain ⟨domain, domainPass⟩ := certify_complete
    (.cons (.domain (arity := arity) (ψ := problem.guard)) valid.forest .nil) domainDecoration (by
      change Forest.cons .domain valid.decoration.erase Forest.nil = _
      rw [valid.erase_decoration])
  obtain ⟨bodyTyping, bodyPass⟩ := atType_complete domain (.line body) .marked True.intro rfl
    (.literal rfl)
  obtain ⟨agreements, agreementPass⟩ := lineAgreements_complete Y body problem.patches patchAgreement
  obtain ⟨intro, introPass⟩ := checkMarkIntro_complete Γ problem.guard body choice problem.tag safety
  let typing : Decorated [.typing Γ (.abs problem.label (.line body)) (.extension problem.label)] :=
    .cons .abs True.intro
      (formed.decoration ::ᵈ bodyTyping.decoration ::ᵈ agreements.decoration ::ᵈ intro.decoration) .nil
  let decoration := formed.decoration ::ᵈ typing
  obtain ⟨checked, pass⟩ := certify_complete decoration.erase decoration rfl
  refine ⟨checked, ?_⟩
  simp only [synthLineSection, formPass, domainPass, introPass, Bind.bind, Except.bind]
  change atType domain (.line body) .marked = .ok bodyTyping at bodyPass
  change certify (lineAgreements (Γ.domain arity problem.guard) body problem.patches) =
    .ok agreements at agreementPass
  rw [bodyPass, agreementPass]
  change certify (formed.decoration ::ᵈ typing).erase = .ok checked at pass
  rw [erase_prepend, formed.erase_decoration] at pass
  change certify
    (formed.forest ::ᶠ Forest.cons .abs
      (formed.decoration ::ᵈ bodyTyping.decoration ::ᵈ agreements.decoration ::ᵈ intro.decoration).erase
      Forest.nil) = .ok checked at pass
  rw [erase_prepend, erase_prepend, erase_prepend, formed.erase_decoration, bodyTyping.erase_decoration,
    agreements.erase_decoration, intro.erase_decoration] at pass
  exact pass

theorem synthLineSection_sound (valid : Certificate [.valid Γ]) (problem : LineProblem k n arity)
    (annotation : FormRequest Γ (.extension problem.label))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity)))
    {result : Certificate [.form Γ (.extension problem.label),
      .typing Γ (.abs problem.label (.line body)) (.extension problem.label)]}
    (_accepted : synthLineSection valid problem annotation body choice = .ok result) :
    CheckedTyping Γ (.abs problem.label (.line body)) (.extension problem.label) :=
  ⟨valid.checked.down.1, result.checked.down.2.1⟩

private def splitSection {formGoal typingGoal : Goal} (proof : Forest [formGoal, typingGoal]) :
    Forest [formGoal] × Forest [typingGoal] :=
  match proof with
  | .cons rule children tail => (.cons rule children .nil, tail)

private def splitDecoratedSection {formGoal typingGoal : Goal}
    (proof : Decorated [formGoal, typingGoal]) : Decorated [formGoal] × Decorated [typingGoal] :=
  match proof with
  | .cons rule side children tail => (.cons rule side children .nil, tail)

private theorem split_erase {formGoal typingGoal : Goal} (proof : Decorated [formGoal, typingGoal]) :
    splitSection proof.erase =
      ((splitDecoratedSection proof).1.erase, (splitDecoratedSection proof).2.erase) := by
  cases proof
  rfl

/-- Apply the checked abstraction at the written tuple. The admission test
uses the domain, also at tuples outside every patch. -/
def synthLineApplication (valid : Certificate [.valid Γ]) (problem : LineProblem k n arity)
    (annotation : FormRequest Γ (.extension problem.label))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity)))
    (tuple : ShapeTuple k arity) :
    Except Failure (Certificate
      [.typing Γ (.eval problem.label (.abs problem.label (.line body)) tuple) .marked]) := do
  let checkedSection ← synthLineSection valid problem annotation body choice
  let (label, abs) := splitSection checkedSection.forest
  let domain ← certify (leaf (.entails (φ := Γ.guard)
    (χ := problem.guard.subst tuple.insert))) .inadmissibleTuple
  let fiber ← formLiteral valid .marked
  certify (.cons .eval (label ::ᶠ abs ::ᶠ domain.forest ::ᶠ fiber.forest) .nil)

theorem synthLineApplication_complete (valid : Certificate [.valid Γ])
    (problem : LineProblem k n arity) (annotation : FormRequest Γ (.extension problem.label))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity)))
    (tuple : ShapeTuple k arity)
    (labelFormable : annotation.WellDecorated)
    (patchAgreement : problem.patches.Agrees (Γ.domain arity problem.guard) body)
    (safety : LineIntroAdmissible Γ problem.guard body choice problem.tag)
    (admitted : Γ.guard.Entails (problem.guard.subst tuple.insert)) :
    ∃ result, synthLineApplication valid problem annotation body choice tuple = .ok result := by
  obtain ⟨checkedSection, absPass⟩ :=
    synthLineSection_complete valid problem annotation body choice labelFormable patchAgreement safety
  let domainDecoration : Decorated [.entails Γ.guard (problem.guard.subst tuple.insert)] :=
    .cons .entails admitted .nil .nil
  obtain ⟨domain, domainPass⟩ := certify_complete (leaf .entails) domainDecoration rfl .inadmissibleTuple
  obtain ⟨fiber, fiberPass⟩ := formLiteral_complete valid .marked True.intro
  let pieces := splitDecoratedSection checkedSection.decoration
  have split : splitSection checkedSection.forest = (pieces.1.erase, pieces.2.erase) := by
    rw [← checkedSection.erase_decoration, split_erase]
  let decoration : Decorated
      [.typing Γ (.eval problem.label (.abs problem.label (.line body)) tuple) .marked] :=
    .cons .eval True.intro (pieces.1 ::ᵈ pieces.2 ::ᵈ domain.decoration ::ᵈ fiber.decoration) .nil
  obtain ⟨checked, pass⟩ := certify_complete decoration.erase decoration rfl
  refine ⟨checked, ?_⟩
  simp only [synthLineApplication, absPass, domainPass, fiberPass, split, Bind.bind, Except.bind]
  change certify (Forest.cons .eval
    (pieces.1 ::ᵈ pieces.2 ::ᵈ domain.decoration ::ᵈ fiber.decoration).erase .nil) = .ok checked at pass
  rw [erase_prepend, erase_prepend, erase_prepend, domain.erase_decoration, fiber.erase_decoration] at pass
  exact pass

theorem synthLineApplication_sound (valid : Certificate [.valid Γ])
    (problem : LineProblem k n arity) (annotation : FormRequest Γ (.extension problem.label))
    (body : IntervalExpr (k + arity)) (choice : Option (IntervalExpr (k + arity)))
    (tuple : ShapeTuple k arity)
    {result : Certificate [.typing Γ (.eval problem.label (.abs problem.label (.line body)) tuple)
      .marked]}
    (_accepted : synthLineApplication valid problem annotation body choice tuple = .ok result) :
    CheckedTyping Γ (.eval problem.label (.abs problem.label (.line body)) tuple) .marked :=
  ⟨valid.checked.down.1, result.checked.down.1⟩

end RzkCore.C1.Check
