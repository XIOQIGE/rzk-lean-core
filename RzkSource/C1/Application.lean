import RzkCore.C1.Check
import RzkCore.C1.Footprint

/-!
# A checked C1 source application and its imported use

The ambient shape is one unrestricted coordinate. The section parameter has
a plain extension type with domain `j ≤ bound`, empty patches and fiber
`P(w(j))`. An alias keeps the earlier typed term and converts its certificate
to a new, independently formed fiber. Both operations retain their public
verification forests for the occurrence accounting of K §9.
-/

namespace RzkSource.C1

open RzkCore.C1
open RzkCore.C1.Judgment RzkCore.C1.Verify

abbrev Point := IntervalExpr 1

private def domain (bound : Point) : Tope 2 :=
  .le (.coord 1) (bound.subst (ShapeTuple.weaken 1 1))

private def lineFamily (point : IntervalExpr k) : LiteralType k n :=
  .family (.line point)

private def label (bound : Point) : Label 1 n 1 0 :=
  .mk 1 (domain bound) (lineFamily (.coord 1)).type .nil .plain

/-- The free coordinate and the single section parameter. -/
def context (bound : Point) : Block 1 1 :=
  (Block.empty .top).snoc (.extension (label bound))

private def writtenApplication (bound actual : Point) : Conversion.Application (context bound) 1 :=
  ⟨domain bound, (lineFamily (.coord 1)).type, .nil, .plain, 0, fun _ => actual⟩

def application (bound actual : Point) : Term 1 1 :=
  (writtenApplication bound actual).term

def fiber (expected : Point) : TypeAt 1 1 0 :=
  (lineFamily expected).type

private def leaf (rule : Rule [] goal) : Forest [goal] :=
  .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def extensionAnnotation (Γ : Block 1 n) (bound : Point) :
    Check.FormRequest Γ (.extension (label bound)) :=
  .extension (.literal (lineFamily (.coord 1))) (some
    ⟨leaf .typesNil, leaf .overlapsNil, leaf .plain⟩)

structure Evidence (bound actual expected : Point) where
  validity : Check.Certificate [.valid (context bound)]
  typingCertificate : Check.Certificate [.typing (context bound) (application bound actual)
    (fiber expected)]
  accepted : (verifyTyping (validity.typingForest typingCertificate)).isSome = true

/-- Export the actual validity and typing occurrences at the public roots. -/
def Evidence.forest (e : Evidence bound actual expected) :
    Forest [.valid (context bound), .typing (context bound) (application bound actual)
      (fiber expected)] :=
  e.validity.typingForest e.typingCertificate

def Evidence.report (e : Evidence bound actual expected) : Footprint.Report :=
  Footprint.inspect e.forest

theorem Evidence.sound (e : Evidence bound actual expected) :
    CheckedTyping (context bound) (application bound actual) (fiber expected) :=
  verifyTyping_sound (proof := e.forest) e.accepted

private def replay {bound actual expected : Point}
    (validity : Check.Certificate [.valid (context bound)])
    (typed : Check.Certificate [.typing (context bound) (application bound actual)
      (fiber expected)]) : Except Check.Failure (Evidence bound actual expected) :=
  if accepted : (verifyTyping (validity.typingForest typed)).isSome = true then
    .ok ⟨validity, typed, accepted⟩
  else
    .error .invalidDecoration

/-- Check the entire parameter stack and then check the annotated application. -/
def checkApplication (bound actual expected : Point) :
    Except Check.Failure (Evidence bound actual expected) := do
  let valid ← Check.stack (.snoc (.empty .top) (extensionAnnotation (Block.empty .top) bound))
  let typed ← Check.atApplication valid (writtenApplication bound actual)
    (extensionAnnotation (context bound) bound)
    (some (.cons (.lookup 0) valid.forest .nil))
    (lineFamily expected)
  replay valid typed

private def lineTyping (Γ : Block 1 n) (r : Point) :
    Forest [.typing Γ (.line r) .marked] :=
  .cons .line (leaf .marked) .nil

private def fiberEquation {Γ : Block 1 1} {prior expected : Point}
    (left : Forest [.form Γ (fiber prior)]) (right : Forest [.form Γ (fiber expected)]) :
    Forest [.typeEq Γ (fiber prior) (fiber expected)] :=
  .cons .familyEq (left ::ᶠ right ::ᶠ
    .cons (Rule.lineEq (r := prior) (s := expected))
      (lineTyping Γ prior ::ᶠ lineTyping Γ expected ::ᶠ leaf .entails ::ᶠ leaf .entails) .nil)
    .nil

/-- The first premise of this conversion is the earlier declaration's exact
typing certificate. The other premises form and compare the written fibers. -/
def Evidence.aliasTypingForest (e : Evidence bound actual prior)
    (left : Forest [.form (context bound) (fiber prior)])
    (right : Forest [.form (context bound) (fiber expected)]) :
    Forest [.typing (context bound) (application bound actual) (fiber expected)] :=
  .cons .convert (e.typingCertificate.forest ::ᶠ fiberEquation left right ::ᶠ right) .nil

/-- An imported use checks its new annotation and converts the earlier proof. -/
def checkAlias {bound actual prior : Point} (e : Evidence bound actual prior) (expected : Point) :
    Except Check.Failure (Evidence bound actual expected) := do
  let right ← Check.form e.validity (.literal (lineFamily expected))
  let left ← Check.form e.validity (.literal (lineFamily prior))
  let forest := e.aliasTypingForest left.forest right.forest
  if accepted : forest.replay.isSome = true then
    replay e.validity ⟨forest, accepted⟩
  else
    throw .noComparison

/-- The alias keeps the prior validity root and uses the earlier typing proof
as the first premise of the new conversion. Both annotations were formed
through the public formation checker. -/
theorem checkAlias_forest {e : Evidence bound actual prior}
    {result : Evidence bound actual expected} (checked : checkAlias e expected = .ok result) :
    ∃ (left : Check.Certificate [.form (context bound) (fiber prior)])
      (right : Check.Certificate [.form (context bound) (fiber expected)]),
      Check.form e.validity (.literal (lineFamily prior)) = .ok left ∧
      Check.form e.validity (.literal (lineFamily expected)) = .ok right ∧
      result.validity = e.validity ∧
      result.typingCertificate.forest = e.aliasTypingForest left.forest right.forest := by
  unfold checkAlias at checked
  cases rightPass : Check.form e.validity (.literal (lineFamily expected)) with
  | error failure => simp [rightPass, Bind.bind, Except.bind] at checked
  | ok right =>
    cases leftPass : Check.form e.validity (.literal (lineFamily prior)) with
    | error failure => simp [rightPass, leftPass, Bind.bind, Except.bind] at checked
    | ok left =>
      simp only [rightPass, leftPass, Bind.bind, Except.bind] at checked
      split at checked
      · unfold replay at checked
        split at checked
        · cases checked
          exact ⟨left, right, rfl, rfl, rfl, rfl⟩
        · cases checked
      · cases checked

/-- The imported typing root occurs at [1, 0]. Every deeper address under
that root follows the earlier proof, with the new conversion as its parent. -/
theorem checkAlias_occurrence {e : Evidence bound actual prior}
    {result : Evidence bound actual expected} (checked : checkAlias e expected = .ok result)
    (tail : Footprint.Address) :
    Footprint.occurrenceAt [] 0 result.forest (1 :: 0 :: tail) =
      Footprint.occurrenceAt [1] 0 e.typingCertificate.forest (0 :: tail) := by
  obtain ⟨left, right, _, _, validity, typing⟩ := checkAlias_forest checked
  unfold Evidence.forest Check.Certificate.typingForest
  rw [validity, typing]
  unfold Evidence.aliasTypingForest
  cases e.validity.forest with
  | cons rule children rest =>
    cases rest
    cases e.typingCertificate.forest with
    | cons rule children rest =>
      cases rest
      cases tail <;> rfl

end RzkSource.C1
