import RzkSource.C1.YonedaReader
import RzkSource.C1.YonedaProgram

/-!
# Checked Y source → C1

Translate the binding graph into terms before using the conversion
proofs. At a global call weaken the corresponding closed transparent
definition. At a local use take the variable at its ordinary slot, even
under a shape binder or the fresh anonymous argument of an arrow.
-/

namespace RzkSource.C1.Yoneda.Source

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify
open YonedaEvaluation (obj base context withMap value familyBinder)
local infixr:65 " ::ᶠ " => PlainHom.prepend

abbrev Refs := List (Nat × Nat)

def slot (rs : Refs) (use : Nat) : Option Slot := do
  let (_, site) ← rs.find? (·.1 == use)
  let b ← bindings.find? (·.site == site)
  return b.slot

def localTerm (rs : Refs) (use k n : Nat) : Option (Term k n) := do
  let some (.ordinary i) := slot rs use | none
  if h : i < n then some (.var ⟨i, h⟩) else none

def objectType (rs : Refs) (use n : Nat) : Option (TypeAt 0 n 0) := do
  return .el 0 (← localTerm rs use 0 n)

def ordered (rs : Refs) : Option (Term 0 3) := do
  let some (.shape 0) := slot rs 32 | none
  let some (.shape 0) := slot rs 38 | none
  let A ← objectType rs 30 3
  let x ← localTerm rs 36 0 3
  let y ← localTerm rs 42 0 3
  return .quote (.extension (PlainHom.label A x y))

/-- Both calls occur in type annotations. The variable for the second
endpoint is read here, before any diagonal substitution. -/
def useHom (rs : Refs) (site n : Nat) : Option (Term 0 (n + 1)) := do
  let some (.global 0) := slot rs site | none
  let A ← localTerm rs (site + 1) 0 (n + 1)
  let x ← localTerm rs (site + 2) 0 (n + 1)
  let y ← localTerm rs (site + 3) 0 (n + 1)
  let h := (homTerm 0 0).subst (weakenTo (n + 1))
  return .app (afterX 0 n) (.app (afterA 0 n) (.app (homA 0 (n + 1)) h A) x) y

def sectionBody (rs : Refs) : Option (Term 0 2) := do
  return .abs (idLabel 0 0) (← localTerm rs 70 1 2)

def valueAt (rs : Refs) (site n : Nat) : Option (TypeAt 0 (n + 1) 0) := do
  let C ← localTerm rs site 0 (n + 1)
  let z ← localTerm rs (site + 1) 0 (n + 1)
  return .el 0 (.app (familyBinder 0 0 n) C z)

def useIdentity (rs : Refs) : Option (Term 0 4) := do
  let some (.global 1) := slot rs 117 | none
  let A ← localTerm rs 118 0 4
  let a ← localTerm rs 119 0 4
  let f := (idTerm 0 0).subst (weakenTo 4)
  return .app (idAfterA 0 2) (.app (idA 0 4) f A) a

def firstApp (rs : Refs) : Option (Term 0 4) := do
  let f ← localTerm rs 114 0 4
  let a ← localTerm rs 115 0 4
  return .app (YonedaEvaluation.transform 0 0 1) f a

def secondApp (rs : Refs) : Option (Term 0 4) := do
  return .app (YonedaEvaluation.atBase 0 0) (← firstApp rs) (← useIdentity rs)

/-- All 29 occurrences. In particular, C z keeps z at position 3
under the anonymous binder. The body of the identity uses shape arity
one and the very same ordinary position as its written point. -/
structure Linked (rs : Refs) : Prop where
  x : objectType rs 11 1 = some (obj 0 0 0)
  y : objectType rs 16 2 = some (obj 0 0 1)
  hom : ordered rs = some (homBody 0 0)
  point : objectType rs 55 1 = some (obj 0 0 0)
  idType : useHom rs 58 1 = some (homCall 0 1 (base 0 0) (base 0 0))
  sectionTerm : sectionBody rs = some (idBody 0 0)
  a : objectType rs 82 1 = some (obj 0 0 0)
  family : objectType rs 87 2 = some (obj 0 0 1)
  z : objectType rs 99 3 = some (obj 0 0 2)
  premise : useHom rs 102 3 = some (homCall 0 3 (base 0 2) (.var (3 : Fin 4)))
  conclusion : valueAt rs 107 4 = some (value 0 0 2 (.var (3 : Fin 5)))
  result : valueAt rs 111 3 = some (value 0 0 1 (base 0 2))
  identity : useIdentity rs = some (idCall 0 2)
  first : firstApp rs = some (YonedaEvaluation.specialized 0 0)
  second : secondApp rs = some (argument 0 0)

theorem WrittenAt.linked {bytes e} (h : WrittenAt bytes e) : Linked e.refs := by
  rw [h.names]
  constructor <;> rfl

/-- Inspect exactly the nine forests replayed by replay. Reserve
depends on every premise, including the equality proofs. -/
def reports (u v : Nat) : List Footprint.Report :=
  [Footprint.inspect (homCertificate u),
   Footprint.inspect (reduction u),
   Footprint.inspect (validPoint u ::ᶠ identityBody u),
   Footprint.inspect (idCertificate u),
   Footprint.inspect (YonedaEvaluation.validMap u v ::ᶠ callEq u v),
   Footprint.inspect (YonedaEvaluation.validMap u v ::ᶠ YonedaEvaluation.specialize u v),
   Footprint.inspect (YonedaEvaluation.validMap u v ::ᶠ bodyEq u v),
   Footprint.inspect (YonedaEvaluation.validContext u v ::ᶠ mapEq u v),
   Footprint.inspect (declaration u v)]

def fits (height : Nat) : Bool :=
  (reports 0 0).all fun r => decide (Levels.requiredHeight r ≤ height)

structure Checked (bytes : ByteArray) (e : Evidence) : Prop where
  written : WrittenAt bytes e
  linked : Linked e.refs
  earlier : e.calls = [(58,1), (102,1), (117,45)]
  height : ∀ r ∈ reports 0 0, Levels.Fits r e.file.height
  replayed : replay 0 0 = true
  judgments : Correct 0 0

def check (bytes : ByteArray) : Except Failure Evidence :=
  match read bytes with
  | .error d => .error d
  | .ok e =>
    let whole := (⟨0, bytes.size⟩ : Span)
    if validate bytes e then
      if fits e.file.height then
        if replay 0 0 then .ok e
        else .error ⟨.invalid, whole⟩
      else .error ⟨.height, whole⟩
    else .error ⟨.stale, whole⟩

theorem check_sound {bytes e} (h : check bytes = .ok e) : Checked bytes e := by
  unfold check at h
  split at h
  · cases h
  split at h
  next hw =>
    split at h
    next hf =>
      split at h
      next hr =>
        cases h
        have w := validate_iff.mp hw
        exact ⟨w, w.linked, w.calls,
          fun r hr' => Levels.fits_of_height
            (of_decide_eq_true (List.all_eq_true.mp hf r hr')),
          hr, correct 0 0⟩
      · cases h
    · cases h
  · cases h

/-- The actual reconstructed expression has the actual reconstructed
type. Its last argument is the earlier definition applied twice. -/
theorem check_result {bytes e} (h : check bytes = .ok e) :
    ∃ t T, secondApp e.refs = some t ∧ valueAt e.refs 111 3 = some T ∧
      CheckedTyping (withMap 0 0) t T := by
  let q := check_sound h
  exact ⟨_, _, q.linked.second, q.linked.result, q.judgments.result⟩

/-- Reject stale provenance before running any C1 verification. -/
def recheck (bytes : ByteArray) (proposal : Evidence) : Bool :=
  validate bytes proposal &&
    match check bytes with
    | .error _ => false
    | .ok e => decide (e = proposal)

theorem recheck_iff {bytes e} : recheck bytes e = true ↔ check bytes = .ok e := by
  unfold recheck
  rw [Bool.and_eq_true]
  have eq : (match check bytes with
    | .error _ => false
    | .ok a => decide (a = e)) = true ↔ check bytes = .ok e := by
    cases check bytes <;> simp
  rw [eq]
  exact ⟨And.right, fun h => ⟨validate_iff.mpr (check_sound h).written, h⟩⟩

theorem same_revision {bytes other e}
    (h : check bytes = .ok e) (h' : recheck other e = true) : other = bytes :=
  (check_sound (recheck_iff.mp h')).written.revision.symm.trans (check_sound h).written.revision

end RzkSource.C1.Yoneda.Source
