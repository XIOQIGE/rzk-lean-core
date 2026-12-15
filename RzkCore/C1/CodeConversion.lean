import RzkCore.C1.Conversion
import RzkCore.C1.Quotation

/-!
# Certified decoding of forced universe codes

This implements the unit and marked type readings of the universe test in
Phase III N §§3 and 6 (specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`). The application has a variable
head and the literal fiber `U₀` in one directed block. On a live guard the
ordered scan either leaves it neutral or exposes a forced code. A forced
quote is decoded by composing the checked congruence and quotation readings.
-/

namespace RzkCore.C1.CodeConversion

open Judgment Verify
open Conversion (ScanHit PatchScan scanPatches)

variable {k n l arity : Nat} {Γ : Block k n}

/-- A variable applied at the written universe-valued label. -/
structure Application (Γ : Block k n) (arity : Nat) where
  domain : Tope (k + arity)
  patches : PatchList (k + arity) n
  mark : Mark (k + arity) n
  head : Fin n
  tuple : ShapeTuple k arity

namespace Application

def label (app : Application Γ arity) : Label k n arity 1 :=
  .mk arity app.domain (.universe 0) app.patches app.mark

def term (app : Application Γ arity) : Term k n :=
  .eval app.label (.var app.head) app.tuple

def type (app : Application Γ arity) : TypeAt k n 0 :=
  .el 0 app.term

def Admitted (app : Application Γ arity) : Prop :=
  Γ.guard.Entails (app.domain.subst app.tuple.insert)

/-- Pull back the label and the actual tuple along the same shape map. -/
def onShapes (app : Application Γ arity) (σ : ShapeTuple l k) (φ : Tope l) :
    Application (Γ.onShapes σ φ) arity :=
  let s := (shapeMap σ n).extendShapes arity
  ⟨app.domain.subst s.shapeTuple, app.patches.subst s, app.mark.subst s,
    app.head, σ.comp app.tuple⟩

theorem type_onShapes (app : Application Γ arity) (σ : ShapeTuple l k) (φ : Tope l) :
    (app.onShapes σ φ).type = app.type.subst (shapeMap σ n) :=
  rfl

end Application

variable {app : Application Γ arity}

/-- Syntax-indexed premises before independent replay. -/
structure Premises (app : Application Γ arity) where
  valid : Forest [.valid Γ]
  formed : Forest [.form Γ (.extension app.label)]
  head : Forest [.typing Γ (.var app.head) (.extension app.label)]

private def leaf (rule : Rule [] goal) : Forest [goal] :=
  .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def Premises.decoded (premises : Premises app) : Forest [.form Γ app.type] :=
  let typed := Forest.cons .eval
    (premises.formed ::ᶠ premises.head ::ᶠ leaf .entails ::ᶠ leaf .universeForm) .nil
  .cons .elForm typed .nil

private def replayReading {code : Term k n} {A : TypeAt k n 0}
    (certificate : Forest [.valid Γ, .typeEq Γ (.el 0 code) A]) :
    Option (Quotation.Reading Γ code) :=
  match accepted : verifyTypeEq certificate with
  | none => none
  | some checked => some ⟨A, certificate, checked.down, accepted⟩

/-- The selected code and final decoded endpoints both have independent
replay evidence. -/
structure Replay (app : Application Γ arity) (hit : ScanHit Γ app.tuple app.patches) where
  selection : Forest [.forcedCode Γ app.label (.var app.head) app.tuple hit.index 1
    (instanceTerm hit.value app.tuple)]
  checked : ForcedCodeAt Γ app.label (.var app.head) app.tuple hit.index 1
    (instanceTerm hit.value app.tuple)
  accepted : verifyForcedCode selection = some ⟨checked⟩
  reading : Quotation.Reading Γ app.term

/-- Inconclusive search outcomes are distinct from a failed domain test. -/
inductive Failure (app : Application Γ arity) where
  | exhausted
  | inadmissible (refutes : ¬ app.Admitted)
  | emptyGuard
  | unsupportedReadback
  | invalidEvidence
  | noCertificate

private structure Prepared (app : Application Γ arity) where
  admitted : app.Admitted
  live : ¬ Γ.guard.Entails .bot
  found : PatchScan Γ app.tuple app.patches

private def prepare (fuel : Nat) (app : Application Γ arity) : Except (Failure app) (Prepared app) :=
  if admitted : Γ.guard.checkEntails (app.domain.subst app.tuple.insert) = true then
    if empty : Γ.guard.checkEntails .bot = true then
      .error .emptyGuard
    else
      match scanPatches Γ app.tuple fuel app.patches with
      | none => .error .exhausted
      | some found => .ok ⟨(Tope.checkEntails_eq_true_iff ..).mp admitted,
          fun h => empty ((Tope.checkEntails_eq_true_iff ..).mpr h), found⟩
  else
    .error (.inadmissible (fun h => admitted ((Tope.checkEntails_eq_true_iff ..).mpr h)))

private def composeQuote (premises : Premises app) {A : TypeAt k n 0}
    (formed : Forest [.form Γ A])
    (congruence : Forest [.typeEq Γ app.type (.el 0 (.quote A))]) :
    Option (Quotation.Reading Γ app.term) := do
  match equation : Quotation.readback (.quote A) premises.valid formed with
  | .read reading =>
    let target : Forest [.form Γ reading.type] :=
      (Quotation.readback_quote_type equation).symm ▸ formed
    let .cons _ _ beta := reading.certificate
    replayReading (premises.valid ::ᶠ .cons .transType
      (premises.decoded ::ᶠ target ::ᶠ congruence ::ᶠ beta) .nil)
  | .invalidEvidence | .unsupported => none

private def replayHit (premises : Premises app) (hit : ScanHit Γ app.tuple app.patches) :
    Except (Failure app) (Replay app hit) := do
  let selection : Forest [.forcedCode Γ app.label (.var app.head) app.tuple hit.index 1
      (instanceTerm hit.value app.tuple)] :=
    .cons (.forceCode hit.index)
      (premises.valid ::ᶠ premises.head ::ᶠ leaf .entails ::ᶠ hit.path ::ᶠ
        leaf .entails ::ᶠ leaf .index ::ᶠ leaf .index) .nil
  let congruence : Forest [.typeEq Γ app.type (.el 0 (instanceTerm hit.value app.tuple))] :=
    .cons .elEq (.cons .forcedCodeEquation selection .nil) .nil
  match accepted : verifyForcedCode selection with
  | none => throw .invalidEvidence
  | some checked =>
    let reading ← match actual : instanceTerm hit.value app.tuple with
      | .quote (level := 0) .unit =>
        match composeQuote premises (leaf .unit) (actual ▸ congruence) with
        | none => throw .invalidEvidence
        | some reading => pure reading
      | .quote (level := 0) .marked =>
        match composeQuote premises (leaf .marked) (actual ▸ congruence) with
        | none => throw .invalidEvidence
        | some reading => pure reading
      | _ => throw .unsupportedReadback
    return ⟨selection, checked.down, accepted, reading⟩

/-- A checked neutral decoding, or the checked reading at the selected code. -/
inductive Reading (app : Application Γ arity) where
  | neutral (reading : Quotation.Reading Γ app.term) (sameType : reading.type = app.type)
  | forced (hit : ScanHit Γ app.tuple app.patches) (replay : Replay app hit)

def Reading.decoded : Reading app → Quotation.Reading Γ app.term
  | .neutral reading _ => reading
  | .forced _ replay => replay.reading

def Reading.type (reading : Reading app) : TypeAt k n 0 := reading.decoded.type

def Reading.position : Reading app → Option Nat
  | .neutral .. => none
  | .forced hit _ => some hit.index

theorem Reading.sound (reading : Reading app) : CheckedTypeEq Γ app.type reading.type :=
  reading.decoded.checked

structure Evaluation (app : Application Γ arity) where
  admitted : app.Admitted
  live : ¬ Γ.guard.Entails .bot
  found : PatchScan Γ app.tuple app.patches
  readback : Reading app
  neutralUnforced : readback.position = none → found.hits = []

theorem Evaluation.neutral_not_forced (e : Evaluation app) (neutral : e.readback.position = none)
    {index : Nat} {face : Tope (k + arity)} {value : Term (k + arity) n}
    (member : PatchAt app.patches index face value) :
    ¬ Γ.guard.Entails (face.subst app.tuple.insert) := by
  intro forced
  obtain ⟨_, present, _⟩ := e.found.complete member forced
  rw [e.neutralUnforced neutral] at present
  exact List.not_mem_nil present

/-- Scan the ordered positions and replay the neutral or forced decoding. -/
def evaluate (fuel : Nat) (premises : Premises app) : Except (Failure app) (Evaluation app) := do
  let prepared ← prepare fuel app
  match hits : prepared.found.hits with
  | [] =>
    let certificate := premises.valid ::ᶠ .cons .reflType premises.decoded .nil
    match accepted : verifyTypeEq certificate with
    | none => throw .invalidEvidence
    | some checked =>
      return ⟨prepared.admitted, prepared.live, prepared.found,
        .neutral ⟨app.type, certificate, checked.down, accepted⟩ rfl, fun _ => hits⟩
  | hit :: _ =>
    let replay ← replayHit premises hit
    return ⟨prepared.admitted, prepared.live, prepared.found, .forced hit replay, fun eq => nomatch eq⟩

/-- A checked comparison at a requested literal endpoint. -/
structure Comparison (app : Application Γ arity) (result : LiteralType k n) where
  hit : ScanHit Γ app.tuple app.patches
  replay : Replay app hit
  endpoint : result.type = replay.reading.type

/-- The composed certificate at the comparison's exact requested endpoints. -/
def Comparison.certificate {result : LiteralType k n} (proof : Comparison app result) :
    Forest [.valid Γ, .typeEq Γ app.type result.type] :=
  proof.endpoint.symm ▸ proof.replay.reading.certificate

theorem Comparison.replays {result : LiteralType k n} (proof : Comparison app result) :
    (verifyTypeEq proof.certificate).isSome = true := by
  have transportReplay {A B : TypeAt k n 0} (same : A = B)
      {forest : Forest [.valid Γ, .typeEq Γ app.type A]}
      (replays : (verifyTypeEq forest).isSome = true) :
      (verifyTypeEq (same ▸ forest : Forest [.valid Γ, .typeEq Γ app.type B])).isSome = true := by
    cases same
    exact replays
  exact transportReplay proof.endpoint.symm (forest := proof.replay.reading.certificate)
    (by
      change (verifyTypeEq (A := .el 0 app.term) proof.replay.reading.certificate).isSome = true
      exact congrArg Option.isSome proof.replay.reading.accepted)

private def compareHit (premises : Premises app) (result : LiteralType k n)
    (hit : ScanHit Γ app.tuple app.patches) : Option (Comparison app result) := do
  let replay ← (replayHit premises hit).toOption
  let matchEndpoint ← (leaf (Rule.typeLiteral (T := replay.reading.type)
    (annotation := result))).replay
  return ⟨hit, replay, matchEndpoint.down.1⟩

/-- Search for a replayable decoded comparison at any forced position. -/
def compare (fuel : Nat) (premises : Premises app) (result : LiteralType k n) :
    Except (Failure app) (Comparison app result) := do
  let prepared ← prepare fuel app
  if (verifyDecoding (premises.valid ::ᶠ premises.decoded)).isNone then
    throw .invalidEvidence
  let some proof := prepared.found.hits.findSome? (compareHit premises result)
    | throw .noCertificate
  return proof

theorem compare_sound {fuel : Nat} {premises : Premises app} {result : LiteralType k n}
    {proof : Comparison app result} (_accepted : compare fuel premises result = .ok proof) :
    CheckedTypeEq Γ app.type result.type :=
  verifyTypeEq_sound proof.replays

/-- Recompute the face test at the pulled tuple and compare the new reading
with the transported source reading. The target retains its own replay. -/
def Evaluation.reevaluate (source : Evaluation app) (σ : ShapeTuple l k) (φ : Tope l)
    (guard : φ.Entails (Γ.guard.subst σ)) (fuel : Nat)
    (premises : Premises (app.onShapes σ φ)) :
    Except (Failure (app.onShapes σ φ))
      { target : Evaluation (app.onShapes σ φ) //
        CheckedTypeEq (Γ.onShapes σ φ) (source.readback.type.subst (shapeMap σ n))
          target.readback.type } := do
  let target ← evaluate fuel premises
  return ⟨target, by
    have sourceEq := source.readback.sound.subst
      (TypedMap.onShapes source.readback.sound.valid σ φ guard)
    rw [← app.type_onShapes σ φ] at sourceEq
    have targetEq := target.readback.sound
    exact ⟨targetEq.valid, .trans sourceEq.derives.formations.2 targetEq.derives.formations.2
      (.symm sourceEq.derives.formations.2 sourceEq.derives.formations.1 sourceEq.derives)
      targetEq.derives⟩⟩

end RzkCore.C1.CodeConversion
