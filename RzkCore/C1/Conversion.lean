import RzkCore.C1.Verify

/-!
# Certified readback of explicit C1 extension applications

This implements the forcing step of N §§6, 8–10 and the certified comparison
interface of K §2, at specification `8c97f8ab716bc372` in reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`. The section is a variable in a
single directed block, and its level-zero fiber may depend on the tuple. A
forced readback is limited to the literal endpoints and types of the #1667
public verifier. Reindexing acts on the whole annotated application and
runs the evaluator again in the changed block.

The verifier checks formation of `El₀(c)` for `c : U₀` (#1709). Readback
at such a fiber still needs comparison and computation certificates
beyond the current literal result grammar. Termination of general
normalization, completeness of conversion, and canonicity of scoped
normal forms are separate open obligations.
-/

namespace RzkCore.C1.Conversion

open Judgment Verify

variable {k n l arity : Nat} {Γ : Block k n}

/-- A neutral head at its explicit label, before checking the application. -/
structure Application (Γ : Block k n) (arity : Nat) where
  domain : Tope (k + arity)
  fiber : TypeAt (k + arity) n 0
  patches : PatchList (k + arity) n
  mark : Mark (k + arity) n
  head : Fin n
  tuple : ShapeTuple k arity

namespace Application

def label (app : Application Γ arity) : Label k n arity 0 :=
  .mk arity app.domain app.fiber app.patches app.mark

def term (app : Application Γ arity) : Term k n :=
  .eval app.label (.var app.head) app.tuple

def type (app : Application Γ arity) : TypeAt k n 0 :=
  instanceType app.fiber app.tuple

def Admitted (app : Application Γ arity) : Prop :=
  Γ.guard.Entails (app.domain.subst app.tuple.insert)

/-- Shape substitution preserves the variable and pulls back all label fields. -/
def onShapes (app : Application Γ arity) (σ : ShapeTuple l k) (φ : Tope l) :
    Application (Γ.onShapes σ φ) arity :=
  let s := (shapeMap σ n).extendShapes arity
  ⟨app.domain.subst s.shapeTuple, app.fiber.subst s, app.patches.subst s,
    app.mark.subst s, app.head, σ.comp app.tuple⟩

theorem term_onShapes (app : Application Γ arity) (σ : ShapeTuple l k) (φ : Tope l) :
    (app.onShapes σ φ).term = app.term.subst (shapeMap σ n) :=
  rfl

theorem type_onShapes (app : Application Γ arity) (σ : ShapeTuple l k) (φ : Tope l) :
    (app.onShapes σ φ).type = app.type.subst (shapeMap σ n) :=
  (Ty.subst_insertShapes (a := root k n) (b := root l n) arity
    app.fiber (shapeMap σ n) app.tuple).symm

end Application

variable {app : Application Γ arity}

/-- Supplied validity and head-typing premises. Decoration supplies evidence
for local side conditions. Comparison builds and replays its own root. -/
structure Premises (app : Application Γ arity) where
  valid : Decorated [.valid Γ]
  head : Decorated [.typing Γ (.var app.head) (.extension app.label)]

private theorem decoratedHolds : (forest : Decorated goals) → HoldsAll goals
  | .nil => True.intro
  | .cons rule side children rest => ⟨rule.sound side (decoratedHolds children), decoratedHolds rest⟩

private def leaf (rule : Rule [] goal) : Forest [goal] :=
  .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

/-- A forced occurrence carries both mathematical selection evidence and the
position proof tree to use when producing a certificate. -/
structure ScanHit (Γ : Block k n) (tuple : ShapeTuple k arity)
    (patches : PatchList (k + arity) n) where
  index : Nat
  face : Tope (k + arity)
  value : Term (k + arity) n
  member : PatchAt patches index face value
  path : Forest [.patchAt patches index face value]
  forced : Γ.guard.Entails (face.subst tuple.insert)

/-- A forced occurrence in a level-zero application. -/
structure Hit (app : Application Γ arity) (patches : PatchList (k + arity) n) where
  index : Nat
  face : Tope (k + arity)
  value : Term (k + arity) n
  member : PatchAt patches index face value
  path : Forest [.patchAt patches index face value]
  forced : Γ.guard.Entails (face.subst app.tuple.insert)

private def ScanHit.next {tuple : ShapeTuple k arity} {tail : PatchList (k + arity) n}
    (hit : ScanHit Γ tuple tail) (face : Tope (k + arity))
    (value : Term (k + arity) n) : ScanHit Γ tuple (.cons face value tail) :=
  ⟨hit.index + 1, hit.face, hit.value, .next hit.member,
    .cons .patchNext hit.path .nil, hit.forced⟩

/-- A successful scan retains every forced occurrence in the actual list,
including distinct positions whose faces or values coincide. -/
structure PatchScan (Γ : Block k n) (tuple : ShapeTuple k arity)
    (patches : PatchList (k + arity) n) where
  hits : List (ScanHit Γ tuple patches)
  complete : ∀ {index face value}, PatchAt patches index face value →
    Γ.guard.Entails (face.subst tuple.insert) →
    ∃ hit ∈ hits, hit.index = index ∧ hit.face = face ∧ hit.value = value

/-- A complete scan at a level-zero application. -/
structure Scan (app : Application Γ arity) (patches : PatchList (k + arity) n) where
  hits : List (Hit app patches)
  complete : ∀ {index face value}, PatchAt patches index face value →
    Γ.guard.Entails (face.subst app.tuple.insert) →
    ∃ hit ∈ hits, hit.index = index ∧ hit.face = face ∧ hit.value = value

private def PatchScan.nil {tuple : ShapeTuple k arity} : PatchScan Γ tuple .nil :=
  ⟨[], fun atNil => nomatch atNil⟩

private def PatchScan.cons {tuple : ShapeTuple k arity} {tail : PatchList (k + arity) n}
    (rest : PatchScan Γ tuple tail) (face : Tope (k + arity))
    (value : Term (k + arity) n) : PatchScan Γ tuple (.cons face value tail) :=
  let later := rest.hits.map (fun hit => hit.next face value)
  if h : Γ.guard.checkEntails (face.subst tuple.insert) = true then
    let first : ScanHit Γ tuple (.cons face value tail) :=
      ⟨0, face, value, .first, leaf .patchFirst, (Tope.checkEntails_eq_true_iff ..).mp h⟩
    ⟨first :: later, by
      intro _ _ _ member forced
      cases member with
      | first => exact ⟨first, List.mem_cons_self, rfl, rfl, rfl⟩
      | next member =>
        obtain ⟨hit, present, rfl, rfl, rfl⟩ := rest.complete member forced
        exact ⟨hit.next face value, List.mem_cons_of_mem _ (List.mem_map_of_mem present),
          rfl, rfl, rfl⟩⟩
  else
    ⟨later, by
      intro _ _ _ member forced
      cases member with
      | first => exact (h ((Tope.checkEntails_eq_true_iff ..).mpr forced)).elim
      | next member =>
        obtain ⟨hit, present, rfl, rfl, rfl⟩ := rest.complete member forced
        exact ⟨hit.next face value, List.mem_map_of_mem present, rfl, rfl, rfl⟩⟩

/-- One unit of fuel per patch occurrence. A partial scan returns no hits. -/
def scanPatches (Γ : Block k n) (tuple : ShapeTuple k arity) :
    Nat → (patches : PatchList (k + arity) n) → Option (PatchScan Γ tuple patches)
  | _, .nil => some .nil
  | 0, .cons .. => none
  | fuel + 1, .cons face value tail =>
    (scanPatches Γ tuple fuel tail).map (fun rest => rest.cons face value)

private def ScanHit.forApplication (hit : ScanHit Γ app.tuple patches) : Hit app patches :=
  ⟨hit.index, hit.face, hit.value, hit.member, hit.path, hit.forced⟩

private def PatchScan.forApplication (found : PatchScan Γ app.tuple patches) : Scan app patches :=
  ⟨found.hits.map ScanHit.forApplication, by
    intro _ _ _ member forced
    obtain ⟨hit, present, rfl, rfl, rfl⟩ := found.complete member forced
    exact ⟨hit.forApplication, List.mem_map_of_mem present, rfl, rfl, rfl⟩⟩

def scan (app : Application Γ arity) (fuel : Nat) (patches : PatchList (k + arity) n) :
    Option (Scan app patches) :=
  (scanPatches Γ app.tuple fuel patches).map PatchScan.forApplication

/-- Fuel for a complete scan counts written positions, including duplicates. -/
def patchCount : PatchList k n → Nat
  | .nil => 0
  | .cons _ _ rest => patchCount rest + 1

/-- The scanner exhausts its budget exactly below the number of patches.
This bound concerns the scan alone, independent of domain admissibility
and without any claim of completeness for the subsequent comparison. -/
theorem scanPatches_isSome_iff (Γ : Block k n) (tuple : ShapeTuple k arity) (fuel : Nat)
    (patches : PatchList (k + arity) n) :
    (scanPatches Γ tuple fuel patches).isSome = true ↔ patchCount patches ≤ fuel := by
  induction fuel generalizing patches with
  | zero => cases patches <;> simp [scanPatches, patchCount]
  | succ fuel ih =>
    cases patches with
    | nil => simp [scanPatches, patchCount]
    | cons face value tail =>
      simp only [scanPatches, Option.isSome_map, ih tail, patchCount, Nat.succ_le_succ_iff]

theorem scan_isSome_iff (app : Application Γ arity) (fuel : Nat)
    (patches : PatchList (k + arity) n) :
    (scan app fuel patches).isSome = true ↔ patchCount patches ≤ fuel := by
  simpa only [scan, Option.isSome_map] using scanPatches_isSome_iff Γ app.tuple fuel patches

private theorem sameValue {patches : PatchList k n} {index : Nat} {face other : Tope k}
    {value right : Term k n}
    (first : PatchAt patches index face value) (second : PatchAt patches index other right) :
    value = right := by
  induction first with
  | first => cases second; rfl
  | next _ ih => cases second with | next second => exact ih second

/-- The ordered agreement premise of the checked extension is cut along
tuple insertion into the intersection of both forced faces. -/
theorem Hit.reconcile (premises : Premises app) (admitted : app.Admitted)
    (left right : Hit app app.patches) :
    CheckedTermEq Γ (instanceTerm left.value app.tuple)
      (instanceTerm right.value app.tuple) app.type := by
  have valid : Valid Γ := (decoratedHolds premises.valid).1
  have head : HasType Γ (.var app.head) (.extension app.label) := (decoratedHolds premises.head).1
  have ordered : ∀ (first second : Hit app app.patches), first.index < second.index →
      TermEq Γ (instanceTerm first.value app.tuple) (instanceTerm second.value app.tuple)
        app.type := by
    intro first second lt
    cases head.formation with
    | extension _ _ agreements _ =>
      let cut := OpenMap.insertShapes valid admitted
      exact (agreements lt first.member second.member).subst
        ((cut.intoFace first.face first.forced).intoFace second.face second.forced)
  refine ⟨valid, ?_⟩
  rcases Nat.lt_trichotomy left.index right.index with lt | eq | gt
  · exact ordered left right lt
  · have equal : left.value = right.value :=
      sameValue left.member (eq.symm ▸ right.member)
    rw [← equal]
    exact .refl (TermEq.forcePatch head valid admitted left.member left.forced).typings.2
  · exact .symm (ordered right left gt).typings.2 (ordered right left gt).typings.1
      (ordered right left gt)

/-- Positive conversion retains its generated certificate and the evidence
returned by the public replay, at exactly the requested literals. -/
structure Replay (app : Application Γ arity) (index : Nat)
    (result : LiteralTerm k n) (type : LiteralType k n) where
  certificate : Forest [.forced Γ app.label (.var app.head) app.tuple index result type]
  checked : ForcedAt Γ app.label (.var app.head) app.tuple index result.term type.type
  accepted : verify certificate = some ⟨checked⟩

theorem Replay.type_eq {index : Nat} {result : LiteralTerm k n} {type : LiteralType k n}
    (proof : Replay app index result type) : type.type = app.type := by
  obtain ⟨_, _, _, _, _, _, exactType⟩ := proof.checked.selection
  exact exactType

private def Hit.replay (hit : Hit app app.patches) (premises : Premises app)
    (result : LiteralTerm k n) (type : LiteralType k n) :
    Option (Replay app hit.index result type) :=
  let certificate := Forest.cons (.force hit.index)
    (premises.valid.erase ::ᶠ premises.head.erase ::ᶠ leaf .entails ::ᶠ hit.path ::ᶠ
      leaf .entails ::ᶠ leaf .index ::ᶠ leaf .termLiteral ::ᶠ leaf .typeLiteral) .nil
  match accepted : verify certificate with
  | none => none
  | some checked => some ⟨certificate, checked.down, accepted⟩

/-- Fuel exhaustion, domain refutation, unsupported literal readback and
failure to find a replayable comparison are distinct outcomes. -/
inductive Failure (app : Application Γ arity) where
  | exhausted
  | inadmissible (refutes : ¬ app.Admitted)
  | unsupportedReadback
  | noCertificate

private def prepare (fuel : Nat) (app : Application Γ arity) :
    Except (Failure app) (PLift app.Admitted × Scan app app.patches) :=
  if admitted : Γ.guard.checkEntails (app.domain.subst app.tuple.insert) = true then
    match scan app fuel app.patches with
    | none => .error .exhausted
    | some found => .ok (⟨(Tope.checkEntails_eq_true_iff ..).mp admitted⟩, found)
  else
    .error (.inadmissible (fun h => admitted ((Tope.checkEntails_eq_true_iff ..).mpr h)))

private def quoteTerm : Term k n → Option (LiteralTerm k n)
  | .var i => some (.var i)
  | .line r => some (.line r)
  | .star => some .star
  | _ => none

private def quoteType : TypeAt k n 0 → Option (LiteralType k n)
  | .unit => some .unit
  | .marked => some .marked
  | .family t => (quoteTerm t).map LiteralType.family
  | _ => none

/-- An uncovered application has a checked neutral reading. A forced reading
carries the literal equation and selected index accepted by replay. -/
inductive Reading (app : Application Γ arity) where
  | neutral (typed : CheckedTyping Γ app.term app.type)
  | forced (index : Nat) (result : LiteralTerm k n) (type : LiteralType k n)
      (proof : Replay app index result type)

def Reading.term : Reading app → Term k n
  | .neutral _ => app.term
  | .forced _ result _ _ => result.term

theorem Reading.sound (reading : Reading app) :
    CheckedTermEq Γ app.term reading.term app.type := by
  cases reading with
  | neutral typed => exact ⟨typed.valid, .refl typed.derives⟩
  | forced _ _ _ proof =>
    simpa only [Reading.term, Application.term, proof.type_eq] using proof.checked.equation

structure Evaluation (app : Application Γ arity) where
  admitted : app.Admitted
  found : Scan app app.patches
  readback : Reading app
  neutralUnforced : ∀ typed, readback = .neutral typed → found.hits = []
  reconcile : ∀ left right : Hit app app.patches,
    CheckedTermEq Γ (instanceTerm left.value app.tuple)
      (instanceTerm right.value app.tuple) app.type

theorem Evaluation.neutral_not_forced (e : Evaluation app)
    {typed : CheckedTyping Γ app.term app.type} (neutral : e.readback = .neutral typed)
    {index : Nat} {face : Tope (k + arity)} {value : Term (k + arity) n}
    (member : PatchAt app.patches index face value) :
    ¬ Γ.guard.Entails (face.subst app.tuple.insert) := by
  intro forced
  obtain ⟨_, present, _⟩ := e.found.complete member forced
  rw [e.neutralUnforced typed neutral] at present
  exact List.not_mem_nil present

/-- Scan, choose a representative, and construct its checked readback. -/
def evaluate (fuel : Nat) (premises : Premises app) : Except (Failure app) (Evaluation app) := do
  let (admitted, found) ← prepare fuel app
  match hh : found.hits with
  | [] =>
    let valid : Valid Γ := (decoratedHolds premises.valid).1
    let head : HasType Γ (.var app.head) (.extension app.label) := (decoratedHolds premises.head).1
    return ⟨admitted.down, found, .neutral ⟨valid, head.evaluate valid admitted.down⟩,
      fun _ _ => hh, fun left right => left.reconcile premises admitted.down right⟩
  | hit :: _ =>
    let some result := quoteTerm (instanceTerm hit.value app.tuple)
      | throw .unsupportedReadback
    let some type := quoteType app.type
      | throw .unsupportedReadback
    let some proof := hit.replay premises result type
      | throw .noCertificate
    return ⟨admitted.down, found, .forced hit.index result type proof,
      (fun _ h => nomatch h), fun left right => left.reconcile premises admitted.down right⟩

/-- The requested endpoint may be the literal value of any forced occurrence.
The verifier checks the exact requested result and common type. A search
failure carries no assertion of inequivalence. -/
def compare (fuel : Nat) (premises : Premises app) (result : LiteralTerm k n)
    (type : LiteralType k n) :
    Except (Failure app) ((index : Nat) × Replay app index result type) := do
  let (_, found) ← prepare fuel app
  let some proof := found.hits.findSome? (fun hit =>
    (hit.replay premises result type).map (fun proof => ⟨hit.index, proof⟩))
    | throw .noCertificate
  return proof

/-- For an admitted tuple, failure by exhaustion is independent of the
requested literal. With enough fuel the search can still miss a certificate. -/
theorem compare_exhausted_iff (fuel : Nat) (premises : Premises app)
    (result : LiteralTerm k n) (type : LiteralType k n) (admitted : app.Admitted) :
    compare fuel premises result type = .error .exhausted ↔
      fuel < patchCount app.patches := by
  have h := (Tope.checkEntails_eq_true_iff ..).mpr admitted
  have enough := scan_isSome_iff app fuel app.patches
  unfold compare prepare
  rw [dite_eq_left h]
  cases eq : scan app fuel app.patches with
  | none =>
    rw [eq] at enough
    have small := Nat.lt_of_not_ge (fun he => by cases enough.mpr he)
    exact iff_of_true rfl small
  | some found =>
    rw [eq] at enough
    refine iff_of_false ?_ (Nat.not_lt_of_ge (enough.mp rfl))
    simp only [Bind.bind, Except.bind]
    split <;> intro bad <;> cases bad

theorem compare_sound {fuel : Nat} {premises : Premises app} {result : LiteralTerm k n}
    {type : LiteralType k n} {proof : (index : Nat) × Replay app index result type}
    (_accepted : compare fuel premises result type = .ok proof) :
    CheckedTermEq Γ app.term result.term type.type :=
  proof.2.checked.equation

/-- Recompute in the changed block with premises indexed by the pulled
application. The rebuilt reading is compared to the transported source
reading by the typed shape action. -/
def Evaluation.reevaluate (source : Evaluation app) (σ : ShapeTuple l k) (φ : Tope l)
    (guard : φ.Entails (Γ.guard.subst σ)) (fuel : Nat)
    (premises : Premises (app.onShapes σ φ)) :
    Except (Failure (app.onShapes σ φ))
      { target : Evaluation (app.onShapes σ φ) //
        CheckedTermEq (Γ.onShapes σ φ) (source.readback.term.subst (shapeMap σ n))
          target.readback.term (app.onShapes σ φ).type } := do
  let target ← evaluate fuel premises
  return ⟨target, by
    have sourceEq := source.readback.sound.subst
      (TypedMap.onShapes source.readback.sound.valid σ φ guard)
    rw [← app.term_onShapes σ φ, ← app.type_onShapes σ φ] at sourceEq
    have targetEq := target.readback.sound
    exact ⟨targetEq.valid, .trans sourceEq.typings.2.derives targetEq.typings.2.derives
      (.symm sourceEq.typings.2.derives sourceEq.typings.1.derives sourceEq.derives)
      targetEq.derives⟩⟩

end RzkCore.C1.Conversion
