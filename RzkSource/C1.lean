import RzkSource.C1.Files
import RzkSource.C1.Syntax
import RzkSource.C1.Application
import RzkSource.Ordered

/-!
# Ordered C1v1 source projects

One directed root, one explicit section parameter and any nonempty list
of definitions. Resolve every reference against the already checked prefix.
An imported alias reuses the exact earlier typing tree. The result keeps
the signature, parameter, declaration keys, dependencies and proof forests.
The statement starts at the manifest and module bytes read by the driver.
-/

namespace RzkSource.C1

open RzkCore (DeclarationKey)
open RzkCore.C1.Judgment (CheckedTyping)

def ModuleFile.words (f : ModuleFile) := f.tokens.map Token.text

/-- Keys use the full local revision and the actual hierarchy reserve.
There are no level parameters or ordinary schema arguments in this grammar. -/
def ModuleFile.keyFor (file : ModuleFile) (name : String) (reserve : Nat) : DeclarationKey :=
  ⟨⟨file.key.owner, file.key.revision, file.path, [], name⟩, [], reserve, []⟩

/-- A C1v1 use follows one checked definition at a time until it reaches
the declared section parameter. Written imports need not occur on this path. -/
inductive DependencyTrace where
  | section (key : DeclarationKey)
  | reference (key : DeclarationKey) (earlier : DependencyTrace)
  deriving DecidableEq

def DependencyTrace.head : DependencyTrace → DeclarationKey
  | .section key | .reference key _ => key

def DependencyTrace.keys : DependencyTrace → List DeclarationKey
  | .section key => [key]
  | .reference key earlier => key :: earlier.keys

def DependencyTrace.assumption : DependencyTrace → DeclarationKey
  | .section key => key
  | .reference _ earlier => earlier.assumption

structure Result (h : Header) (expected : Point) where
  actual : Point
  trace : DependencyTrace
  evidence : Evidence h.bound.point actual expected

def Result.dependency (result : Result h expected) : DeclarationKey := result.trace.head

structure Entry (h : Header) where
  file : ModuleFile
  decl : Definition
  result : Result h decl.expected.point

def Entry.name (row : Entry h) := row.decl.name

def Entry.key (row : Entry h) :=
  row.file.keyFor row.name row.result.evidence.report.reserve

/-- The section parameter is an assumption in the base telescope. Its type
is the level-zero extension in context, with one level of reserve. -/
def parameterKey (base : ModuleFile) (h : Header) :=
  base.keyFor h.parameter 1

/-- Resolution concerns an earlier entry in this very run. In the reference
case the earlier term, the key and the actual input to conversion all come
from the same selected row. -/
inductive Resolves (base : ModuleFile) (h : Header) (prior : List (Entry h)) (expected : Point) :
    Body → Result h expected → Prop where
  | apply (a : Index) {proof : Evidence h.bound.point a.point expected}
      (pass : checkApplication h.bound.point a.point expected = .ok proof) :
      Resolves base h prior expected (.apply a) ⟨a.point, .section (parameterKey base h), proof⟩
  | reference (row : Entry h) {name : String}
      {proof : Evidence h.bound.point row.result.actual expected}
      (earlier : row ∈ prior) (named : row.name = name)
      (pass : checkAlias row.result.evidence expected = .ok proof) :
      Resolves base h prior expected (.reference name)
        ⟨row.result.actual, .reference row.key row.result.trace, proof⟩

def freshName (h : Header) (prior : List (Entry h)) (name : String) : Prop :=
  available name ∧ name ≠ h.parameter ∧ name ≠ h.shape ∧ name ∉ prior.map Entry.name

instance (h : Header) (prior : List (Entry h)) (name : String) :
    Decidable (freshName h prior name) := by unfold freshName; infer_instance

/-- Import spelling covers the complete file prefix in declaration order. -/
inductive History (base : ModuleFile) (h : Header) : List (Entry h) → Prop where
  | start : History base h []
  | extend (earlier : History base h prior) (row : Entry h)
      (spelling : row.file.words = row.decl.spell h (base.name :: prior.map (·.file.name)))
      (fresh : freshName h prior row.name)
      (checked : Resolves base h prior row.decl.expected.point row.decl.body row.result) :
      History base h (prior ++ [row])

private def reason : RzkCore.C1.Check.Failure → String
  | .inadmissibleTuple => "argument outside section domain"
  | .noComparison => "no comparison for the expected fiber"
  | .missingAnnotation => "missing annotation"
  | .unsupported => "unsupported C1 request"
  | .differentLevels => "different levels"
  | .exhausted => "comparison exhausted"
  | .invalidDecoration => "invalid proof evidence"

/-- Keep the exact checker failure through resolution; rendering is separate. -/
private inductive ResolutionFailure (body : Body) where
  | checking (failure : RzkCore.C1.Check.Failure)
  | unknownEarlier (name : String) (reference : body = .reference name)

private def resolve (base : ModuleFile) (h : Header) (prior : List (Entry h)) (expected : Point)
    (body : Body) : Except (ResolutionFailure body) { r : Result h expected // Resolves base h prior expected body r } :=
  match body with
  | .apply a =>
    match pass : checkApplication h.bound.point a.point expected with
    | .error e => .error (.checking e)
    | .ok proof => .ok ⟨⟨a.point, .section (parameterKey base h), proof⟩, .apply a pass⟩
  | .reference name =>
    match found : Ordered.lookup prior Entry.name name with
    | none => .error (.unknownEarlier name rfl)
    | some row =>
      match pass : checkAlias row.result.evidence expected with
      | .error e => .error (.checking e)
      | .ok proof =>
        let earlier := Ordered.lookup_sound found
        .ok ⟨⟨row.result.actual, .reference row.key row.result.trace, proof⟩,
          .reference row earlier.1 earlier.2 pass⟩

inductive RejectionKind where
  | source
  | missingWrittenFamily
  | checker (failure : RzkCore.C1.Check.Failure)
  deriving Repr

/-- Keep source diagnostics and exact checker failures distinct through the installed path. -/
structure Rejection where
  source : Project.Failure
  kind : RejectionKind
  deriving Repr

def Rejection.exitCode (failure : Rejection) : UInt32 :=
  match failure.kind with
  | .missingWrittenFamily | .checker .missingAnnotation => 3
  | .checker .exhausted => 4
  | _ => 1

private def ModuleFile.offsetAt (file : ModuleFile) (index : Nat) : Nat :=
  (file.tokens[index]?.map (·.span.start)).getD
    ((file.tokens.getLast?.map (·.span.stop)).getD 0)

private def atToken (file : ModuleFile) (index : Nat) (message : String)
    (kind : RejectionKind := .source) : Rejection :=
  ⟨⟨file.path, ⟨file.offsetAt index, message⟩⟩, kind⟩

private def matchingPrefix : List String → List Token → Nat
  | word :: words, token :: tokens =>
    if word == token.text then 1 + matchingPrefix words tokens else 0
  | _, _ => 0

private def declarationError (file : ModuleFile) (earlierNames : List String)
    (failure : DefinitionFailure) : Rejection :=
  let preamble := "C1v1" :: imports earlierNames
  match failure with
  | .missingFamily =>
    atToken file (preamble.length + 2) failure.message .missingWrittenFamily
  | .syntax message =>
    atToken file (matchingPrefix preamble file.tokens) message

/-- A parsed reference is a single final token, not an earlier token with the same spelling. -/
private theorem referenceTokenExists {file : ModuleFile} {h : Header} {earlierNames : List String}
    {d : Definition} {name : String} (spelling : file.words = d.spell h earlierNames)
    (ref : d.body = .reference name) : file.tokens.getLast?.isSome := by
  have last : file.tokens.getLast?.map Token.text = some name := by
    rw [← List.getLast?_map]
    change file.words.getLast? = some name
    rw [spelling]
    simp only [Definition.spell, ref, Body.spell, List.getLast?_append] <;> rfl
  cases e : file.tokens.getLast? with
  | none => simp [e] at last
  | some _ => rfl

private def locateResolution {h : Header} {earlierNames : List String} (file : ModuleFile)
    (d : Definition) (spelling : file.words = d.spell h earlierNames) :
    ResolutionFailure d.body → Rejection
  | .checking failure =>
    let expectedIndex := 7 + (imports earlierNames).length
    let bodyIndex := file.tokens.length - (d.body.spell h).length
    let index := match failure, d.body with
      | .inadmissibleTuple, .apply _ => bodyIndex + 2
      | .noComparison, _ => expectedIndex
      | _, _ => bodyIndex
    atToken file index (reason failure) (.checker failure)
  | .unknownEarlier name ref =>
    let token := file.tokens.getLast?.get (referenceTokenExists spelling ref)
    ⟨⟨file.path, ⟨token.span.start, s!"unknown earlier definition '{name}'"⟩⟩, .source⟩

private def nextEntry (base : ModuleFile) (h : Header) (prior : List (Entry h))
    (history : History base h prior) (file : ModuleFile) :
    Except Rejection { row : Entry h // row.file = file ∧ History base h (prior ++ [row]) } := do
  let earlierNames := base.name :: prior.map (·.file.name)
  let d ← (definitionDetailed h earlierNames file.words).mapError (declarationError file earlierNames)
  if fresh : freshName h prior d.val.name then
    let result ← (resolve base h prior d.val.expected.point d.val.body).mapError
      (locateResolution file d.val d.property)
    let row : Entry h := ⟨file, d.val, result.val⟩
    return ⟨row, rfl, .extend history row d.property fresh result.property⟩
  else
    throw (atToken file (2 + (imports earlierNames).length)
      "invalid, shadowed or duplicate definition name")

structure ProjectResult where
  base : ModuleFile
  signature : Header
  prior : List (Entry signature)
  client : Entry signature

def ProjectResult.files (p : ProjectResult) : List ModuleFile :=
  p.base :: (p.prior ++ [p.client]).map Entry.file

/-- The tokens, declarations and conclusion are attached to the same payloads. -/
structure Corresponds (contents : ByteArray) (payloads : List (String × ByteArray))
    (p : ProjectResult) : Prop where
  sources : ReadFiles contents payloads p.files
  signature : p.signature.fresh
  header : p.base.words = p.signature.spell
  checked : History p.base p.signature (p.prior ++ [p.client])

private def finish (base : ModuleFile) (h : Header) (prior : List (Entry h))
    (history : History base h prior) (file : ModuleFile) (rest : List ModuleFile) :
    Except Rejection { out : List (Entry h) × Entry h //
      History base h (out.1 ++ [out.2]) ∧
      (out.1 ++ [out.2]).map Entry.file = prior.map Entry.file ++ file :: rest } := do
  let current ← nextEntry base h prior history file
  match shape : rest with
  | [] => return ⟨(prior, current.val), current.property.2, by simp [current.property.1, shape]⟩
  | next :: tail =>
    let result ← finish base h (prior ++ [current.val]) current.property.2 next tail
    return ⟨result.val, result.property.1, by
      rw [result.property.2]
      simp [current.property.1, shape]⟩

def checkProjectDetailed (contents : ByteArray) (payloads : List (String × ByteArray)) :
    Except Rejection { p : ProjectResult // Corresponds contents payloads p } := do
  match loaded : readFiles contents payloads with
  | .error err => throw ⟨err, .source⟩
  | .ok (base :: file :: rest) =>
    let h ← (header base.words).mapError (atToken base 0)
    let result ← finish base h.val [] .start file rest
    let p : ProjectResult := ⟨base, h.val, result.val.1, result.val.2⟩
    have source : ReadFiles contents payloads p.files := by
      change ReadFiles _ _ (base :: (result.val.1 ++ [result.val.2]).map Entry.file)
      rw [result.property.2]
      exact readFiles_sound loaded
    return ⟨p, source, h.property.1, h.property.2, result.property.1⟩
  | .ok _ => throw ⟨⟨"<manifest>", ⟨0, "expected a signature module and client"⟩⟩, .source⟩

def checkProject (contents : ByteArray) (payloads : List (String × ByteArray)) :
    Except Project.Failure { p : ProjectResult // Corresponds contents payloads p } :=
  (checkProjectDetailed contents payloads).mapError Rejection.source

/-- Pure processing used by the installed driver, after the file reads. -/
def processDetailed (contents : ByteArray) (payloads : List (String × ByteArray)) :
    Except Rejection ProjectResult :=
  (checkProjectDetailed contents payloads).map Subtype.val

/-- Compatibility projection for callers that only use the source diagnostic. -/
def process (contents : ByteArray) (payloads : List (String × ByteArray)) :
    Except Project.Failure ProjectResult :=
  (checkProject contents payloads).map Subtype.val

theorem processDetailed_sound {contents payloads p}
    (pass : processDetailed contents payloads = .ok p) : Corresponds contents payloads p := by
  unfold processDetailed at pass
  cases ok : checkProjectDetailed contents payloads with
  | error => simp [ok, Except.map] at pass
  | ok result =>
    have same : result.val = p := by simpa [ok, Except.map] using pass
    exact same ▸ result.property

theorem process_sound {contents payloads p} (pass : process contents payloads = .ok p) :
    Corresponds contents payloads p ∧
      CheckedTyping (context p.signature.bound.point)
        (application p.signature.bound.point p.client.result.actual)
        (fiber p.client.decl.expected.point) := by
  unfold process at pass
  cases ok : checkProject contents payloads with
  | error => simp [ok, Except.map] at pass
  | ok result =>
    have same : result.val = p := by simpa [ok, Except.map] using pass
    subst p
    exact ⟨result.property, result.val.client.result.evidence.sound⟩

private theorem History.last {base : ModuleFile} {h : Header} {prior : List (Entry h)} {row : Entry h}
    (history : History base h (prior ++ [row])) :
    Resolves base h prior row.decl.expected.point row.decl.body row.result := by
  generalize eq : prior ++ [row] = rows at history
  cases history with
  | start => simp at eq
  | extend earlier next spelling fresh checked =>
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp eq
    exact checked

private theorem History.resolveEntry {base h rows} (hist : History base h rows)
    {row : Entry h} (mem : row ∈ rows) :
    ∃ prior tail, rows = prior ++ [row] ++ tail ∧
      Resolves base h prior row.decl.expected.point row.decl.body row.result := by
  induction hist with
  | start => simp at mem
  | extend earlier item spelling fresh checked ih =>
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨q, tail, eq, ok⟩ := ih m
      exact ⟨q, tail ++ [item], by rw [eq, List.append_assoc], ok⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨_, [], (List.append_nil _).symm, checked⟩

open RzkCore.C1.Footprint (occurrenceAt)

/-- Every reference in the successfully checked prefix, not only the final client,
resolves to an earlier checked declaration. Its exact typing proof is kept at
the conversion child (the first address component selects typing). -/
theorem process_imported_entry {contents payloads p name} (pass : process contents payloads = .ok p)
    {row : Entry p.signature} (mem : row ∈ p.prior ++ [p.client])
    (ref : row.decl.body = .reference name) :
    ∃ before after, p.prior ++ [p.client] = before ++ [row] ++ after ∧
      ∃ earlier ∈ before, earlier.name = name ∧
        row.result.dependency = earlier.key ∧ row.result.actual = earlier.result.actual ∧
        CheckedTyping (context p.signature.bound.point)
          (application p.signature.bound.point earlier.result.actual)
          (fiber earlier.decl.expected.point) ∧
        ∀ tail, occurrenceAt [] 0 row.result.evidence.forest (1 :: 0 :: tail) =
          occurrenceAt [1] 0 earlier.result.evidence.typingCertificate.forest (0 :: tail) := by
  obtain ⟨prior, suffix, eq, resolved⟩ := (process_sound pass).1.checked.resolveEntry mem
  refine ⟨prior, suffix, eq, ?_⟩
  rw [ref] at resolved
  generalize e : row.result = result at resolved ⊢
  cases resolved with
  | reference x earlier named accepted =>
    exact ⟨x, earlier, named, rfl, rfl, x.result.evidence.sound, checkAlias_occurrence accepted⟩

/-- An imported definition resolves to the actual earlier declaration, with
its checked instance and the exact earlier proof at the conversion child.
The first address component selects typing after ambient validity. -/
theorem process_imported {contents payloads p name}
    (pass : process contents payloads = .ok p)
    (ref : p.client.decl.body = .reference name) :
    ∃ earlier ∈ p.prior, earlier.name = name ∧
      p.client.result.dependency = earlier.key ∧
      p.client.result.actual = earlier.result.actual ∧
      CheckedTyping (context p.signature.bound.point)
        (application p.signature.bound.point earlier.result.actual)
        (fiber earlier.decl.expected.point) ∧
      ∀ tail, occurrenceAt [] 0 p.client.result.evidence.forest (1 :: 0 :: tail) =
        occurrenceAt [1] 0 earlier.result.evidence.typingCertificate.forest (0 :: tail) := by
  have resolved := (process_sound pass).1.checked.last
  rw [ref] at resolved
  generalize eq : p.client.result = result at resolved ⊢
  cases resolved with
  | reference row earlier named accepted =>
    exact ⟨row, earlier, named, rfl, rfl, row.result.evidence.sound,
      checkAlias_occurrence accepted⟩

end RzkSource.C1
