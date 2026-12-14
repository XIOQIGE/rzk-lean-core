import RzkSource.ProjectSyntax
import RzkSource.Literate
import RzkCore.SourceFiles

/-!
# Ordered checking of a local definition and a literate importing client

The project supplies bytes, never certificates, captures or dependency lists.
The same assignment and height specialize both definitions. The second
certificate must reference the first result and replay both applications.
-/

namespace RzkSource.Project
open RzkCore RzkCore.FullVerify RzkSource.Synthesis

structure Failure where
  path : String
  diagnostic : Diagnostic
  deriving Repr

def located {α} (path : String) (r : Except Diagnostic α) : Except Failure α :=
  r.mapError (Failure.mk path)

/-- Local identities store the complete UTF-8 strings in place of lossy
digests. Length framing separates the manifest and both input texts. -/
def framed (s : String) := toString s.utf8ByteSize ++ ":" ++ s

/-- Construct both local file identities, including the written import. -/
def files (p : Input) (a : Application) (code : ByteArray) :
    Except Diagnostic (List SourceFiles.File) := do
  let some manifestText := String.fromUTF8? p.contents | throw ⟨0, "invalid manifest"⟩
  let some source := String.fromUTF8? p.base | throw ⟨0, "invalid source"⟩
  let some document := String.fromUTF8? p.client | throw ⟨0, "invalid document"⟩
  let some active := String.fromUTF8? code | throw ⟨0, "invalid extracted code"⟩
  let revision := framed manifestText ++ framed source ++ framed document
  let key (path raw extracted : String) : SourceFiles.FileKey :=
    ⟨"local/J0.1", revision, path, path, raw, extracted⟩
  let base := key p.modules.source source source
  let requested := key (a.moduleName.text ++ ".rzk") source source
  let client := key p.modules.document document active
  return [⟨base, [], []⟩, ⟨client, [requested], []⟩]

private def declaration (key : SourceFiles.FileKey) (name : String) (levels : List Level)
    (v h : Nat) (claim : Claim) : DeclarationInstance :=
  ⟨⟨key.owner, key.revision, key.path, [], name⟩, [], signature levels, bounded v h claim.typing⟩

private def reference (d : DeclarationInstance) : DeclarationUse :=
  ⟨d.key, d.instanceData.judgment⟩

/-- Weaken the closed imported definition under the client's two binders.
The second domain is computed by substitution of the actual first argument. -/
def applyEarlier (dep : DeclarationInstance) (s : Scope) (pos : Nat) (e : Expr) :
    Except Diagnostic TermEvidence := do
  let .hasType _ f (.pi A B) := dep.instanceData.judgment
    | throw ⟨pos, "expected imported function"⟩
  let .app (.app _ x) y := e | throw ⟨pos, "expected two arguments"⟩
  let p := core (.closed f (.pi A B)) [s.context, .ref (.earlier (reference dep))]
  let q := core (.app A B f x) [p, ← termAtom s pos x]
  let .pi C D := B.substTerm [] (.single x) | throw ⟨pos, "expected second product"⟩
  return ⟨core (.app C D (.app f x) y) [q, ← termAtom s pos y], []⟩

structure Prepared (p : Input) (v h : Nat) where
  base : RzkSource.Checked p.base v h
  code : ByteArray
  extracted : literate p.client = .ok code
  application : Application
  parsed : Project.application code = .ok application
  modules : List SourceFiles.File
  ordered : SourceFiles.importsOK [] modules = true
  depKey : SourceFiles.FileKey
  clientKey : SourceFiles.FileKey
  claim : Claim
  resolved : application.resolve base.decl.name.text base.claim.body = .ok claim
  evidence : Evidence

def Prepared.dependency {p v h} (d : Prepared p v h) :=
  declaration d.depKey d.base.decl.name.text d.base.levels v h d.base.claim

def Prepared.client {p v h} (d : Prepared p v h) :=
  declaration d.clientKey d.application.decl.name.text
    (d.evidence.levels ++ d.base.levels) v h d.claim

def Prepared.submissions {p v h} (d : Prepared p v h) :
    List (DeclarationSubmission Certificate) :=
  [⟨d.dependency, some {tree := d.base.bodyProof}⟩, ⟨d.client, some {tree := d.evidence.typing}⟩]

private def recordResult {α : Type} (r : Except Diagnostic α) :
    Except Diagnostic {x // r = .ok x} :=
  match r with
  | .ok x => .ok ⟨x, rfl⟩
  | .error e => .error e

def prepare (p : Input) (v h : Nat) : Except Failure (Prepared p v h) := do
  let base ← located p.modules.source (checkFile p.base v h)
  let file := p.modules.document
  let code ← located file (recordResult (literate p.client))
  let parsed ← located file (recordResult (application code.val))
  let a := parsed.val
  let ms ← located file (files p a code.val)
  if order : SourceFiles.importsOK [] ms = true then
    let [dep, client] := ms | throw ⟨file, ⟨0, "expected two modules"⟩⟩
    let d := declaration dep.key base.decl.name.text base.levels v h base.claim
    let c ← located file (recordResult (a.resolve base.decl.name.text base.claim.body))
    let ev ← located file (synthesize (applyEarlier d) ⟨[], core .base⟩
      a.decl.type.result.span.start a.callee.span.start a.decl.body.binders c.val.type c.val.body)
    return ⟨base, code.val, code.property, a, parsed.property, ms, order, dep.key, client.key,
      c.val, c.property, ev⟩
  else throw ⟨file, ⟨a.moduleName.span.start, s!"unresolved import '{a.moduleName.text}'"⟩⟩

/-- Pin the checked entries to the actual compiled inputs and require exactly
one earlier reference in the proof ledger, no conversion uses or assumptions. -/
def Matches {p v h} (d : Prepared p v h) (first second : CheckedDeclaration) : Prop :=
  reference first.declaration = reference d.dependency ∧
  reference second.declaration = reference d.client ∧
  first.footprint = ⟨⟨[], []⟩, ⟨[], []⟩⟩ ∧
  second.footprint = ⟨⟨[reference d.dependency], []⟩, ⟨[], []⟩⟩ ∧
  second.dependencyClosure = [d.dependency.key] ∧ second.reportedAssumptions = []

private instance {p v h} (d : Prepared p v h) (x y : CheckedDeclaration) :
    Decidable (Matches d x y) := by unfold Matches; infer_instance

structure Checked (p : Input) (v h : Nat) where
  data : Prepared p v h
  compiled : prepare p v h = .ok data
  formed : (checker (limits v h)).verify (data.claim.formation data.evidence.formation.level)
    data.evidence.formation.proof = true
  first : CheckedDeclaration
  second : CheckedDeclaration
  history : run [] data.submissions = some [second, first]
  linked : Matches data first second

def check (p : Input) (v h : Nat) : Except Failure (Checked p v h) :=
  match compiled : prepare p v h with
  | .error e => .error e
  | .ok d =>
    let failure (msg : String) := Except.error (α := Checked p v h)
      (Failure.mk p.modules.document ⟨d.application.callee.span.start, msg⟩)
    if formed : (checker (limits v h)).verify (d.claim.formation d.evidence.formation.level)
        d.evidence.formation.proof = true then
      match history : run [] d.submissions with
      | some [second, first] =>
        if linked : Matches d first second then
          .ok ⟨d, compiled, formed, first, second, history, linked⟩
        else failure "unexpected dependency ledger"
      | _ => failure "application typing failed in ordered replay"
    else failure "client type formation failed"

theorem Checked.sound {p v h} (r : Checked p v h) :
    Source p.base r.data.base.decl ∧
    r.data.code.size = p.client.size ∧
    SourceFiles.importsOK [] r.data.modules = true ∧
    Derivable (limits v h) r.data.base.claim.typing ∧
    Derivable (limits v h) (r.data.claim.formation r.data.evidence.formation.level) ∧
    Derivable (limits v h) r.data.claim.typing ∧
    r.second.dependencyClosure = [r.data.dependency.key] ∧ r.second.reportedAssumptions = [] := by
  have typed := closed_sound r.history r.second (by simp)
  have tied := r.linked.2.1
  have atUse : Derivable (atKey (reference r.second.declaration).key)
      (reference r.second.declaration).expected := typed
  rw [tied] at atUse
  exact ⟨r.data.base.sound.1, literate_size r.data.extracted, r.data.ordered, r.data.base.sound.2.2.2, (checker _).sound r.formed,
    atUse, r.linked.2.2.2.2⟩

end RzkSource.Project
