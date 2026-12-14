import RzkSource.Functions.PathSyntax
import RzkSource.Functions.EnclosingInput
import RzkSource.Project
import RzkSource.Manifest

/-!
# G0.15 · instantiate the last parameter from an ordered paths import

An ordinary file supplies one closed declaration. The selected literate
code names its module, export, level instance and local slot. Check the
client in its own right first. Its last parameter is then discharged in
both the written type and the term, retaining every outer annotation.
-/

namespace RzkSource.Functions.PathProject
open RzkCore
open RzkSource.Project (Modules Input Failure located framed)

/-- The call must use the imported slot at its head, with at least one argument. -/
private def headName : Term → Option String
  | .ref t => some t.text
  | .app _ f _ _ => headName f
  | _ => none

def callee : Term → Option String
  | .app _ f _ _ => headName f
  | _ => none

/-- The alias refers to the last binder of each independently resolved
telescope. The export and client can use different level parameter names. -/
structure ResolvesImport (m : Modules) (base : Definition) (a : Header)
    (d : Definition) : Prop where
  moduleName : a.moduleName.text = m.base
  exportName : a.exportName.text = base.name.text
  instanceName : a.level.text = d.level.text
  distinct : d.name.text ≠ a.exportName.text ∧ d.name.text ≠ a.slot.text
  product : (d.domains.map (·.name.text)).getLast? = some a.slot.text
  lambda : (d.binders.map (·.name.text)).getLast? = some a.slot.text
  head : callee d.term = some a.slot.text

private def requireAt (pos : Nat) (message : String) (P : Prop) [Decidable P] :
    Except Diagnostic (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error ⟨pos, message⟩

private def resolveImport (m : Modules) (base : Definition) (a : Header) (d : Definition) :
    Except Diagnostic (PLift (ResolvesImport m base a d)) := do
  let moduleOk ← requireAt a.moduleName.span.start "unresolved import" (a.moduleName.text = m.base)
  let nameOk ← requireAt a.exportName.span.start "unresolved declaration"
    (a.exportName.text = base.name.text)
  let levelOk ← requireAt a.level.span.start "unresolved level" (a.level.text = d.level.text)
  let distinct ← requireAt d.name.span.start "import shadowed by client declaration"
    (d.name.text ≠ a.exportName.text ∧ d.name.text ≠ a.slot.text)
  let product ← requireAt a.slot.span.start "expected final parameter in product"
    ((d.domains.map (·.name.text)).getLast? = some a.slot.text)
  let lambda ← requireAt a.slot.span.start "expected final parameter in lambda"
    ((d.binders.map (·.name.text)).getLast? = some a.slot.text)
  let head ← requireAt d.term.span.start "expected application of final parameter"
    (callee d.term = some a.slot.text)
  return ⟨⟨moduleOk.down, nameOk.down, levelOk.down, distinct.down,
    product.down, lambda.down, head.down⟩⟩

/-- Exact original file contents and offset-preserving active code.
These strings are used directly in the file keys. -/
structure Texts (contents base document code : ByteArray) where
  manifest : String
  source : String
  client : String
  active : String
  contentsEq : manifest.toUTF8 = contents
  sourceEq : source.toUTF8 = base
  clientEq : client.toUTF8 = document
  codeEq : active.toUTF8 = code

private def decode (b : ByteArray) : Except Diagnostic {s : String // s.toUTF8 = b} :=
  match eq : String.fromUTF8? b with
  | none => .error ⟨invalidUTF8Offset b 0, "invalid UTF-8"⟩
  | some s => .ok ⟨s, by unfold String.fromUTF8? at eq; split at eq <;> cases eq; rfl⟩

private def snapshot (p : Input) (code : ByteArray) :
    Except Failure (Texts p.contents p.base p.client code) := do
  let m ← located p.modules.document (decode p.contents)
  let b ← located p.modules.source (decode p.base)
  let d ← located p.modules.document (decode p.client)
  let c ← located p.modules.document (decode code)
  return ⟨m.val, b.val, d.val, c.val, m.property, b.property, d.property, c.property⟩

namespace Texts
variable {contents base document code} (t : Texts contents base document code)

def revision := framed t.manifest ++ framed t.source ++ framed t.client

def dependency (m : Modules) : SourceFiles.FileKey :=
  ⟨"local/G0.15", t.revision, m.source, m.source, t.source, t.source⟩

def consumer (m : Modules) : SourceFiles.FileKey :=
  ⟨"local/G0.15", t.revision, m.document, m.document, t.client, t.active⟩

def files (m : Modules) (a : Header) : List SourceFiles.File :=
  let requested := t.dependency {m with base := a.moduleName.text}
  [⟨t.dependency m, [], []⟩, ⟨t.consumer m, [requested], []⟩]

end Texts

/-- All expressions are in the original domains. The codomain and body
still see the extra local parameter at index zero. -/
structure Slot where
  domains : List Expr
  codomain : Expr
  body : Expr

namespace Slot
variable (s : Slot) (base : Claim)

def before : Claim :=
  ⟨s.domains.foldr Expr.pi (.pi base.type s.codomain),
   s.domains.foldr Expr.lam (.lam base.type s.body)⟩

def outer := s.domains.foldl Context.withTerm ⟨[], [], []⟩

def after : Claim :=
  ⟨s.domains.foldr Expr.pi (s.codomain.substTerm [] (.single base.body)),
   s.domains.foldr Expr.lam (s.body.substTerm [] (.single base.body))⟩

def beta : Judgment :=
  .termEq s.outer (.app (.lam base.type s.body) base.body)
    (s.body.substTerm [] (.single base.body)) (s.codomain.substTerm [] (.single base.body))

private def isHead : Expr → Bool
  | .app f _ => isHead f
  | .var 0 => true
  | _ => false

def usesSlot : Bool :=
  match s.body with
  | .app f _ => isHead f
  | _ => false

end Slot

def declaration (key : SourceFiles.FileKey) (name : String) (sig : SchemaSignature)
    (v h : Nat) (claim : Claim) : DeclarationInstance :=
  ⟨⟨key.owner, key.revision, key.path, [], name⟩, [], sig, bounded v h claim.typing⟩

structure Sources (p : Input) (v h : Nat) where
  base : ProfileChecked .paths p.base v h
  code : ByteArray
  selection : Selection p.client code
  client : Client code v h
  resolved : ResolvesImport p.modules base.decl client.header client.localFile.decl
  texts : Texts p.contents p.base p.client code
  ordered : SourceFiles.importsOK [] (texts.files p.modules client.header) = true

namespace Sources
variable {p : Input} {v h} (s : Sources p v h)

def dependency := declaration (s.texts.dependency p.modules) s.base.decl.name.text
  (signature s.base.levels) v h s.base.claim

def prefixInput : List (DeclarationSubmission FullVerify.Certificate) :=
  [⟨s.dependency, some ⟨s.base.bodyProof, []⟩⟩]

def consumer (slot : Slot) (sig : SchemaSignature) :=
  declaration (s.texts.consumer p.modules) s.client.localFile.decl.name.text sig v h
    (slot.after s.base.claim)

end Sources

private def readSources (p : Input) (v h : Nat) : Except Failure (Sources p v h) := do
  let base ← located p.modules.source (checkProfile .paths p.base v h)
  let file := p.modules.document
  match eq : literate p.client with
  | .error e => throw ⟨file, e⟩
  | .ok code =>
    let client ← located file (checkClient code v h)
    let valid ← located file (resolveImport p.modules base.decl client.header client.localFile.decl)
    let texts ← snapshot p code
    if order : SourceFiles.importsOK [] (texts.files p.modules client.header) = true then
      return ⟨base, code, literate_sound eq, client, valid.down, texts, order⟩
    else throw ⟨file, ⟨client.header.moduleName.span.start, "unexpected import order"⟩⟩

variable {p : Input} {v h : Nat}

/-- Check the untrusted proposed decomposition against the entire local
claim, including the binder count. An additional lambda within the body
cannot change which binder is selected. -/
def Matches (s : Sources p v h) (slot : Slot) (i : Enclosing.Input) : Prop :=
  s.client.localFile.decl.domains.length = slot.domains.length + 1 ∧
  s.client.localFile.claim = slot.before s.base.claim ∧
  slot.usesSlot = true ∧
  i.request.use = ⟨s.dependency.key, s.base.claim.typing⟩ ∧
  i.request.comparison = slot.beta s.base.claim ∧
  i.formation = (slot.after s.base.claim).formation i.level

private instance (s : Sources p v h) (t : Slot) (i : Enclosing.Input) :
    Decidable (Matches s t i) := by unfold Matches; infer_instance

def Reports (first second : CheckedDeclaration) : Prop :=
  first.footprint = ⟨⟨[], []⟩, ⟨[], []⟩⟩ ∧
  first.dependencyClosure = [] ∧ first.reportedAssumptions = [] ∧
  second.dependencyClosure = [first.key, first.key]

private instance (f g : CheckedDeclaration) : Decidable (Reports f g) := by
  unfold Reports
  infer_instance

structure Checked (p : Input) (v h : Nat) where
  sources : Sources p v h
  slot : Slot
  sig : SchemaSignature
  input : Enclosing.Input
  matched : Matches sources slot input
  first : CheckedDeclaration
  second : CheckedDeclaration
  history : Enclosing.run sources.prefixInput (sources.consumer slot sig) input = some [second, first]
  reports : Reports first second

/-- Check an ordered, explicitly instantiated import. The manifest and
two original files are the only inputs besides the universe instance. -/
def check (p : Input) (v h : Nat) : Except Failure (Checked p v h) := do
  let s ← readSources p v h
  let c := s.client.localFile
  let file := p.modules.document
  let key := s.texts.consumer p.modules
  let (d, i) ← located file (Enclosing.prepare c s.dependency
    ⟨key.owner, key.revision, key.path, [], c.decl.name.text⟩)
  let t : Slot := ⟨i.frames.map (·.domain), i.request.codomain, i.request.body⟩
  if matched : Matches s t i then
    match history : Enclosing.run s.prefixInput (s.consumer t d.signature) i with
    | some [second, first] =>
      if reports : Reports first second then
        return ⟨s, t, d.signature, i, matched, first, second, history, reports⟩
      else throw ⟨file, ⟨c.decl.term.span.start, "unexpected dependency ledger"⟩⟩
    | _ => throw ⟨file, ⟨c.decl.term.span.start, "imported application failed ordered replay"⟩⟩
  else throw ⟨file, ⟨c.decl.term.span.start, "final parameter does not match the import"⟩⟩

end RzkSource.Functions.PathProject
