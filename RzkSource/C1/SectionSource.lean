import RzkSource.C1.SectionTarget
import RzkSource.Syntax

/-!
# Written sections and independent insertion evidence

One canonical UTF-8 section, no comments. The earlier environment is supplied
newest first. The external prefix supplies A, a, b and a checked projection
p : term(A). A can instead be a granted external code. Only the ordinary
section suffix or the single shape is generalized. J0.1, Decl 0.1 §§1–4,
Locks 0.1 §1 and the C1 local and directed rules govern this fragment.
-/

namespace RzkSource.C1.Section

open RzkCore.C1 RzkCore.C1.Judgment
open Instance (Key Decl Requirement)

structure Prefix where
  level : Nat
  code : String
  first : String
  second : String
  parameter : String
  projection : Projection
  origin : Option Decl := none
  deriving DecidableEq, Repr

def Prefix.names (p : Prefix) : List String := [p.code, p.first, p.second, p.parameter]

/-- One resolved earlier export. Keep a public qualifier (module or
namespace) distinct from a section, which contributes only to provenance.
A transitive dependency is available to its caller but not to direct lookup. -/
structure Entry where
  source : Decl
  name : String
  qualifier : Option String := none
  sectionName : Option String := none
  visible : Bool := true
  deriving DecidableEq, Repr

private def qualify (part : Option String) (name : String) : String :=
  match part with
  | some n => n ++ "." ++ name
  | none => name

def Entry.publicName (d : Entry) := qualify d.qualifier d.name

def Entry.origin (d : Entry) := qualify d.qualifier (qualify d.sectionName d.name)

def Entry.binding (d : Entry) : Option String :=
  if d.visible then some d.publicName else none

/-- Ordered slots are never renumbered by filtering visibility. -/
def Entry.looksUp (d : Entry) (name : String) : Bool := d.binding == some name

def sameFile (a b : Key) : Bool :=
  a.repository == b.repository && a.revision == b.revision && a.path == b.path

structure Context where
  earlier : List Entry
  current : Key
  publicName : String
  params : Prefix
  height : Nat
  grants : List Requirement
  mode : Mode := .directed
  locks : List String := []
  deriving DecidableEq, Repr

structure Input where
  context : Context
  bytes : ByteArray
  deriving DecidableEq

inductive Locals where
  | objects (x typeX y typeY : String)
  | shape (i : String)
  deriving DecidableEq, Repr

def Locals.names : Locals → List String
  | .objects x _ y _ => [x, y]
  | .shape i => [i]

/-- A checked code can be decoded at its actual level, in either spelling. -/
def Decodes (p : Prefix) (ty : String) : Prop :=
  ty = p.code ∨ ty = s!"El[{p.level}] {p.code}"

instance (p : Prefix) (ty : String) : Decidable (Decodes p ty) := by
  unfold Decodes
  infer_instance

def Locals.validFor (p : Prefix) : Locals → Prop
  | .objects _ a _ b => Decodes p a ∧ Decodes p b
  | .shape _ => False

def Ref.name (p : Prefix) (l : Locals) : Ref → String
  | .first => p.first
  | .second => p.second
  | .parameter => p.parameter
  | .x => l.names[0]?.getD ""
  | .y => l.names[1]?.getD ""

inductive Expected where
  | named (name : String)
  | el (level : Nat) (code : String)
  | lift (level : Nat) (code : String)
  deriving DecidableEq, Repr

inductive Argument where
  | omitted
  | named (code : String)
  | positional (code : String)
  | unitCode
  | positionalUnit
  deriving DecidableEq, Repr

structure Call where
  library : String
  symbol : String
  level : Nat
  typeArg : Argument
  value : String
  deriving DecidableEq, Repr

def Call.qualified (c : Call) : String := c.library ++ "." ++ c.symbol

inductive Expr where
  | variable (name : String)
  | up (level : Nat) (name : String)
  | star
  | call (c : Call)
  | line (shape : String)
  deriving DecidableEq, Repr

structure Source where
  scope : String
  locals : Locals
  name : String
  expected : Expected
  body : Expr
  deriving DecidableEq, Repr

def Source.invocation (s : Source) : Option Call :=
  match s.body with
  | .call c => some c
  | _ => none

inductive Site where
  | punctuation | header | sectionName | first | second | shape | typeX | typeY
  | name | expected | operator | level | supplied | argument | ending
  deriving DecidableEq, Repr

abbrev Pieces := List (Site × String)

private def text (s : String) : Site × String := (.punctuation, s)

def Expected.spell : Expected → String
  | .named x => x
  | .el n x => s!"El[{n}] {x}"
  | .lift n x => s!"Lift[{n}] {x}"

def Argument.spell : Argument → String
  | .omitted => ""
  | .named a => "{A := " ++ a ++ "} "
  | .positional a => a ++ " "
  | .unitCode => "{A := quote[0] Unit} "
  | .positionalUnit => "(quote[0] Unit) "

def Expr.pieces : Expr → Pieces
  | .variable x => [(.argument, x)]
  | .star => [(.argument, "⋆")]
  | .up n x => [(.operator, s!"up[{n}]"), text " ", (.argument, x)]
  | .line i => [(.operator, "w"), text " ", (.argument, i)]
  | .call c =>
    [(.operator, c.qualified), text ".{", (.level, toString c.level), text "} ",
      (.supplied, c.typeArg.spell), (.argument, c.value)]

def Locals.pieces : Locals → Pieces
  | .objects x a y b =>
    [text "#variable (", (.first, x), text " : ", (.typeX, a), text ")\n",
     text "#variable (", (.second, y), text " : ", (.typeY, b), text ")\n"]
  | .shape i => [text "#variable [", (.shape, i), text " : II]\n"]

def Source.pieces (s : Source) : Pieces :=
  let header : Pieces := match s.invocation with
    | some c => [text "#import ", (.header, c.library), text "\n"]
    | none => []
  header ++ [text "#section ", (.sectionName, s.scope), text "\n"] ++ s.locals.pieces ++
    [text "#define ", (.name, s.name), text " : ", (.expected, s.expected.spell), text " := "] ++
    s.body.pieces ++ [text "\n#end ", (.ending, s.scope), text "\n"]

def Source.render (s : Source) : String := String.join (s.pieces.map Prod.snd)

def positions (start : Nat) : Pieces → List (Site × Token)
  | [] => []
  | (site, s) :: rest =>
    let stop := start + s.utf8ByteSize
    (site, ⟨s, ⟨start, stop⟩⟩) :: positions stop rest

def Source.tokens (s : Source) := positions 0 s.pieces

def Source.span (s : Source) (site : Site) : Span :=
  ((s.tokens.lookup site).map Token.span).getD ⟨0, 0⟩

/-- A syntactic pattern for an ordinary argument or expected type El[u] A.
The Unit call uses an explicit quote and two checked conversions instead. -/
def expectedCode (p : Prefix) (s : Source) : Prop :=
  s.expected = .named p.code ∨ s.expected = .el p.level p.code

def Calls (s : Source) (n : Nat) (value : String) (arg : Argument → Prop) : Prop :=
  match s.invocation with
  | some c => c.level = n ∧ c.value = value ∧ arg c.typeArg
  | none => False

/-- Reference and insertion rules stated directly on the written syntax.
A term that happens to type-check at the same type cannot change a reference. -/
def Means (p : Prefix) (s : Source) : Action → Prop
  | .keep r => s.locals.validFor p ∧ expectedCode p s ∧ s.body = .variable (r.name p s.locals)
  | .applyId r => s.locals.validFor p ∧ expectedCode p s ∧
    Calls s p.level (r.name p s.locals)
      (fun a => a = .omitted ∨ a = .named p.code ∨ a = .positional p.code)
  | .raise r => s.locals.validFor p ∧ s.expected = .lift p.level p.code ∧
    s.body = .up p.level (r.name p s.locals)
  | .star => s.locals.validFor p ∧ s.expected = .named "Unit" ∧ s.body = .star
  | .applyUnit => s.locals.validFor p ∧ s.expected = .named "Unit" ∧
    Calls s 0 "⋆" (fun a => a = .unitCode ∨ a = .positionalUnit)
  | .line => s.expected = .named "D" ∧ match s.locals with
    | .shape i => s.body = .line i
    | _ => False

def legal (name : String) : Bool :=
  identifier name && !["Unit", "D", "II", "El", "Lift", "up", "down", "quote", "w"].contains name

def publicNames (e : Context) : List String := e.publicName :: e.earlier.filterMap Entry.binding

def localNames (e : Context) (s : Source) : List String :=
  e.params.names ++ s.locals.names

/-- A declaration's address includes its source file. Identical qualified
spellings in different files may have different public bindings. -/
def address (k : Key) := (k.repository, k.revision, k.path, k.name)

/-- Hiding an imported binding at the use site cannot repair a duplicate
public export at the definition site. -/
def publicAddress (k : Key) (name : String) := (k.repository, k.revision, k.path, name)

def Entry.published (d : Entry) := publicAddress d.source.key d.publicName

def Distinct (e : Context) : Prop :=
  (address e.current :: e.earlier.map (fun d => address d.source.key)).Nodup ∧
  (publicAddress e.current e.publicName :: e.earlier.map Entry.published).Nodup

instance (e : Context) : Decidable (Distinct e) := by
  unfold Distinct
  infer_instance

/-- The only hidden slots in this profile are transitive imports.
A declaration already in the current file cannot be hidden to free a name. -/
def Entry.valid (d : Entry) (current : Key) : Bool :=
  d.source.key.complete && d.source.key.profile == current.profile && d.source.key.name == d.origin &&
    legal d.name && d.qualifier.all legal && d.sectionName.all legal &&
    (d.visible || !sameFile d.source.key current)

def Names (e : Context) (s : Source) : Prop :=
  e.current.complete = true ∧ e.current.profile = "Decl 0.1" ∧
  e.current.name = s.scope ++ "." ++ s.name ∧ e.publicName = s.name ∧
  e.current.options = ["transparent"] ∧ Distinct e ∧
  legal s.scope = true ∧ legal s.name = true ∧ (publicNames e).Nodup ∧
  (∀ d ∈ e.earlier, d.valid e.current = true) ∧
  (localNames e s).Nodup ∧ ∀ name ∈ localNames e s, legal name = true ∧ name ∉ publicNames e

/-- No slot is inferred merely because a producer supplies a proposal.
Only transparent identity exports can be unfolded. -/
def transparent (k : Key) : Bool :=
  k.options == ["transparent"] || k.options == ["transparent", "implicit:A"]

def optionsFor : Argument → List String
  | .positional _ | .positionalUnit => ["transparent"]
  | .omitted | .named _ | .unitCode => ["transparent", "implicit:A"]

structure Link where
  position : Nat
  result : Instance.Result
  deriving DecidableEq, Repr

/-- A granted external code and a transitive import can name the same
earlier declaration. At one address they must agree on the whole export,
including options, telescope, bounds and body. -/
def Agrees (e : Context) (a : Decl) : Prop :=
  address a.key ≠ address e.current ∧ address a.key ≠ publicAddress e.current e.publicName ∧
  ∀ d ∈ e.earlier, (address a.key = address d.source.key ∨ address a.key = d.published) →
    a = d.source

instance (e : Context) (a : Decl) : Decidable (Agrees e a) := by
  unfold Agrees
  infer_instance

def Supplied (e : Context) (evidence : Option Instance.Result) : Prop :=
  match e.params.origin, evidence with
  | none, none => True
  | some d, some out =>
    d.key.profile = e.current.profile ∧ d.key.name = e.params.code ∧ d.key.options = ["assume"] ∧
    Instance.Accepted [] d [e.params.level] e.height e.grants out ∧
    out.recipe = .assumeCode e.params.level ∧ Agrees e d
  | _, _ => False

/-- Consecutive earlier declarations in the same file do not cross
an import boundary. Once a call leaves a file it cannot return to it. -/
def fileOf (k : Key) := (k.repository, k.revision, k.path)

def fileRoute (r : Instance.Result) : List (String × String × String) :=
  (r.chain.callers ++ [r.chain.leaf]).foldr (fun f rest =>
    let file := fileOf f.source.key
    if rest.head? = some file then rest else file :: rest) []

def Imported (e : Context) (s : Source) (link : Option Link) : Prop :=
  match s.invocation, link with
  | none, none => True
  | some c, some l =>
    let d := l.result.input.current
    let prior := l.result.input.earlier
    legal c.library = true ∧ legal c.symbol = true ∧
    (e.earlier.map Entry.source).drop l.position = d :: prior ∧
    (e.earlier.map Entry.binding)[l.position]? = some (some c.qualified) ∧
    d.key.profile = e.current.profile ∧
    d.key.options = optionsFor c.typeArg ∧
    Instance.Accepted prior d [c.level] e.height [] l.result ∧
    l.result.recipe = .identity c.level ∧
    (fileOf e.current :: fileRoute l.result).Nodup ∧
    ∀ f ∈ l.result.chain.callers ++ [l.result.chain.leaf], transparent f.source.key = true
  | _, _ => False

inductive Dependency where
  | prefixCode
  | prefixArgument (value : Projection)
  | external (supplied : Projection)
  | shapeBinder
  | shapeUse
  | localRef (r : Ref)
  | typeUse (site : Site) (level : Nat)
  | direct (key : Key) (values : List Nat)
  | transitive (key : Key) (values : List Nat)
  | hypothesis (grant : Requirement)
  | codeArgument (level : Nat) (written : Argument) (inserted : Argument)
  | up (level : Nat)
  | convertArgument
  | convertResult
  deriving DecidableEq, Repr

def Ref.edges : Ref → List Dependency
  | .first => [.localRef .first, .prefixArgument .first]
  | .second => [.localRef .second, .prefixArgument .second]
  | r => [.localRef r]

/-- Retain the entire prefix, even when the conclusion is Unit. Keep
direct occurrences separate from the chain and conversion inputs. -/
def ledger (p : Prefix) (s : Source) (a : Action) (origin : Option Instance.Result)
    (link : Option Link) : List Dependency :=
  let given := origin.toList.flatMap (fun r => r.requirements.map Dependency.hypothesis)
  let chain := link.toList.flatMap fun l =>
    let frames := l.result.chain.callers ++ [l.result.chain.leaf]
    let ρ := Levels.valuation l.result.input.values
    Dependency.direct l.result.input.current.key l.result.input.values ::
      frames.tail.map (fun f => Dependency.transitive f.source.key (f.values ρ))
  let base : List Dependency := [.prefixCode, .prefixArgument .first, .prefixArgument .second,
    .external p.projection]
  let binders : List Dependency := match s.locals with
    | .objects .. => [.typeUse .typeX p.level, .typeUse .typeY p.level]
    | .shape .. => [.shapeBinder]
  let expected : List Dependency := match a with
    | .keep _ | .applyId _ | .raise _ => [.typeUse .expected p.level]
    | _ => []
  let argument := s.invocation.toList.map fun c =>
    let inserted := match c.typeArg with
      | .omitted => Argument.named p.code
      | written => written
    Dependency.codeArgument c.level c.typeArg inserted
  let proof : List Dependency := match a with
    | .keep r | .applyId r => r.edges
    | .raise r => .up p.level :: r.edges
    | .applyUnit => [.convertArgument, .convertResult]
    | .line => [.shapeUse]
    | .star => []
  given ++ base ++ binders ++ expected ++ chain ++ argument ++ proof

structure Evidence where
  input : Input
  source : Source
  action : Action
  origin : Option Instance.Result
  link : Option Link
  dependencies : List Dependency
  deriving DecidableEq

def Evidence.target (out : Evidence) : Target :=
  out.action.target out.input.context.params.level out.input.context.params.projection

/-- The only new public name is the definition. The local suffix is
discharged by the lambdas or the plain section in Action.target. -/
def Evidence.exposed (out : Evidence) : List String := [out.input.context.publicName]

/-- Independent of parsing, inference, replay success and the producer.
All source names, the earlier environment and insertion evidence are fixed. -/
structure Elaborates (i : Input) (out : Evidence) : Prop where
  input : out.input = i
  written : out.source.render.toUTF8 = i.bytes
  rootMode : i.context.mode = .directed
  accessible : i.context.locks = []
  names : Names i.context out.source
  meaning : Means i.context.params out.source out.action
  supplied : Supplied i.context out.origin
  imported : Imported i.context out.source out.link
  dependencies : out.dependencies =
    ledger i.context.params out.source out.action out.origin out.link
  closed : ∀ x ∈ out.source.locals.names, x ∉ out.exposed

inductive Stage where
  | encoding | syntax | scope | wrongLock | dependency | authorization | level
  | missingLevel | expected | argument | coercion | invalid | height | stale
  | unsupported | ambiguous | timeout
  deriving DecidableEq, Repr

structure Failure where
  stage : Stage
  span : Span
  deriving DecidableEq, Repr

end RzkSource.C1.Section
