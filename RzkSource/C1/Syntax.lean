import RzkSource.Syntax
import RzkCore.C1.Shape

/-!
# Explicit C1v1 module syntax

The first file declares the signature, one shape and a section over a
dependent fiber. A later declaration applies this section or uses a previous
definition. The complete token spelling includes the ordered module imports.
See Phase III K §§7–9, reading edition d63a8dfb6a436b5d542b22ddfd3334722b48b9c6.
-/

namespace RzkSource.C1

/-- A single free interval coordinate. -/
inductive Coordinate where
  | zero | one | free
  deriving DecidableEq, Repr

def Coordinate.spell (shape : String) : Coordinate → String
  | .zero => "zero"
  | .one => "one"
  | .free => shape

def Coordinate.point : Coordinate → RzkCore.C1.IntervalExpr 1
  | .zero => .zero
  | .one => .one
  | .free => .coord 0

inductive Index where
  | atom (a : Coordinate)
  | join (a b : Coordinate)
  | meet (a b : Coordinate)
  deriving DecidableEq, Repr

def Index.spell (shape : String) : Index → List String
  | .atom a => [a.spell shape]
  | .join a b => ["join", a.spell shape, b.spell shape]
  | .meet a b => ["meet", a.spell shape, b.spell shape]

def Index.point : Index → RzkCore.C1.IntervalExpr 1
  | .atom a => a.point
  | .join a b => .join a.point b.point
  | .meet a b => .meet a.point b.point

/-- Keep all binder names, including the local tuple coordinate. -/
structure Header where
  shape : String
  parameter : String
  binder : String
  bound : Index
  deriving DecidableEq, Repr

def available (word : String) : Bool :=
  identifier word && !["C1v1", "signature", "D", "P", "w", "shape", "section",
    "le", "zero", "one", "join", "meet", "import"].contains word

def Header.fresh (h : Header) : Prop :=
  available h.shape ∧ available h.parameter ∧ available h.binder ∧
    [h.shape, h.parameter, h.binder].Nodup

instance (h : Header) : Decidable h.fresh := by unfold Header.fresh; infer_instance

def Header.spell (h : Header) : List String :=
  ["C1v1", "signature", "D", "P", "w", "shape", h.shape, "section", h.parameter,
    "[", h.binder, "le"] ++ h.bound.spell h.shape ++ ["]", ":", "P", "(", "w", h.binder, ")"]

inductive Body where
  | apply (argument : Index)
  | reference (name : String)
  deriving DecidableEq, Repr

def Body.spell (h : Header) : Body → List String
  | .apply a => [h.parameter, "["] ++ a.spell h.shape ++ ["]"]
  | .reference name => [name]

structure Definition where
  name : String
  expected : Index
  body : Body
  deriving DecidableEq, Repr

def imports (names : List String) : List String :=
  names.flatMap fun name => ["import", name]

def Definition.spell (h : Header) (prior : List String) (d : Definition) : List String :=
  ["C1v1"] ++ imports prior ++ ["def", d.name, ":", "P", "(", "w"] ++
    d.expected.spell h.shape ++ [")", ":="] ++ d.body.spell h

private def coordinate (shape token : String) : Option Coordinate :=
  if token = "zero" then some .zero
  else if token = "one" then some .one
  else if token = shape then some .free
  else none

private def indexFrom (shape : String) : List String → Option (Index × List String)
  | "join" :: a :: b :: rest => do
    return (.join (← coordinate shape a) (← coordinate shape b), rest)
  | "meet" :: a :: b :: rest => do
    return (.meet (← coordinate shape a) (← coordinate shape b), rest)
  | a :: rest => do return (.atom (← coordinate shape a), rest)
  | [] => none

/-- A successful parse accounts for the entire spelling. A repeated binder
or a reference to another shape cannot supply the dependent result. -/
def header (words : List String) :
    Except String { h : Header // h.fresh ∧ words = h.spell } := do
  let "C1v1" :: "signature" :: "D" :: "P" :: "w" :: "shape" :: shape :: "section" ::
      param :: "[" :: binder :: "le" :: tail := words
    | throw "expected C1v1 signature D P w and a shape and section declaration"
  let some (bound, _) := indexFrom shape tail | throw "invalid section bound"
  let h := Header.mk shape param binder bound
  if ok : h.fresh ∧ words = h.spell then return ⟨h, ok⟩
  else throw "expected distinct binders and the fiber P (w j) at the tuple binder j"

private def readBody (h : Header) : List String → Except String Body
  | [name] => pure (.reference name)
  | name :: "[" :: args => do
    unless name == h.parameter do throw "unknown section parameter"
    let some (arg, ["]"]) := indexFrom h.shape args | throw "invalid section argument"
    return .apply arg
  | _ => throw "expected a section application or an earlier definition"

inductive DefinitionFailure where
  | syntax (message : String)
  | missingFamily

def DefinitionFailure.message : DefinitionFailure → String
  | .syntax message => message
  | .missingFamily => "missing explicit result family"

/-- Check the written import list against the exact prefix in manifest order.
The import syntax remains part of the independent spelling assertion. -/
def definitionDetailed (h : Header) (prior words : List String) :
    Except DefinitionFailure { d : Definition // words = d.spell h prior } := do
  let preamble := "C1v1" :: imports prior
  unless words.take preamble.length == preamble do
    throw (.syntax "expected C1v1 and all earlier imports in manifest order")
  let declaration := words.drop preamble.length
  if let "def" :: name :: ":=" :: body := declaration then
    if identifier name && (readBody h body).isOk then throw .missingFamily
  let "def" :: name :: ":" :: "P" :: "(" :: "w" :: tail := declaration
    | throw (.syntax "expected a definition with an explicit family")
  let some (point, ")" :: ":=" :: body) := indexFrom h.shape tail
    | throw (.syntax "invalid expected fiber")
  let d := Definition.mk name point (← (readBody h body).mapError .syntax)
  if ok : words = d.spell h prior then return ⟨d, ok⟩
  else throw (.syntax "unexpected syntax after definition")

def definition (h : Header) (prior words : List String) :
    Except String { d : Definition // words = d.spell h prior } :=
  (definitionDetailed h prior words).mapError DefinitionFailure.message

end RzkSource.C1
