import RzkSource.Check

/-! G0.1 ordered pair of local modules with one explicit import. -/

namespace RzkSource.Project
open RzkCore

structure Modules where
  base : String
  client : String
  deriving Repr, DecidableEq

def Modules.source (m : Modules) := m.base ++ ".rzk"
def Modules.document (m : Modules) := m.client ++ ".rzk.md"

/-- Read one manifest path, returning its name before the expected suffix. -/
def moduleName (line suffix : String) (offset : Nat) : Except Diagnostic String := do
  let name := (line.dropEnd suffix.length).toString
  unless line.endsWith suffix && identifier name do
    throw ⟨offset, s!"expected {suffix} file with a simple module name"⟩
  return name

/-- Two basenames on separate lines. No directories or directives. -/
def manifest (bytes : ByteArray) : Except Diagnostic Modules := do
  let some text := String.fromUTF8? bytes | throw ⟨invalidUTF8Offset bytes 0, "invalid UTF-8 in manifest"⟩
  let lines := (text.replace "\r\n" "\n").splitOn "\n"
  let [first, second] := (if lines.getLast? = some "" then lines.dropLast else lines)
    | throw ⟨0, "expected .rzk then .rzk.md on two lines"⟩
  let base ← moduleName first ".rzk" 0
  let start := first.utf8ByteSize + (if text.startsWith (first ++ "\r\n") then 2 else 1)
  let client ← moduleName second ".rzk.md" start
  if base = client then throw ⟨start, "duplicate module"⟩
  return ⟨base, client⟩

/-- Keep the original bytes, including all prose and the manifest. -/
structure Input where
  contents : ByteArray
  modules : Modules
  ordered : manifest contents = .ok modules
  base : ByteArray
  client : ByteArray

structure Application where
  moduleName : Token
  prefixDecl : Declaration
  callee : Token
  level : Token
  first : Token
  second : Token

/-- The prefix retains the parser's original head atom and its exact spans.
The complete declaration and λ extend through the final argument. -/
def Application.decl (a : Application) : Declaration :=
  let d := a.prefixDecl
  let body := {d.body with span := ⟨d.body.span.start, a.second.span.stop⟩}
  {d with body, span := ⟨d.span.start, a.second.span.stop⟩}

/-- The prefix ends at the referenced name. Consume exactly [level] x y. -/
def application (code : ByteArray) : Except Diagnostic Application := do
  let tokens ← lex code
  let k ← readMark code.size "import" tokens
  let m ← readName code.size k.rest
  let p ← parsePrefix code.size m.rest
  let .ref f := p.value.body.result
    | throw ⟨p.value.body.result.span.start, "expected imported declaration"⟩
  let l ← readMark code.size "[" p.rest
  let i ← readName code.size l.rest
  let r ← readMark code.size "]" i.rest
  let x ← readName code.size r.rest
  let y ← readName code.size x.rest
  if let extra :: _ := y.rest then
    throw ⟨extra.span.start, "expected end of input after application"⟩
  return ⟨m.value, p.value, f, i.value, x.value, y.value⟩

/-- Independently resolve both argument occurrences under the actual λ binders.
The earlier closed body is the function at the head of the resulting application. -/
def Application.resolve (a : Application) (name : String) (fn : Expr) : Except Diagnostic Claim := do
  let d := a.decl
  if a.level.text ≠ d.level.text then
    throw ⟨a.level.span.start, s!"unresolved level '{a.level.text}'"⟩
  if a.callee.text ≠ name then
    throw ⟨a.callee.span.start, s!"unresolved declaration '{a.callee.text}'"⟩
  if d.name.text == name || d.body.binders.any (·.name.text == name) then
    throw ⟨a.callee.span.start, "imported name shadowed by local declaration or binder"⟩
  let arg (x : Token) := RzkSource.resolve {d with body := {d.body with result := .ref x}}
  let left ← arg a.first
  let right ← arg a.second
  let .lam A (.lam B x) := left.val.body | throw ⟨a.first.span.start, "expected two binders"⟩
  let .lam _ (.lam _ y) := right.val.body | throw ⟨a.second.span.start, "expected two binders"⟩
  return ⟨left.val.type, .lam A (.lam B (.app (.app fn x) y))⟩

end RzkSource.Project
