import RzkSource.C1.SectionSource

/-!
# Read the canonical section profile

This reader proposes syntax only. The acceptance path separately requires
exact reproduction of every byte and validates all names and fields. The
byte budget bounds the source input before decoding or level parsing.
-/

namespace RzkSource.C1.Section

/-- Use a structurally recursive splitter so a successful byte example
can also be reduced by the Lean kernel. Every separator below is nonempty.
Each step consumes at least one character. -/
private def pieces (sep : List Char) : Nat → List Char → List Char → List String → List String
  | 0, rest, word, acc => (String.ofList (word.reverse ++ rest) :: acc).reverse
  | _ + 1, [], word, acc => (String.ofList word.reverse :: acc).reverse
  | k + 1, c :: cs, word, acc =>
    if sep.isPrefixOf (c :: cs) then
      pieces sep k ((c :: cs).drop sep.length) [] (String.ofList word.reverse :: acc)
    else pieces sep k cs (c :: word) acc

private def fields (s sep : String) : List String :=
  pieces sep.toList s.toList.length s.toList [] []

private def between (left right s : String) : Option String := do
  guard (s.startsWith left && s.endsWith right && left.length + right.length ≤ s.length)
  return ((s.drop left.length).dropEnd right.length).toString

/-- Decimal parsing on the same total list operations as the splitter.
Canonical spelling is verified by the final byte comparison. -/
private def decimal (s : String) : Option Nat := do
  guard (!s.isEmpty)
  s.toList.foldlM (fun n c => do
    guard c.isDigit
    return 10 * n + (c.toNat - '0'.toNat)) 0

private def namedLevel (op token : String) : Option Nat := do
  decimal (← between (op ++ "[") "]" token)

private def readExpected (s : String) : Option Expected := do
  match fields s " " with
  | [name] => return .named name
  | [op, code] =>
    if op.startsWith "El[" then return .el (← namedLevel "El" op) code
    return .lift (← namedLevel "Lift" op) code
  | _ => none

private def readCall (f : String) (arg : Argument) (value : String) : Option Expr := do
  let [lib, name, vector] := fields f "." | none
  let n ← decimal (← between "{" "}" vector)
  return .call ⟨lib, name, n, arg, value⟩

private def readExpr (body : String) : Option Expr := do
  match fields body " " with
  | ["⋆"] => return .star
  | [name] => return .variable name
  | ["w", i] => return .line i
  | [op, x] =>
    if op.startsWith "up[" then return .up (← namedLevel "up" op) x
    readCall op .omitted x
  | [op, code, x] => readCall op (.positional code) x
  | [op, "(quote[0]", "Unit)", x] => readCall op .positionalUnit x
  | [op, "{A", ":=", "quote[0]", "Unit}", x] => readCall op .unitCode x
  | [op, "{A", ":=", code, x] => readCall op (.named (← between "" "}" code)) x
  | _ => none

private def readVariable (line : String) : Option (String × String) := do
  let [name, ty] := fields (← between "#variable (" ")" line) " : " | none
  return (name, ty)

private def readLocals : List String → Option Locals
  | [a, b] => do
    let (x, A) ← readVariable a
    let (y, B) ← readVariable b
    return .objects x A y B
  | [i] => do return .shape (← between "#variable [" " : II]" i)
  | _ => none

private def readLines (lines : List String) : Option Source := do
  let lines := if lines.head?.any (·.startsWith "#import ") then lines.tail else lines
  let first :: rest := lines | none
  let "" :: _end :: statement :: binders := rest.reverse | none
  let scope ← between "#section " "" first
  let locals ← readLocals binders.reverse
  let header :: body := fields statement " := " | none
  let [defName, expected] := fields header " : " | none
  let name ← between "#define " "" defName
  return ⟨scope, locals, name, ← readExpected expected, ← readExpr (String.intercalate " := " body)⟩

/-- A recognizable qualified application without its required vector
has an insertion point just after the callee. This diagnostic cannot
provide an inferred level or otherwise turn a failure into success. -/
private def missingVector (lines : List String) : Option Span := do
  let "" :: _end :: statement :: revPrefix := lines.reverse | none
  let header :: body :: _ := fields statement " := " | none
  guard (header.startsWith "#define ")
  let op :: _ :: _ := fields body " " | none
  let [lib, name] := fields op "." | none
  guard (legal lib && legal name)
  let before := String.join (revPrefix.reverse.map (· ++ "\n"))
  let start := (before ++ header ++ " := " ++ op).utf8ByteSize
  return ⟨start, start⟩

private def full (bytes : ByteArray) (stage : Stage) : Failure :=
  ⟨stage, ⟨0, bytes.size⟩⟩

def read (fuel : Nat) (bytes : ByteArray) : Except Failure Source := do
  if bytes.size > fuel then throw (full bytes .timeout)
  let some content := String.fromUTF8? bytes | do
    let pos := invalidUTF8Offset bytes 0
    throw ⟨.encoding, ⟨pos, min bytes.size (pos + 1)⟩⟩
  let lines := fields content "\n"
  let some src := readLines lines | do
    if let some span := missingVector lines then throw ⟨.missingLevel, span⟩
    throw (full bytes .unsupported)
  if src.render.toUTF8 != bytes then
    let last := lines.reverse[1]?.getD ""
    if last != "#end " ++ src.scope then
      throw ⟨.scope, ⟨bytes.size - (last.utf8ByteSize + 1), bytes.size - 1⟩⟩
    if let some c := src.invocation then
      let first := lines.head?.getD ""
      if first != "#import " ++ c.library then
        throw ⟨.dependency, ⟨0, first.utf8ByteSize⟩⟩
    throw (full bytes .syntax)
  return src

end RzkSource.C1.Section
