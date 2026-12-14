import RzkSource.Literate

open RzkSource

private def blank (line : String) (ending : String := "\n") : String :=
  String.ofList (List.replicate line.utf8ByteSize ' ') ++ ending

private def expectOutput (label input expected : String) : IO ByteArray :=
  match literate input.toUTF8 with
  | .ok output => do
    unless output = expected.toUTF8 do
      throw (IO.userError s!"{label}: expected {repr expected}, got {repr (String.fromUTF8? output)}")
    return output
  | .error diagnostic =>
    throw (IO.userError s!"{label}: byte {diagnostic.offset}: {diagnostic.message}")

private def expectError (label : String) (input : ByteArray) (offset : Nat) (message : String) :
    IO Unit :=
  match literate input with
  | .ok _ => throw (IO.userError s!"{label}: expected rejection")
  | .error diagnostic =>
    unless diagnostic.offset = offset && diagnostic.message.contains message do
      throw (IO.userError s!"{label}: expected '{message}' at byte {offset}, got {repr diagnostic}")

def main : IO Unit := do
  let prose := "λ prose 𝕀"
  let firstOpen := "   ```` \trzk\t"
  let firstClose := "````` \t"
  let middle := "An inline ```rzk example"
  let secondOpen := "~~~rzk"
  let secondClose := "  ~~~~"
  let beforeFirst := prose ++ "\r\n" ++ firstOpen ++ "\r\n"
  let beforeSecond := beforeFirst ++ "\tΠ A\r\n" ++ firstClose ++ "\r\n" ++ middle ++ "\n" ++
    secondOpen ++ "\n"
  let output ← expectOutput "both marker forms and multibyte offsets"
    (beforeSecond ++ "λ b\n" ++ secondClose)
    (blank prose "\r\n" ++ blank firstOpen "\r\n" ++ "\tΠ A\r\n" ++ blank firstClose "\r\n" ++
      blank middle ++ blank secondOpen ++ "λ b\n" ++ blank secondClose "")
  let piStart := beforeFirst.utf8ByteSize + 1
  let lambdaStart := beforeSecond.utf8ByteSize
  match lex output with
  | .ok [pi, a, lam, b] =>
    unless pi.span = ⟨piStart, piStart + 2⟩ && a.span = ⟨piStart + 3, piStart + 4⟩ &&
        lam.span = ⟨lambdaStart, lambdaStart + 2⟩ && b.span = ⟨lambdaStart + 3, lambdaStart + 4⟩ do
      throw (IO.userError "lexer did not report original Markdown byte offsets")
  | result => throw (IO.userError s!"expected four active tokens, got {repr result}")

  let ignored := ["````text", "```rzk option", "invalid ? code", "```", "~~~rzk",
    "more invalid code", "~~~", "````", "    ```rzk", "```Rzk", "?", "```", "~~~", "?", "~~~"]
  let ignoredText := String.join (ignored.map (· ++ "\n"))
  let ignoredMask := String.join (ignored.map (blank ·))
  let active := "  ```\trzk"
  let retained := "``\n~~~\n``` suffix\n```rzk\ncode\n"
  let close := "```\t"
  let tail := "tail\r"
  let _ ← expectOutput "inactive blocks hide examples and active blocks retain nonclosing lines"
    (ignoredText ++ active ++ "\n" ++ retained ++ close ++ "\n" ++ tail)
    (ignoredMask ++ blank active ++ retained ++ blank close ++ blank tail "")

  let _ ← expectOutput "empty active block" "~~~ rzk\n~~~\n" "       \n   \n"
  expectError "no active fence" "```text\n```rzk\n\n```\n".toUTF8 0 "no active rzk fence"
  expectError "case-sensitive tag" "~~~Rzk\n~~~".toUTF8 0 "no active rzk fence"
  expectError "explicit tag boundary" "~~~rzk-other\n~~~".toUTF8 0 "no active rzk fence"
  expectError "active tag options" "π\r\n  ~~~ rzk\t extra\n~~~".toUTF8 6 "unexpected options"
  expectError "unclosed active fence" "π\n  ````rzk\nvalid\n```\n~~~\n".toUTF8 5 "unclosed"
  expectError "unclosed unrelated fence" "```rzk\nvalid\n```\n ~~~text\n".toUTF8 18 "unclosed"
  let invalidPrefix := "```text\nλ"
  expectError "invalid UTF-8 in an inactive fence"
    (invalidPrefix.toUTF8 ++ ByteArray.mk #[0xff] ++ "\n```\n```rzk\nvalid\n```".toUTF8)
    invalidPrefix.utf8ByteSize "invalid UTF-8"

  let longLine := String.ofList (List.replicate (128 * 1024 + 1) 'x')
  let _ ← expectOutput "long prose and active lines"
    (longLine ++ "\n~~~rzk\n" ++ longLine ++ "\n~~~\n")
    (blank longLine ++ blank "~~~rzk" ++ longLine ++ "\n" ++ blank "~~~")
  IO.println "Literate source tests passed"
