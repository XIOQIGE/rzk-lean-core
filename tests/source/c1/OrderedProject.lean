import RzkSource.C1.CLI

open Lean (Json FromJson)
open RzkSource.C1 RzkSource.C1.OrderedProject

private def require (yes : Bool) (message : String) : IO Unit := do
  unless yes do throw (IO.userError message)

private def field (value : Json) (name : String) (α : Type) [FromJson α] : IO α :=
  IO.ofExcept <| value.getObjValAs? α name

private def readReport (cli : String) (dir : System.FilePath) : IO Json := do
  let result ← IO.Process.output {
    cmd := cli
    cwd := some dir
    args := #["--c1-project", "--report", "test.rzkp"]
  }
  require (result.exitCode == 0 && result.stderr.isEmpty)
    s!"native C1v1 report failed: {result.stderr}"
  IO.ofExcept <| Json.parse result.stdout

private def checkReport (report : Json) (revision selected : String) (firstActive : Nat) : IO Unit := do
  require ((← field report "revision" String) == revision) "report lost the original source bytes"
  let #[_, _, b, _, _] ← field report "files" (Array Json)
    | throw (IO.userError "expected five reported source files")
  let tokens ← field b "tokens" (Array Json)
  let some token := tokens[0]? | throw (IO.userError "expected an active version token")
  require ((← field token "text" String) == "C1v1" && (← field token "start" Nat) == firstActive &&
    (← field token "stop" Nat) == firstActive + 4) "wrong byte span after inactive UTF-8 prose"
  let rows ← field report "declarations" (List Json)
  let paths ← rows.mapM fun row => do
    let keys ← field row "dependencyPath" (List Json)
    keys.mapM fun key => field key "name" String
  require (paths == [["s"], ["s"], [selected, "s"], ["relay", selected, "s"]])
    "reference trace used an unused import or skipped an earlier dependency"
  let some last := rows.getLast? | throw (IO.userError "expected the final declaration")
  let assumption ← field last "sectionParameter" Json
  require ((← field assumption "name" String) == "s" &&
    (← field assumption "module" String) == "S.rzk") "missing explicit section assumption"
  let conversions ← field last "conversionAddresses" (List (List Nat))
  let proof ← field last "proofAddresses" (List (List Nat))
  require (conversions.contains [1] && conversions.contains [1, 0] &&
    conversions.all proof.contains) "missing current or inherited conversion occurrences"

private def checkRejections : IO Unit := do
  let failure : RzkSource.Project.Failure := ⟨"A.rzk", ⟨0, "test"⟩⟩
  let code (kind : RejectionKind) := (Rejection.mk failure kind).exitCode
  require (code .missingWrittenFamily == 3 && code (.checker .missingAnnotation) == 3 &&
    code (.checker .exhausted) == 4 && code (.checker .noComparison) == 1 && code .source == 1)
    "the native status classifier conflates distinct checker outcomes"

#print axioms check_sound

def main (args : List String) : IO Unit := do
  let [cli] := args | throw (IO.userError "expected the absolute path to installed rzk-check")
  checkRejections
  IO.FS.withTempDir fun dir => do
    let manifest := "S.rzk\r\nA.rzk\r\nB.rzk.md\r\nRelay.rzk\r\nEnd.rzk.md\r\n"
    let writeSource (path : String) (body : String) := IO.FS.writeFile (dir / path) body
    let signature := "C1v1\nsignature D P w shape i section s [j le i] : P (w j)\n"
    let a := "C1v1\nimport S\ndef a : P (w zero) := s [zero]\n"
    let fence := "π inactive\r\n```rzk\r\n"
    let b := fence ++ "C1v1\r\nimport S\r\nimport A\r\ndef b : P (w zero) := s [zero]\r\n```\r\n"
    let client := "```rzk\nC1v1\nimport S\nimport A\nimport B\nimport Relay\n" ++
      "def client : P (w meet zero i) := relay\n```\n"
    writeSource "test.rzkp" manifest
    writeSource "S.rzk" signature
    writeSource "A.rzk" a
    writeSource "B.rzk.md" b
    writeSource "End.rzk.md" client
    for selected in ["a", "b"] do
      let relay := s!"C1v1\nimport S\nimport A\nimport B\ndef relay : P (w zero) := {selected}\n"
      writeSource "Relay.rzk" relay
      let revision := String.join ([manifest, signature, a, b, relay, client].map RzkSource.Project.framed)
      checkReport (← readReport cli dir) revision selected fence.utf8ByteSize
  IO.println "Installed C1v1 report, dependency closure and status classifier passed"
