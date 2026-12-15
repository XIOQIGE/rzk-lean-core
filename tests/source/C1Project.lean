import RzkSource.C1

open RzkSource RzkSource.C1
open RzkCore (DeclarationKey)
open RzkCore.SourceFiles (FileKey)
open RzkCore.C1
open RzkCore.C1.Judgment (CheckedTyping)
open RzkCore.C1.Verify (verifyTyping)

example {contents payloads p} (pass : process contents payloads = .ok p) :
    Corresponds contents payloads p ∧
      CheckedTyping (context p.signature.bound.point)
        (application p.signature.bound.point p.client.result.actual)
        (fiber p.client.decl.expected.point) :=
  process_sound pass

private def manifestText := "Base.rzk\r\nEarly.rzk\nLater.rzk\r\nClient.rzk.md\n"
private def base := "C1v1\nsignature D P w shape i section s [j le i] : P (w j)\n"
private def early := "C1v1\nimport Base\ndef earlier : P (w zero) := s [zero]\n"
private def later := "C1v1\nimport Base\nimport Early\ndef later : P (w i) := s [i]\n"
private def client :=
  "C1v1\r\nimport Base\r\nimport Early\r\nimport Later\r\ndef result : P (w meet zero i) := earlier\r\n"

private def document (prose body : String) :=
  prose ++ "\r\n```rzk\r\n" ++ body ++ "```\r\n"

private def plainFiles : List (String × ByteArray) :=
  [("Base.rzk", base.toUTF8), ("Early.rzk", early.toUTF8), ("Later.rzk", later.toUTF8)]

private def files (doc : String) : List (String × ByteArray) :=
  plainFiles ++ [("Client.rzk.md", doc.toUTF8)]

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def run (doc : String) : IO ProjectResult :=
  match process manifestText.toUTF8 (files doc) with
  | .ok result => pure result
  | .error e => throw (IO.userError s!"{e.path}: {repr e.diagnostic}")

private def reject (contents : ByteArray) (payloads : List (String × ByteArray))
    (path message : String) : IO Unit :=
  match process contents payloads with
  | .ok _ => throw (IO.userError s!"accepted a project expected to fail with '{message}'")
  | .error e =>
    require (e.path == path && e.diagnostic.message.contains message)
      s!"expected '{message}' in {path}, got {e.path}: {repr e.diagnostic}"

private def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

private def revision (doc : String) : String :=
  String.join ([manifestText, base, early, later, doc].map Project.framed)

private def declarationKey (rev path name : String) : DeclarationKey :=
  ⟨⟨"local/C1v1", rev, path, [], name⟩, [], 1, []⟩

private def addressesBelow (report : Footprint.Report) (root : Footprint.Address) :
    List Footprint.Address :=
  report.nodes.filterMap fun node =>
    if root.isPrefixOf node.address then some (node.address.drop root.length) else none

private def checkAccepted (prose doc : String) (result : ProjectResult) : IO Unit := do
  let [first, recent] := result.prior | throw (IO.userError "expected two checked definitions")
  let imported := result.client
  require (decide (result.signature = ⟨"i", "s", "j", .atom .free⟩))
    "the shape, section and tuple binder signature changed"
  let rev := revision doc
  let key (path raw active : String) : FileKey := ⟨"local/C1v1", rev, path, path, raw, active⟩
  let active := spaces prose.utf8ByteSize ++ "\r\n      \r\n" ++ client ++ "   \r\n"
  require (decide (result.files.map ModuleFile.key =
    [key "Base.rzk" base base, key "Early.rzk" early early, key "Later.rzk" later later,
     key "Client.rzk.md" doc active])) "full ordered file keys differ"
  let parameter := declarationKey rev "Base.rzk" "s"
  let selected := declarationKey rev "Early.rzk" "earlier"
  require (decide (parameterKey result.base result.signature = parameter ∧
    first.key = selected ∧ first.result.dependency = parameter ∧
    recent.key = declarationKey rev "Later.rzk" "later" ∧ recent.result.dependency = parameter ∧
    imported.key = declarationKey rev "Client.rzk.md" "result" ∧
    imported.result.dependency = selected))
    "the imported name did not select the exact older declaration key"
  require (decide (imported.decl.body = .reference "earlier" ∧
    first.decl.expected = .atom .zero ∧ recent.result.actual = .coord 0 ∧
    imported.result.actual = .zero ∧ imported.decl.expected = .meet .zero .free))
    "the alias did not retain the earlier term and its own written fiber"
  let evidence := imported.result.evidence
  let report := evidence.report
  require ((verifyTyping evidence.forest).isSome && report.standingRoots.contains [0] &&
    report.targetLevel == 0 && report.reserve == 1)
    "the public forest or its level report changed"
  let priorTyping := addressesBelow first.result.evidence.report [1]
  let comparesWrittenFibers := report.nodes.any fun
    | ⟨[1, 1, 2], _, _, .lineEq (r := r) (s := s)⟩ =>
      match r, s with
      | .zero, .meet .zero (.coord i) => i.val == 0
      | _, _ => false
    | _ => false
  require (!priorTyping.isEmpty && addressesBelow report [1, 0] == priorTyping &&
    comparesWrittenFibers &&
    report.nodes.any (fun node => node.address == [1, 2]))
    "the report is missing the earlier typing, family comparison or new formation premise"

private def checkMixedLayout : IO Unit := do
  let manifest := "Base.rzk\r\nMiddle.rzk.md\r\nClient.rzk\r\n"
  let fence := "説明 π\r\n```text\r\nC1v2 import Bogus\r\n```\r\n```rzk\r\n"
  let head := "C1v1\r\nimport Base\r\ndef atShape : P (w i) := "
  let middle := fence ++ head ++ "s [i]\r\n```\r\n"
  let client := "C1v1\nimport Base\nimport Middle\ndef result : P (w join i zero) := atShape\n"
  let payloads (source : String) : List (String × ByteArray) :=
    [("Base.rzk", base.toUTF8), ("Middle.rzk.md", source.toUTF8), ("Client.rzk", client.toUTF8)]
  let .ok p := process manifest.toUTF8 (payloads middle)
    | throw (IO.userError "expected an interior literate module and a plain client")
  let [_, module, _] := p.files
    | throw (IO.userError "manifest did not retain the three file entries")
  require (module.path == "Middle.rzk.md" && module.key.digest == middle)
    "the read did not retain the original interior literate source bytes"
  require (module.tokens.head?.any (fun t => t.text == "C1v1" && t.span.start == fence.utf8ByteSize))
    "inactive fences shifted the first active token from its raw UTF-8 offset"
  require (p.client.result.dependency.source.modulePath == "Middle.rzk.md")
    "the plain client did not use the checked interior literate definition"
  let bad := fence ++ head ++ "@\r\n```\r\n"
  match process manifest.toUTF8 (payloads bad) with
  | .ok _ => throw (IO.userError "accepted an invalid token in the interior literate source")
  | .error e =>
    require (e.path == "Middle.rzk.md" && e.diagnostic.offset == (fence ++ head).utf8ByteSize)
      s!"unexpected location for the interior invalid token: {e.path}: {repr e.diagnostic}"

#print axioms manifest_sound
#print axioms readFiles_sound

def main : IO Unit := do
  checkMixedLayout
  let prose := "Inactive π"
  let doc := document prose client
  let result ← run doc
  checkAccepted prose doc result
  let edited := document "Inactive σ" client
  let changed ← run edited
  require (changed.client.file.key.codeDigest == result.client.file.key.codeDigest &&
    changed.client.file.key.digest == edited &&
    changed.base.key.revision == revision edited &&
    changed.base.key.revision != result.base.key.revision)
    "an inactive prose edit must update the shared revision and retain the selected code"

  -- Keep the written tuple and the matching result fiber fixed.
  -- Changing just the section bound from one to i removes admission.
  let tiny := "Base.rzk\nClient.rzk.md\n".toUTF8
  let useOne := document prose "C1v1 import Base def endpoint : P (w one) := s [one]\n"
  let project (signature : String) :=
    [("Base.rzk", signature.toUTF8), ("Client.rzk.md", useOne.toUTF8)]
  let .ok endpoint := process tiny (project (base.replace "j le i" "j le one"))
    | throw (IO.userError "expected the right endpoint under the constant bound")
  require (endpoint.client.result.evidence.report.nodes.any fun node => node.address == [1, 0])
    "missing checked evaluation at one"
  reject tiny (project base) "Client.rzk.md" "argument outside section domain"

  let contents := manifestText.toUTF8
  let payloads := files doc
  reject contents payloads.reverse "<manifest>" "payload paths must match"
  reject (contents ++ ⟨#[255]⟩) payloads "<manifest>" "invalid UTF-8"
  reject contents (plainFiles ++ [("Client.rzk.md", doc.toUTF8 ++ ⟨#[255]⟩)])
    "Client.rzk.md" "invalid UTF-8"
  reject contents (files (document prose (client.replace "C1v1" "C1v2")))
    "Client.rzk.md" "expected C1v1"
  reject contents (files (document prose (client.replace "import Early\r\nimport Later"
    "import Later\r\nimport Early"))) "Client.rzk.md" "earlier imports in manifest order"
  reject contents (files (document prose (client.replace ":= earlier" ":= later")))
    "Client.rzk.md" "no comparison for the expected fiber"
  IO.println "C1 project source, ordered imports, public proof footprint and rejection checks passed"
