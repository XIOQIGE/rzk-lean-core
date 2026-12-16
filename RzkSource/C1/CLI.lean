import RzkSource.C1.OrderedProjectProof
import Lean.Data.Json

/-! Serialization of the checked C1v1 project and its occurrence ledger. -/

namespace RzkSource.C1.OrderedProject

open Lean (Json toJson)
open RzkCore (DeclarationKey)

-- The full source revision and repository are shared by every key in the
-- report. C1v1 declarations have no ordinary schema arguments.
private def keyJson (key : DeclarationKey) : Json :=
  Json.mkObj [
    ("module", toJson key.source.modulePath), ("sectionPath", toJson key.source.sectionPath),
    ("name", toJson key.source.name), ("levelValues", toJson key.levelValues),
    ("reserve", toJson key.height)]

private def tokenJson (token : Token) : Json :=
  Json.mkObj [
    ("text", toJson token.text), ("start", toJson token.span.start),
    ("stop", toJson token.span.stop)]

private def fileJson (file : ModuleFile) : Json :=
  Json.mkObj [("path", toJson file.path), ("tokens", toJson (file.tokens.map tokenJson))]

private def originJson : RzkCore.C1.Footprint.DeclarationOrigin → Json
  | .root address position => Json.mkObj [
      ("rootAddress", toJson address), ("position", toJson position)]
  | .observer address => Json.mkObj [("observerAddress", toJson address)]

private def conversionAddress : RzkCore.C1.Footprint.Occurrence →
    Option RzkCore.C1.Footprint.Address
  | ⟨address, _, _, .convert⟩ => some address
  | _ => none

private def rowJson (row : RowLedger) : Json :=
  let footprint := row.footprint
  Json.mkObj [
    ("key", keyJson row.key),
    ("dependencyPath", toJson (row.dependencies.keys.map keyJson)),
    ("sectionParameter", keyJson row.dependencies.assumption),
    ("proofAddresses", toJson (footprint.nodes.map (·.address))),
    ("conversionAddresses", toJson (footprint.nodes.filterMap conversionAddress)),
    ("proofSupport", toJson (footprint.proofSupport.map originJson)),
    ("openSupport", toJson (footprint.openSupport.map originJson)),
    ("targetLevels", toJson footprint.targetLevels), ("proofLevels", toJson footprint.proofLevels),
    ("treeHeight", toJson footprint.treeHeight)]

/-- Structured report for the same successful project returned by `check`.
Proof addresses refer to the retained, replayed forests on its entries. -/
def reportJson (project : ProjectResult) : Json :=
  Json.mkObj [
    ("format", "C1v1"),
    ("repository", toJson project.base.key.owner),
    ("revision", toJson project.base.key.revision),
    ("shape", toJson project.signature.shape),
    ("files", toJson (project.files.map fileJson)),
    ("sectionParameter", keyJson (parameterKey project.base project.signature)),
    ("declarations", toJson ((ledger project).map rowJson))]

end RzkSource.C1.OrderedProject
