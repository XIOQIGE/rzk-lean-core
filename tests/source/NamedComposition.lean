import RzkSource.Functions.EnclosingInput
import RzkSource.Functions.NamedComposition

/-!
Replay the [original G0.16 `hasSectionOpen` fixture](https://github.com/higher-category-formalization/rzk-lean-core/blob/c0d6a200b5bd820f6cdb44ac4c83e38c7d107c18/tests/source/finality/has-section-open.rzk#L1-L10)
and the three local ports at the same Core revision.
[Section and retraction](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/hott/03-equivalences.rzk.md#L12-L24),
[`comp` and `id`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/hott/00-common.rzk.md#L50-L75),
and [`homotopy`](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/hott/02-homotopies.rzk.md#L11-L22)
come from the same pinned rzk-shott revision.

The full [#699 section and retraction judgments](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/705#issuecomment-7704846099) with both historical ledgers
`[comp, homotopy, identity]` remain the open comparison target. Successive
last-binder discharge would visit `[identity, homotopy, comp]`. Resolving all
three choices from actual import bytes in the historical replay order, the
finality root with explicit FunExt, and concrete model validity remain open.
This test assumes faithful file reads and Lean execution.
-/

open RzkCore RzkCore.FullVerify RzkSource.Functions RzkSource.Synthesis

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

private def checked (path : String) : IO (Σ bytes, ProfileChecked .paths bytes 0 3) := do
  let bytes ← IO.FS.readBinFile path
  let .ok r := checkProfile .paths bytes 0 3 | throw (IO.userError s!"failed checking {path}")
  return ⟨bytes, r⟩

private def sourceId (path name : String) : DeclarationId :=
  ⟨"higher-category-formalization/rzk-lean-core", "c0d6a200b5bd820f6cdb44ac4c83e38c7d107c18",
    path, [], name⟩

private def submission {bytes} (path : String) (r : ProfileChecked .paths bytes 0 3) :
    DeclarationSubmission FullVerify.Certificate :=
  ⟨⟨sourceId path r.decl.name.text, [], RzkSource.signature r.levels,
    RzkSource.bounded 0 3 r.claim.typing⟩, some ⟨r.bodyProof, []⟩⟩

private def useOf (input : DeclarationSubmission FullVerify.Certificate) : DeclarationUse :=
  ⟨input.declaration.key, input.declaration.instanceData.judgment⟩

private def blank : Context := ⟨[], [], []⟩
private def limits := RzkSource.limits 0 3
private def i := Level.var 0
private def U := Expr.univ i
private def emptyLedger : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[], []⟩⟩

-- Peel the retained slots from the checked source syntax, preserving
-- the original annotations in both telescopes.
private def peel : Nat → RzkSource.Claim → Option (List Expr × RzkSource.Claim)
  | 0, c => some ([], c)
  | n + 1, ⟨.pi D C, .lam A t⟩ => do
    guard (decide (D = A))
    let (ds, leaf) ← peel n ⟨C, t⟩
    return (D :: ds, leaf)
  | _ + 1, _ => none

private def checkResidual (sectionFile comp hom ident : RzkSource.Claim)
    (first : Enclosing.Input) (r : NamedSubstitution.Request) (prior : List CheckedDeclaration)
    (proofLedger : DeclarationFootprint) : IO Unit := do
  let some (ds, ⟨.pi H (.pi I C), .lam H' (.lam I' t)⟩) := peel 4 sectionFile
    | throw (IO.userError "expected two final binders in the original section claim")
  require (decide (ds = [U, U, .pi (.var 1) (.var 1), comp.type] ∧ H = H' ∧ I = I' ∧
    H = hom.type ∧ I = ident.type ∧ C = U)) "the checked ports differ from the written domains"
  let replaceSlots : TermSubst
    | 0 => ident.body
    | 1 => hom.body
    | n + 2 => .var n
  let expectedType := C.substTerm [] replaceSlots
  let expectedBody := t.substTerm [] replaceSlots
  let ctx := ds.foldl Context.withTerm blank
  let B := Expr.var 3
  let A := Expr.var 4
  let composite := [B, A, B, .var 2, .var 0].foldl Expr.app (.var 1)
  let family := [B, B, composite, .app ident.body B].foldl Expr.app hom.body
  require (decide (expectedType = U ∧ expectedBody = .sigma (.pi (.var 2) (.var 4)) family))
    "incorrect section condition after substituting the two exact slots"
  let firstCodomain := C.substTerm [] (.single ident.body)
  let firstBody := t.substTerm [] (.single ident.body)
  let beta := Judgment.termEq ctx (.app (.lam H firstBody) hom.body) expectedBody expectedType
  let closed := Judgment.hasType blank (ds.foldr Expr.lam expectedBody) (ds.foldr Expr.pi expectedType)
  let residual : Enclosing.Input :=
    ⟨first.frames.dropLast, r, i.succ, core (.universe i) [r.contextProof]⟩
  require (decide (r.typing = .hasType ctx expectedBody expectedType ∧ r.comparison = beta ∧
    r.codomain = firstCodomain ∧ residual.claim = closed)) "wrong residual typing or typed Π-β claim"
  require (decide (ContextReplay.footprint limits prior false closed residual.typingProof =
    some proofLedger)) "the full residual claim did not replay with the exact proof uses"

-- In this valid identity formation child, the two endpoints independently
-- consult the same verified entry. Encoding preserves both visits.
private def checkDuplicates {bytes} (ident : ProfileChecked .paths bytes 0 3)
    (u : DeclarationUse) (prior : List CheckedDeclaration) : IO Unit := do
  let A := ident.claim.type
  let a := ident.claim.body
  let point := Proof.ref (.earlier u)
  let code := Expr.id A a a
  let form := core (.id A a a ident.level) [ident.typeProof, point, point]
  let tree := core (.encode code ident.level) [form]
  let goal := Judgment.hasType blank code (.univ ident.level)
  let deps : DeclarationDependencies := ⟨[u, u], []⟩
  for (inConversion, ledger) in [(false, ⟨deps, ⟨[], []⟩⟩), (true, ⟨⟨[], []⟩, deps⟩)] do
    require (decide (ContextReplay.footprint limits prior inConversion goal tree = some ledger ∧
      (replay limits prior inConversion goal tree).map Result.footprint = some ledger))
      "valid child failed to report repeated references in replay order"

open NamedComposition in
def main : IO Unit := do
  let compPath := "tests/source/finality/comp.rzk"
  let homPath := "tests/source/finality/homotopy.rzk"
  let idPath := "tests/source/identity.rzk"
  let sectionPath := "tests/source/finality/has-section-open.rzk"
  let ⟨_, comp⟩ ← checked compPath
  let ⟨_, hom⟩ ← checked homPath
  let ⟨_, ident⟩ ← checked idPath
  let ⟨_, sectionFile⟩ ← checked sectionPath
  let slots := ["A", "B", "f", "comp", "homotopy", "identity"]
  require (sectionFile.decl.name.text == "hasSectionOpen" &&
    (sectionFile.decl.domains.map (·.name.text)) == slots &&
    (sectionFile.decl.binders.map (·.name.text)) == slots)
    "the original section telescope changed"
  let compInput := submission compPath comp
  let homInput := submission homPath hom
  let idInput := submission idPath ident
  let inputs := [compInput, homInput, idInput]
  let some prior := FullVerify.run [] inputs | throw (IO.userError "failed verifying earlier ports")
  require (decide (prior.map CheckedDeclaration.key = [useOf idInput, useOf homInput, useOf compInput].map
    (·.key) ∧ prior.all (fun d => d.footprint = emptyLedger && d.reportedAssumptions.isEmpty) = true))
    "wrong verified prefix or an external assumption"
  require (decide (ContextReplay.footprint limits [] false sectionFile.claim.typing sectionFile.bodyProof =
    some emptyLedger)) "the checked local section should use no earlier declarations"
  let residualId := sourceId sectionPath "hasSectionOpenAfterIdentity"
  let .ok (d, first) := Enclosing.prepare sectionFile idInput.declaration residualId
    | throw (IO.userError "failed preparing the final identity slot")
  require (Enclosing.check prior d first) "the first discharge failed its singleton check"

  -- These expectations are read from the independently checked port
  -- submissions and never computed from either discharge certificate.
  let uses : ExpectedUses := ⟨useOf idInput, useOf homInput⟩
  let proofLedger : DeclarationFootprint := ⟨⟨[uses.first, uses.second], []⟩, ⟨[], []⟩⟩
  let convLedger : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[uses.first, uses.second], []⟩⟩
  let some r := compose first (useOf homInput) | throw (IO.userError "failed preparing homotopy slot")
  -- The cache has a proved agreement theorem with FullVerify replay.
  let actual (prior : List CheckedDeclaration) (r : NamedSubstitution.Request)
      (p c : DeclarationFootprint) :=
    decide (ContextReplay.footprint limits prior false r.typing r.typingProof = some p ∧
      ContextReplay.footprint limits prior false r.comparison r.comparisonProof = some c)
  require (run [0] 3 inputs first (useOf homInput) uses && actual prior r proofLedger convLedger)
    "second discharge failed or lost the ordered proof or conversion uses"
  checkResidual sectionFile.claim comp.claim hom.claim ident.claim first r prior proofLedger

  let aliasInput := {idInput with declaration :=
    {idInput.declaration with source := sourceId idPath "idAlias"}}
  let alias := useOf aliasInput
  let extended := inputs ++ [aliasInput]
  let some aliasPrior := FullVerify.run [] extended | throw (IO.userError "alias failed verification")
  require (decide (alias.expected = uses.first.expected ∧ alias.key ≠ uses.first.key))
    "the alias must have the same judgment under a distinct full key"
  let aliasFirst := {first with request := {first.request with key := alias.key}}
  let some aliasR := compose aliasFirst (useOf homInput)
    | throw (IO.userError "failed constructing same-judgment alias candidate")
  let aliasUses : ExpectedUses := ⟨alias, uses.second⟩
  require (decide (aliasR.typing = r.typing ∧ aliasR.comparison = r.comparison) &&
    actual aliasPrior aliasR aliasUses.typingLedger aliasUses.comparisonLedger &&
    check [0] 3 aliasPrior first (useOf homInput) uses &&
    check [0] 3 aliasPrior aliasFirst (useOf homInput) aliasUses)
    "the alias control changed a judgment or failed a valid replay"
  require (!checkTyping limits aliasPrior aliasR uses && !checkComparison limits aliasPrior aliasR uses &&
    !run [0] 3 extended aliasFirst (useOf homInput) uses) "the alias passed against the original uses"

  let reversed : ExpectedUses := ⟨uses.second, uses.first⟩
  require (!checkTyping limits prior r reversed && !checkComparison limits prior r reversed &&
    !run [0] 3 inputs first (useOf homInput) reversed) "the reversed order was accepted"
  let stale : ExpectedUses := ⟨{uses.first with expected := uses.second.expected}, uses.second⟩
  require (!run [0] 3 inputs first (useOf homInput) stale &&
    !run [1] 3 inputs first (useOf homInput) uses && !run [0] 4 inputs first (useOf homInput) uses &&
    !run [0] 3 [compInput, homInput] first (useOf homInput) uses &&
    !run [0] 3 [compInput, homInput, {idInput with certificate := none}] first (useOf homInput) uses)
    "accepted a wrong expected judgment, bounds, or unverified prefix"
  checkDuplicates ident uses.first prior
  IO.println "Section composition passed at [0]/3 with exact [identity, homotopy] ledgers"
  IO.println "Alias, reversed order, stale judgment, bounds, prefix and duplicate-use controls passed"
