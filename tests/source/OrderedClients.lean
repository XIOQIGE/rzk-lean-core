import RzkSource.Functions.OrderedClients

/-!
Replay the two unchanged G0.16 clients and their three local ports at
[0]/3. The raw reference claims and full keys below record the bounded
[#699 BR-1 comparison](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/705#issuecomment-7704846099)
at entries nine and ten, with the [pinned source](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/03-equivalences.rzk.md#L12-L24).
The test reads repository fixtures. It needs no historical capture or
external parser. The historical keys are explicit selections for locally
verified port bodies.
-/

open RzkCore RzkCore.FullVerify RzkSource.Functions RzkSource.Functions.OrderedClients

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

private def checked (bytes : ByteArray) (v h : Nat) :
    IO (ProfileChecked .paths bytes v h) := do
  let .ok r := checkProfile .paths bytes v h
    | throw (IO.userError "local paths fixture failed checking")
  return r

private def source (file sectionName name : String) : DeclarationId :=
  ⟨"rzk-lang/sHoTT", "f3176d918c293faa42efbdda729963aba05bbf7e",
    "src/hott/" ++ file ++ ".rzk.md", [sectionName], name⟩

private def limits := RzkSource.limits 0 3
private def codeUniverse := Expr.univ (.var 0)
private def blank : Context := ⟨[], [], []⟩
private def emptyLedger : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[], []⟩⟩

private def varArrow (n : Nat) : Expr := .pi (.var n) (.var n)

private def closeClaim (ds : List Expr) (type body : Expr) : RzkSource.Claim :=
  ⟨ds.foldr Expr.pi type, ds.foldr Expr.lam body⟩

private def composition : RzkSource.Claim :=
  closeClaim [codeUniverse, codeUniverse, codeUniverse, varArrow 1, varArrow 3, .var 4] (.var 3)
    (.app (.var 2) (.app (.var 1) (.var 0)))

private def homotopy : RzkSource.Claim :=
  closeClaim [codeUniverse, codeUniverse, varArrow 1, varArrow 2] codeUniverse
    (.pi (.var 3) (.id (.var 3) (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))

private def identity : RzkSource.Claim := closeClaim [codeUniverse, .var 0] (.var 1) (.var 0)

private def historicalUses : Uses :=
  ⟨⟨⟨source "00-common" "basic-functions" "comp", [0], 3, []⟩, composition.typing⟩,
    ⟨⟨source "02-homotopies" "homotopies" "homotopy", [0], 3, []⟩, homotopy.typing⟩,
    ⟨⟨source "00-common" "basic-functions" "identity", [0], 3, []⟩, identity.typing⟩⟩

private def outerDomains := [codeUniverse, codeUniverse, varArrow 1]

-- In the sum family the indices of A, B, f and the section or
-- retraction are 3, 2, 1 and 0. The final β redex leaves one more
-- binder before the sum and uses that binder in the identity position.
private def condition (isSection : Bool) (shift : Nat) (identityFn : Expr) : Expr :=
  let A := Expr.var (3 + shift)
  let B := Expr.var (2 + shift)
  let f := Expr.var (1 + shift)
  let s := Expr.var 0
  let (X, args) := if isSection then (B, [B, A, B, f, s]) else (A, [A, B, A, s, f])
  let composite := args.foldl Expr.app composition.body
  .sigma (.pi (.var (1 + shift)) (.var (3 + shift)))
    ([X, X, composite, .app identityFn X].foldl Expr.app homotopy.body)

private def historicalClaim (isSection : Bool) : RzkSource.Claim :=
  closeClaim outerDomains codeUniverse (condition isSection 0 identity.body)

private def port (path : String) (expected : DeclarationUse) :
    IO (DeclarationSubmission FullVerify.Certificate) := do
  let bytes ← IO.FS.readBinFile path
  let p ← checked bytes 0 3
  require (decide (p.claim.typing = expected.expected)) s!"historical raw port mismatch in {path}"
  let i : DeclarationInstance :=
    ⟨expected.key.source, [], RzkSource.signature p.levels, RzkSource.bounded 0 3 p.claim.typing⟩
  require (decide (i.key = expected.key)) s!"historical key mismatch in {path}"
  return ⟨i, some ⟨p.bodyProof, []⟩⟩

private def succeeds (outcome : Except Error α) : IO α :=
  match outcome with
  | .ok x => pure x
  | .error e => throw (IO.userError (reprStr e))

private def rejects (outcome : Except Error α) (expected : Error) : Bool :=
  match outcome with
  | .ok _ => false
  | .error e => e == expected

private def checkLedgers (prior : List CheckedDeclaration) (uses : List DeclarationUse)
    (t : Target) (cert : Enclosing.Input) : IO Unit := do
  let typingLedger : DeclarationFootprint := ⟨⟨uses, []⟩, ⟨[], []⟩⟩
  let comparisonLedger : DeclarationFootprint := ⟨⟨[], []⟩, ⟨uses, []⟩⟩
  let fp := ContextReplay.footprint limits prior false
  require (decide (fp t.closed.typing cert.typingProof = some typingLedger ∧
    fp (t.closed.formation cert.level) cert.formationProof = some emptyLedger ∧
    fp t.leaf cert.request.typingProof = some typingLedger ∧
    fp t.comparison cert.request.comparisonProof = some comparisonLedger))
    "incorrect proof, formation, local typing or comparison ledger"

private def checkClient (path name : String) (isSection : Bool)
    (inputs : List (DeclarationSubmission FullVerify.Certificate))
    (prior : List CheckedDeclaration) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile path
  let client ← checked bytes 0 3
  let slots := ["A", "B", "f", "comp", "homotopy", "identity"]
  require (client.decl.name.text == name &&
    client.decl.domains.map (·.name.text) == slots && client.decl.binders.map (·.name.text) == slots)
    "the original written annotations changed"
  require (decide (ContextReplay.footprint limits [] false client.claim.typing client.bodyProof =
    some emptyLedger)) "the original open client must check without imports"
  let uses := historicalUses
  let (t, cert) ← succeeds (OrderedClients.run client inputs uses uses)
  let expected := historicalClaim isSection
  let outer := outerDomains.foldl Context.withTerm blank
  let body := condition isSection 0 identity.body
  let redex := Expr.app (.lam identity.type (condition isSection 1 (.var 1))) identity.body
  let level := Level.succ (.var 0)
  require (decide (t.closed = expected ∧ t.outerDomains = outerDomains ∧
    t.leaf = .hasType outer body codeUniverse ∧ t.comparison = .termEq outer redex body codeUniverse ∧
    cert.claim = expected.typing ∧ cert.level = level))
    "closed historical judgment or final local judgment differs"
  checkLedgers prior [uses.first, uses.second, uses.third] t cert
  IO.println s!"{name}: BR-1 closed judgment and both ordered ledgers passed at [0]/3"
  return bytes

def main : IO Unit := do
  let uses := historicalUses
  let comp ← port "tests/source/finality/comp.rzk" uses.first
  let hom ← port "tests/source/finality/homotopy.rzk" uses.second
  let ident ← port "tests/source/identity.rzk" uses.third
  let inputs := [comp, ident, hom]
  let some prior := FullVerify.run [] inputs | throw (IO.userError "failed verifying the prefix")
  require (prior.all (fun d => d.footprint = emptyLedger && d.reportedAssumptions.isEmpty))
    "the port prefix must have no dependencies or assumptions"
  let sectionPath := "tests/source/finality/has-section-open.rzk"
  let sectionBytes ← checkClient sectionPath "hasSectionOpen" true inputs prior
  let _ ← checkClient "tests/source/finality/has-retraction-open.rzk" "hasRetractionOpen" false inputs prior

  let client ← checked sectionBytes 0 3
  let aliasSource := {ident.declaration.source with name := "identity-alias"}
  let aliasPort := {ident with declaration := {ident.declaration with source := aliasSource}}
  let extended := inputs ++ [aliasPort]
  let alias := {uses.third with key := aliasPort.declaration.key}
  let aliasUses := {uses with third := alias}
  let some aliasPrior := FullVerify.run [] extended | throw (IO.userError "alias failed verification")
  require (decide (alias.expected = uses.third.expected ∧ alias.key ≠ uses.third.key))
    "the alias must have the same judgment and a different full key"
  let (t, cert) ← succeeds (OrderedClients.run client extended aliasUses aliasUses)
  require (decide (t.closed = historicalClaim true)) "alias changed the raw typing judgment"
  checkLedgers aliasPrior [uses.first, uses.second, alias] t cert
  require (rejects (OrderedClients.run client extended aliasUses uses) .replayRejected)
    "same-judgment alias passed against the original expected ledger"

  let reversed : Uses := ⟨uses.third, uses.second, uses.first⟩
  require (rejects (OrderedClients.run client inputs uses reversed) .slotMismatch)
    "reversed expected slots were accepted"
  require (rejects (OrderedClients.run client [comp, hom] uses uses) .replayRejected &&
    rejects (OrderedClients.run client [comp, {ident with certificate := none}, hom] uses uses)
      .historyRejected) "missing or unverified prefix entry was accepted"
  let differentBound ← checked sectionBytes 0 4
  require (rejects (OrderedClients.run differentBound inputs uses uses) .replayRejected)
    "history at another height was accepted"

  let some sourceText := String.fromUTF8? sectionBytes | throw (IO.userError "invalid source fixture")
  let sourcePrefix := (sourceText.splitOn "\n    [Σ").head!
  let changeResult := (sourcePrefix.replace ", U i\n  :=" ", Π(z:A),B\n  :=") ++ " f\n"
  let changedResult ← checked changeResult.toUTF8 0 3
  require (rejects (OrderedClients.run changedResult inputs uses uses) .unsupportedTelescope)
    "a non-universe result was accepted in this fragment"
  let changeSlot :=
    sourcePrefix.replace "identity:Π(X:U i),Π(x:X),X" "identity:Π(X:U i),Π(x:X),Π(y:X),X" ++
    "\n    [Σ (s:[Π (y:B), A]), ((((homotopy B) B) (((((comp B) A) B) f) s)) (((((comp B) A) B) f) s))]\n"
  let changedSlot ← checked changeSlot.toUTF8 0 3
  require (rejects (OrderedClients.run changedSlot inputs uses uses) .slotMismatch)
    "the altered original slot was accepted against the historical domain"
  let repeatedSource := "def repeatOpen [i] :\n" ++
    "  Π (A:U i) (one:Π(X:U i),Π(x:X),X) (two:Π(X:U i),Π(x:X),X) (three:Π(X:U i),Π(x:X),X), U i\n" ++
    "  := λ (A:U i) (one:Π(X:U i),Π(x:X),X) (two:Π(X:U i),Π(x:X),X) (three:Π(X:U i),Π(x:X),X),\n" ++
    "    [Π (x:A), A]\n"
  let repeatedClient ← checked repeatedSource.toUTF8 0 3
  let repeated : Uses := ⟨uses.third, uses.third, alias⟩
  let (r, rc) ← succeeds (OrderedClients.run repeatedClient extended repeated repeated)
  checkLedgers aliasPrior [uses.third, uses.third, alias] r rc
  let reversedRepeated : Uses := ⟨alias, uses.third, uses.third⟩
  require (rejects (OrderedClients.run repeatedClient extended repeated reversedRepeated) .replayRejected)
    "reversed same-judgment uses passed the ledger check"
  IO.println "Alias, reversed order, repeated uses, bounds, prefix and altered source controls passed"
