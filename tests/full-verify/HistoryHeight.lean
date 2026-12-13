import RzkCore.ClosureInventory

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.HistoryHeight

namespace HistoryHeightTests

private def Γ : Context := ⟨[], [], []⟩
private def one := Level.succ .zero
private def higherLevel := Level.succ (.succ (.var 0))
private def U₀ := Expr.univ .zero
private def coercion := Expr.lam U₀ (.var 0)
private def goal := Judgment.hasType Γ (.coerce coercion U₀ .unitType) U₀

private def core (r : Verify.Rule) (ps : List Proof := []) := Proof.node (.core r) ps
private def formUniverse := core (.universe .zero) [core .base]
private def argumentProof := core (.encode .unitType .zero) [.node .unitType [core .base]]
private def comparisonProof (l : Level) :=
  core (.conversion (.typeLift U₀ U₀ one l))
    [core (.conversion (.typeRefl U₀ one)) [formUniverse]]

private def decl (name : String) (j : Judgment) (height : Nat)
    (levels : List Level := []) (values : List Nat := [0]) : DeclarationInstance :=
  ⟨⟨"local", "universe-height", "tests/full-verify/HistoryHeight.lean", [], name⟩, [],
    ⟨values.length, [], levels, []⟩, ⟨values, height, [], j⟩⟩

private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩

private def argument (height : Nat) := decl "argument" (.hasType Γ .unitType U₀) height
private def comparison (height : Nat) (l : Level) (values : List Nat := [0]) :=
  decl "comparison" (.typeEq Γ U₀ U₀ l) height [] values
private def client (height : Nat) := decl "client" goal height [one]

-- The same source and judgment at a different assignment evaluate to level five.
private def unrelated := comparison 6 higherLevel [3]

-- The comparison supplies the subtyping witness. Codomain formation and the
-- argument are separate premises, and the argument belongs to the proof ledger.
private def cast (height : Nat) (l : Level) (eq : Proof) :=
  submit (client height) (.node (.coerce U₀ U₀ coercion .unitType one)
    [.node (.subConv U₀ U₀ l) [eq], formUniverse, ref (argument height)])

private def earlier (height : Nat) (l : Level) :=
  [submit (argument height) argumentProof, submit (comparison height l) (comparisonProof l),
    submit unrelated (comparisonProof higherLevel)]
private def imported (height : Nat) (l : Level) :=
  earlier height l ++ [cast height l (ref (comparison height l))]

private def report {α : Type} (inputs : List (DeclarationSubmission Certificate))
    (f : List CheckedDeclaration → CheckedDeclaration → α) : Option α := do
  let ds ← run [] inputs
  let d ← ds.head?
  return f ds d

private def heights (ds : List CheckedDeclaration) (d : CheckedDeclaration) :=
  (localHeight d, required ds d, recorded ds d)
private def selectedKeys (ds : List CheckedDeclaration) (d : CheckedDeclaration) :=
  (selected ds d).map CheckedDeclaration.key

#guard report (imported 3 higherLevel) (fun _ d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations)) =
  some ([useOf (argument 3)], [useOf (comparison 3 higherLevel)])
#guard report (imported 3 higherLevel) (fun _ d => d.dependencyClosure) =
  some [(argument 3).key, (comparison 3 higherLevel).key]
#guard report (imported 3 higherLevel) selectedKeys =
  some [(client 3).key, (comparison 3 higherLevel).key, (argument 3).key]
#guard report (imported 3 higherLevel) (fun ds _ => ds.map fun d => (d.key, localHeight d)) =
  some [((client 3).key, 2), (unrelated.key, 6), ((comparison 3 higherLevel).key, 3),
    ((argument 3).key, 1)]
#guard report (imported 3 higherLevel) heights = some (2, 3, 3)

-- A further proof-only use of the client still needs the higher comparison.
private def downstream := decl "downstream" goal 3 [one]
private def downstreamInputs := imported 3 higherLevel ++ [submit downstream (ref (client 3))]
#guard report downstreamInputs (fun _ d => d.footprint.declarations) = some [useOf (client 3)]
#guard report downstreamInputs selectedKeys =
  some [downstream.key, (client 3).key, (comparison 3 higherLevel).key, (argument 3).key]
#guard report downstreamInputs heights = some (2, 3, 3)

-- Height two fits the same import structure at the lower comparison level.
#guard report (imported 2 one) heights = some (2, 2, 2)
#guard (run [] (imported 2 higherLevel)).isNone

-- Changing the use to the unrelated key preserves the expected judgment.
#guard (run [] (earlier 3 higherLevel ++ [cast 3 higherLevel (ref unrelated)])).isNone
private def wrongHeight : DeclarationUse :=
  let u := useOf (comparison 3 higherLevel)
  {u with key := {u.key with height := 2}}
#guard (run [] (earlier 3 higherLevel ++ [cast 3 higherLevel (.ref (.earlier wrongHeight))])).isNone

-- With the comparison inlined, the level two step is absent from every
-- selected declaration inventory. The certificate still checks it.
private def inlined (height : Nat) (l : Level) :=
  [submit (argument height) argumentProof, cast height l (comparisonProof l)]
#guard report (inlined 3 higherLevel) (fun _ d => d.footprint.conversionDeps.declarations) = some []
#guard report (inlined 3 higherLevel) selectedKeys = some [(client 3).key, (argument 3).key]
#guard report (inlined 3 higherLevel) heights = some (2, 2, 3)
#guard report (inlined 2 one) heights = some (2, 2, 2)
#guard (run [] (inlined 2 higherLevel)).isNone

private def closureRoot (height : Nat) := decl "closure-root" goal height [one]
private def closureInputs (height : Nat) (l : Level) :=
  inlined height l ++ [submit unrelated (comparisonProof higherLevel),
    submit (closureRoot height) (ref (client height))]

private def closureReport {α : Type} (inputs : List (DeclarationSubmission Certificate))
    (f : List ClosureInventory.Row → ClosureInventory.Row → α)
    (allowed : List ExternalAssumption := []) : Option α := do
  let rows ← ClosureInventory.audit allowed inputs
  let root ← rows.head?
  return f rows root

private def rowHeight (row : ClosureInventory.Row) : Nat :=
  requiredUniverseHeight row.entry.declaration.instanceData.limits.valuation row.levels

private def closureKeys (rows : List ClosureInventory.Row) (root : ClosureInventory.Row) :=
  (ClosureInventory.selected rows root).map fun row => row.entry.key

private def closureHeights (rows : List ClosureInventory.Row) (root : ClosureInventory.Row) :=
  let entries := rows.map (·.entry)
  (required entries root.entry, ClosureInventory.height rows root, recorded entries root.entry)

-- The imported proof contains the higher conversion. The root's only visit
-- is its own low judgment. The unrelated row is evaluated at its own assignment.
#guard closureReport (closureInputs 3 higherLevel) (fun _ root => root.report.visits) =
  some [⟨goal, false⟩]
#guard closureReport (closureInputs 3 higherLevel) (fun rows _ =>
    rows.map fun row => (row.entry.key, rowHeight row)) =
  some [((closureRoot 3).key, 2), (unrelated.key, 6), ((client 3).key, 3),
    ((argument 3).key, 1)]
#guard closureReport (closureInputs 3 higherLevel) closureKeys =
  some [(closureRoot 3).key, (client 3).key, (argument 3).key]
#guard closureReport (closureInputs 3 higherLevel) closureHeights = some (2, 3, 3)
#guard closureReport (closureInputs 2 one) closureHeights = some (2, 2, 2)
#guard (ClosureInventory.audit [] (closureInputs 2 higherLevel)).isNone

-- Height three fits the collected levels even for the height-four run.
-- Its exact import still requires the height-four key.
#guard closureReport (closureInputs 4 higherLevel) closureHeights = some (2, 3, 4)
#guard (ClosureInventory.audit [] (inlined 4 higherLevel ++
    [submit (closureRoot 3) (ref (client 4))])).isNone
#guard (ClosureInventory.audit [] [submit (argument 3) argumentProof, ⟨client 3, none⟩,
    submit (closureRoot 3) (ref (client 3))]).isNone

private def namedUnit := decl "named-unit" (.hasType Γ .unit .unitType) 3
private def formation := decl "formation" (.isType Γ U₀ one) 3
private def proofHyp : ExternalAssumption := ⟨.sectionParameter, useOf (argument 3)⟩
private def schemaHyp : ExternalAssumption :=
  ⟨.sectionParameter, useOf (decl "named-parameter" namedUnit.instanceData.judgment 3)⟩
private def conversionHyp : ExternalAssumption :=
  ⟨.sectionParameter, useOf (decl "comparison-parameter" (.typeEq Γ U₀ U₀ one) 3)⟩

private def schemaClient : DeclarationInstance :=
  {client 3 with
    schemaBindings := [⟨namedUnit.source, .term⟩, ⟨schemaHyp.use.key.source, .term⟩]
    signature := ⟨1, [], [one], [.term, .term]⟩
    instanceData := ⟨[0], 3, [.decl 0, .decl 1], goal⟩}

private def supportedTree :=
  let eq := core (.conversion (.typeTrans U₀ U₀ U₀ one))
    [ref (comparison 3 one), .ref (.external conversionHyp)]
  Proof.node (.coerce U₀ U₀ coercion .unitType one)
    [.node (.subConv U₀ U₀ one) [eq], ref formation, .ref (.external proofHyp)]

private def schemaInputs (refs : List CertificateReference) : List (DeclarationSubmission Certificate) :=
  [submit namedUnit (.node .unit [core .base]), submit formation formUniverse,
    submit (comparison 3 one) (comparisonProof one), ⟨schemaClient, some ⟨supportedTree, refs⟩⟩,
    submit (closureRoot 3) (ref schemaClient)]

private def supportedInputs := schemaInputs [.earlier (useOf namedUnit), .external schemaHyp]
private def support := [proofHyp, schemaHyp, conversionHyp]
private def schemaRow := (ClosureInventory.audit support supportedInputs).bind fun rows => rows[1]?

#guard schemaRow.map (·.report.footprint) =
  some ⟨⟨[useOf formation], [proofHyp]⟩, ⟨[useOf (comparison 3 one)], [conversionHyp]⟩⟩
#guard schemaRow.map (·.schema) = some ⟨[useOf namedUnit], [schemaHyp]⟩
#guard schemaRow.map (·.entry.footprint) =
  some ⟨⟨[useOf formation, useOf namedUnit], [proofHyp, schemaHyp]⟩,
    ⟨[useOf (comparison 3 one)], [conversionHyp]⟩⟩
#guard closureReport supportedInputs closureKeys support =
  some [(closureRoot 3).key, schemaClient.key, (comparison 3 one).key, formation.key, namedUnit.key]
#guard closureReport supportedInputs (fun _ root => root.entry.reportedAssumptions) support = some support

-- The schema-only dependency's unit rule contributes a guard level.
#guard closureReport supportedInputs (fun rows _ => rows.getLast?.map fun row =>
    (inventory row.entry, row.report.levels, row.levels)) support = some (some ([], [], [.zero]))
#guard (ClosureInventory.audit support (schemaInputs [.earlier (useOf namedUnit)])).isNone
#guard (ClosureInventory.audit [schemaHyp, conversionHyp] supportedInputs).isNone
#guard (ClosureInventory.audit [proofHyp, conversionHyp] supportedInputs).isNone
#guard (ClosureInventory.audit [proofHyp, schemaHyp] supportedInputs).isNone

end HistoryHeightTests
