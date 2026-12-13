import RzkCore.ClosureInventory

open RzkCore RzkCore.FullVerify

namespace SchemaHeightTests

private def Γ : Context := ⟨[], [], []⟩
private def one := Level.succ .zero
private def two := Level.succ one
private def telescope (types : TyCtx) : Context := {Γ with types}
private def atUniverse (l : Level) := telescope [(.id, .univ l)]
private def dependent (l : Level) := telescope [(.id, .var 0), (.id, .univ l)]
private def unitAt (ctx : Context) := Judgment.hasType ctx .unit .unitType
private def base := Proof.node (.core .base) []
private def unitProof := Proof.node .unit [base]

private def decl (name : String) (height : Nat) (j : Judgment) (values : List Nat := []) :
    DeclarationInstance :=
  ⟨⟨"local", "schema-height", "tests/full-verify/SchemaHeight.lean", [], name⟩, [],
    ⟨values.length, [], [], []⟩, ⟨values, height, [], j⟩⟩

private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def parameter (height : Nat) (j : Judgment) (values : List Nat := []) : ExternalAssumption :=
  ⟨.sectionParameter, useOf (decl "parameter" height j values)⟩

private def client (height : Nat) (bindings : List DeclarationId) (args : List SchemaArg)
    (values : List Nat := []) : DeclarationInstance :=
  let d := decl "client" height (unitAt Γ) values
  {d with
    schemaBindings := bindings.map fun identity => ⟨identity, .term⟩
    signature := {d.signature with parameterKinds := args.map fun _ => .term},
    instanceData := {d.instanceData with args}}

private def submit (d : DeclarationInstance) (p : Proof) (refs : List CertificateReference := []) :
    DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, refs⟩⟩

private def report (allowed : List ExternalAssumption) (inputs : List (DeclarationSubmission Certificate)) :
    Option (List ClosureInventory.Row × ClosureInventory.Row) := do
  let rows ← ClosureInventory.audit allowed inputs
  return (rows, ← rows.head?)

private def external (height : Nat) (arg : ExternalAssumption) :=
  report [arg] [submit (client height [arg.use.key.source] [.decl 0]) unitProof [.external arg]]

private def heights (result : List ClosureInventory.Row × ClosureInventory.Row) : Nat × Nat × Nat :=
  let (rows, root) := result
  let entries := rows.map (·.entry)
  (HistoryHeight.required entries root.entry, ClosureInventory.height rows root,
    HistoryHeight.recorded entries root.entry)

-- The closed tree checks only Unit's level zero. The argument written as
-- X : U₁ contributes level one and the telescope check contributes level two.
#guard (report [] [submit (client 1 [] []) unitProof]).map heights = some (0, 1, 1)
private def high (height : Nat) := parameter height (unitAt (atUniverse one))
private def low (height : Nat) := parameter height (unitAt (atUniverse .zero))
#guard (external 3 (high 3)).map heights = some (0, 3, 3)
#guard (external 3 (high 3)).map (fun (_, row) => row.report.visits) =
  some [⟨unitAt Γ, false⟩, ⟨.isContext Γ, false⟩]
#guard (external 3 (high 3)).map (fun (_, row) => row.levels) = some [.zero, one, two]
#guard (external 2 (high 2)).isNone
#guard (external 2 (low 2)).map heights = some (0, 2, 2)

-- The collected checks fit at height three. A key recorded at four still
-- requires a client at four, even with that same expected judgment.
#guard (external 4 (high 4)).map heights = some (0, 3, 4)
#guard CertificateReference.schemaChecks (decl "limits" 3 (unitAt Γ)).instanceData.limits
  (.external (high 4))
#guard (external 3 (high 4)).isNone

-- x : X gets its classifier from the older X : U₁ binding.
private def dependentArg (height : Nat) := parameter height (unitAt (dependent one))
#guard (external 3 (dependentArg 3)).map (fun (_, row) => row.levels) =
  some [.zero, one, one, two]
#guard (external 2 (dependentArg 2)).isNone
private def reversed := telescope (dependent one).types.reverse
#guard (external 3 (parameter 3 (unitAt reversed))).isNone

-- Only the older X can classify a type in the final binding. The nearer
-- x : X passes scope checks but is a term of type X.
private def skipsTerm := telescope [(.id, .var 1), (.id, .var 0), (.id, .univ one)]
private def illClassified := telescope [(.id, .var 0), (.id, .var 0), (.id, .univ one)]
#guard (external 3 (parameter 3 (unitAt skipsTerm))).map (fun (_, row) => row.levels) =
  some [.zero, one, one, one, two]
#guard (unitAt illClassified).checkObjectScope
#guard (external 3 (parameter 3 (unitAt illClassified))).isNone

-- The explicit universe in the conclusion can contribute a level even with
-- an empty telescope. These are section parameters supplied by the caller.
private def written (height : Nat) (l : Level) := parameter height (.hasType Γ .unitType (.univ l))
#guard (external 3 (written 3 two)).map (fun (_, row) => row.levels) = some [.zero, two]
#guard (external 2 (written 2 two)).isNone
#guard (external 2 (written 2 one)).map heights = some (0, 2, 2)

private def earlier := decl "earlier" 5 (unitAt (atUniverse .zero)) [2]
private def earlierProof := Proof.node .unit
  [Proof.node (.core (.extend (.univ .zero) one))
    [base, Proof.node (.core (.universe .zero)) [base]]]
private def earlierSubmission := submit earlier earlierProof
private def arg := parameter 5 (unitAt (dependent (.var 0))) [2]
private def earlierRef := CertificateReference.earlier (useOf earlier)
private def externalRef := CertificateReference.external arg
private def mixedClient := client 5 [earlier.source, arg.use.key.source]
  [.decl 1, .term (.univ .zero), .decl 0, .decl 1, .decl 0] [2]
private def mixedRefs := [externalRef, earlierRef, externalRef, earlierRef]
private def mixedInputs (refs : List CertificateReference) :=
  [earlierSubmission, submit mixedClient unitProof refs]
private def mixed := report [arg] (mixedInputs mixedRefs)

-- The literal consumes no reference. Written levels and classifiers recur
-- in schema argument order, with the external level variable evaluated at 2.
#guard mixed.map (fun (_, row) => row.levels) = some
  [.zero, .zero, .var 0, .var 0, .succ (.var 0), .zero, one,
    .var 0, .var 0, .succ (.var 0), .zero, one]
#guard mixed.map heights = some (1, 4, 5)
#guard mixed.map (fun (_, row) => row.schema) = some ⟨[useOf earlier, useOf earlier], [arg, arg]⟩
#guard mixed.map (fun (_, row) => row.report.footprint) = some ⟨⟨[], []⟩, ⟨[], []⟩⟩
#guard mixed.map (fun (_, row) => row.entry.reportedAssumptions) = some [arg, arg]
#guard mixed.map (fun (rows, root) => (ClosureInventory.selected rows root).map (·.entry.key)) =
  some [mixedClient.key, earlier.key]
#guard (report [] (mixedInputs mixedRefs)).isNone
#guard (report [arg] (mixedInputs [externalRef, earlierRef, externalRef])).isNone
#guard (report [arg] (mixedInputs [earlierRef, externalRef, externalRef, earlierRef])).isNone
#guard (report [arg] (mixedInputs mixedRefs).reverse).isNone
private def wrongEarlier := CertificateReference.earlier {useOf earlier with expected := unitAt Γ}
#guard (report [arg] (mixedInputs [externalRef, earlierRef, externalRef, wrongEarlier])).isNone

end SchemaHeightTests
