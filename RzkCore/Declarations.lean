import RzkCore.Instantiation

/-!
# Dependency closure of checked declarations

An import resolves to an earlier checked entry in the same ordered run. Its
qualified source identity, concrete schema application and expected judgment
must agree. Local definitions are earlier entries with their own qualified
identities. Section parameters and postulates enter through the explicit
assumption list and are reported when used. Section generalization and binding
these identities to the actual source bytes are source elaboration obligations.

The per-declaration verifier supplies the footprint of the checked certificate,
including dependencies used for conversion and in instantiated arguments. Its
soundness contract is about this footprint. The ordered checker neither reads
dependency claims from an unverified exporter nor implements a judgment kernel.
Named schema references in arguments resolve through qualified bindings. A
partially applied schema must be named by its own elaborated binding before it
appears as a referenced argument in this fragment.
-/

namespace RzkCore

/-- Qualified source identity, with section path for local entries. -/
structure DeclarationId where
  repository : String
  revision : String
  modulePath : String
  sectionPath : List String
  name : String
  deriving DecidableEq

/-- A named schematic binding, with its qualified identity and checked kind. -/
structure SchemaBinding where
  identity : DeclarationId
  kind : SchemaKind
  deriving DecidableEq

/-- A concrete argument or a resolved binding, independent of the binding table's index. -/
inductive DeclarationArgument where
  | literal : SchemaArg → DeclarationArgument
  | named : SchemaBinding → DeclarationArgument
  /-- Retained in raw keys for diagnostics. An instance with this argument fails the prefix check. -/
  | unresolved : Nat → DeclarationArgument
  deriving DecidableEq

/-- Identity of one checked application of a schematic declaration. -/
structure DeclarationKey where
  source : DeclarationId
  levelValues : List Nat
  height : Nat
  args : List DeclarationArgument
  deriving DecidableEq

/-- A declaration use expects this exact instance and this exact judgment. -/
structure DeclarationUse where
  key : DeclarationKey
  expected : Judgment
  deriving DecidableEq

/-- An assumption's role in the elaborated declaration environment. -/
inductive AssumptionKind where
  | sectionParameter
  | postulate
  deriving DecidableEq

/-- A named, typed assumption authorized by the caller. -/
structure ExternalAssumption where
  kind : AssumptionKind
  use : DeclarationUse
  deriving DecidableEq

/-- The references and assumptions used by one part of a certificate. -/
structure DeclarationDependencies where
  declarations : List DeclarationUse
  assumptions : List ExternalAssumption
  deriving DecidableEq

/-- Actual dependencies from both derivation checking and conversion checking. -/
structure DeclarationFootprint where
  proofDeps : DeclarationDependencies
  conversionDeps : DeclarationDependencies
  deriving DecidableEq

def DeclarationFootprint.declarations (a : DeclarationFootprint) : List DeclarationUse :=
  a.proofDeps.declarations ++ a.conversionDeps.declarations

def DeclarationFootprint.assumptions (a : DeclarationFootprint) : List ExternalAssumption :=
  a.proofDeps.assumptions ++ a.conversionDeps.assumptions

/-- The proposed source and raw object data for one declaration instance. -/
structure DeclarationInstance where
  source : DeclarationId
  schemaBindings : List SchemaBinding
  signature : SchemaSignature
  instanceData : SchemaInstance

def DeclarationInstance.schemaKinds (d : DeclarationInstance) : List SchemaKind :=
  d.schemaBindings.map SchemaBinding.kind

private def resolveSchemaArgument (bindings : List SchemaBinding) : SchemaArg → DeclarationArgument
  | .decl i =>
      match bindings[i]? with
      | some binding => .named binding
      | none => .unresolved i
  | a => .literal a

def DeclarationInstance.key (d : DeclarationInstance) : DeclarationKey :=
  ⟨d.source, d.instanceData.values, d.instanceData.height,
    d.instanceData.args.map (resolveSchemaArgument d.schemaBindings)⟩

/-- An elaborated declaration and its optional certificate. `none` represents an unresolved hole. -/
structure DeclarationSubmission (Cert : Type) where
  declaration : DeclarationInstance
  certificate : Option Cert

/-- An entry of the ordered output, with transitive reports read by membership. -/
structure CheckedDeclaration where
  declaration : DeclarationInstance
  footprint : DeclarationFootprint
  dependencyClosure : List DeclarationKey
  reportedAssumptions : List ExternalAssumption

def CheckedDeclaration.key (d : CheckedDeclaration) : DeclarationKey := d.declaration.key

/-- A checked certificate returns the exact support on which its validity relies. The caller
supplies `Valid` and the proof tying certificate acceptance to that support. -/
structure DeclarationVerifier (Cert : Type)
    (Valid : List CheckedDeclaration → DeclarationInstance → DeclarationFootprint → Prop) where
  verify : List CheckedDeclaration → DeclarationInstance → Cert → Option DeclarationFootprint
  sound : ∀ {earlier d cert footprint}, verify earlier d cert = some footprint →
    Valid earlier d footprint

private def matchesUse (u : DeclarationUse) (d : CheckedDeclaration) : Bool :=
  decide (d.key = u.key ∧ d.declaration.instanceData.judgment = u.expected)

private def resolveUses (earlier : List CheckedDeclaration) :
    List DeclarationUse → Option (List CheckedDeclaration)
  | [] => some []
  | u :: uses => do
      let d ← earlier.find? (matchesUse u)
      let ds ← resolveUses earlier uses
      return d :: ds

/-- Each requested dependency resolves to an earlier entry, with equal key and judgment. -/
def UsesResolved (earlier : List CheckedDeclaration) :
    List DeclarationUse → List CheckedDeclaration → Prop
  | [], [] => True
  | u :: uses, d :: ds => d ∈ earlier ∧ d.key = u.key ∧
      d.declaration.instanceData.judgment = u.expected ∧ UsesResolved earlier uses ds
  | _, _ => False

private theorem resolveUses_sound {earlier : List CheckedDeclaration} {uses : List DeclarationUse}
    {resolved : List CheckedDeclaration} (h : resolveUses earlier uses = some resolved) :
    UsesResolved earlier uses resolved := by
  induction uses generalizing resolved with
  | nil =>
      simp [resolveUses] at h
      subst resolved
      trivial
  | cons u uses ih =>
      cases hd : earlier.find? (matchesUse u) with
      | none => simp [resolveUses, hd] at h
      | some d =>
          cases hds : resolveUses earlier uses with
          | none => simp [resolveUses, hd, hds] at h
          | some ds =>
              simp [resolveUses, hd, hds] at h
              subst resolved
              have hmatch := List.find?_some hd
              simp only [matchesUse, decide_eq_true_eq] at hmatch
              exact ⟨List.mem_of_find?_eq_some hd, hmatch.1, hmatch.2, ih hds⟩

private def noDuplicate (earlier : List CheckedDeclaration) (d : DeclarationInstance) : Bool :=
  !(earlier.any fun e => decide (e.key = d.key))

private def assumptionsAuthorized (allowed : List ExternalAssumption) (a : DeclarationFootprint) : Bool :=
  a.assumptions.all fun h => decide (h ∈ allowed)

private def transitiveDeclarations (parents : List CheckedDeclaration) : List DeclarationKey :=
  parents.flatMap fun d => d.key :: d.dependencyClosure

private def transitiveAssumptions (a : DeclarationFootprint) (parents : List CheckedDeclaration) :
    List ExternalAssumption :=
  a.assumptions ++ parents.flatMap CheckedDeclaration.reportedAssumptions

private def checkOne {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    (allowed : List ExternalAssumption) (earlier : List CheckedDeclaration)
    (sub : DeclarationSubmission Cert) : Option CheckedDeclaration := do
  let d := sub.declaration
  if d.instanceData.check d.schemaKinds d.signature && noDuplicate earlier d then
    let cert ← sub.certificate
    let footprint ← verifier.verify earlier d cert
    if assumptionsAuthorized allowed footprint then
      let parents ← resolveUses earlier footprint.declarations
      return ⟨d, footprint, transitiveDeclarations parents, transitiveAssumptions footprint parents⟩
    else none
  else none

/-- Local validity and exact reports relative to the earlier checked entries. -/
structure CheckedEntryValid
    (Valid : List CheckedDeclaration → DeclarationInstance → DeclarationFootprint → Prop)
    (allowed : List ExternalAssumption) (earlier : List CheckedDeclaration) (d : CheckedDeclaration) : Prop where
  instanceValid : d.declaration.instanceData.Admissible d.declaration.schemaKinds d.declaration.signature
  fresh : noDuplicate earlier d.declaration = true
  certificateValid : Valid earlier d.declaration d.footprint
  directAssumptions : ∀ a ∈ d.footprint.assumptions, a ∈ allowed
  exactReports : ∃ parents, UsesResolved earlier d.footprint.declarations parents ∧
    d.dependencyClosure = transitiveDeclarations parents ∧
    d.reportedAssumptions = transitiveAssumptions d.footprint parents

private theorem checkOne_sound {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    {allowed : List ExternalAssumption} {earlier : List CheckedDeclaration}
    {sub : DeclarationSubmission Cert} {entry : CheckedDeclaration}
    (h : checkOne verifier allowed earlier sub = some entry) :
    CheckedEntryValid Valid allowed earlier entry := by
  simp only [checkOne] at h
  split at h
  next hready =>
    simp only [Bool.and_eq_true] at hready
    cases hc : sub.certificate with
    | none => simp [hc] at h
    | some cert =>
        cases hv : verifier.verify earlier sub.declaration cert with
        | none => simp [hc, hv] at h
        | some audit =>
            cases ha : assumptionsAuthorized allowed audit with
            | false => simp [hc, hv, ha] at h
            | true =>
                cases hp : resolveUses earlier audit.declarations with
                | none => simp [hc, hv, ha, hp] at h
                | some parents =>
                    simp [hc, hv, ha, hp] at h
                    subst entry
                    refine ⟨SchemaInstance.check_iff.mp hready.1, hready.2, verifier.sound hv, ?_,
                      ⟨parents, resolveUses_sound hp, rfl, rfl⟩⟩
                    simpa [assumptionsAuthorized, List.all_eq_true] using ha
  next => contradiction

/-- Newest-first history of checked declarations, with each new entry checked over its tail. -/
inductive CheckedHistory
    (Valid : List CheckedDeclaration → DeclarationInstance → DeclarationFootprint → Prop)
    (allowed : List ExternalAssumption) : List CheckedDeclaration → Prop where
  | empty : CheckedHistory Valid allowed []
  | extend {earlier : List CheckedDeclaration} {d : CheckedDeclaration} :
      CheckedHistory Valid allowed earlier → CheckedEntryValid Valid allowed earlier d →
      CheckedHistory Valid allowed (d :: earlier)

private def checkFrom {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    (allowed : List ExternalAssumption) (earlier : List CheckedDeclaration) :
    List (DeclarationSubmission Cert) → Option (List CheckedDeclaration)
  | [] => some earlier
  | sub :: todo => do
      let entry ← checkOne verifier allowed earlier sub
      checkFrom verifier allowed (entry :: earlier) todo

/-- Check a dependency-ordered list of declarations, beginning with no checked entries. -/
def checkDeclarations {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    (allowed : List ExternalAssumption) (inputs : List (DeclarationSubmission Cert)) :
    Option (List CheckedDeclaration) :=
  checkFrom verifier allowed [] inputs

private theorem checkFrom_sound {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    {allowed : List ExternalAssumption} {earlier output : List CheckedDeclaration}
    {inputs : List (DeclarationSubmission Cert)} (hbase : CheckedHistory Valid allowed earlier)
    (h : checkFrom verifier allowed earlier inputs = some output) : CheckedHistory Valid allowed output := by
  induction inputs generalizing earlier with
  | nil =>
      simp [checkFrom] at h
      subst output
      exact hbase
  | cons sub inputs ih =>
      cases he : checkOne verifier allowed earlier sub with
      | none => simp [checkFrom, he] at h
      | some entry =>
          apply ih (.extend hbase (checkOne_sound verifier he))
          simpa [checkFrom, he] using h

/-- Every item in a successful history is certified over its own earlier entries, with exact reports. -/
theorem checkDeclarations_sound {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    {allowed : List ExternalAssumption} {inputs : List (DeclarationSubmission Cert)} {output}
    (h : checkDeclarations verifier allowed inputs = some output) : CheckedHistory Valid allowed output :=
  checkFrom_sound verifier .empty h

/-- Newest-first alignment of submissions and checked entries, recording each submitted
certificate's verification over the checked entries that precede it. -/
inductive CheckedSubmissions {Cert : Type}
    {Valid : List CheckedDeclaration → DeclarationInstance → DeclarationFootprint → Prop}
    (verifier : DeclarationVerifier Cert Valid) :
    List (DeclarationSubmission Cert) → List CheckedDeclaration → Prop where
  | nil : CheckedSubmissions verifier [] []
  | cons {older : List (DeclarationSubmission Cert)} {prior : List CheckedDeclaration}
      {d : CheckedDeclaration} {cert : Cert} (previous : CheckedSubmissions verifier older prior)
      (verified : verifier.verify prior d.declaration cert = some d.footprint) :
      CheckedSubmissions verifier (⟨d.declaration, some cert⟩ :: older) (d :: prior)

private theorem checkOne_submission {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    {allowed : List ExternalAssumption} {prior : List CheckedDeclaration}
    {sub : DeclarationSubmission Cert} {d : CheckedDeclaration}
    (ok : checkOne verifier allowed prior sub = some d) :
    ∃ cert, sub = ⟨d.declaration, some cert⟩ ∧
      verifier.verify prior d.declaration cert = some d.footprint := by
  obtain ⟨declaration, certificate⟩ := sub
  simp only [checkOne] at ok
  split at ok
  next =>
    cases certificate with
    | none => simp at ok
    | some cert =>
        cases hv : verifier.verify prior declaration cert with
        | none => simp [hv] at ok
        | some footprint =>
            cases ha : assumptionsAuthorized allowed footprint with
            | false => simp [hv, ha] at ok
            | true =>
                cases hp : resolveUses prior footprint.declarations with
                | none => simp [hv, ha, hp] at ok
                | some parents =>
                    simp [hv, ha, hp] at ok
                    subst d
                    exact ⟨cert, rfl, hv⟩
  next => contradiction

private theorem checkFrom_submissions {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    {allowed : List ExternalAssumption} {prior ds : List CheckedDeclaration}
    {older inputs : List (DeclarationSubmission Cert)}
    (previous : CheckedSubmissions verifier older prior)
    (ok : checkFrom verifier allowed prior inputs = some ds) :
    CheckedSubmissions verifier (inputs.reverse ++ older) ds := by
  induction inputs generalizing older prior with
  | nil =>
      simp [checkFrom] at ok
      subst ds
      simpa using previous
  | cons sub inputs ih =>
      cases he : checkOne verifier allowed prior sub with
      | none => simp [checkFrom, he] at ok
      | some d =>
          have checked : checkFrom verifier allowed (d :: prior) inputs = some ds := by
            simpa [checkFrom, he] using ok
          obtain ⟨cert, rfl, verified⟩ := checkOne_submission verifier he
          simpa [List.reverse_cons, List.append_assoc] using ih (.cons previous verified) checked

/-- Each checked entry of a successful run aligns with the actual input certificate and the
prior checked entries used to verify it. -/
theorem checkDeclarations_submissions {Cert : Type} {Valid} (verifier : DeclarationVerifier Cert Valid)
    {allowed : List ExternalAssumption} {inputs : List (DeclarationSubmission Cert)} {ds}
    (ok : checkDeclarations verifier allowed inputs = some ds) :
    CheckedSubmissions verifier inputs.reverse ds := by
  simpa using checkFrom_submissions verifier .nil ok

private theorem UsesResolved.parents_mem {earlier : List CheckedDeclaration} {uses : List DeclarationUse}
    {parents : List CheckedDeclaration} (h : UsesResolved earlier uses parents) :
    ∀ d ∈ parents, d ∈ earlier := by
  induction uses generalizing parents with
  | nil => cases parents <;> simp_all [UsesResolved]
  | cons u uses ih =>
      cases parents with
      | nil => simp [UsesResolved] at h
      | cons d parents =>
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact h.1
          · exact ih h.2.2.2 e he

/-- An entry's dependencies are present, and its reported assumptions are explicitly authorized. -/
def ReportsValid (allowed : List ExternalAssumption) (entries : List CheckedDeclaration)
    (d : CheckedDeclaration) : Prop :=
  (∀ key ∈ d.dependencyClosure, ∃ e ∈ entries, e.key = key) ∧
  (∀ a ∈ d.reportedAssumptions, a ∈ allowed)

private theorem CheckedEntryValid.reports {Valid} {allowed : List ExternalAssumption}
    {earlier : List CheckedDeclaration} {d : CheckedDeclaration}
    (h : CheckedEntryValid Valid allowed earlier d) (previous : ∀ e ∈ earlier, ReportsValid allowed earlier e) :
    ReportsValid allowed earlier d := by
  obtain ⟨parents, hp, hd, ha⟩ := h.exactReports
  constructor
  · intro key hk
    rw [hd] at hk
    obtain ⟨p, hmem, hkey⟩ := List.mem_flatMap.mp hk
    have he := hp.parents_mem p hmem
    rcases List.mem_cons.mp hkey with hkey | hkey
    · exact ⟨p, he, hkey.symm⟩
    · exact (previous p he).1 key hkey
  · intro a hmem
    rw [ha] at hmem
    rcases List.mem_append.mp hmem with hdirect | hinherited
    · exact h.directAssumptions a hdirect
    · obtain ⟨p, hmem, hreport⟩ := List.mem_flatMap.mp hinherited
      exact (previous p (hp.parents_mem p hmem)).2 a hreport

private theorem ReportsValid.cons {allowed : List ExternalAssumption} {entries : List CheckedDeclaration}
    {d : CheckedDeclaration} (h : ReportsValid allowed entries d) (e : CheckedDeclaration) :
    ReportsValid allowed (e :: entries) d := by
  refine ⟨?_, h.2⟩
  intro key hk
  obtain ⟨p, hp, he⟩ := h.1 key hk
  exact ⟨p, List.mem_cons_of_mem _ hp, he⟩

/-- Closure reports in a successful history contain only checked entries and allowed assumptions. -/
theorem CheckedHistory.reports {Valid} {allowed : List ExternalAssumption} {entries : List CheckedDeclaration}
    (h : CheckedHistory Valid allowed entries) : ∀ d ∈ entries, ReportsValid allowed entries d := by
  induction h with
  | empty => simp
  | @extend earlier d _ hentry ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact (hentry.reports ih).cons _
      · exact (ih e he).cons d

/-- The newest entry's transitive dependencies all occur strictly earlier in the history. -/
theorem CheckedHistory.newestReports {Valid} {allowed : List ExternalAssumption}
    {earlier : List CheckedDeclaration} {d : CheckedDeclaration}
    (h : CheckedHistory Valid allowed (d :: earlier)) : ReportsValid allowed earlier d := by
  cases h with
  | extend hbase hentry => exact hentry.reports hbase.reports

/-! ## Ordered checker examples -/

private def sampleInstance : SchemaInstance :=
  ⟨[], 2, [], .isType ⟨[], [], []⟩ (.univ .zero) (.succ .zero)⟩

private theorem sampleDerivation : Derivable sampleInstance.limits sampleInstance.judgment :=
  Derivable.univForm (.boundedContext rfl .nil) ⟨trivial, by decide⟩

-- A tiny verifier for these ordering tests recognizes only the sample judgment. Its certificate
-- supplies the test fixture's explicit reference trace. Source proofs use their own verifier.
private def sampleVerifier : DeclarationVerifier DeclarationFootprint
    (fun _ d _ => Derivable sampleInstance.limits d.instanceData.judgment) where
  verify _ d cert := if d.instanceData.judgment = sampleInstance.judgment then some cert else none
  sound := by
    intro prior d cert footprint h
    split at h
    next heq => rw [heq]; exact sampleDerivation
    next => contradiction

private def sampleDeclaration (modulePath name : String) : DeclarationInstance :=
  ⟨⟨"Example", "pinned-revision", modulePath, [], name⟩, [], ⟨0, [], [], []⟩, sampleInstance⟩

private def imported := sampleDeclaration "Foundation" "imported"
private def firstUser := sampleDeclaration "Client" "first"
private def secondUser := sampleDeclaration "Client" "second"
private def finalUser := sampleDeclaration "Client" "combine"

private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def axiomUse : ExternalAssumption :=
  ⟨.postulate, useOf (sampleDeclaration "Foundation" "explicit-assumption")⟩

private def submission (d : DeclarationInstance) (terms conversion : List DeclarationUse)
    (assumptions : List ExternalAssumption) : DeclarationSubmission DeclarationFootprint :=
  ⟨d, some ⟨⟨terms, assumptions⟩, ⟨conversion, []⟩⟩⟩

private def baseSubmission := submission imported [] [] [axiomUse]
private def firstSubmission := submission firstUser [useOf imported] [] []
private def secondSubmission := submission secondUser [useOf imported] [] []
private def finalSubmission := submission finalUser [useOf firstUser] [useOf secondUser] []

private def sharedResult := checkDeclarations sampleVerifier [axiomUse]
  [baseSubmission, firstSubmission, secondSubmission, finalSubmission]

example : sharedResult.isSome = true := rfl

-- The assumption from the shared import is retained along both paths, including conversion.
example : (sharedResult.bind fun env => env.head?.map CheckedDeclaration.dependencyClosure) =
    some [firstUser.key, imported.key, secondUser.key, imported.key] := rfl

example : (sharedResult.bind fun env => env.head?.map CheckedDeclaration.reportedAssumptions) =
    some [axiomUse, axiomUse] := rfl

example : (checkDeclarations sampleVerifier [axiomUse] [firstSubmission, baseSubmission]).isNone =
    true := rfl

private def wrongImportType : DeclarationUse :=
  ⟨imported.key, .hasType ⟨[], [], []⟩ (.univ .zero) (.univ .zero)⟩

example : (checkDeclarations sampleVerifier [axiomUse]
    [baseSubmission, submission firstUser [wrongImportType] [] []]).isNone = true := rfl

example : (checkDeclarations sampleVerifier [axiomUse]
    [baseSubmission, ⟨firstUser, none⟩]).isNone = true := rfl

example : (checkDeclarations sampleVerifier [] [baseSubmission, firstSubmission]).isNone = true := rfl

private def namedInstance (name : String) : DeclarationInstance :=
  let bindingKind := SchemaKind.function .cube .term
  { imported with
    schemaBindings := [⟨(sampleDeclaration "Foundation" name).source, bindingKind⟩]
    signature := ⟨0, [], [], [bindingKind]⟩
    instanceData := { sampleInstance with args := [.decl 0] } }

-- Both candidates pass the instance check, but changing the resolved binding changes the
-- identity of the checked import even though the raw argument index and judgment agree.
example : (checkDeclarations sampleVerifier []
    [submission (namedInstance "schema-A") [] [] [],
      submission firstUser [useOf (namedInstance "schema-B")] [] []]).isNone = true := rfl

example : (checkDeclarations sampleVerifier []
    [submission (namedInstance "schema-A") [] [] [],
      submission firstUser [useOf (namedInstance "schema-A")] [] []]).isSome = true := rfl

end RzkCore
