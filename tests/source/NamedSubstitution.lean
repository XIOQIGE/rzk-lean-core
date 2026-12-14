import RzkSource.Functions.EnclosingInput

open RzkCore RzkCore.FullVerify RzkSource.Functions
namespace NamedTests

def require (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

def checked (path : String) : IO (Σ bytes, ProfileChecked .paths bytes 0 3) := do
  let bytes ← IO.FS.readBinFile path
  let .ok r := checkProfile .paths bytes 0 3 | throw (IO.userError s!"failed checking {path}")
  return ⟨bytes, r⟩

def dependency : IO (DeclarationSubmission Certificate) := do
  let ⟨_, base⟩ ← checked "tests/source/finality/ind-path.rzk"
  let d : DeclarationInstance :=
    ⟨⟨"local", "test", "ind-path.rzk", [], base.decl.name.text⟩, [],
      RzkSource.signature base.levels, RzkSource.bounded 0 3 base.claim.typing⟩
  return ⟨d, some ⟨base.bodyProof, []⟩⟩

def request (earlier : CheckedDeclaration) (name : String) :
    IO (DeclarationInstance × Enclosing.Input) := do
  let .hasType _ value _ := earlier.declaration.instanceData.judgment
    | throw (IO.userError "expected a closed typing")
  let ⟨_, localCall⟩ ← checked s!"tests/source/finality/{name}-result.rzk"
  let .ok (d, i) := Enclosing.prepare localCall earlier.declaration ⟨"local", "test", name, [], name⟩
    | throw (IO.userError "failed to prepare enclosing certificate")
  let some r := NamedSubstitution.extract earlier.key value 6 localCall.bodyProof
    | throw (IO.userError "missing local lambda")
  require (decide (i.request.typing = r.typing ∧ i.request.comparison = r.comparison))
    "wrong selected binder"
  return (d, i)

end NamedTests
open NamedTests

open RzkSource.Synthesis
private def blank : Context := ⟨[], [], []⟩
private def limits := RzkSource.limits 0 3

private def entry (name : String) (goal : Judgment) (proof : Proof) : IO CheckedDeclaration := do
  let d : DeclarationInstance := ⟨⟨"local", "test", "cases", [], name⟩, [],
    RzkSource.signature [.zero], RzkSource.bounded 0 3 goal⟩
  let some [res] := FullVerify.run [] [⟨d, some ⟨proof, []⟩⟩]
    | throw (IO.userError "failed test dependency")
  return res

-- Reuse the same proof across ordinary and conversion premises.
-- A distinct proof of the same context can contribute a different ledger.
private def contexts : IO Unit := do
  let goal := Judgment.isContext blank
  let first ← entry "first" goal (core .base)
  let second ← entry "second" goal (core .base)
  let prior := [second, first]
  let a : DeclarationUse := ⟨first.key, goal⟩
  let b : DeclarationUse := ⟨second.key, goal⟩
  let x := Proof.ref (.earlier a)
  let y := Proof.ref (.earlier b)
  let extA := ExternalAssumption.mk .sectionParameter a
  let extB := ExternalAssumption.mk .sectionParameter b
  let u := Proof.ref (.external extA)
  let v := Proof.ref (.external extB)
  let unitAt (p : Proof) := Proof.node .unit [p]
  let typeAt (p : Proof) := Proof.node .unitType [p]
  let transport (p q : Proof) := core (.conversion (.transport .unit .unitType .unitType .zero))
    [unitAt p, core (.conversion (.typeRefl .unitType .zero)) [typeAt q]]
  let tree (p q r : Proof) := core (.id .unitType .unit .unit .zero) [typeAt p, unitAt q, r]
  let j := Judgment.isType blank (.id .unitType .unit .unit) .zero
  let test (p : Proof) (fp : DeclarationFootprint) (conv := false) : IO Unit := do
    let expected := some fp
    require (decide (ContextReplay.footprint limits prior conv j p = expected ∧
      (replay limits prior conv j p).map Result.footprint = expected)) "wrong ordered ledger"
  test (tree x y (unitAt x)) ⟨⟨[a, b, a], []⟩, ⟨[], []⟩⟩
  -- After switching proofs the repeated y still contributes its own use.
  test (tree x y (unitAt y)) ⟨⟨[a, b, b], []⟩, ⟨[], []⟩⟩
  let invalid := tree x y (unitAt (unitAt y))
  require ((ContextReplay.footprint limits prior false j invalid).isNone &&
    (replay limits prior false j invalid).isNone) "typing proof accepted as a cached context"
  test (tree x y (unitAt x)) ⟨⟨[], []⟩, ⟨[a, b, a], []⟩⟩ true
  test (tree x x (transport x y)) ⟨⟨[a, a], []⟩, ⟨[a, b], []⟩⟩
  test (tree u v (unitAt u)) ⟨⟨[], [extA, extB, extA]⟩, ⟨[], []⟩⟩
  test (tree x u (transport v x)) ⟨⟨[a], [extA]⟩, ⟨[a], [extB]⟩⟩
  require ((ContextReplay.footprint limits [first] false j (tree x y (unitAt x))).isNone)
    "another proof at a cached context hid a missing reference"
  require (!ContextReplay.check limits j (tree u v (unitAt u))) "external assumptions became closed"

-- The variable being discharged occurs in both term and type.
private def dependent : IO Unit := do
  let base := core .base
  let unitTy := Proof.node .unitType [base]
  let earlier ← entry "point" (.hasType blank .unit .unitType) (.node .unit [base])
  let ctx := core (.extend .unitType .zero) [base, unitTy]
  let ty := Proof.node .unitType [ctx]
  let x := Expr.var 0
  let point := core (.var 0 .unitType) [ctx]
  let id := Expr.id .unitType x x
  let binder := core (.lam .unitType id (.refl x) .zero .zero)
    [unitTy, core (.id .unitType x x .zero) [ty, point, point], core (.refl .unitType x .zero) [ty, point]]
  let some r := NamedSubstitution.extract earlier.key .unit 0 binder
    | throw (IO.userError "expected a lambda")
  require (NamedSubstitution.check limits [earlier] r && r.result == .refl .unit &&
    r.resultType == .id .unitType .unit .unit) "incorrect dependent substitution"
  let other := Proof.node .unit [ctx]
  let swapped := {r with bodyProof := core (.refl .unitType x .zero) [ty, other]}
  require (ContextReplay.check limits (.hasType (blank.withTerm .unitType) .unit .unitType) other &&
    !NamedSubstitution.check limits [earlier] swapped) "accepted a valid child at the wrong goal"
  let use : DeclarationUse := ⟨earlier.key, .isContext blank⟩
  let extra := {r with contextProof := .ref (.external ⟨.sectionParameter, use⟩)}
  require ((ContextReplay.footprint limits [earlier] false extra.typing extra.typingProof).isSome &&
    !NamedSubstitution.check limits [earlier] extra) "an extra assumption escaped the ledger check"

-- The reversed identity is a well-formed return. Its formation proof
-- checks independently, but cannot replace the submitted return proof.
private def enclosing (input : DeclarationSubmission Certificate) (d : DeclarationInstance)
    (i : Enclosing.Input) : IO Unit := do
  let some [client, prior] := Enclosing.run [input] d i | throw (IO.userError "enclosing replay")
  let u := DeclarationUse.mk prior.key prior.declaration.instanceData.judgment
  let domains := i.request.outer.types.reverse.map Prod.snd
  let term := domains.foldr Expr.lam i.request.result
  let ty := domains.foldr Expr.pi i.request.resultType
  require (decide (i.frames.map (·.domain) = domains ∧
    client.declaration.instanceData.judgment = .hasType blank term ty ∧
    client.footprint = ⟨⟨[u], []⟩, ⟨[u], []⟩⟩ ∧ client.dependencyClosure = [prior.key, prior.key] ∧
    client.reportedAssumptions = [] ∧ prior.reportedAssumptions = [])) "wrong declaration or ledger"
  let .step (.core (.id A x y l)) (.cons a (.cons b (.cons c .nil))) := i.resultProof
    | throw (IO.userError "expected identity formation")
  let reversed := core (.id A y x l) [a, c, b]
  let swapped := domains.foldr Expr.pi (.id A y x)
  let changed := {d with instanceData := {d.instanceData with judgment := .hasType blank term swapped}}
  require (ty != swapped && ContextReplay.check limits (.isType i.outer (.id A y x) l) reversed &&
    (Enclosing.run [input] changed i).isNone &&
    (Enclosing.run [input] d {i with resultProof := reversed}).isNone) "changed return or proof"
  let f :: g :: rest := i.frames | throw (IO.userError "missing domains")
  let wrongBinder := {i with frames := {f with domain := .unitType} :: g :: rest}
  let replaced := {d with instanceData := {d.instanceData with judgment := wrongBinder.claim}}
  require ((Enclosing.run [input] replaced wrongBinder).isNone) "changed binder and advertised claim"
  let wrongChild := {i with frames := f :: {g with proof := f.proof} :: rest}
  require (ContextReplay.check limits (.isType blank f.domain f.level) f.proof &&
    (Enclosing.run [input] d wrongChild).isNone) "first formation accepted under a new binder"
  let higher := {d with instanceData := {d.instanceData with height := 4}}
  require ((Enclosing.run [] d i).isNone && (Enclosing.run [input] higher i).isNone &&
    (Enclosing.run [{input with certificate := none}] d i).isNone) "missing history or wrong bounds"

def main : IO Unit := do
  contexts
  dependent
  let input ← dependency
  let some [earlier] := FullVerify.run [] [input] | throw (IO.userError "earlier declaration failed")
  let other ← entry "different" (.hasType blank .unit .unitType) (.node .unit [core .base])
  let different := {other with declaration := {other.declaration with source := earlier.declaration.source}}
  for name in ["concat", "ap"] do
    let (d, i) ← request earlier name
    let r := i.request
    enclosing input d i
    let check := NamedSubstitution.check
    require (check limits [earlier] r && r.outer.types.length == 6 &&
      decide (r.use.expected = earlier.declaration.instanceData.judgment)) s!"failed {name}"
    let .app (.app (.app (.app (.app (.app head _) _) _) _) _) _ := r.result
      | throw (IO.userError "expected all six applications")
    let expected := if name == "concat" then Expr.id (.var 5) (.var 4) (.var 2)
      else .id (.var 4) (.app (.var 1) (.var 3)) (.app (.var 1) (.var 2))
    require (head == r.value && r.resultType == expected) "incorrect substituted call or return"
    require (!check limits [] r && !check limits [different] r &&
      !check (RzkSource.limits 1 3) [earlier] r && !check (RzkSource.limits 0 4) [earlier] r)
      s!"accepted a changed earlier entry or instance for {name}"
    let bad := {r with codomainProof := r.domainProof}
    require (!check limits [earlier] bad) "domain proof reused for codomain"
  IO.println "Named substitution, dependent result, closed declarations and ordered ledgers passed"
