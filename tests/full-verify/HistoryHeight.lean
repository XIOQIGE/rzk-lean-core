import RzkCore.HistoryHeight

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

end HistoryHeightTests
