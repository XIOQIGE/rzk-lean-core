import RzkSource.Call
import RzkSource.Client
import RzkSource.Manifest

/-!
# G0.1 source correspondence for ordered projects

We begin with the bytes actually read. No claim is made about filesystem
authentication, the completeness of the checker or a semantic model.
-/

namespace RzkSource.Project
open RzkCore RzkCore.FullVerify Ordinary Synthesis

/-- The revision commits to all three original strings, including inactive
prose. The client also records the selected code in the same byte coordinates. -/
structure Snapshot (contents base document code : ByteArray) (m : Modules) (a : Application)
    (ms : List SourceFiles.File) (dep client : SourceFiles.FileKey) : Prop where
  imported : a.moduleName.text = m.base
  order : ms = [⟨dep, [], []⟩, ⟨client, [dep], []⟩]
  keys : ∃ manifestText source doc active : String,
    manifestText.toUTF8 = contents ∧ source.toUTF8 = base ∧ doc.toUTF8 = document ∧
    active.toUTF8 = code ∧
    let rev := framed manifestText ++ framed source ++ framed doc
    dep = ⟨"local/J0.1", rev, m.source, m.source, source, source⟩ ∧
    client = ⟨"local/J0.1", rev, m.document, m.document, doc, active⟩

private theorem utf8 {bytes text} (h : String.fromUTF8? bytes = some text) :
    text.toUTF8 = bytes := by
  unfold String.fromUTF8? at h
  split at h <;> cases h
  rfl

theorem snapshot_of_files {p a code ms dep client} (ok : files p a code = .ok ms)
    (ordered : SourceFiles.importsOK [] ms = true)
    (keys : ms.map (·.key) = [dep, client]) :
    Snapshot p.contents p.base p.client code p.modules a ms dep client := by
  unfold files at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i m hm _ s hs _ d hd _ x hx
  cases ok
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at keys
  obtain ⟨rfl, rfl, _⟩ := keys
  simp [SourceFiles.importsOK, Modules.source] at ordered
  exact ⟨ordered, by rw [ordered]; rfl, m, s, d, x, utf8 hm, utf8 hs, utf8 hd, utf8 hx, rfl, rfl⟩

private theorem unlocate {α : Type} {path} {r : Except Diagnostic α} {a}
    (ok : located path r = .ok a) : r = .ok a := by
  cases r <;> cases ok
  rfl

private theorem prepared_ok {p v h} {d : Prepared p v h} (ok : prepare p v h = .ok d) :
    checkFile p.base v h = .ok d.base ∧
    files p d.application d.code = .ok d.modules ∧
    d.modules.map (·.key) = [d.depKey, d.clientKey] ∧
    synthesize (applyEarlier d.dependency) ⟨[], core .base⟩
      d.application.decl.type.result.span.start d.application.callee.span.start
      d.application.decl.body.binders d.claim.type d.claim.body = .ok d.evidence := by
  unfold prepare at ok
  obtain ⟨_, base, step⟩ := bind_ok ok
  obtain ⟨_, _, step⟩ := bind_ok step
  obtain ⟨_, _, step⟩ := bind_ok step
  obtain ⟨_, snapshot, step⟩ := bind_ok step
  dsimp only at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  obtain ⟨_, _, step⟩ := bind_ok step
  obtain ⟨_, gen, done⟩ := bind_ok step
  cases done
  exact ⟨unlocate base, unlocate snapshot, rfl, unlocate gen⟩

private theorem sub_head {decl cert older d prior}
    (ok : CheckedSubmissions verifier (⟨decl, some cert⟩ :: older) (d :: prior)) :
    d.declaration = decl ∧ verifier.verify prior decl cert = some d.footprint ∧
      CheckedSubmissions verifier older prior := by
  cases ok with
  | cons prev verified => exact ⟨rfl, verified, prev⟩

private theorem reports {first second}
    (history : CheckedHistory Valid [] [second, first])
    (empty : first.footprint = ⟨⟨[], []⟩, ⟨[], []⟩⟩) :
    first.dependencyClosure = [] ∧ first.reportedAssumptions = [] ∧
    second.declaration.instanceData.Admissible second.declaration.schemaKinds
      second.declaration.signature := by
  cases history with
  | extend older next =>
    cases older with
    | extend _ old =>
      obtain ⟨parents, uses, deps, assumptions⟩ := old.exactReports
      rw [empty] at uses assumptions
      cases parents
      · exact ⟨deps, assumptions, next.instanceValid⟩
      · cases uses

private theorem formation_scope {earlier v h l ls bs} {c : Claim}
    (inv : Ordinary.Telescope (Call earlier) [] c.type c.body l ls)
    (body : (bounded v h c.typing).Admissible [] (signature (ls ++ bs))) :
    (bounded v h (c.formation l)).Admissible [] (signature (ls ++ bs)) := by
  have mem : l ∈ ls := by
    generalize c.type = A, c.body = t at inv
    cases inv <;> simp
  have sub : ∀ k ∈ (bounded v h (c.formation l)).usedLevels (signature (ls ++ bs)),
      k ∈ (bounded v h c.typing).usedLevels (signature (ls ++ bs)) := by
    intro k hk
    simp [SchemaInstance.usedLevels, bounded, signature, Claim.formation, Claim.typing,
      Judgment.levels, Judgment.context] at hk ⊢
    grind
  obtain ⟨arity, bounds, scopeOK, fits⟩ := body.levels
  refine ⟨⟨arity, bounds, fun k hk => scopeOK k (sub k hk), fun k hk => fits k (sub k hk)⟩,
    body.argumentsMatch, rfl, ?_⟩
  exact (Bool.and_eq_true_iff.mp body.judgmentScoped).2

/-- Independent source and typing requirements, indexed by ordinary data.
Neither checker success nor a supplied parser or replay witness is a premise. -/
structure Typed (contents base document code : ByteArray) (m : Modules) (v h : Nat)
    (decl : Declaration) (b : Claim) (bl : Level) (bs : List Level)
    (a : Application) (c : Claim) (l : Level) (ls : List Level)
    (ms : List SourceFiles.File) (dep client : SourceFiles.FileKey)
    (first second : CheckedDeclaration) : Prop where
  manifest : ManifestSource contents m
  ordinary : Ordinary.Typed base v h decl b bl bs
  selected : Selection document code
  syntaxOK : ClientSource code a
  snapshot : Snapshot contents base document code m a ms dep client
  resolved : ClientResolves a decl.name.text b.body c
  inventory : Ordinary.Telescope (Call b.typing) [] c.type c.body l ls
  typeScope : (bounded v h (c.formation l)).Admissible [] (signature (ls ++ bs))
  bodyScope : (bounded v h c.typing).Admissible [] (signature (ls ++ bs))
  formation : Derivable (limits v h) (c.formation l)
  typing : Derivable (limits v h) c.typing
  baseEntry : first.declaration =
    ⟨⟨dep.owner, dep.revision, dep.path, [], decl.name.text⟩, [], signature bs, bounded v h b.typing⟩
  clientEntry : second.declaration =
    ⟨⟨client.owner, client.revision, client.path, [], a.decl.name.text⟩, [],
      signature (ls ++ bs), bounded v h c.typing⟩
  baseLedger : first.footprint = ⟨⟨[], []⟩, ⟨[], []⟩⟩
  closed : first.dependencyClosure = [] ∧ first.reportedAssumptions = []
  use : second.footprint = ⟨⟨[⟨first.key, b.typing⟩], []⟩, ⟨[], []⟩⟩
  closure : second.dependencyClosure = [first.key] ∧ second.reportedAssumptions = []

/-- Success on the original ordered input yields the independent judgment.
The replay facts are separate so the judgment needs no certificate as input.
The returned value itself carries the equations for preparation and history,
so the proof can use them directly without unfolding the outer success test. -/
theorem check_sound {p v h} {r : Checked p v h} (_ok : check p v h = .ok r) :
    Typed p.contents p.base p.client r.data.code p.modules v h
      r.data.base.decl r.data.base.claim r.data.base.level r.data.base.levels
      r.data.application r.data.claim r.data.evidence.formation.level r.data.evidence.levels
      r.data.modules r.data.depKey r.data.clientKey r.first r.second ∧
    ClosedReplay (limits v h) (r.data.base.claim.formation r.data.base.level) r.data.base.typeProof ∧
    ClosedReplay (limits v h) r.data.base.claim.typing r.data.base.bodyProof ∧
    ClosedReplay (limits v h) (r.data.claim.formation r.data.evidence.formation.level)
      r.data.evidence.formation.proof ∧
    verifier.verify [r.first] r.second.declaration { tree := r.data.evidence.typing } =
      some r.second.footprint := by
  obtain ⟨base, snapshot, keys, generated⟩ := prepared_ok r.compiled
  obtain ⟨ordinary, form, body⟩ := checkFile_sound base
  have subs := checkDeclarations_submissions verifier r.history
  obtain ⟨clientEq, verified, previous⟩ := sub_head subs
  obtain ⟨baseEq, _, _⟩ := sub_head previous
  obtain ⟨_, _, replayed, _⟩ := verifier_replay verified
  have replayOK : Replays (limits v h) [r.first] ⟨[], [], []⟩ r.data.claim.body
      r.data.claim.type r.data.evidence.typing := Option.isSome_iff_exists.mpr ⟨_, replayed⟩
  have inv := synthesis_at (rule := Call r.data.base.claim.typing) []
    (call_ok (dep := r.data.dependency) rfl) generated replayOK rfl
  obtain ⟨_, _, empty, use, deps, assumptions⟩ := r.linked
  obtain ⟨noDeps, noAssumptions, scopeOK⟩ := reports (run_sound r.history).1 empty
  rw [clientEq] at scopeOK
  refine ⟨?_, form, body, closed_of_verify r.formed, ?_⟩
  · refine ⟨manifest_sound p.ordered, ordinary, literate_sound r.data.extracted,
      application_sound r.data.parsed, snapshot_of_files snapshot r.data.ordered keys,
      Application.resolve_sound r.data.resolved, inv, formation_scope inv scopeOK,
      scopeOK, (checker _).sound r.formed, r.sound.2.2.2.2.2.1, baseEq, clientEq,
      empty, ⟨noDeps, noAssumptions⟩, ?_, ?_⟩
    · unfold CheckedDeclaration.key
      rw [baseEq]
      exact use
    · unfold CheckedDeclaration.key
      rw [baseEq]
      exact ⟨deps, assumptions⟩
  · rw [clientEq]
    exact verified

end RzkSource.Project
