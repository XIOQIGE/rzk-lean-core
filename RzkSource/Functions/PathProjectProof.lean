import RzkSource.Functions.PathProject

/-! Source correspondence for G0.14, from the three byte arrays read
by the driver. No caller-provided certificate or source name is needed. -/

namespace RzkSource.Functions.PathProject
open RzkCore
open RzkSource.Project (Modules ManifestSource manifest_sound)

/-- Independent of the certificate and of the checker. The earlier type
and value in the source judgment are the same ones used for substitution,
for the local β comparison, and for the two dependency occurrences. -/
structure Typed (contents base document code : ByteArray) (m : Modules) (v h : Nat)
    (texts : Texts contents base document code)
    (dep : Definition) (b : Claim) (bl : Level) (bs : List Level)
    (a : Header) (client : Definition) (l : Level) (ls : List Level)
    (slot : Slot) (level : Level) (sig : SchemaSignature)
    (first second : CheckedDeclaration) : Prop where
  manifest : ManifestSource contents m
  earlier : ProfileTyped .paths base v h dep b bl bs
  selection : Selection document code
  localTyping : ProfileTyped .paths code v h client (slot.before b) l ls
    (fun bytes => ClientSource bytes a)
  resolution : ResolvesImport m dep a client
  files : texts.files m a =
    [⟨texts.dependency m, [], []⟩, ⟨texts.consumer m, [texts.dependency m], []⟩]
  arity : client.domains.length = slot.domains.length + 1
  head : slot.usesSlot = true
  comparison : Derivable (limits v h) (slot.beta b)
  formation : Derivable (limits v h) ((slot.after b).formation level)
  typing : Derivable (limits v h) (slot.after b).typing
  baseEntry : first.declaration = declaration (texts.dependency m) dep.name.text (signature bs) v h b
  clientEntry : second.declaration =
    declaration (texts.consumer m) client.name.text sig v h (slot.after b)
  reports : Reports first second
  ledger : second.footprint = ⟨⟨[⟨first.key, b.typing⟩], []⟩, ⟨[⟨first.key, b.typing⟩], []⟩⟩
  closed : second.reportedAssumptions = []

variable {p : Project.Input} {v h : Nat} (r : Checked p v h)

/-- In particular, `Checked.ledger_exact` from the enclosing verifier
applies to this very pair, including the selected comparison proof. -/
theorem Checked.replayed :
    Enclosing.Checked r.sources.prefixInput (r.sources.consumer r.slot r.sig) r.input
      r.second [r.first] := by
  obtain ⟨entry, prior, eq, checked⟩ := Enclosing.run_sound r.history
  cases eq
  exact checked

private theorem dependency_eq {f g first second}
    (aligned : CheckedSubmissions Enclosing.verifier [g, f] [second, first]) :
    first.declaration = f.declaration := by
  cases aligned with
  | cons prev _ =>
    cases prev
    rfl

/-- Both scope resolutions and the original G0.13 typing are retained,
even though the exported declaration has one fewer binder. -/
theorem check_sound {r : Checked p v h} (_ok : check p v h = .ok r) :
    Typed p.contents p.base p.client r.sources.code p.modules v h r.sources.texts
      r.sources.base.decl r.sources.base.claim r.sources.base.level r.sources.base.levels
      r.sources.client.header r.sources.client.localFile.decl
      r.sources.client.localFile.level r.sources.client.localFile.levels
      r.slot r.input.level r.sig r.first r.second ∧
    Enclosing.Checked r.sources.prefixInput (r.sources.consumer r.slot r.sig) r.input
      r.second [r.first] := by
  have checked := r.replayed
  obtain ⟨arity, before, head, earlier, beta, formed⟩ := r.matched
  have first : r.first.declaration = r.sources.dependency := dependency_eq checked.submissions
  refine ⟨⟨manifest_sound p.ordered, r.sources.base.judgment, r.sources.selection, ?_,
    r.sources.resolved, ?_, arity, head, ?_, ?_, ?_, first, checked.declaration,
    r.reports, ?_, checked.reported⟩, checked⟩
  · rw [← before]
    exact r.sources.client.localFile.judgment
  · unfold Texts.files
    rw [r.sources.resolved.moduleName]
  · rw [← beta]
    exact checked.comparison
  · rw [← formed]
    exact checked.formation
  · have ht := checked.typing
    rw [← checked.accepted.claim] at ht
    exact ht
  · rw [checked.footprint, earlier]
    unfold CheckedDeclaration.key
    rw [first]

end RzkSource.Functions.PathProject
