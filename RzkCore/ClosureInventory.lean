import RzkCore.RuleGuards

/-!
# Level inventories of checked declaration closures

Replay each submitted tree at its original prefix. Keep the proof and
conversion reports intact and account separately for schema arguments.
All results concern the original ordinary verifier and the original keys.
-/

namespace RzkCore.FullVerify.ClosureInventory

structure Row where
  entry : CheckedDeclaration
  report : LevelTrace.Report
  schema : DeclarationDependencies
  levels : List Level

private def collect : List (DeclarationSubmission Certificate) → List CheckedDeclaration →
    Option (List Row)
  | [], [] => some []
  | ⟨_, some c⟩ :: ss, d :: prior => do
    let i := d.declaration.instanceData
    let (report, ls) ← LevelTrace.inspect i.limits prior false i.judgment c.tree
    let args ← checkSchemaReferences prior d.declaration i.args c.schemaReferences
    let rows ← collect ss prior
    return ⟨d, report, args, HistoryHeight.inventory d ++ ls ++
      c.schemaReferences.flatMap CertificateReference.schemaLevels⟩ :: rows
  | _, _ => none

/-- Inputs are submitted oldest first. Rows follow the newest-first order of `run`. -/
def audit (allowed : List ExternalAssumption) (inputs : List (DeclarationSubmission Certificate)) :
    Option (List Row) :=
  (run allowed inputs).bind (collect inputs.reverse)

/-- Relate every report to the actual certificate and the exact prior entries
used to check it. Both assumption lists are part of the footprint equality. -/
inductive Aligned : List (DeclarationSubmission Certificate) → List CheckedDeclaration →
    List Row → Prop where
  | nil : Aligned [] [] []
  | cons {ss prior rows} {d : CheckedDeclaration} {c : Certificate}
      {r : LevelTrace.Report} {ls args} (prev : Aligned ss prior rows)
      (verified : verifier.verify prior d.declaration c = some d.footprint)
      (trace : LevelTrace.inspect d.declaration.instanceData.limits prior false
        d.declaration.instanceData.judgment c.tree = some (r, ls))
      (schema : checkSchemaReferences prior d.declaration d.declaration.instanceData.args
        c.schemaReferences = some args)
      (fp : d.footprint = {r.footprint with proofDeps := r.footprint.proofDeps.append args}) :
      Aligned (⟨d.declaration, some c⟩ :: ss) (d :: prior)
        (⟨d, r, args, HistoryHeight.inventory d ++ ls ++
          c.schemaReferences.flatMap CertificateReference.schemaLevels⟩ :: rows)

variable {allowed : List ExternalAssumption} {inputs ss : List (DeclarationSubmission Certificate)}
  {ds : List CheckedDeclaration} {rows : List Row} {root row : Row} {n : Nat}

private theorem collect_exact (checked : CheckedSubmissions verifier ss ds) :
    ∃ rs, collect ss ds = some rs ∧ Aligned ss ds rs := by
  induction checked with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons older prior d c _ verified ih =>
    obtain ⟨rs, hrows, prev⟩ := ih
    obtain ⟨res, args, replayOk, schema, fp⟩ := verifier_replay verified
    have success : (LevelTrace.inspect d.declaration.instanceData.limits prior false
        d.declaration.instanceData.judgment c.tree).isSome = true := by
      rw [LevelTrace.inspect_isSome, replayOk]
      rfl
    obtain ⟨⟨r, ls⟩, trace⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨other, eq, ledger⟩ := (LevelTrace.exact_replay (LevelTrace.inspect_exact trace).1).1
    have sameResult := Option.some.inj (eq.symm.trans replayOk)
    subst other
    refine ⟨_, ?_, .cons prev verified trace schema ?_⟩
    · simp [collect, trace, schema, hrows]
    · rw [ledger, fp]

theorem audit_isSome (allowed : List ExternalAssumption)
    (inputs : List (DeclarationSubmission Certificate)) :
    (audit allowed inputs).isSome = (run allowed inputs).isSome := by
  unfold audit
  cases h : run allowed inputs with
  | none => rfl
  | some ds =>
    obtain ⟨rs, eq, _⟩ := collect_exact (checkDeclarations_submissions verifier h)
    simp [eq]

theorem Aligned.entries (h : Aligned ss ds rows) : rows.map Row.entry = ds := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp only [List.map_cons, ih]

theorem exact_run (ok : audit allowed inputs = some rows) :
    run allowed inputs = some (rows.map Row.entry) ∧
      Aligned inputs.reverse (rows.map Row.entry) rows := by
  obtain ⟨ds, success, eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rs, eq', h⟩ := collect_exact (checkDeclarations_submissions verifier success)
  have := Option.some.inj (eq'.symm.trans eq)
  subst rs
  rw [h.entries]
  exact ⟨success, h⟩

def selected (rows : List Row) (root : Row) : List Row :=
  root :: rows.filter fun r => decide (r.entry.key ∈ root.entry.dependencyClosure)

def height (rows : List Row) (root : Row) : Nat :=
  (selected rows root).foldr (fun r n => Nat.max
    (requiredUniverseHeight r.entry.declaration.instanceData.limits.valuation r.levels) n) 0

theorem selected_entries (rows : List Row) (root : Row) :
    (selected rows root).map Row.entry = HistoryHeight.selected (rows.map Row.entry) root.entry := by
  simp only [selected, HistoryHeight.selected, List.map_cons, List.filter_map, Function.comp_def]

/-- Every transitive import has a selected row, including imports appearing
only inside a conversion or in schema arguments. -/
theorem covers (ok : audit allowed inputs = some rows) (rootOk : root ∈ rows) :
    ∀ k ∈ root.entry.dependencyClosure, ∃ r ∈ selected rows root, r.entry.key = k := by
  intro k hk
  obtain ⟨e, he, eq⟩ := HistoryHeight.covers (exact_run ok).1 (List.mem_map_of_mem rootOk) k hk
  rw [← selected_entries] at he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact ⟨r, hr, eq⟩

theorem height_le_iff :
    height rows root ≤ n ↔ ∀ r ∈ selected rows root,
      LevelsFit r.entry.declaration.instanceData.limits.valuation n r.levels := by
  unfold height
  induction selected rows root with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldr_cons, Nat.max_le, requiredUniverseHeight_le_iff, ih, List.forall_mem_cons]

theorem Aligned.levels (h : Aligned ss ds rows) (hr : row ∈ rows) :
    ∃ ls, row.levels = HistoryHeight.inventory row.entry ++ ls ∧
      ∀ l ∈ ls, row.entry.declaration.instanceData.limits.Allows l := by
  induction h with
  | nil => cases hr
  | cons _ _ trace schema _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨_, List.append_assoc _ _ _, ?_⟩
      intro l hl
      rcases List.mem_append.mp hl with visit | arg
      · exact LevelTrace.inspect_allows trace l visit
      · exact checkSchemaReferences_allows schema l arg
    · exact ih hr

private theorem mem_rows (rootOk : root ∈ rows) (hr : row ∈ selected rows root) :
    row ∈ rows := by
  rcases List.mem_cons.mp hr with rfl | h
  · exact rootOk
  · exact (List.mem_filter.mp h).1

theorem submitted_le_height (ok : audit allowed inputs = some rows) (rootOk : root ∈ rows) :
    HistoryHeight.required (rows.map Row.entry) root.entry ≤ height rows root := by
  apply HistoryHeight.required_le_iff.mpr
  rw [← selected_entries]
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  obtain ⟨ls, eq, _⟩ := (exact_run ok).2.levels (mem_rows rootOk hr)
  have fit := height_le_iff.mp (Nat.le_refl _) r hr
  rw [eq] at fit
  exact fun l hl => fit l (List.mem_append_left _ hl)

theorem allows (ok : audit allowed inputs = some rows) (hr : row ∈ rows) :
    ∀ l ∈ row.levels, row.entry.declaration.instanceData.limits.Allows l := by
  obtain ⟨success, h⟩ := exact_run ok
  obtain ⟨ls, eq, extra⟩ := h.levels hr
  have hd := List.mem_map_of_mem (f := Row.entry) hr
  have fit := HistoryHeight.levels_admissible success hd
    (HistoryHeight.mem_selected.mpr (.inl rfl))
    (Nat.le_trans (HistoryHeight.required_le_recorded success hd)
      (Nat.le_of_eq (HistoryHeight.recorded_eq success hd)))
  rw [eq]
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · have arity : row.entry.declaration.instanceData.limits.arity =
        row.entry.declaration.signature.arity := fit.1
    exact ⟨arity.symm ▸ fit.2.2.1 l hl, fit.2.2.2 l hl⟩
  · exact extra l hl

theorem height_le_recorded (ok : audit allowed inputs = some rows) (rootOk : root ∈ rows) :
    height rows root ≤ HistoryHeight.recorded (rows.map Row.entry) root.entry := by
  apply height_le_iff.mpr
  intro r hr l hl
  have bound := HistoryHeight.recorded_le_iff.mp
    (Nat.le_refl (HistoryHeight.recorded (rows.map Row.entry) root.entry))
  rw [← selected_entries] at bound
  exact Nat.lt_of_lt_of_le (allows ok (mem_rows rootOk hr) l hl).2
    (bound r.entry (List.mem_map_of_mem hr))

/-- Least height for these executable level tests with arities and valuations
unchanged. Reference identity still requires the original recorded height. -/
theorem height_checks_iff (ok : audit allowed inputs = some rows) (rootOk : root ∈ rows) :
    height rows root ≤ n ↔ ∀ r ∈ selected rows root,
      r.levels.all ({r.entry.declaration.instanceData.limits with height := n} :
        UniverseLimits).checkLevel = true := by
  simp only [height_le_iff, List.all_eq_true, UniverseLimits.checkLevel, Bool.and_eq_true,
    Level.checkScope_iff, decide_eq_true_eq]
  constructor
  · exact fun fit r hr l hl => ⟨(allows ok (mem_rows rootOk hr) l hl).1, fit r hr l hl⟩
  · exact fun h r hr l hl => (h r hr l hl).2

/-- Recover the actual checked judgments at any height covering the original
recorded bound. No change to dependency keys or to the external hypotheses. -/
theorem derive (ok : audit allowed inputs = some rows) (rootOk : root ∈ rows)
    (external : ∀ a ∈ allowed, Derivable (atKey a.use.key) a.use.expected)
    (h : HistoryHeight.recorded (rows.map Row.entry) root.entry ≤ n)
    (hr : row ∈ selected rows root) :
    Derivable {row.entry.declaration.instanceData.limits with height := n}
      row.entry.declaration.instanceData.judgment := by
  apply HistoryHeight.derive (exact_run ok).1 (List.mem_map_of_mem rootOk) external h
  rw [← selected_entries]
  exact List.mem_map_of_mem hr

end RzkCore.FullVerify.ClosureInventory
