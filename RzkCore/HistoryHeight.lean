import RzkCore.FullVerify
import RzkCore.Height

/-!
# Universe heights for an actual checked declaration closure

There are two bounds. The submitted level inventory has an exact minimum
at the supplied valuations. The recorded heights suffice to raise the
checked derivations, even if an intermediate conversion level was omitted
from that inventory. Neither operation changes a declaration key.
-/

namespace RzkCore

/-- A fixed valuation makes the finite inventory bound least. -/
theorem requiredUniverseHeight_le_iff {ρ : Nat → Nat} {levels : List Level} {n : Nat} :
    requiredUniverseHeight ρ levels ≤ n ↔ LevelsFit ρ n levels := by
  refine ⟨fun h => (levelsFit_requiredUniverseHeight ρ levels).mono h, ?_⟩
  induction levels with
  | nil => exact fun _ => Nat.zero_le _
  | cons l ls ih =>
    intro fit
    exact Nat.max_le.mpr ⟨fit l (by simp), ih fun m hm => fit m (List.mem_cons_of_mem _ hm)⟩

namespace FullVerify.HistoryHeight

def inventory (d : CheckedDeclaration) : List Level :=
  d.declaration.instanceData.usedLevels d.declaration.signature

def localHeight (d : CheckedDeclaration) : Nat :=
  requiredUniverseHeight d.declaration.instanceData.limits.valuation (inventory d)

/-- Filter by complete keys in the existing transitive report. A repeated
use needs no extra height. The original ledgers remain unchanged. -/
def selected (ds : List CheckedDeclaration) (d : CheckedDeclaration) : List CheckedDeclaration :=
  d :: ds.filter fun e => decide (e.key ∈ d.dependencyClosure)

private def maximum (f : CheckedDeclaration → Nat) (xs : List CheckedDeclaration) : Nat :=
  xs.foldr (fun e n => Nat.max (f e) n) 0

def required (ds : List CheckedDeclaration) (d : CheckedDeclaration) : Nat :=
  maximum localHeight (selected ds d)

def recorded (ds : List CheckedDeclaration) (d : CheckedDeclaration) : Nat :=
  maximum (fun e => e.key.height) (selected ds d)

variable {ds : List CheckedDeclaration} {d e : CheckedDeclaration} {n : Nat}
  {allowed : List ExternalAssumption} {inputs : List (DeclarationSubmission Certificate)}

theorem mem_selected :
    e ∈ selected ds d ↔ e = d ∨ e ∈ ds ∧ e.key ∈ d.dependencyClosure := by
  simp only [selected, List.mem_cons, List.mem_filter, decide_eq_true_eq]

private theorem maximum_le {xs : List CheckedDeclaration} {f : CheckedDeclaration → Nat} :
    maximum f xs ≤ n ↔ ∀ e ∈ xs, f e ≤ n := by
  induction xs with
  | nil => simp [maximum]
  | cons x xs ih =>
    change Nat.max (f x) (maximum f xs) ≤ n ↔ _
    rw [Nat.max_le, ih, List.forall_mem_cons]

theorem required_le_iff :
    required ds d ≤ n ↔ ∀ e ∈ selected ds d,
      LevelsFit e.declaration.instanceData.limits.valuation n (inventory e) := by
  simp only [required, maximum_le, localHeight, requiredUniverseHeight_le_iff]

theorem recorded_le_iff :
    recorded ds d ≤ n ↔ ∀ e ∈ selected ds d, e.key.height ≤ n :=
  maximum_le

/-- Every key in the report has its actual checked entry in the selection. -/
theorem covers (runOk : run allowed inputs = some ds) (hd : d ∈ ds) :
    ∀ k ∈ d.dependencyClosure, ∃ e ∈ selected ds d, e.key = k := by
  intro k hk
  obtain ⟨e, he, eq⟩ := ((run_sound runOk).2 d hd).1 k hk
  exact ⟨e, mem_selected.mpr (.inr ⟨he, eq.symm ▸ hk⟩), eq⟩

theorem mem_history (hd : d ∈ ds) (he : e ∈ selected ds d) : e ∈ ds := by
  rcases mem_selected.mp he with rfl | h
  · exact hd
  · exact h.1

private theorem parents_same {prior parents : List CheckedDeclaration}
    {uses : List DeclarationUse} {i : SchemaInstance}
    (resolved : UsesResolved prior uses parents) (agree : ∀ u ∈ uses, same i u.key) :
    ∀ e ∈ parents, e ∈ prior ∧ same i e.key := by
  induction uses generalizing parents with
  | nil => cases parents <;> simp_all [UsesResolved]
  | cons u us ih =>
    cases parents with
    | nil => cases resolved
    | cons p ps =>
      obtain ⟨mem, key, _, tail⟩ := resolved
      intro e he
      rcases List.mem_cons.mp he with rfl | h
      · exact ⟨mem, key.symm ▸ agree u (by simp)⟩
      · exact ih tail (fun v hv => agree v (List.mem_cons_of_mem _ hv)) e h

private theorem closure_same (hist : CheckedHistory Valid allowed ds) :
    ∀ d ∈ ds, ∀ k ∈ d.dependencyClosure, same d.declaration.instanceData k := by
  induction hist with
  | empty => simp
  | extend _ ok ih =>
    intro d hd k hk
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨parents, resolved, report, _⟩ := ok.exactReports
      rw [report] at hk
      obtain ⟨p, hp, path⟩ := List.mem_flatMap.mp hk
      obtain ⟨mem, direct⟩ := parents_same resolved ok.certificateValid.imports p hp
      rcases List.mem_cons.mp path with rfl | tail
      · exact direct
      · have indirect := ih p mem k tail
        exact ⟨indirect.1.trans direct.1, indirect.2.trans direct.2⟩
    · exact ih d hd k hk

/-- The ordinary verifier requires matching assignments on edges. The
same agreement reaches even imports used only in an ancestor's conversion. -/
theorem selected_same (runOk : run allowed inputs = some ds) (hd : d ∈ ds)
    (he : e ∈ selected ds d) : same d.declaration.instanceData e.key := by
  rcases mem_selected.mp he with rfl | h
  · exact ⟨rfl, rfl⟩
  · exact closure_same (run_sound runOk).1 d hd _ h.2

theorem recorded_eq (runOk : run allowed inputs = some ds) (hd : d ∈ ds) :
    recorded ds d = d.key.height := by
  apply Nat.le_antisymm
  · exact recorded_le_iff.mpr fun _ he => Nat.le_of_eq (selected_same runOk hd he).2
  · exact (recorded_le_iff.mp (Nat.le_refl _)) d (mem_selected.mpr (.inl rfl))

private theorem admissible (hist : CheckedHistory Valid allowed ds) :
    ∀ e ∈ ds, e.declaration.instanceData.Admissible e.declaration.schemaKinds
      e.declaration.signature := by
  induction hist with
  | empty => simp
  | extend _ ok ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ok.instanceValid
    · exact ih _ he

/-- The joint inventory bound retains the constraints and level scopes
of each selected instance, even when the surrounding history is mixed. -/
theorem levels_admissible (runOk : run allowed inputs = some ds) (hd : d ∈ ds)
    (he : e ∈ selected ds d) (h : required ds d ≤ n) :
    ({e.declaration.instanceData with height := n} : SchemaInstance).LevelsAdmissible
      e.declaration.signature := by
  have ok := (admissible (run_sound runOk).1 e (mem_history hd he)).levels
  exact ⟨ok.1, ok.2.1, ok.2.2.1, required_le_iff.mp h e he⟩

theorem required_le_recorded (runOk : run allowed inputs = some ds) (hd : d ∈ ds) :
    required ds d ≤ recorded ds d := by
  apply required_le_iff.mpr
  intro e he
  have ok := (admissible (run_sound runOk).1 e (mem_history hd he)).levels
  exact ok.2.2.2.mono (recorded_le_iff.mp (Nat.le_refl _) e he)

/-- Raise the actual checked derivations without changing declaration
identity or dropping evidence for authorized external assumptions. -/
theorem derive (runOk : run allowed inputs = some ds) (hd : d ∈ ds)
    (external : ∀ a ∈ allowed, Derivable (atKey a.use.key) a.use.expected)
    (h : recorded ds d ≤ n) (he : e ∈ selected ds d) :
    Derivable {e.declaration.instanceData.limits with height := n}
      e.declaration.instanceData.judgment :=
  (project (run_sound runOk).1 external e (mem_history hd he)).raiseHeight
    (recorded_le_iff.mp h e he)

end FullVerify.HistoryHeight
end RzkCore
