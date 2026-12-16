import RzkSource.C1.OrderedProject

/-! Successful installed checks account for every declaration and each exact
reference back through strictly earlier manifest entries to its section. -/

namespace RzkSource.C1.OrderedProject

open RzkCore.C1.Judgment (CheckedTyping)

/-- A trace witnesses the exact earlier row at every step. The earlier row's
tail must itself be justified in the strict prefix before that row. -/
inductive CheckedTrace (base : ModuleFile) (h : Header) : List (Entry h) → DependencyTrace → Prop
  | terminal (rows : List (Entry h)) :
      CheckedTrace base h rows (.section (parameterKey base h))
  | reference {before after : List (Entry h)} {row : Entry h}
      (earlier : CheckedTrace base h before row.result.trace) :
      CheckedTrace base h (before ++ row :: after) (.reference row.key row.result.trace)

theorem CheckedTrace.assumption_eq {base h rows trace}
    (checked : CheckedTrace base h rows trace) : trace.assumption = parameterKey base h := by
  induction checked with
  | terminal => rfl
  | reference _ ih => exact ih

private theorem resolved_trace {base h prior expected body result}
    (resolved : Resolves base h prior expected body result)
    (lookup : ∀ earlier ∈ prior, ∃ before after, prior = before ++ earlier :: after ∧
      CheckedTrace base h before earlier.result.trace) :
    CheckedTrace base h prior result.trace := by
  cases resolved with
  | apply => exact .terminal _
  | reference earlier present _ _ =>
    obtain ⟨before, after, split, trace⟩ := lookup earlier present
    rw [split]
    exact .reference trace

private theorem history_entry {base h rows} (history : History base h rows)
    {row : Entry h} (member : row ∈ rows) :
    ∃ before after, rows = before ++ row :: after ∧
      Resolves base h before row.decl.expected.point row.decl.body row.result ∧
      CheckedTrace base h before row.result.trace := by
  induction history generalizing row with
  | start => simp at member
  | @extend prior hist current _ _ resolved ih =>
    rcases List.mem_append.mp member with earlier | last
    · obtain ⟨before, after, split, resolution, trace⟩ := ih earlier
      exact ⟨before, after ++ [current], by simp [split, List.append_assoc], resolution, trace⟩
    · obtain rfl := List.mem_singleton.mp last
      refine ⟨prior, [], rfl, resolved, ?_⟩
      apply resolved_trace resolved
      intro earlier present
      obtain ⟨before, after, split, _, trace⟩ := ih present
      exact ⟨before, after, split, trace⟩

/-- The installed source checker gives the raw-source correspondence and the
actual typed certificate and ordered dependency path for every manifest row. -/
theorem check_sound {manifest payloads p} (accepted : check manifest payloads = .ok p) :
    Corresponds manifest payloads p ∧
    ∀ row ∈ entries p, ∃ before after, entries p = before ++ row :: after ∧
      Resolves p.base p.signature before row.decl.expected.point row.decl.body row.result ∧
      CheckedTrace p.base p.signature before row.result.trace ∧
      CheckedTyping (context p.signature.bound.point)
        (application p.signature.bound.point row.result.actual) (fiber row.decl.expected.point) := by
  have source := processDetailed_sound accepted
  refine ⟨source, fun row member => ?_⟩
  obtain ⟨before, after, split, resolution, trace⟩ := history_entry source.checked member
  exact ⟨before, after, split, resolution, trace, row.result.evidence.sound⟩

end RzkSource.C1.OrderedProject
