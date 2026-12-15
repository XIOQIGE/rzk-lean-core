import RzkSource.Functions.Enclosing

/-!
# Compose two final-binder discharges

Carry the first substituted typing tree as the body premise of the second
discharge. The second typing and typed Π-β comparison use that same body and
codomain. The two expected uses are inputs to the check, ordered by replay.
The caller chooses the dependencies and supplies the local certificate.
-/

namespace RzkSource.Functions.NamedComposition
open RzkCore RzkCore.FullVerify RzkSource.Synthesis

private def empty : Context := ⟨[], [], []⟩

/-- Read the last remaining ordinary binder. The first typing tree is
replayed at the exact body judgment of that binder. -/
def compose (first : Enclosing.Input) (next : DeclarationUse) :
    Option NamedSubstitution.Request := do
  let frame ← first.frames.getLast?
  let .hasType ⟨[], [], []⟩ value domain := next.expected | none
  let (outer, contextProof) := first.frames.dropLast.foldl (fun (Γ, p) f =>
    (Γ.withTerm f.domain, core (.extend f.domain f.level) [p, f.proof])) (empty, core .base)
  guard (decide (domain = frame.domain ∧ first.request.outer = outer.withTerm domain))
  return ⟨next.key, value, outer, contextProof, domain, first.request.resultType,
    first.request.result, frame.level, first.resultLevel, frame.proof, first.resultProof,
    first.request.typingProof⟩

def limits (values : List Nat) (height : Nat) : UniverseLimits :=
  ⟨values.length, fun i => values[i]?.getD 0, height⟩

/-- The full declarations expected by the consumer, in traversal order. -/
structure ExpectedUses where
  first : DeclarationUse
  second : DeclarationUse

def ExpectedUses.typingLedger (uses : ExpectedUses) : DeclarationFootprint :=
  ⟨⟨[uses.first, uses.second], []⟩, ⟨[], []⟩⟩

def ExpectedUses.comparisonLedger (uses : ExpectedUses) : DeclarationFootprint :=
  ⟨⟨[], []⟩, ⟨[uses.first, uses.second], []⟩⟩

def Resolves (values : List Nat) (height : Nat) (prior : List CheckedDeclaration)
    (u : DeclarationUse) : Prop :=
  (u.key.levelValues = values ∧ u.key.height = height) ∧
    ∃ d ∈ prior, d.key = u.key ∧ d.declaration.instanceData.judgment = u.expected

private def resolves (values : List Nat) (height : Nat) (prior : List CheckedDeclaration)
    (u : DeclarationUse) : Bool :=
  decide (u.key.levelValues = values ∧ u.key.height = height) &&
    prior.any (fun d => decide (d.key = u.key ∧ d.declaration.instanceData.judgment = u.expected))

private theorem resolves_iff {values height prior u} :
    resolves values height prior u = true ↔ Resolves values height prior u := by
  simp only [resolves, Resolves, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]

def checkTyping (L : UniverseLimits) (prior : List CheckedDeclaration)
    (r : NamedSubstitution.Request) (uses : ExpectedUses) : Bool :=
  decide (ContextReplay.footprint L prior false r.typing r.typingProof = some uses.typingLedger)

def checkComparison (L : UniverseLimits) (prior : List CheckedDeclaration)
    (r : NamedSubstitution.Request) (uses : ExpectedUses) : Bool :=
  decide (ContextReplay.footprint L prior false r.comparison r.comparisonProof =
    some uses.comparisonLedger)

/-- Compare both replay ledgers with the independent full uses at these bounds.
Use `run` to verify the supplied prefix as well. -/
def check (values : List Nat) (height : Nat) (prior : List CheckedDeclaration)
    (first : Enclosing.Input) (next : DeclarationUse) (uses : ExpectedUses) : Bool :=
  match compose first next with
  | none => false
  | some r =>
    resolves values height prior uses.first && resolves values height prior uses.second &&
      checkTyping (limits values height) prior r uses &&
      checkComparison (limits values height) prior r uses

/-- Both exact replays and both full lookups concern the same prefix and bounds. -/
structure Accepted (values : List Nat) (height : Nat) (prior : List CheckedDeclaration)
    (r : NamedSubstitution.Request) (uses : ExpectedUses) : Prop where
  first : Resolves values height prior uses.first
  second : Resolves values height prior uses.second
  typing : (replay (limits values height) prior false r.typing r.typingProof).map Result.footprint =
    some uses.typingLedger
  comparison :
    (replay (limits values height) prior false r.comparison r.comparisonProof).map Result.footprint =
      some uses.comparisonLedger

theorem check_iff {values height prior first next uses} :
    check values height prior first next uses = true ↔
      ∃ r, compose first next = some r ∧ Accepted values height prior r uses := by
  cases h : compose first next with
  | none => simp [check, h]
  | some r =>
    simp only [check, h, Option.some.injEq, exists_eq_left', Bool.and_eq_true, resolves_iff,
      checkTyping, checkComparison, decide_eq_true_eq, ContextReplay.footprint_agrees]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      exact ⟨a, b, c, d⟩
    · intro accepted
      exact ⟨⟨⟨accepted.first, accepted.second⟩, accepted.typing⟩, accepted.comparison⟩

private theorem Resolves.derivable {values height prior u inputs}
    (h : Resolves values height prior u) (history : FullVerify.run [] inputs = some prior) :
    Derivable (limits values height) u.expected := by
  obtain ⟨⟨vs, ht⟩, d, mem, key, goal⟩ := h
  rw [← goal]
  suffices bound : d.declaration.instanceData.limits = limits values height from
    bound ▸ FullVerify.closed_sound history d mem
  change atKey d.key = limits values height
  simp only [key, atKey, limits, vs, ht]

/-- Resolve the two uses in the verified assumption-free prefix, then
discharge the support of both replay results at those same bounds. -/
theorem Accepted.sound {values height prior r uses inputs}
    (h : Accepted values height prior r uses) (history : FullVerify.run [] inputs = some prior) :
    Derivable (limits values height) uses.first.expected ∧
    Derivable (limits values height) uses.second.expected ∧
    Derivable (limits values height) r.typing ∧ Derivable (limits values height) r.comparison := by
  have first := h.first.derivable history
  have second := h.second.derivable history
  obtain ⟨typing, _, ht⟩ := Option.map_eq_some_iff.mp h.typing
  obtain ⟨comparison, _, hc⟩ := Option.map_eq_some_iff.mp h.comparison
  refine ⟨first, second, typing.sound ?_, comparison.sound ?_⟩
  · simp [ht, ExpectedUses.typingLedger, Supports, ReplaySupport, first, second]
  · simp [hc, ExpectedUses.comparisonLedger, Supports, ReplaySupport, first, second]

/-- Verify the entire prefix before attempting the two dependent replays. -/
def run (values : List Nat) (height : Nat)
    (inputs : List (DeclarationSubmission FullVerify.Certificate))
    (first : Enclosing.Input) (next : DeclarationUse) (uses : ExpectedUses) : Bool :=
  match FullVerify.run [] inputs with
  | none => false
  | some prior => check values height prior first next uses

theorem run_sound {values height inputs first next uses}
    (ok : run values height inputs first next uses = true) :
    ∃ prior r, FullVerify.run [] inputs = some prior ∧ compose first next = some r ∧
      Accepted values height prior r uses ∧
      Derivable (limits values height) uses.first.expected ∧
      Derivable (limits values height) uses.second.expected ∧
      Derivable (limits values height) r.typing ∧ Derivable (limits values height) r.comparison := by
  cases history : FullVerify.run [] inputs with
  | none => simp [run, history] at ok
  | some prior =>
    have checked : check values height prior first next uses = true := by
      simpa only [run, history] using ok
    obtain ⟨r, hr, accepted⟩ := check_iff.mp checked
    exact ⟨prior, r, rfl, hr, accepted, accepted.sound history⟩

end RzkSource.Functions.NamedComposition
