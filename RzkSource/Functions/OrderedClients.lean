import RzkSource.Ordered
import RzkSource.Functions.EnclosingInput
import RzkSource.Functions.NamedComposition

/-!
# Ordered discharge of three written parameters

The supported fragment has three final ordinary slots with closed types, a
written universe as result, and one explicit level assignment. The caller
supplies the full selected uses and the ordered prefix. For the proof tree
only, the slots are reversed and rechecked so the existing final-binder
operation visits them in written order. The claims used for acceptance
come from simultaneous substitution in the original resolved telescope.
-/

namespace RzkSource.Functions.OrderedClients
open RzkCore RzkCore.FullVerify RzkSource.Synthesis

/-- Full uses in the order of the final three written slots. -/
structure Uses where
  first : DeclarationUse
  second : DeclarationUse
  third : DeclarationUse

def Uses.ordered (u : Uses) : List DeclarationUse := [u.first, u.second, u.third]

def Uses.typingLedger (u : Uses) : DeclarationFootprint :=
  ⟨⟨u.ordered, []⟩, ⟨[], []⟩⟩

def Uses.comparisonLedger (u : Uses) : DeclarationFootprint :=
  ⟨⟨[], []⟩, ⟨u.ordered, []⟩⟩

private def empty : Context := ⟨[], [], []⟩

/-- Raw targets read from the original claim and full uses. -/
structure Target where
  outerDomains : List Expr
  result : RzkSource.Claim
  betaInput : Expr
  deriving Repr, DecidableEq

def Target.outer (t : Target) : Context := t.outerDomains.foldl Context.withTerm empty

def Target.closed (t : Target) : RzkSource.Claim :=
  ⟨t.outerDomains.foldr Expr.pi t.result.type, t.outerDomains.foldr Expr.lam t.result.body⟩

def Target.leaf (t : Target) : Judgment := .hasType t.outer t.result.body t.result.type

def Target.comparison (t : Target) : Judgment :=
  .termEq t.outer t.betaInput t.result.body t.result.type

inductive Error where
  | unsupportedTelescope
  | slotMismatch
  | historyRejected
  | missingUse
  | layoutRejected
  | replayRejected
  deriving Repr, DecidableEq

private def peel : Nat → RzkSource.Claim → Except Error (List Expr × RzkSource.Claim)
  | 0, c => .ok ([], c)
  | n + 1, ⟨.pi A B, .lam D t⟩ => do
    unless A = D do throw .slotMismatch
    let (outer, leaf) ← peel n ⟨B, t⟩
    return (A :: outer, leaf)
  | _ + 1, _ => .error .unsupportedTelescope

/-- Read both original raw annotations at every slot. Insert the three
closed bodies in a single capture-avoiding substitution, leaving the
outer entries untouched. For the β input, keep the final original slot
bound and insert only the first two bodies. -/
def target (d : Definition) (c : RzkSource.Claim) (u : Uses) : Except Error Target := do
  let outer + 3 := d.domains.length | throw .unsupportedTelescope
  let .univ .. := d.result | throw .unsupportedTelescope
  let (ds, ⟨.pi A (.pi B (.pi C (.univ l))), .lam A' (.lam B' (.lam C' body))⟩) ← peel outer c
    | throw .unsupportedTelescope
  let .hasType ⟨[], [], []⟩ a aTy := u.first.expected | throw .slotMismatch
  let .hasType ⟨[], [], []⟩ b bTy := u.second.expected | throw .slotMismatch
  let .hasType ⟨[], [], []⟩ c cTy := u.third.expected | throw .slotMismatch
  unless [A, B, C] = [aTy, bTy, cTy] ∧ [A', B', C'] = [aTy, bTy, cTy] do
    throw .slotMismatch
  let σ : TermSubst
    | 0 => c
    | 1 => b
    | 2 => a
    | j + 3 => .var j
  let keepLast : TermSubst
    | 0 => .var 0
    | 1 => b.renameTerm Nat.succ
    | 2 => a.renameTerm Nat.succ
    | j + 3 => .var (j + 1)
  return ⟨ds, ⟨(Expr.univ l).substTerm [] σ, body.substTerm [] σ⟩,
    .app (.lam C (body.substTerm [] keepLast)) c⟩

private def lookup (prior : List CheckedDeclaration) (u : DeclarationUse) :
    Option CheckedDeclaration :=
  Ordered.lookup prior (fun d => (d.key, d.declaration.instanceData.judgment)) (u.key, u.expected)

private def useMatches (v h : Nat) (prior : List CheckedDeclaration) (u : DeclarationUse) : Bool :=
  decide (u.key.levelValues = [v] ∧ u.key.height = h) && (lookup prior u).isSome

private theorem matches_iff {v h prior u} :
    useMatches v h prior u = true ↔ NamedComposition.Resolves [v] h prior u := by
  simp only [useMatches, NamedComposition.Resolves, Bool.and_eq_true, decide_eq_true_eq,
    lookup, Ordered.lookup_iff, Prod.mk.injEq]

private theorem earlier_sound {v h prior u inputs}
    (m : NamedComposition.Resolves [v] h prior u) (history : FullVerify.run [] inputs = some prior) :
    Derivable (RzkSource.limits v h) u.expected := by
  obtain ⟨⟨values, height⟩, d, mem, key, goal⟩ := m
  have bounds : d.declaration.instanceData.limits = RzkSource.limits v h := by
    change atKey d.key = _
    simp only [key, atKey, values, height, RzkSource.limits, RzkSource.bounded, SchemaInstance.limits]
  rw [← goal, ← bounds]
  exact FullVerify.closed_sound history d mem

private def reverseSlots {α} (xs : List α) : List α :=
  let n := xs.length - 3
  xs.take n ++ (xs.drop n).reverse

private def layout (d : Definition) : Definition :=
  {d with domains := reverseSlots d.domains, binders := reverseSlots d.binders}

private def close (frames : List Enclosing.Frame) (r : NamedSubstitution.Request)
    (l : Level) : Enclosing.Input :=
  ⟨frames.dropLast, r, l.succ, core (.universe l) [r.contextProof]⟩

private def prepare {bytes v h} (client : ProfileChecked .paths bytes v h)
    (prior : List CheckedDeclaration) (choices : Uses) : Except Error Enclosing.Input := do
  let some first := lookup prior choices.first | throw .missingUse
  let .ok internal := checkDefinition (v := v) (h := h)
      (sourceRule := fun b d => ∃ s, ProfileSource .paths b s ∧ d = layout s)
      (layout client.decl) ⟨_, client.judgment.source, rfl⟩ | throw .layoutRejected
  -- Only the proof data is needed. The returned declaration is never submitted.
  let .ok (_, a) := Enclosing.prepare internal first.declaration first.declaration.source
    | throw .layoutRejected
  let .univ l := a.request.codomain | throw .layoutRejected
  let some b := NamedComposition.compose a choices.second | throw .slotMismatch
  let middle := close a.frames b l
  let some c := NamedComposition.compose middle choices.third | throw .slotMismatch
  return close middle.frames c l

/-- Four exact statements about kernel replay. Formation contributes no
uses. Both typing trees and the β comparison must resolve the independently
supplied full uses, with order and multiplicity preserved. -/
structure Accepted (v h : Nat) (prior : List CheckedDeclaration) (u : Uses)
    (t : Target) (cert : Enclosing.Input) : Prop where
  aligned : cert.claim = t.closed.typing ∧ cert.formation = t.closed.formation cert.level ∧
    cert.request.typing = t.leaf ∧ cert.request.comparison = t.comparison
  resolutions : ∀ use ∈ u.ordered, NamedComposition.Resolves [v] h prior use
  typing : (replay (RzkSource.limits v h) prior false t.closed.typing
    cert.typingProof).map FullVerify.Result.footprint = some u.typingLedger
  formation : (replay (RzkSource.limits v h) prior false (t.closed.formation cert.level)
    cert.formationProof).map FullVerify.Result.footprint = some ⟨⟨[], []⟩, ⟨[], []⟩⟩
  leaf : (replay (RzkSource.limits v h) prior false t.leaf
    cert.request.typingProof).map FullVerify.Result.footprint = some u.typingLedger
  comparison : (replay (RzkSource.limits v h) prior false t.comparison
    cert.request.comparisonProof).map FullVerify.Result.footprint = some u.comparisonLedger

private def check (v h : Nat) (prior : List CheckedDeclaration) (u : Uses) (t : Target)
    (cert : Enclosing.Input) : Bool :=
  let L := RzkSource.limits v h
  decide (cert.claim = t.closed.typing ∧ cert.formation = t.closed.formation cert.level ∧
    cert.request.typing = t.leaf ∧ cert.request.comparison = t.comparison) &&
    u.ordered.all (useMatches v h prior) &&
    decide (ContextReplay.footprint L prior false t.closed.typing cert.typingProof =
      some u.typingLedger) &&
    decide (ContextReplay.footprint L prior false (t.closed.formation cert.level) cert.formationProof =
      some ⟨⟨[], []⟩, ⟨[], []⟩⟩) &&
    decide (ContextReplay.footprint L prior false t.leaf cert.request.typingProof =
      some u.typingLedger) &&
    decide (ContextReplay.footprint L prior false t.comparison cert.request.comparisonProof =
      some u.comparisonLedger)

private theorem check_iff {v h prior u t cert} :
    check v h prior u t cert = true ↔ Accepted v h prior u t cert := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, matches_iff,
    ContextReplay.footprint_agrees]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, m⟩, t⟩, f⟩, l⟩, c⟩
    exact ⟨a, m, t, f, l, c⟩
  · rintro ⟨a, m, t, f, l, c⟩
    exact ⟨⟨⟨⟨⟨a, m⟩, t⟩, f⟩, l⟩, c⟩

private theorem replay_sound {L prior j p fp}
    (e : (replay L prior false j p).map FullVerify.Result.footprint = some fp)
    (support : Supports L fp) : Derivable L j := by
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp e
  exact r.sound support

/-- Check the supplied history, then check all candidate trees at the
judgments computed from the original bytes' resolved claim. The selected
uses build the candidate. The expected uses independently specify its
allowed support. -/
def run {bytes v h} (client : ProfileChecked .paths bytes v h)
    (inputs : List (DeclarationSubmission FullVerify.Certificate)) (choices expected : Uses) :
    Except Error (Target × Enclosing.Input) :=
  match target client.decl client.claim expected with
  | .error e => .error e
  | .ok t =>
    match FullVerify.run [] inputs with
    | none => .error .historyRejected
    | some prior =>
      match prepare client prior choices with
      | .error e => .error e
      | .ok cert => if check v h prior expected t cert then .ok (t, cert) else .error .replayRejected

/-- Success supplies the original source judgment, the target computed
from its raw annotations, the exact kernel replays and all derivations
at the same bounds. The prior derivations come from the verified prefix
with no allowed assumptions. -/
theorem run_sound {bytes v h} {client : ProfileChecked .paths bytes v h}
    {inputs choices expected t cert} (ok : run client inputs choices expected = .ok (t, cert)) :
    ProfileTyped .paths bytes v h client.decl client.claim client.level client.levels ∧
    target client.decl client.claim expected = .ok t ∧
    ∃ prior, FullVerify.run [] inputs = some prior ∧ Accepted v h prior expected t cert ∧
      (∀ use ∈ expected.ordered, Derivable (RzkSource.limits v h) use.expected) ∧
      Derivable (RzkSource.limits v h) t.closed.typing ∧
      Derivable (RzkSource.limits v h) (t.closed.formation cert.level) ∧
      Derivable (RzkSource.limits v h) t.leaf ∧
      Derivable (RzkSource.limits v h) t.comparison := by
  cases ht : target client.decl client.claim expected with
  | error e => simp [run, ht] at ok
  | ok t' =>
    cases hp : FullVerify.run [] inputs with
    | none => simp [run, ht, hp] at ok
    | some prior =>
      cases hc : prepare client prior choices with
      | error e => simp [run, ht, hp, hc] at ok
      | ok cert' =>
        by_cases hv : check v h prior expected t' cert' = true
        · have pair : (t', cert') = (t, cert) := by simpa [run, ht, hp, hc, hv] using ok
          cases pair
          have accepted := check_iff.mp hv
          have earlier use mem := earlier_sound (accepted.resolutions use mem) hp
          have ts : Supports (RzkSource.limits v h) expected.typingLedger :=
            ⟨⟨earlier, by simp [Uses.typingLedger]⟩, by simp [Uses.typingLedger, ReplaySupport]⟩
          have bs : Supports (RzkSource.limits v h) expected.comparisonLedger :=
            ⟨by simp [Uses.comparisonLedger, ReplaySupport], ⟨earlier, by simp [Uses.comparisonLedger]⟩⟩
          refine ⟨client.judgment, rfl, prior, rfl, accepted, earlier,
            replay_sound accepted.typing ts, replay_sound accepted.formation ?_,
            replay_sound accepted.leaf ts, replay_sound accepted.comparison bs⟩
          simp [Supports, ReplaySupport]
        · simp [run, ht, hp, hc, hv] at ok

end RzkSource.Functions.OrderedClients
