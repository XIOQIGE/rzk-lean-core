import RzkSource.Correspondence
import RzkSource.Functions.NamedSubstitution

/-!
# Close a telescope around one named substitution

The last binder is discharged by a declaration in the same ordered
history. The remaining domains, outermost first, determine both the
context of that substitution and the lambdas and products in the closed
claim. Check the whole typing tree, the whole formation tree and the
local β comparison with the very same substituted leaf.
-/

namespace RzkSource.Functions.Enclosing
open RzkCore RzkCore.FullVerify RzkSource.Synthesis

structure Frame where
  domain : Expr
  level : Level
  proof : Proof

structure Input where
  frames : List Frame
  request : NamedSubstitution.Request
  resultLevel : Level
  resultProof : Proof

private def empty : Context := ⟨[], [], []⟩

private structure Layer where
  term : Expr
  type : Expr
  level : Level
  typing : Proof
  formation : Proof

private def wrap (f : Frame) (b : Layer) : Layer :=
  let j := Ordinary.principal f.level b.level
  ⟨.lam f.domain b.term, .pi f.domain b.type, j,
    core (.lam f.domain b.type b.term f.level b.level) [f.proof, b.formation, b.typing],
    core (.pi f.domain b.type f.level b.level j) [f.proof, b.formation]⟩

namespace Input
variable (i : Input)

def outer := i.frames.foldl (fun Γ f => Γ.withTerm f.domain) empty

private def build : Layer :=
  i.frames.foldr wrap ⟨i.request.result, i.request.resultType, i.resultLevel,
    i.request.typingProof, i.resultProof⟩

def term := i.build.term
def type := i.build.type
def level := i.build.level
def typingProof := i.build.typing
def formationProof := i.build.formation
def claim : Judgment := .hasType empty i.term i.type
def formation : Judgment := .isType empty i.type i.level

private theorem build_eq :
    i.term = i.frames.foldr (fun f t => .lam f.domain t) i.request.result ∧
    i.type = i.frames.foldr (fun f T => .pi f.domain T) i.request.resultType ∧
    i.level = i.frames.foldr (fun f k => Ordinary.principal f.level k) i.resultLevel := by
  rcases i with ⟨fs, r, l, p⟩
  simp only [term, type, level, build]
  induction fs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons f fs ih => simp only [List.foldr_cons, wrap, ih.1, ih.2.1, ih.2.2, and_self]

/-- Read the raw claim without depending on the certificates. -/
theorem claim_eq : i.claim = .hasType ⟨[], [], []⟩
    (i.frames.foldr (fun f t => .lam f.domain t) i.request.result)
    (i.frames.foldr (fun f T => .pi f.domain T) i.request.resultType) := by
  rw [claim, empty, i.build_eq.1, i.build_eq.2.1]

theorem formation_eq : i.formation = .isType ⟨[], [], []⟩
    (i.frames.foldr (fun f T => .pi f.domain T) i.request.resultType)
    (i.frames.foldr (fun f k => Ordinary.principal f.level k) i.resultLevel) := by
  rw [formation, empty, i.build_eq.2.1, i.build_eq.2.2]

def ledger : DeclarationFootprint :=
  ⟨i.request.typingLedger.proofDeps, i.request.comparisonLedger.conversionDeps⟩

def formationInstance (d : DeclarationInstance) : SchemaInstance :=
  {d.instanceData with judgment := i.formation}

end Input

private def clear : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[], []⟩⟩

/-- Only the typing tree and the selected comparison may contribute a
use. In particular the formation replay and schema arguments are empty
of references. The leaf typing check is repeated inside the full tree,
not charged twice. -/
def check (prior : List CheckedDeclaration) (d : DeclarationInstance) (i : Input) : Bool :=
  let L := d.instanceData.limits
  decide (d.instanceData.args = [] ∧
    i.request.key.levelValues = d.instanceData.values ∧ i.request.key.height = d.instanceData.height ∧
    i.request.outer = i.outer ∧ d.instanceData.judgment = i.claim) &&
  (i.formationInstance d).check d.schemaKinds d.signature &&
  NamedSubstitution.check L prior i.request &&
  decide (ContextReplay.footprint L prior false i.formation i.formationProof = some clear) &&
  decide (ContextReplay.footprint L prior false i.claim i.typingProof = some i.request.typingLedger)

variable {prior : List CheckedDeclaration} {d : DeclarationInstance} {i : Input}

/-- Kernel statements for the four replays over the same prefix. -/
structure Accepted (prior : List CheckedDeclaration) (d : DeclarationInstance) (i : Input) : Prop where
  args : d.instanceData.args = []
  bounds : same d.instanceData i.request.key
  outer : i.request.outer = i.outer
  claim : d.instanceData.judgment = i.claim
  admissible : (i.formationInstance d).Admissible d.schemaKinds d.signature
  earlier : ∃ e ∈ prior, e.key = i.request.key ∧
    e.declaration.instanceData.judgment = i.request.use.expected
  leaf : (replay d.instanceData.limits prior false i.request.typing
    i.request.typingProof).map Result.footprint = some i.request.typingLedger
  comparison : (replay d.instanceData.limits prior false i.request.comparison
    i.request.comparisonProof).map Result.footprint = some i.request.comparisonLedger
  formation : (replay d.instanceData.limits prior false i.formation
    i.formationProof).map Result.footprint = some ⟨⟨[], []⟩, ⟨[], []⟩⟩
  typing : (replay d.instanceData.limits prior false i.claim
    i.typingProof).map Result.footprint = some i.request.typingLedger

theorem check_iff : check prior d i = true ↔ Accepted prior d i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, SchemaInstance.check_iff,
    NamedSubstitution.check_iff, ContextReplay.footprint_agrees]
  constructor
  · rintro ⟨⟨⟨⟨⟨a, b, c, o, j⟩, s⟩, e, t, k⟩, f⟩, p⟩
    exact ⟨a, ⟨b, c⟩, o, j, s, e, t, k, f, p⟩
  · rintro ⟨a, ⟨b, c⟩, o, j, s, e, t, k, f, p⟩
    exact ⟨⟨⟨⟨⟨a, b, c, o, j⟩, s⟩, e, t, k⟩, f⟩, p⟩

theorem Accepted.valid (h : Accepted prior d i) : Valid prior d i.ledger := by
  constructor
  · simpa [DeclarationFootprint.declarations, Input.ledger, NamedSubstitution.Request.typingLedger,
      NamedSubstitution.Request.comparisonLedger, NamedSubstitution.Request.use] using h.bounds
  · simp [DeclarationFootprint.assumptions, Input.ledger, NamedSubstitution.Request.typingLedger,
      NamedSubstitution.Request.comparisonLedger]
  · intro support
    rw [h.claim]
    obtain ⟨res, _, eq⟩ := Option.map_eq_some_iff.mp h.typing
    apply res.sound
    rw [eq]
    exact ⟨support.1, by simp [NamedSubstitution.Request.typingLedger, ReplaySupport]⟩

inductive Certificate where
  | ordinary (cert : FullVerify.Certificate)
  | enclosing (input : Input)

def verifier : DeclarationVerifier Certificate Valid where
  verify prior d
    | .ordinary c => FullVerify.verifier.verify prior d c
    | .enclosing i => if check prior d i then some i.ledger else none
  sound := by
    intro prior d cert fp ok
    cases cert with
    | ordinary c => exact FullVerify.verifier.sound (cert := c) ok
    | enclosing i =>
      change (if check prior d i then some i.ledger else none) = some fp at ok
      split at ok
      next h =>
        cases ok
        exact (check_iff.mp h).valid
      next => contradiction

def ordinary (sub : DeclarationSubmission FullVerify.Certificate) :
    DeclarationSubmission Certificate := ⟨sub.declaration, sub.certificate.map .ordinary⟩

/-- Check the entire ordered input with no allowed external assumptions. -/
def run (inputs : List (DeclarationSubmission FullVerify.Certificate))
    (d : DeclarationInstance) (i : Input) : Option (List CheckedDeclaration) :=
  checkDeclarations verifier [] (inputs.map ordinary ++ [⟨d, some (.enclosing i)⟩])

/-- The checked entry is aligned with the submitted certificate. Its
prefix is exactly the one used in the replays in `accepted`. -/
structure Checked (inputs : List (DeclarationSubmission FullVerify.Certificate))
    (d : DeclarationInstance) (i : Input) (entry : CheckedDeclaration)
    (prior : List CheckedDeclaration) : Prop where
  declaration : entry.declaration = d
  history : CheckedHistory Valid [] (entry :: prior)
  submissions : CheckedSubmissions verifier
    (⟨d, some (.enclosing i)⟩ :: (inputs.map ordinary).reverse) (entry :: prior)
  accepted : Accepted prior d i
  footprint : entry.footprint = ⟨⟨[i.request.use], []⟩, ⟨[i.request.use], []⟩⟩
  reported : entry.reportedAssumptions = []
  earlier : Derivable d.instanceData.limits i.request.use.expected
  leaf : Derivable d.instanceData.limits i.request.typing
  comparison : Derivable d.instanceData.limits i.request.comparison
  formation : Derivable d.instanceData.limits i.formation
  typing : Derivable d.instanceData.limits i.claim

variable {inputs : List (DeclarationSubmission FullVerify.Certificate)} {entry : CheckedDeclaration}

/-- Append the two actual ledgers in full. Neither the check of the local
typing in isolation nor the reference-free formation adds another use. -/
theorem Checked.ledger_exact (h : Checked inputs d i entry prior) :
    ∃ t b,
      replay d.instanceData.limits prior false i.claim i.typingProof = some t ∧
      replay d.instanceData.limits prior false i.request.comparison i.request.comparisonProof = some b ∧
      entry.footprint = ⟨t.footprint.proofDeps.append b.footprint.proofDeps,
        t.footprint.conversionDeps.append b.footprint.conversionDeps⟩ := by
  obtain ⟨t, ht, et⟩ := Option.map_eq_some_iff.mp h.accepted.typing
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp h.accepted.comparison
  refine ⟨t, b, ht, hb, ?_⟩
  rw [et, eb]
  exact h.footprint

/-- The successful ordered run supplies all derivations, including that of
the earlier definition. No assumption about caller-provided history is needed. -/
theorem run_sound {output} (ok : run inputs d i = some output) :
    ∃ entry prior, output = entry :: prior ∧ Checked inputs d i entry prior := by
  have hist := checkDeclarations_sound verifier ok
  have aligned := checkDeclarations_submissions verifier ok
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append,
    List.nil_append] at aligned
  cases aligned with
  | @cons _ prior entry _ previous verified =>
    have submitted := CheckedSubmissions.cons previous verified
    change (if check prior entry.declaration i then some i.ledger else none) =
      some entry.footprint at verified
    split at verified
    next hc =>
      have h := check_iff.mp hc
      have all := FullVerify.project hist (by simp)
      obtain ⟨e, mem, key, goal⟩ := h.earlier
      have lim : e.declaration.instanceData.limits = entry.declaration.instanceData.limits := by
        change atKey e.key = _
        rw [key]
        simp only [atKey, SchemaInstance.limits, h.bounds.1, h.bounds.2]
      have earlier : Derivable entry.declaration.instanceData.limits i.request.use.expected := by
        rw [← lim, ← goal]
        exact all e (List.mem_cons_of_mem _ mem)
      obtain ⟨leaf, beta⟩ := NamedSubstitution.sound
        (NamedSubstitution.check_iff.mpr ⟨h.earlier, h.leaf, h.comparison⟩) earlier
      refine ⟨entry, prior, rfl, rfl, hist, submitted, h, (Option.some.inj verified).symm,
        ?_, earlier, leaf, beta, ?_, ?_⟩
      · exact List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
          simpa using hist.newestReports.2 a ha
      · obtain ⟨res, _, eq⟩ := Option.map_eq_some_iff.mp h.formation
        apply res.sound
        rw [eq]
        simp [Supports, ReplaySupport]
      · rw [← h.claim]
        exact all entry (by simp)
    next => contradiction

end RzkSource.Functions.Enclosing
