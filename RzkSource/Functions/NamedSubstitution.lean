import RzkSource.Functions.ContextReplay
import RzkSource.Check

/-!
# Discharge a local binder with an earlier closed definition

Replay both the typing of the substituted body and the comparison
from the application to that same body. These are separate kernel
judgments on the same four children. Only the comparison puts the
earlier reference under conversion.
-/

namespace RzkSource.Functions.NamedSubstitution
open RzkCore RzkCore.FullVerify RzkSource.Synthesis

/-- Data for one ordinary lambda under its outer telescope. The supplied
proofs are untrusted, including the proof of the surrounding context. -/
structure Request where
  key : DeclarationKey
  value : Expr
  outer : Context
  contextProof : Proof
  domain : Expr
  codomain : Expr
  body : Expr
  l : Level
  k : Level
  domainProof : Proof
  codomainProof : Proof
  bodyProof : Proof

private def descend (key : DeclarationKey) (value : Expr) (Γ : Context) (ctx : Proof) :
    Nat → Proof → Option Request
  | depth, .step (.core (.lam A B t l k)) (.cons a (.cons b (.cons p .nil))) =>
    match depth with
    | 0 => some ⟨key, value, Γ, ctx, A, B, t, l, k, a, b, p⟩
    | n + 1 => descend key value (Γ.withTerm A) (core (.extend A l) [ctx, a]) n p
  | _, _ => none
termination_by structural depth _ => depth

/-- Recover a candidate from the indicated lambda. Only the selected
local operation will be checked, not the entire enclosing declaration. -/
def extract (key : DeclarationKey) (value : Expr) (depth : Nat) (p : Proof) : Option Request :=
  descend key value ⟨[], [], []⟩ (core .base) depth p

namespace Request
variable (r : Request)

def use : DeclarationUse :=
  ⟨r.key, .hasType ⟨[], [], []⟩ r.value r.domain⟩

def result := r.body.substTerm r.outer.cubes (.single r.value)
def resultType := r.codomain.substTerm r.outer.cubes (.single r.value)

def typing : Judgment := .hasType r.outer r.result r.resultType
def comparison : Judgment :=
  .termEq r.outer (.app (.lam r.domain r.body) r.value) r.result r.resultType

private def children : List Proof :=
  let earlier := core (.closed r.value r.domain) [r.contextProof, .ref (.earlier r.use)]
  [r.domainProof, r.codomainProof, r.bodyProof, earlier]

def typingProof : Proof :=
  .node (.letTerm r.domain r.codomain r.body r.value r.l r.k) r.children

def comparisonProof : Proof :=
  core (.conversion (.piBeta r.domain r.codomain r.body r.value r.l r.k)) r.children

def typingLedger : DeclarationFootprint := ⟨⟨[r.use], []⟩, ⟨[], []⟩⟩
def comparisonLedger : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[r.use], []⟩⟩

def matchesEntry (d : CheckedDeclaration) : Bool :=
  decide (d.key = r.key ∧ d.declaration.instanceData.judgment = r.use.expected)

end Request

/-- The result ledgers are compared with the exact singleton use,
including the full expected judgment. No other support is admitted. -/
def check (L : UniverseLimits) (prior : List CheckedDeclaration) (r : Request) : Bool :=
  prior.any r.matchesEntry &&
  decide (ContextReplay.footprint L prior false r.typing r.typingProof = some r.typingLedger) &&
  decide (ContextReplay.footprint L prior false r.comparison r.comparisonProof = some r.comparisonLedger)

variable {L : UniverseLimits} {prior : List CheckedDeclaration} {r : Request}

/-- An independent statement about both original kernel runs. -/
theorem check_iff : check L prior r = true ↔
    (∃ d ∈ prior, d.key = r.key ∧ d.declaration.instanceData.judgment = r.use.expected) ∧
    (replay L prior false r.typing r.typingProof).map Result.footprint = some r.typingLedger ∧
    (replay L prior false r.comparison r.comparisonProof).map Result.footprint =
      some r.comparisonLedger := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, Request.matchesEntry, decide_eq_true_eq,
    ContextReplay.footprint_agrees, and_assoc]

private theorem replaySound {j p fp}
    (h : (replay L prior false j p).map Result.footprint = some fp)
    (support : Supports L fp) : Derivable L j := by
  obtain ⟨res, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact res.sound support

/-- A successful lookup in unverified history does not discharge the
assumption that the named earlier judgment is derivable. -/
theorem sound (ok : check L prior r = true) (earlier : Derivable L r.use.expected) :
    Derivable L r.typing ∧ Derivable L r.comparison := by
  obtain ⟨_, ht, hc⟩ := check_iff.mp ok
  exact ⟨replaySound ht (by simp [Supports, Request.typingLedger, ReplaySupport, earlier]),
    replaySound hc (by simp [Supports, Request.comparisonLedger, ReplaySupport, earlier])⟩

/-- A closed ordered history supplies the earlier derivation at the
exact assignment and height recorded in the named declaration key. -/
theorem closed_sound {inputs} (history : FullVerify.run [] inputs = some prior)
    (ok : check (atKey r.key) prior r = true) :
    Derivable (atKey r.key) r.typing ∧ Derivable (atKey r.key) r.comparison := by
  obtain ⟨d, mem, key, goal⟩ := (check_iff.mp ok).1
  apply sound ok
  rw [← key, ← goal]
  exact FullVerify.closed_sound history d mem

end RzkSource.Functions.NamedSubstitution
