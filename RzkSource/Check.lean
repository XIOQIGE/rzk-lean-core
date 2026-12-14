import RzkSource
import RzkSource.Resolve
import RzkCore.FullVerify

/-!
# One bounded instance of a closed J0.1 definition

Certificate synthesis is untrusted. Both goals come from the resolved file.
The closed checker replays both trees with no imports or conversion footprint.
-/

namespace RzkSource
open RzkCore RzkCore.FullVerify

/- Certificate construction is shared with the importing client. The
closed and project checkers both replay its output independently. -/
namespace Synthesis

def core (r : Verify.Rule) (cs : List Proof := []) : Proof := .node (.core r) cs

structure Scope where
  types : List Expr
  context : Proof

structure Formation where
  level : Level
  proof : Proof

/-- Look up the original annotation. The variable rule performs weakening. -/
private def variableProof (s : Scope) (i : Nat) (atByte : Nat) :
    Except Diagnostic (Expr × Proof) := do
  let some A := s.types[i]? | throw ⟨atByte, "variable outside telescope"⟩
  return (A, core (.var i A) [s.context])

private def formAtom (s : Scope) (atByte : Nat) : Expr → Except Diagnostic Formation
  | .univ l => .ok ⟨.succ l, core (.universe l) [s.context]⟩
  | .var i => do
    let (.univ l, p) ← variableProof s i atByte
      | throw ⟨atByte, "type formation: expected a variable declared in a universe"⟩
    return ⟨l, core (.decode (.var i) l) [p]⟩
  | _ => .error ⟨atByte, "unsupported type expression"⟩

def termAtom (s : Scope) (atByte : Nat) : Expr → Except Diagnostic Proof
  | .var i => do return (← variableProof s i atByte).2
  | .univ l => .ok (core (.encode (.univ l) (.succ l)) [core (.universe l) [s.context]])
  | _ => .error ⟨atByte, "unsupported term expression"⟩

/-- One explicit level, so the only atomic formation levels are i and i+1.
The kernel still checks the actual maximum at each product. -/
private def joinLevel (l k : Level) : Level :=
  if l = k then l
  else if l = .succ k then l
  else if k = .succ l then k
  else .max l k

structure TermEvidence where
  proof : Proof
  levels : List Level

/-- A written sum is a type code. Its family must itself be a type
in the extended context. The result classifier accounts for both levels. -/
def bodyTerm (s : Scope) (pos : Nat) (e : Expr) : Except Diagnostic TermEvidence := do
  match e with
  | .sigma A B =>
    let a ← formAtom s pos A
    let ext := core (.extend A a.level) [s.context, a.proof]
    let b ← formAtom ⟨A :: s.types, ext⟩ pos B
    let m := joinLevel a.level b.level
    let form := core (.sigma A B a.level b.level m) [a.proof, b.proof]
    return ⟨core (.encode e m) [form], [a.level, b.level, .max a.level b.level, m]⟩
  | _ => return ⟨← termAtom s pos e, []⟩

structure Evidence where
  formation : Formation
  typing : Proof
  levels : List Level

def synthesize (leaf : Scope → Nat → Expr → Except Diagnostic TermEvidence)
    (s : Scope) (result body : Nat) (bs : List Binder) (ty tm : Expr) : Except Diagnostic Evidence := do
  match bs with
  | [] =>
    let a ← formAtom s result ty
    let t ← leaf s body tm
    return ⟨a, t.proof, a.level :: t.levels⟩
  | b :: rest =>
    let .pi A B := ty | throw ⟨b.span.start, "expected product type"⟩
    let .lam A' t := tm | throw ⟨b.span.start, "expected lambda"⟩
    if A ≠ A' then throw ⟨b.annotation.span.start, "lambda annotation disagrees with product"⟩
    let a ← formAtom s b.annotation.span.start A
    let ext := core (.extend A a.level) [s.context, a.proof]
    let f ← synthesize leaf ⟨A :: s.types, ext⟩ result body rest B t
    let k := f.formation.level
    let m := joinLevel a.level k
    let pi := core (.pi A B a.level k m) [a.proof, f.formation.proof]
    let lam := core (.lam A B t a.level k) [a.proof, f.formation.proof, f.typing]
    return ⟨⟨m, pi⟩, lam, a.level :: .max a.level k :: m :: f.levels⟩

end Synthesis

open Synthesis

def Claim.formation (c : Claim) (l : Level) : Judgment :=
  .isType ⟨[], [], []⟩ c.type l

def Claim.typing (c : Claim) : Judgment :=
  .hasType ⟨[], [], []⟩ c.body c.type

/-- No written inequalities, schema parameters or prefix arguments in J0.1. -/
def signature (levels : List Level) : SchemaSignature := ⟨1, [], levels, []⟩

def bounded (value height : Nat) (j : Judgment) : SchemaInstance :=
  ⟨[value], height, [], j⟩

def limits (value height : Nat) : UniverseLimits :=
  (bounded value height (.isContext ⟨[], [], []⟩)).limits

/-- Success carries the exact input, resolved claim, and two replayable certificates. -/
structure Checked (input : ByteArray) (value height : Nat) where
  decl : Declaration
  parsed : parse input = .ok decl
  claim : Claim
  resolved : Resolves decl claim
  level : Level
  levels : List Level
  typeScope : (bounded value height (claim.formation level)).Admissible [] (signature levels)
  bodyScope : (bounded value height claim.typing).Admissible [] (signature levels)
  typeProof : Proof
  bodyProof : Proof
  typeOK : (checker (limits value height)).verify (claim.formation level) typeProof = true
  bodyOK : (checker (limits value height)).verify claim.typing bodyProof = true

private def requireCheck (ok : Bool) (offset : Nat) (reason : String) :
    Except Diagnostic (PLift (ok = true)) :=
  if h : ok = true then .ok ⟨h⟩ else .error ⟨offset, reason⟩

def checkFile (input : ByteArray) (value height : Nat) :
    Except Diagnostic (Checked input value height) :=
  match parsed : parse input with
  | .error e => .error e
  | .ok d => do
    let c ← resolve d
    let ev ← synthesize bodyTerm ⟨[], core .base⟩ d.type.result.span.start d.body.result.span.start
      d.body.binders c.val.type c.val.body
    let form := c.val.formation ev.formation.level
    let term := c.val.typing
    let sig := signature ev.levels
    let kernel := checker (limits value height)
    let h₁ ← requireCheck ((bounded value height form).check [] sig)
      d.level.span.start "type scope or universe bound failed"
    let h₂ ← requireCheck ((bounded value height term).check [] sig)
      d.body.span.start "body scope or universe bound failed"
    let h₃ ← requireCheck (kernel.verify form ev.formation.proof)
      d.type.span.start "kernel rejected type formation"
    let h₄ ← requireCheck (kernel.verify term ev.typing)
      d.body.result.span.start "body typing failed: expected the declared result"
    return ⟨d, parsed, c.val, c.property, ev.formation.level, ev.levels,
      SchemaInstance.check_iff.mp h₁.down, SchemaInstance.check_iff.mp h₂.down,
      ev.formation.proof, ev.typing, h₃.down, h₄.down⟩

theorem Checked.sound {input value height} (r : Checked input value height) :
    Source input r.decl ∧ Resolves r.decl r.claim ∧
    Derivable (limits value height) (r.claim.formation r.level) ∧
    Derivable (limits value height) r.claim.typing :=
  ⟨parse_sound r.parsed, r.resolved, (checker _).sound r.typeOK, (checker _).sound r.bodyOK⟩

end RzkSource
