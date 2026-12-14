import RzkSource.Functions.ContextReplay
import RzkSource.Functions.Parser
import RzkSource.Functions.Resolve
import RzkSource.Functions.Synthesis

/-! One checked instance of an explicit local function declaration. -/

namespace RzkSource.Functions
open RzkCore RzkCore.FullVerify

/-- A source judgment on the original bytes. Local typing and formation
refer to the same closed declaration, including every raw annotation.
The source rule specifies whether a header precedes the definition. -/
structure ProfileTyped (profile : Profile) (input : ByteArray) (v h : Nat)
    (d : Definition) (c : Claim) (l : Level) (ls : List Level)
    (sourceRule : ByteArray → Definition → Prop := ProfileSource profile) : Prop where
  source : sourceRule input d
  resolved : Resolved d c
  inventory : Forms [] c.type l ls
  checked : BodyChecks profile [] c.body c.type
  height : v + 1 < h
  typeScope : (bounded v h (c.formation l)).Admissible [] (signature ls)
  bodyScope : (bounded v h c.typing).Admissible [] (signature ls)
  formation : Derivable (limits v h) (c.formation l)
  typing : Derivable (limits v h) c.typing

structure ProfileChecked (profile : Profile) (input : ByteArray) (v h : Nat)
    (sourceRule : ByteArray → Definition → Prop := ProfileSource profile) where
  decl : Definition
  claim : Claim
  level : Level
  levels : List Level
  typeProof : Proof
  bodyProof : Proof
  judgment : ProfileTyped profile input v h decl claim level levels sourceRule
  proofs : Allowed profile typeProof ∧ ResultProof profile bodyProof
  typeOK : (checker (limits v h)).verify (claim.formation level) typeProof = true
  bodyOK : (checker (limits v h)).verify claim.typing bodyProof = true

private def requireOK (b : Bool) (pos : Nat) (reason : String) :
    Except Diagnostic (PLift (b = true)) :=
  if ok : b = true then .ok ⟨ok⟩ else .error ⟨pos, reason⟩

/-- Check the local declaration and retain the caller's exact source judgment. -/
def checkDefinition {profile input v h} {sourceRule : ByteArray → Definition → Prop}
    (d : Definition) (source : sourceRule input d) :
    Except Diagnostic (ProfileChecked profile input v h sourceRule) := do
  let c ← resolve d
  let ev ← synthesize (m := profile) ⟨[], Synthesis.core .base⟩ .base
    d.result d.term d.binders
    c.val.type c.val.body
  let a := ev.formation
  let form := c.val.formation a.level
  let body := c.val.typing
  let sig := signature a.levels
  let verify := ContextReplay.check (limits v h)
  let tf ← requireOK ((bounded v h form).check [] sig) d.level.span.start
    "type scope or universe bound failed"
  let tb ← requireOK ((bounded v h body).check [] sig) d.level.span.start
    "body scope or universe bound failed"
  let pf ← requireOK (verify form a.proof) d.typeSpan.start "kernel rejected formation"
  let pb ← requireOK (verify body ev.proof) d.bodySpan.start "kernel rejected typing"
  have pt := (ContextReplay.agrees (limits v h) form a.proof).symm.trans pf.down
  have pbod := (ContextReplay.agrees (limits v h) body ev.proof).symm.trans pb.down
  have scopedType := SchemaInstance.check_iff.mp tf.down
  have mem := first_level c.property a.formed
  have height : v + 1 < h := scopedType.levels.2.2.2 _
    (List.mem_append_left _ (List.mem_append_left _ mem))
  return ⟨d, c.val, a.level, a.levels, a.proof, ev.proof,
    ⟨source, c.property, a.formed, ev.typed, height, scopedType,
      SchemaInstance.check_iff.mp tb.down, (checker _).sound pt, (checker _).sound pbod⟩,
    ⟨a.direct, ev.direct⟩, pt, pbod⟩

/-- Read only the bytes and instance parameters. Kernel replay starts
without assumptions, supplied proofs or earlier declarations. -/
def checkProfile (profile : Profile) (input : ByteArray) (v h : Nat) :
    Except Diagnostic (ProfileChecked profile input v h) :=
  match parsed : parseProfile profile input with
  | .error e => .error e
  | .ok d => checkDefinition d (parseProfile_sound parsed)

/-- Every successful profile check supplies the independent source judgment
and closed replay of both emitted trees. The `proofs` field limits
conversion to the result and method positions of the body proof. -/
theorem checkProfile_sound {profile input v h} {r : ProfileChecked profile input v h}
    (_ok : checkProfile profile input v h = .ok r) :
    ProfileTyped profile input v h r.decl r.claim r.level r.levels ∧
    Ordinary.ClosedReplay (limits v h) (r.claim.formation r.level) r.typeProof ∧
    Ordinary.ClosedReplay (limits v h) r.claim.typing r.bodyProof :=
  ⟨r.judgment, Ordinary.closed_of_verify r.typeOK, Ordinary.closed_of_verify r.bodyOK⟩

-- Existing G0.2 clients use the original profile.
abbrev Typed := ProfileTyped .functions
abbrev Checked := ProfileChecked .functions
abbrev checkFile := checkProfile .functions

theorem ProfileTyped.localTyping {input v h d c l ls}
    (r : Typed input v h d c l ls) : Has [] c.body c.type := r.checked.functions

theorem ProfileChecked.direct {input v h} (r : Checked input v h) :
    Direct r.typeProof ∧ Direct r.bodyProof := ⟨r.proofs.1, r.proofs.2.functions⟩

theorem checkFile_sound {input v h} {r : Checked input v h}
    (ok : checkFile input v h = .ok r) :
    Typed input v h r.decl r.claim r.level r.levels ∧
    Ordinary.ClosedReplay (limits v h) (r.claim.formation r.level) r.typeProof ∧
    Ordinary.ClosedReplay (limits v h) r.claim.typing r.bodyProof :=
  checkProfile_sound ok

end RzkSource.Functions
