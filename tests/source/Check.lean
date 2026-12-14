import RzkSource.Correspondence

open RzkCore RzkCore.FullVerify RzkSource

private def i := Level.var 0
private def u := Expr.univ i
private def idClaim : Claim :=
  ⟨.pi u (.pi (.var 0) (.var 1)), .lam u (.lam (.var 0) (.var 0))⟩
private def changed : Claim := {idClaim with body := .lam u (.lam (.var 0) (.var 1))}

private def inventory := [i.succ, Level.max i.succ i, i.succ, i, .max i i, i, i]

private theorem id_inventory :
    Ordinary.Telescope Ordinary.Body [] idClaim.type idClaim.body i.succ inventory :=
  .binder (.univ i) (.binder (.var (l := i) rfl)
    (.result (.var (l := i) rfl) (.var (A := .var 0) rfl rfl)))

-- Replacing the outer classifier by its raw maximum preserves all
-- evaluations. It cannot establish the source judgment at this claim.
private theorem raw_eval (ρ : Nat → Nat) : (Level.max i.succ i).eval ρ = i.succ.eval ρ :=
  (Ordinary.principal_eval ρ i.succ i).symm

private theorem raw_excluded {bs v h d ls} :
    ¬ Ordinary.Typed bs v h d idClaim (.max i.succ i) ls := by
  intro bad
  cases (id_inventory.unique bad.inventory).1

-- The same declaration with A as its result term resolves. In the
-- two-binder scope its type is U i, while the declared result is A.
private theorem changed_excluded {bs v h d l ls} : ¬ Ordinary.Typed bs v h d changed l ls := by
  intro bad
  have inv := bad.inventory
  unfold changed idClaim at inv
  dsimp only at inv
  cases inv with
  | result h => cases h
  | binder _ inner =>
    cases inner with
    | result h => cases h
    | binder _ leaf =>
      cases leaf with
      | result _ term =>
        cases term with
        | var lookup expected =>
          have e : some u = _ := lookup
          cases Option.some.inj e
          contradiction

private def accepted (bs : ByteArray) (v h : Nat) (want : Claim) : IO (Checked bs v h) := do
  match ok : checkFile bs v h with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkFile_sound ok
    unless r.claim = want ∧ r.level = .succ i do
      throw (IO.userError s!"unexpected result {repr r.claim} at {repr r.level}")
    let kernel := checker (limits v h)
    unless kernel.verify (want.formation (.succ i)) r.typeProof &&
        kernel.verify want.typing r.bodyProof do
      throw (IO.userError "certificate replay failed")
    return r

private def rejected (bs : ByteArray) (v h : Nat) (reason : String) (offset : Option Nat := none) :
    IO Unit := do
  match checkFile bs v h with
  | .ok r => throw (IO.userError s!"unexpected success {repr r.claim}")
  | .error e =>
    unless e.message.contains reason && offset.all (· == e.offset) do
      throw (IO.userError s!"expected {reason} at {offset}, got {repr e}")

private def variant (ty tm : String) := s!"def f [i] : Π {ty} := λ {tm}".toUTF8

def main : IO Unit := do
  let good ← IO.FS.readBinFile "tests/source/identity.rzk"
  let renamed ← IO.FS.readBinFile "tests/source/renamed.rzk"
  let bad ← IO.FS.readBinFile "tests/source/wrong-body.rzk"
  let .ok d := parse bad | throw (IO.userError "changed body failed syntax")
  let .ok c := resolve d | throw (IO.userError "changed body failed resolution")
  unless c.val = changed do throw (IO.userError "wrong de Bruijn index")
  for (v, h) in [(0, 2), (1, 3)] do
    let r ← accepted good v h idClaim
    let alt ← accepted renamed v h idClaim
    unless r.levels = inventory ∧ alt.levels = inventory ∧
        r.decl.name.text = "id" ∧ r.decl.span = ⟨0, 63⟩ ∧
        alt.decl.name.text = "identity'2" ∧ alt.decl.span = ⟨2, 151⟩ ∧
        alt.decl.body.result.span = ⟨144, 151⟩ do
      throw (IO.userError "changed inventory, spelling or span")
    let .step (.core (.pi A B l k m)) children := r.typeProof
      | throw (IO.userError "expected Π formation")
    let raw := Level.max l k
    let lifted := Proof.step (.core (.pi A B l k raw)) children
    unless m = i.succ ∧ raw = Level.max i.succ i ∧
        (checker (limits v h)).verify (r.claim.formation raw) lifted = true do
      throw (IO.userError "expected a kernel-valid alternative classifier")
    unless (bounded v h c.val.typing).check [] (signature r.levels) do
      throw (IO.userError "changed body must pass structural checks")
    if (checker (limits v h)).verify c.val.typing r.bodyProof then
      throw (IO.userError "identity proof accepted for changed judgment")
    rejected bad v h "body typing failed" (some 62)
  rejected good 1 2 "universe bound" (some 8)
  rejected bad 1 2 "universe bound" (some 8)
  rejected (← IO.FS.readBinFile "tests/source/trailing.rzk") 0 2 "end of input" (some 64)
  -- A is a valid body at a different result type. Also change the inner domain in both telescopes.
  let ty := "(A : U i) (x : A), A"
  let tm := "(B : U i) (y : B), y"
  let _ ← accepted (variant "(A:U i)(x:A), U i" "(B:U i)(y:B), B") 0 2
    ⟨.pi u (.pi (.var 0) u), changed.body⟩
  for (x, n) in [("B", 1), ("C", 0)] do
    let _ ← accepted (variant "(A:U i)(X:U i), U i" s!"(B:U i)(C:U i), {x}") 1 3
      ⟨.pi u (.pi u u), .lam u (.lam u (.var n))⟩
  rejected (variant "(A:U i)(x:A), U i" "(B:U i)(y:B), U i") 0 2 "body typing failed"
  rejected (variant "(A:U i)(x:A), x" tm) 0 2 "type formation"
  rejected (variant ty "(B:U i)(y:U i), y") 0 2 "annotation disagrees"
  rejected (variant ty "(B:U i)(y:B), x") 0 2 "unresolved variable 'x'"
  rejected (variant ty "(B:U i)(y:y), y") 0 2 "unresolved variable 'y'"
  rejected (variant "(A:x)(x:A), A" tm) 0 2 "unresolved variable 'x'"
  rejected (variant ty "(B:U j)(y:B), y") 0 2 "unresolved level 'j'"
  rejected (variant ty "(B:U i)(B:B), B") 0 2 "duplicate binder"
  rejected (variant "(A:U i)(A:A), A" tm) 0 2 "duplicate binder"
  rejected (variant "(A:U i), A" tm) 0 2 "unsupported Π"
  rejected (variant ty "(A:U i), A") 0 2 "unsupported λ"
  IO.println "Bounded source checks passed"
