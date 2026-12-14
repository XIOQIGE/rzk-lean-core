import RzkSource.ProjectProof

open RzkCore RzkCore.FullVerify RzkSource

-- Independent expected BR-1 judgment at #699's first entry. These data are
-- compared with the output only. Neither checker takes a proposed judgment.
private def i := Level.var 0
private def U := Expr.univ i
private def ty := Expr.pi U (.pi U U)
private def sum := Expr.sigma (.var 1) (.var 1)
private def productTerm := Expr.lam U (.lam U sum)
private def expected : Claim := ⟨ty, productTerm⟩

private def underLambda : Proof → Option Proof
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => some body
  | _ => none

/-- Keep both actual premises from the generated certificate. Change only
the result classifier of the very same Σ formation rule and its goal. -/
private def formationControl (r : Checked bs 1 3) : IO Unit := do
  let some (.step (.core (.encode e m)) (.cons form .nil)) :=
      (underLambda r.bodyProof).bind underLambda
    | throw (IO.userError "missing generated encoding")
  let .step (.core (.sigma A B l k result)) children := form
    | throw (IO.userError "missing generated sum formation")
  unless e = sum ∧ m = i ∧ result = i ∧ l = i ∧ k = i do
    throw (IO.userError "unexpected universe levels")
  let ctx : Context := ⟨[], [], []⟩
  let Γ := (ctx.withTerm U).withTerm U
  let kernel := checker (limits 1 3)
  unless kernel.verify (.isType Γ sum i) form do
    throw (IO.userError "rejected the original sum formation")
  let lowered := Proof.step (.core (.sigma A B l k .zero)) children
  if kernel.verify (.isType Γ sum .zero) lowered then
    throw (IO.userError "accepted Σ at a classifier below its domain and family")

private def expectProduct (bs : ByteArray) (v h : Nat) : IO (Checked bs v h) := do
  match ok : checkFile bs v h with
  | .error e => throw (IO.userError s!"unexpected error {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkFile_sound ok
    let slot := [i.succ, Level.max i.succ i.succ, i.succ]
    let inventory := slot ++ slot ++ [i.succ, i, i, .max i i, i]
    unless r.claim = expected ∧ r.level = .succ i ∧ r.levels = inventory do
      throw (IO.userError "expected both ordinary type binders and the exact sum")
    return r

def main : IO Unit := do
  let m ← IO.FS.readBinFile "tests/source/finality/product.rzkp"
  let b ← IO.FS.readBinFile "tests/source/finality/Common.rzk"
  let c ← IO.FS.readBinFile "tests/source/finality/Use.rzk.md"
  let r ← expectProduct b 0 3
  unless r.decl.name.text = "product" do throw (IO.userError "wrong declaration")
  match ordered : Project.manifest m with
  | .error _ => throw (IO.userError "bad manifest")
  | .ok names =>
    let p : Project.Input := ⟨m, names, ordered, b, c⟩
    match ok : Project.check p 0 3 with
    | .error _ => throw (IO.userError "project failed")
    | .ok pr =>
      have ⟨_, _, _, _, _⟩ := Project.check_sound ok
      let first := pr.first
      let a := pr.data.application
      let call := Expr.app (.app productTerm (.var 1)) (.var 0)
      let use : Claim := ⟨ty, .lam U (.lam U call)⟩
      let slot := [i.succ, Level.max i.succ i.succ, i.succ]
      let inventory := slot ++ slot ++ [i.succ]
      unless first.key.levelValues = [0] ∧ first.key.height = 3 ∧ first.key.args = [] ∧
          first.key.source.name = "product" ∧ first.declaration.instanceData.judgment = expected.typing ∧
          first.footprint.declarations = [] ∧ first.reportedAssumptions = [] ∧
          pr.second.footprint.proofDeps.declarations = [⟨first.key, expected.typing⟩] ∧
          pr.second.declaration.instanceData.judgment = use.typing ∧
          pr.data.evidence.formation.level = i.succ ∧ pr.data.evidence.levels = inventory ∧
          pr.second.declaration.signature.levels = inventory ++ r.levels ∧
          c.extract a.second.span.start a.second.span.stop = "Y".toUTF8 do
        throw (IO.userError "BR-1 instance or client import mismatch")
      -- X X is still well typed. The second occurrence has a different binding.
      let q := {p with client := c.set! a.second.span.start 88}
      match edited : Project.check q 0 3 with
      | .error _ => throw (IO.userError "rejected repeated argument")
      | .ok other =>
        have ⟨_, _, _, _, _⟩ := Project.check_sound edited
        let changed := Expr.app (.app productTerm (.var 1)) (.var 1)
        unless q.client.size = c.size ∧ other.data.claim.body = .lam U (.lam U changed) ∧
            other.first.key ≠ first.key do
          throw (IO.userError "lost changed binding or document identity")
        let mixed := other.data.submissions.take 1 ++ pr.data.submissions.drop 1
        if (run [] mixed).isSome then throw (IO.userError "reused dependency after client edit")
  formationControl (← expectProduct b 1 3)
  let _ ← expectProduct
    "def pair [j]:Π(A:U j)(B:U j),U j:=λ(X:U j)(Y:U j),Σ(z:X),Y".toUTF8 5 7
  let bad := "def pair [j]:Π(A:U j)(B:U j),U j:=λ(X:U j)(Y:U j),Σ(z:X),z".toUTF8
  let .ok d := parse bad | throw (IO.userError "wrong family failed parsing")
  let .ok a := resolve d | throw (IO.userError "wrong family failed name resolution")
  unless a.val.body = .lam U (.lam U (.sigma (.var 1) (.var 0))) do
    throw (IO.userError "lost the newly bound variable")
  let .error diag := checkFile bad 0 3 | throw (IO.userError "accepted a term as a type")
  unless diag.message.contains "type formation" do throw (IO.userError "wrong rejection stage")
  let swapped := "def pair [j]:Π(A:U j)(B:U j),U j:=λ(X:U j)(Y:U j),Σ(z:Y),X".toUTF8
  let .ok other := checkFile swapped 0 3 | throw (IO.userError "rejected swapped product")
  unless other.claim.body = .lam U (.lam U (.sigma (.var 0) (.var 2))) do
    throw (IO.userError "wrong family weakening")
  if (checker (limits 0 3)).verify other.claim.typing r.bodyProof then
    throw (IO.userError "reused original proof for swapped factors")
  IO.println "BR-1 product comparisons passed"
