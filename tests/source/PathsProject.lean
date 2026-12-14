import RzkSource.Functions.PathProjectProof

open RzkCore RzkSource RzkSource.Functions

private def project (m b c : ByteArray) : IO Project.Input := do
  match eq : Project.manifest m with
  | .error e => throw (IO.userError s!"unexpected manifest error {repr e}")
  | .ok mods => return ⟨m, mods, eq, b, c⟩

private def checked (p : Project.Input) (v h : Nat) : IO (PathProject.Checked p v h) := do
  match ok : PathProject.check p v h with
  | .error e => throw (IO.userError s!"unexpected paths project error {repr e}")
  | .ok r =>
    have ⟨typed, replayed⟩ := PathProject.check_sound ok
    have _ := typed.comparison
    have _ := replayed.ledger_exact
    return r

-- Even an edit to inactive prose changes both keys. Reusing an
-- identical closed proof from a different snapshot must fail.
private def stale {p q v h w k} (r : PathProject.Checked p v h)
    (s : PathProject.Checked q w k) : IO Unit := do
  unless r.first.declaration.instanceData.judgment = s.first.declaration.instanceData.judgment ∧
      r.second.declaration.instanceData.judgment = s.second.declaration.instanceData.judgment ∧
      r.first.key ≠ s.first.key ∧ r.second.key ≠ s.second.key do
    throw (IO.userError "incorrect snapshot or universe identity")
  if (Enclosing.run s.sources.prefixInput r.second.declaration r.input).isSome then
    throw (IO.userError "accepted stale dependency")

def main : IO Unit := do
  let dir := "tests/source/finality/"
  let b ← IO.FS.readBinFile (dir ++ "Paths.rzk")
  for (name, file) in [("concat", "Concat.rzk.md"), ("ap", "Ap.rzk.md")] do
    let m ← IO.FS.readBinFile (dir ++ name ++ ".rzkp")
    let c ← IO.FS.readBinFile (dir ++ file)
    let p ← project m b c
    let r ← checked p 0 3
    let a := r.sources.client.header
    let u := DeclarationUse.mk r.first.key r.first.declaration.instanceData.judgment
    let expected := if name == "concat" then Expr.id (.var 5) (.var 4) (.var 2)
      else .id (.var 4) (.app (.var 1) (.var 3)) (.app (.var 1) (.var 2))
    unless c.extract a.slot.span.start a.slot.span.stop = "ind".toUTF8 ∧
        r.first.key.source.modulePath = "Paths.rzk" ∧ r.first.key.source.name = "indPath" ∧
        r.second.key.source.modulePath = file ∧ r.second.key.source.name = name ∧
        r.slot.domains.length = 6 ∧ r.input.request.resultType = expected ∧
        r.second.footprint = ⟨⟨[u], []⟩, ⟨[u], []⟩⟩ ∧
        r.second.dependencyClosure = [u.key, u.key] ∧ r.second.reportedAssumptions = [] do
      throw (IO.userError "incorrect source, return or dependency ledger")
    stale r (← checked (← project m (b ++ " ".toUTF8) c) 0 3)
    stale r (← checked (← project m b ("非コード\n".toUTF8 ++ c)) 0 3)
    stale r (← checked (← project s!"Paths.rzk\r\n{file}\r\n".toUTF8 b c) 0 3)
    stale r (← checked p 1 4)
    stale r (← checked p 0 4)
  IO.println "Paths project source identities, instance keys and ordered ledgers passed"
