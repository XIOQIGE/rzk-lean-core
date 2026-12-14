import RzkSource.ProjectProof

open RzkCore RzkCore.FullVerify RzkSource RzkSource.Project

private def project (m b c : ByteArray) : IO Input := do
  match h : manifest m with
  | .error e => throw (IO.userError s!"unexpected manifest error {repr e}")
  | .ok mods => return ⟨m, mods, h, b, c⟩

private def checked (p : Input) (v h : Nat) : IO (Project.Checked p v h) := do
  match ok : Project.check p v h with
  | .error e => throw (IO.userError s!"unexpected project error {repr e}")
  | .ok r =>
    have ⟨_, _, _, _, _⟩ := Project.check_sound ok
    have _ := r.sound
    have _ := r.data.parsed
    have _ := r.data.resolved
    have _ := r.compiled
    have _ := run_sound r.history
    return r

private def stale {p q v h w k} (r : Project.Checked p v h) (s : Project.Checked q w k) :
    IO Unit := do
  if r.first.key = s.first.key then throw (IO.userError "source or instance key collision")
  let mixed := s.data.submissions.take 1 ++ r.data.submissions.drop 1
  if (run [] mixed).isSome then throw (IO.userError "accepted stale dependency")

def main : IO Unit := do
  let m ← IO.FS.readBinFile "tests/source/project/pair.rzkp"
  let b ← IO.FS.readBinFile "tests/source/project/Base.rzk"
  let c ← IO.FS.readBinFile "tests/source/project/Client.rzk.md"
  let p ← project m b c
  let r ← checked p 0 2
  let a := r.data.application
  unless a.prefixDecl.span.stop = a.callee.span.stop ∧
      a.decl.span.stop = a.second.span.stop ∧ a.decl.body.span.stop = a.second.span.stop ∧
      c.extract a.second.span.start a.second.span.stop = "y".toUTF8 do
    throw (IO.userError "client declaration must include both arguments")
  let bad := c.set! a.second.span.start 41
  let q ← project m b bad
  match Project.check q 0 2 with
  | .ok _ => throw (IO.userError "punctuation accepted as a second argument")
  | .error e => unless e.diagnostic.offset = a.second.span.start do
      throw (IO.userError s!"wrong second argument location {repr e}")
  let U := Expr.univ (.var 0)
  let T := Expr.pi U (.pi (.var 0) (.var 1))
  let f := Expr.lam U (.lam (.var 0) (.var 0))
  let use := Expr.lam U (.lam (.var 0) (.app (.app f (.var 1)) (.var 0)))
  let j := Judgment.hasType ⟨[], [], []⟩ f T
  let client := Judgment.hasType ⟨[], [], []⟩ use T
  unless r.first.declaration.instanceData.judgment = j ∧
      r.second.declaration.instanceData.judgment = client ∧
      r.first.key.source.modulePath = "Base.rzk" ∧ r.first.key.source.name = "id" ∧
      r.second.key.source.modulePath = "Client.rzk.md" ∧ r.second.key.source.name = "use" ∧
      r.second.footprint.proofDeps.declarations = [⟨r.first.key, j⟩] ∧
      r.second.footprint.conversionDeps.declarations = [] ∧
      r.second.dependencyClosure = [r.first.key] ∧ r.second.reportedAssumptions = [] do
    throw (IO.userError "unexpected judgment or dependency footprint")
  if (run [] r.data.submissions.reverse).isSome then throw (IO.userError "reversed history")
  if (run [] (r.data.submissions.drop 1)).isSome then throw (IO.userError "absent predecessor")
  -- Identical object judgments do not license crossing source snapshots or instance keys.
  stale r (← checked (← project m (b ++ " ".toUTF8) c) 0 2)
  stale r (← checked (← project m b ("Prose\n".toUTF8 ++ c)) 0 2)
  stale r (← checked (← project "Base.rzk\r\nClient.rzk.md\r\n".toUTF8 b c) 0 2)
  stale r (← checked p 0 3)
  stale r (← checked p 1 3)
  for text in ["../Base.rzk\nClient.rzk.md", "Base.rzk\nBase.rzk.md",
      "Base.rzk\nClient.rzk.md\nextra", "Client.rzk.md\nBase.rzk"] do
    if let .ok _ := manifest text.toUTF8 then throw (IO.userError "unexpected manifest success")
  IO.println "Ordered project checks passed"
