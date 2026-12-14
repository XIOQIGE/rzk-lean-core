import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def accept (b : ByteArray) : IO (ProfileChecked .paths b 0 3) := do
  match ok : checkProfile .paths b 0 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkProfile_sound ok
    return r

private def reject (s reason : String) (pos : Nat) : IO Unit := do
  let .ok d := parseProfile .paths s.toUTF8 | throw (IO.userError "endpoint edit failed parsing")
  let .ok _ := resolve d | throw (IO.userError "endpoint edit failed resolution")
  let .error e := checkProfile .paths s.toUTF8 0 3 | throw (IO.userError s!"accepted {s}")
  unless e.message = reason ∧ e.offset = pos do
    throw (IO.userError s!"expected {reason} at byte {pos}, got {repr e}")

-- Keep rule arguments, goal, carrier proof and enclosing tree fixed.
private def exchange : Nat → Proof → IO Proof
  | 0, .step (.core (.pi A B l k j)) (.cons domain (.cons family .nil)) => do
    let .step (.core (.id D x y i)) (.cons d (.cons a (.cons b .nil))) := domain
      | throw (IO.userError "identity formation missing")
    return .node (.core (.pi A B l k j)) [.node (.core (.id D x y i)) [d, b, a], family]
  | n + 1, .step (.core (.pi A B l k j)) (.cons domain (.cons family .nil)) => do
    return .node (.core (.pi A B l k j)) [domain, ← exchange n family]
  | _, _ => throw (IO.userError "product formation missing")

private def simple (tel result body : String) :=
  s!"def test [i] : Π {tel}, {result} := λ {tel}, {body}"

private def left := "identity formation: left endpoint type mismatch"
private def right := "identity formation: right endpoint type mismatch"

def main : IO Unit := do
  let b ← IO.FS.readBinFile "tests/source/endpoints.rzk"
  let some s := String.fromUTF8? b | throw (IO.userError "invalid fixture")
  let r ← accept b
  let i := Level.var 0
  let u := Expr.univ i
  let domains := [u, u, .var 1, .var 2, .var 2, .id (.var 4) (.var 2) (.var 1)]
  unless r.claim.type = domains.foldr Expr.pi (.var 5) ∧
      r.claim.body = domains.foldr Expr.lam (.var 3) do
    throw (IO.userError "incorrect endpoint order or binder")
  let some p := r.decl.binders[5]? | throw (IO.userError "missing binder")
  let span := p.annotation.span
  unless b.extract span.start span.stop = "[Id A a x]".toUTF8 do
    throw (IO.userError "bad identity span")
  reject (s.replace "Id A a x" "Id A a y") right 116
  reject (s.replace "Id A a x" "Id A y x") left 114
  let rev ← accept (s.replace "Id A a x" "Id A x a").toUTF8
  let kernel := checker (RzkSource.limits 0 3)
  let goal := r.claim.formation r.level
  if kernel.verify goal (← exchange 5 r.typeProof) || kernel.verify goal rev.typeProof ||
      kernel.verify rev.claim.typing r.bodyProof then
    throw (IO.userError "accepted exchanged children or stale certificate")
  let motive := "def motive [i] : Π (A:U i)(a:A)(C:Π(x:A),Π(p:[Id A a x]),U i), A := " ++
    "λ (X:U i)(z:X)(D:Π(t:X),Π(q:[Id X z t]),U i), z"
  let m ← accept motive.toUTF8
  -- The third domain in both telescopes of the #699 ind-path entry.
  let c := Expr.pi (.var 1) (.pi (.id (.var 2) (.var 1) (.var 0)) u)
  let ds := [u, .var 0, c]
  unless m.claim.type = ds.foldr Expr.pi (.var 2) ∧ m.claim.body = ds.foldr Expr.lam (.var 1) do
    throw (IO.userError "incorrect identity in the motive domain")
  let high ← accept (simple "(A:U i)(B:U i)(q:[Id U i A B])" "U i" "A").toUTF8
  let j := i.succ
  let slot := [j, Level.max j j, j]
  unless high.level = j ∧ high.levels = slot ++ slot ++ [j] ++ slot ++ [j] do
    throw (IO.userError "incorrect identity classifier or level inventory")
  let tel := "(A:U i)(a:A)(x:A)(p:[Id A a x])(f:Π(z:A),[Id A a z])(q:[Id [Id A a x] p "
  let nested := simple (tel ++ "(f x)])") "A" "a"
  let n ← accept nested.toUTF8
  let .pi _ (.pi _ (.pi _ (.pi _ (.pi _ (.pi idTy _))))) := n.claim.type
    | throw (IO.userError "missing nested identity")
  unless idTy = .id (.id (.var 4) (.var 3) (.var 2)) (.var 1) (.app (.var 0) (.var 2)) do
    throw (IO.userError "wrong substituted endpoint")
  let pos := nested.toUTF8.size - "(f x)]), a".toUTF8.size
  reject (nested.replace "(f x)" "(f a)") right pos
  reject (nested.replace "(f x)" "(f p)") "application argument type mismatch" (pos + 3)
  let .error _ := parse b | throw (IO.userError "identity leaked into G0.2")
  let .ok _ := checkFile (simple "(Id:U i)(x:Id)" "Id" "x").toUTF8 0 3
    | throw (IO.userError "reserved Id outside brackets")
  IO.println "Identity formation and substituted endpoint controls passed"
