import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def accept (b : ByteArray) : IO (ProfileChecked .paths b 0 3) := do
  match ok : checkProfile .paths b 0 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkProfile_sound ok
    return r

private def reject (s reason : String) (pos : Nat) : IO Unit := do
  let .ok d := parseProfile .paths s.toUTF8 | throw (IO.userError "mutation failed parsing")
  let .ok _ := resolve d | throw (IO.userError "mutation failed resolution")
  let .error e := checkProfile .paths s.toUTF8 0 3 | throw (IO.userError s!"accepted {s}")
  unless e.message = reason ∧ e.offset = pos do
    throw (IO.userError s!"expected {reason} at byte {pos}, got {repr e}")

-- Change only the argument proof under the decode at the result.
private def corrupt : Proof → IO Proof
  | .step (.core (.pi A B l k j)) (.cons d (.cons b .nil)) => do
    return .node (.core (.pi A B l k j)) [d, ← corrupt b]
  | .step (.core (.decode e l)) (.cons t .nil) => do
    let .step (.core (.app A B f x)) (.cons fn (.cons _ .nil)) := t
      | throw (IO.userError "missing application below decode")
    return .node (.core (.decode e l)) [.node (.core (.app A B f x)) [fn, fn]]
  | _ => throw (IO.userError "missing result decode")

private def declaration (tel result term : String) :=
  s!"def dep [i] : Π {tel}, {result} := λ {tel}, {term}"

-- In the negative fixture C x still synthesizes A under A, x, C.
-- This raw application is checked just before adding the binder d.
example : Has [.pi (.var 1) (.var 2), .var 0, .univ (.var 0)]
    (.app (.var 0) (.var 1)) (.var 2) :=
  Has.app (A := .var 2) (B := .var 3) (.var (A := .pi (.var 1) (.var 2)) rfl)
    (.var (A := .var 0) rfl)

private def notType := "type formation: application does not have a universe type"

def main : IO Unit := do
  let b ← IO.FS.readBinFile "tests/source/family.rzk"
  let some src := String.fromUTF8? b | throw (IO.userError "invalid UTF-8 fixture")
  let r ← accept b
  let i := Level.var 0
  let u := Expr.univ i
  let ds := [u, .var 0, .pi (.var 1) u, .app (.var 0) (.var 1)]
  let j := i.succ
  let toHigher := [i, Level.max i j, j]
  let levels := [j, Level.max j j, j] ++ toHigher ++ toHigher ++
    [j, Level.max j i, j, i, Level.max i i, i, i]
  unless r.claim.type = ds.foldr Expr.pi (.app (.var 1) (.var 2)) ∧
      r.claim.body = ds.foldr Expr.lam (.var 0) ∧ r.level = j ∧ r.levels = levels do
    throw (IO.userError "incorrect formation, binder shift or inventory")
  let some d := r.decl.binders[3]? | throw (IO.userError "missing family binder")
  for span in [d.annotation.span, r.decl.result.span] do
    unless b.extract span.start span.stop = "(C x)".toUTF8 do
      throw (IO.userError "incorrect application span")
  let kernel := checker (RzkSource.limits 0 3)
  if kernel.verify (r.claim.formation j) (← corrupt r.typeProof) then
    throw (IO.userError "accepted a forged application below decode")
  -- The argument still has type A. Only the result of the application changed.
  reject (src.replace "Π(z:A),U i" "Π(z:A),A") notType 98
  let .error _ := parse b | throw (IO.userError "applied types leaked into G0.2")
  let .error _ := parseProfile .paths (src.replace "(C x)" "(C x x)").toUTF8
    | throw (IO.userError "accepted an unparenthesized application chain")
  let tel := "(A:U i)(a:A)(x:A)(C:Π(z:A),U i)(d:(C a))"
  let good := declaration tel "(C a)" "d"
  let g ← accept good.toUTF8
  let other ← accept (good.replace "(C a)" "(C x)").toUTF8
  if kernel.verify (g.claim.formation g.level) other.typeProof ||
      kernel.verify other.claim.typing g.bodyProof then
    throw (IO.userError "stale application certificate replayed")
  let stale := declaration tel "(C x)" "d"
  reject stale "local term does not have the declared result type" (stale.toUTF8.size - 1)
  let motive := "(A:U i)(a:A)(x:A)(p:[Id A a x])(C:Π(z:A),Π(q:[Id A a z]),U i)"
  let dep := declaration (motive ++ "(d:((C x) p))") "A" "x"
  let _ ← accept dep.toUTF8
  reject (dep.replace "(C x)" "(C a)") "application argument type mismatch"
    (dep.toUTF8.size - "p)), x".toUTF8.size)
  let partialApp := dep.replace "((C x) p)" "(C x)"
  reject partialApp notType (partialApp.toUTF8.size - "(C x)), x".toUTF8.size)
  IO.println "Applied types, dependent domains and decode replay controls passed"
