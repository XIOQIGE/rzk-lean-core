import RzkSource.Functions.Check

open RzkCore RzkSource.Functions

-- Independent raw judgment for the second BR-1 entry, newest variable first.
private def i := Level.var 0
private def expected : RzkSource.Claim :=
  let u := Expr.univ i
  let domains := [u, u, u, .pi (.var 1) (.var 1), .pi (.var 3) (.var 3), .var 4]
  ⟨domains.foldr Expr.pi (.var 3),
    domains.foldr Expr.lam (.app (.var 2) (.app (.var 1) (.var 0)))⟩

private def inventory : List Level :=
  let s := i.succ
  let higher := [s, Level.max s s, s]
  let slot := [i, Level.max i i, i]
  higher ++ higher ++ [s, .max s i, s] ++ slot ++ slot ++ slot ++ slot ++ slot ++ [i]

private def accept (b : ByteArray) (v h : Nat) : IO Unit := do
  match ok : checkFile b v h with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkFile_sound ok
    unless r.claim = expected ∧ r.level = i.succ ∧ r.levels = inventory do
      throw (IO.userError "unexpected raw composition or level inventory")

private def reject (s : String) (reason : String) (offset : Option Nat := none)
    (v := 0) (h := 3) : IO Unit := do
  let .error e := checkFile s.toUTF8 v h | throw (IO.userError s!"accepted {s}")
  unless e.message.startsWith reason && offset.all (· == e.offset) do
    throw (IO.userError s!"expected {reason} at {offset}, got {repr e}")

private def badApplication (s : String) (offset : Nat) : IO Unit := do
  let .ok d := parse s.toUTF8 | throw (IO.userError "bad syntax in application control")
  let .ok c := resolve d | throw (IO.userError "bad scope in application control")
  unless c.val.type = expected.type ∧ c.val.body ≠ expected.body do
    throw (IO.userError "expected the same declared type and an edited body")
  reject s "application argument type mismatch" (some offset)

def main : IO Unit := do
  let b ← IO.FS.readBinFile "tests/source/finality/comp.rzk"
  let some src := String.fromUTF8? b | throw (IO.userError "invalid UTF-8 fixture")
  accept b 0 3
  accept b 1 3
  let .ok d := parse b | throw (IO.userError "cannot parse composition")
  unless d.name.text = "comp" ∧ b.extract d.term.span.start d.term.span.stop = "(g (f z))".toUTF8 do
    throw (IO.userError "unexpected name or application span")
  badApplication (src.replace "(f z)" "(g z)") 212
  badApplication (src.replace "(g (f z))" "(f (f z))") 209
  let renamed := "def chain [j] : Π (A:U j)(B:U j)(C:U j)(g:Π(b:B),C)(f:Π(a:A),B)(z:A), C := " ++
    "λ (X:U j)(Y:U j)(Z:U j)(q:Π(t:Y),Z)(p:Π(s:X),Y)(w:X), (q (p w))"
  accept renamed.toUTF8 0 3
  reject (renamed.replace "p w" "f w") "unresolved variable 'f'"
  reject (renamed.replace "(w:X)" "(w:Y)") "lambda annotation disagrees"
  reject (renamed.replace "(w:X)" "") "λ telescope"
  reject (renamed.replace "(t:Y)" "(Y:Y)") "duplicate binder 'Y'"
  reject (renamed.replace "(t:Y)" "(t:t)") "unresolved variable 't'"
  reject (renamed.replace "(q (p w))" "(w w)") "application requires a function"
  reject (renamed.replace "(q (p w))" "(p w)") "local term does not have"
  reject (src.replace "U i" "U j") "unresolved level 'j'"
  reject src "type scope or universe bound" (some 10) 1 2
  reject (src ++ "z") "expected end of input" (some b.size)
  reject (src.replace "(f z)" "(f z z)") "expected"
  IO.println "Local function and BR-1 comp controls passed"
