import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def u := Expr.univ i
private def kernel := checker (RzkSource.limits 0 3)

private def expected (domains : List Expr) (code : Expr) : RzkSource.Claim :=
  ⟨domains.foldr Expr.pi u, domains.foldr Expr.lam code⟩

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def accept (input : ByteArray) (v := 0) : IO (ProfileChecked .paths input v 3) := do
  match ok : checkProfile .paths input v 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkProfile_sound ok
    return r

private def reject (s reason : String) (pos : Nat) (v := 0) (h := 3) : IO Unit := do
  let .ok d := parseProfile .paths s.toUTF8 | throw (IO.userError "mutation failed parsing")
  let .ok _ := resolve d | throw (IO.userError "mutation failed resolution")
  let .error e := checkProfile .paths s.toUTF8 v h | throw (IO.userError s!"accepted {s}")
  require (e.message == reason && e.offset == pos) s!"expected {reason} at byte {pos}, got {repr e}"

private def declaration (tel term : String) :=
  s!"def code [i] : Π {tel}, U i := λ {tel}, {term}"

private def encodeLeaf : Proof → IO (Expr × Level × Proof)
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => encodeLeaf body
  | .step (.core (.encode A l)) (.cons formation .nil) => pure (A, l, formation)
  | _ => throw (IO.userError "expected abstractions ending in a one-premise encode")

private def shortChecks : IO Unit := do
  let tel := "(A:U i)(B:U i)(a:A)(x:A)(y:B)"
  let domains : List Expr := [u, u, .var 1, .var 2, .var 2]
  let code := Expr.id (.var 4) (.var 2) (.var 1)
  let alternate := Expr.id (.var 4) (.var 2) (.var 2)
  let src := declaration tel "[Id A a x]"
  let r ← accept src.toUTF8
  require (r.claim == expected domains code && r.level == i.succ) "incorrect closed identity-code judgment"
  let span := r.decl.term.span
  require (src.toUTF8.extract span.start span.stop == "[Id A a x]".toUTF8) "incorrect identity-code span"
  let badCarrier := "identity code: expected a local type variable"
  let badLeft := "identity code: left endpoint type mismatch"
  reject (declaration tel "[Id a a x]") badCarrier (span.start + "[Id ".utf8ByteSize)
  reject (declaration tel "[Id B a x]") badLeft (span.start + "[Id B ".utf8ByteSize)
  reject (declaration tel "[Id A y x]") badLeft (span.start + "[Id A ".utf8ByteSize)
  reject (declaration tel "[Id A a y]") "identity code: right endpoint type mismatch"
    (span.start + "[Id A a ".utf8ByteSize)
  let other ← accept (declaration tel "[Id A a a]").toUTF8
  require (other.claim == expected domains alternate) "alternate right endpoint did not survive encoding"
  let (encoded, level, formation) ← encodeLeaf r.bodyProof
  let (otherEncoded, otherLevel, otherFormation) ← encodeLeaf other.bodyProof
  let ctx := domains.foldl Context.withTerm ⟨[], [], []⟩
  require (encoded == code && level == i && otherEncoded == alternate && otherLevel == i)
    "incorrect arguments on the identity-code encode nodes"
  require (kernel.verify (.isType ctx code i) formation && kernel.verify (.isType ctx alternate i) otherFormation)
    "an identity-code formation child failed at its own raw goal"
  let forged := Proof.node (.core (.encode code i)) [otherFormation]
  require (!kernel.verify (.hasType ctx code u) forged) "accepted formation of a different right endpoint"
  let renamed := "def code [i] : Π " ++ tel ++ ", U i := " ++
    "λ (T:U i)(S:U i)(b:T)(z:T)(w:S), [Id T b z]"
  let higher ← accept renamed.toUTF8 1
  require (higher.claim == expected domains code) "renaming changed the code at valuation one"
  reject renamed "type scope or universe bound failed" 10 1 2
  let .error isolated := parseProfile .functions src.toUTF8
    | throw (IO.userError "an identity code leaked into the functions profile")
  require (isolated.offset == span.start) "functions profile rejected before the identity code term"

private def checkMotive (filename name term : String) (domains : List Expr) (code : Expr) : IO Unit := do
  let input ← IO.FS.readBinFile filename
  let r ← accept input
  let span := r.decl.term.span
  require (r.decl.name.text == name && input.extract span.start span.stop == term.toUTF8)
    s!"incorrect name or code span in {filename}"
  require (r.claim == expected domains code && r.level == i.succ) s!"incorrect raw motive in {filename}"

def main : IO Unit := do
  shortChecks
  checkMotive "tests/source/finality/concat-motive.rzk" "concatMotive" "[Id A x z1]"
    [u, .var 0, .var 1, .var 2, .id (.var 3) (.var 2) (.var 1), .id (.var 4) (.var 2) (.var 1),
      .var 5, .id (.var 6) (.var 4) (.var 0)] (.id (.var 7) (.var 6) (.var 1))
  checkMotive "tests/source/finality/ap-motive.rzk" "apMotive" "[Id B (f x) (f y1)]"
    [u, u, .var 1, .var 2, .pi (.var 3) (.var 3), .id (.var 4) (.var 2) (.var 1),
      .var 5, .id (.var 6) (.var 4) (.var 0)]
    (.id (.var 6) (.app (.var 3) (.var 5)) (.app (.var 3) (.var 1)))
  IO.println "Identity codes, endpoint diagnostics, encode replay and the two scoped motive controls passed"
