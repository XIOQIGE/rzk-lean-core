import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def u := Expr.univ i
private def kernel := checker (RzkSource.limits 0 3)

private def expected (domains : List Expr) (term : Expr) : RzkSource.Claim :=
  ⟨domains.foldr Expr.pi u, domains.foldr Expr.lam term⟩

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

private def rejectScope (s reason : String) (pos : Nat) : IO Unit := do
  let .ok d := parseProfile .paths s.toUTF8 | throw (IO.userError "scope control failed parsing")
  let .error e := resolve d | throw (IO.userError s!"resolved an invalid binder in {s}")
  require (e.message.contains reason && e.offset == pos) s!"expected {reason} at byte {pos}, got {repr e}"

private def declaration (tel term : String) :=
  s!"def arg [i] : Π {tel}, U i := λ {tel}, {term}"

private def argumentProof : Proof → IO Proof
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => argumentProof body
  | .step (.core (.app ..)) (.cons _ (.cons argument .nil)) => pure argument
  | _ => throw (IO.userError "expected abstractions ending in a local application")

private def innerProof : Proof → IO Proof
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => pure body
  | _ => throw (IO.userError "expected a typed family abstraction")

private def localFamily := "[λ (x:A), [λ (q:[Id A a x]), [Id A b x]]]"
private def receiver := "(use:Π(M:Π(t:A),Π(r:[Id A a t]),U i),U i)"

private def shortChecks : IO Unit := do
  let tel := "(A:U i)(a:A)(b:A)" ++ receiver
  let domains : List Expr := [u, .var 0, .var 1,
    .pi (.pi (.var 2) (.pi (.id (.var 3) (.var 2) (.var 0)) u)) u]
  let path := Expr.id (.var 4) (.var 3) (.var 0)
  let code := Expr.id (.var 5) (.var 3) (.var 1)
  let otherCode := Expr.id (.var 5) (.var 4) (.var 1)
  let arg := Expr.lam (.var 3) (.lam path code)
  let src := declaration tel s!"(use {localFamily})"
  let r ← accept src.toUTF8
  require (r.claim == expected domains (.app (.var 0) arg) && r.level == i.succ)
    "incorrect binder indices in the local family argument"
  let span := r.decl.term.span
  require (src.toUTF8.extract span.start span.stop == s!"(use {localFamily})".toUTF8)
    "incorrect local family application span"
  let other ← accept (src.replace "[Id A b x]" "[Id A a x]").toUTF8
  require (other.claim == expected domains (.app (.var 0) (.lam (.var 3) (.lam path otherCode))))
    "incorrect alternative body in the expanded local context"
  let original ← innerProof (← argumentProof r.bodyProof)
  let otherInner ← innerProof (← argumentProof other.bodyProof)
  let .step (.core (.lam A B t l k)) (.cons domain (.cons range (.cons body .nil))) := original
    | throw (IO.userError "missing inner family lambda proof")
  let otherBody ← innerProof otherInner
  let ctx := (domains.foldl Context.withTerm ⟨[], [], []⟩).withTerm (.var 3)
  require (A == path && B == u && t == code && l == i && k == i.succ &&
      kernel.verify (.hasType (ctx.withTerm path) code u) body &&
      kernel.verify (.hasType (ctx.withTerm path) otherCode u) otherBody)
    "incorrect children of the inner family introduction rule"
  let forged := Proof.node (.core (.lam A B t l k)) [domain, range, otherBody]
  require (!kernel.verify (.hasType ctx (.lam path code) (.pi path u)) forged)
    "accepted a different body under the unchanged family lambda"
  let pathEdit := src.replace "(q:[Id A a x])" "(q:[Id A b x])"
  reject pathEdit "application argument type mismatch" (span.start + "(use ".utf8ByteSize)
  let shadow := "[λ (b:A), [λ (q:[Id A a b]), [Id A b b]]]"
  rejectScope (declaration tel s!"(use {shadow})") "duplicate" (span.start + "(use [λ (".utf8ByteSize)
  let self := src.replace "(q:[Id A a x])" "(q:[Id A a q])"
  rejectScope self "unresolved variable 'q'" (span.start + "(use [λ (x:A), [λ (q:[Id A a ".utf8ByteSize)
  let renamed := "def arg [i] : Π " ++ tel ++ ", U i := " ++
    "λ (T:U i)(a0:T)(b0:T)(run:Π(K:Π(y:T),Π(e:[Id T a0 y]),U i),U i), " ++
    "(run [λ (endpt:T), [λ (proof:[Id T a0 endpt]), [Id T b0 endpt]]])"
  let higher ← accept renamed.toUTF8 1
  require (higher.claim == expected domains (.app (.var 0) arg)) "renaming changed the raw local family"
  reject renamed "type scope or universe bound failed" 9 1 2

private def diagnostics : IO Unit := do
  let tel := "(A:U i)(a:A)"
  let badBody := declaration tel "[λ (x:A), x]"
  reject badBody "family abstraction: expected a type-valued body" (badBody.utf8ByteSize - "x]".utf8ByteSize)
  let badDomain := declaration tel "[λ (x:a), A]"
  reject badDomain "family abstraction: expected a domain in a universe"
    (badDomain.utf8ByteSize - "a), A]".utf8ByteSize)
  let escaped := declaration tel "([λ (x:A), A] x)"
  rejectScope escaped "unresolved variable 'x'" (escaped.utf8ByteSize - "x)".utf8ByteSize)
  let neutral := declaration "(A:U i)(f:Π(t:A),U i)" "[λ (x:A), f]"
  reject neutral "family abstraction: expected a type-valued body" (neutral.utf8ByteSize - "f]".utf8ByteSize)
  let isolated := declaration tel "[λ (x:A), A]"
  let .error functions := parseProfile .functions isolated.toUTF8
    | throw (IO.userError "local family leaked into the functions profile")
  let .error legacy := RzkSource.parse isolated.toUTF8
    | throw (IO.userError "local family leaked into the legacy profile")
  let bracket := isolated.utf8ByteSize - "[λ (x:A), A]".utf8ByteSize
  require (functions.offset == bracket && legacy.offset == bracket) "an older profile failed before [λ"

private def checkArgument (filename name : String) (domains : List Expr) (argument : Expr) : IO Unit := do
  let input ← IO.FS.readBinFile filename
  let r ← accept input
  let receivingDomain := Expr.pi (.pi (.var 5) (.pi (.id (.var 6) (.var 4) (.var 0)) u)) u
  require (r.decl.name.text == name && r.level == i.succ &&
      r.claim == expected (domains ++ [receivingDomain]) (.app (.var 0) argument))
    s!"incorrect scoped family supplied to the local consumer in {filename}"

def main : IO Unit := do
  diagnostics
  shortChecks
  let family (code : Expr) := Expr.lam (.var 6) (.lam (.id (.var 7) (.var 5) (.var 0)) code)
  checkArgument "tests/source/finality/concat-argument.rzk" "concatArgument"
    [u, .var 0, .var 1, .var 2, .id (.var 3) (.var 2) (.var 1), .id (.var 4) (.var 2) (.var 1)]
    (family (.id (.var 8) (.var 7) (.var 1)))
  checkArgument "tests/source/finality/ap-argument.rzk" "apArgument"
    [u, u, .var 1, .var 2, .pi (.var 3) (.var 3), .id (.var 4) (.var 2) (.var 1)]
    (family (.id (.var 7) (.app (.var 4) (.var 6)) (.app (.var 4) (.var 1))))
  IO.println "Local family arguments, binder diagnostics and kernel child replacement passed"
