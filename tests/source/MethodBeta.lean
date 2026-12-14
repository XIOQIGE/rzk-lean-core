import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def u := Expr.univ i
private def kernel := checker (RzkSource.limits 0 3)

private def raw (domains : List Expr) (written term : Expr) : RzkSource.Claim :=
  ⟨domains.foldr Expr.pi written, domains.foldr Expr.lam term⟩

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

private def declaration (tel result term : String) :=
  s!"def method [i] : Π {tel}, {result} := λ {tel}, {term}"

private def leaf : Proof → Proof
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => leaf body
  | p => p

private def shortTel := "(A:U i)(x:A)(y:A)(p:[Id A x y])"
private def shortDomains : List Expr := [u, .var 0, .var 1, .id (.var 2) (.var 1) (.var 0)]
private def shortDomain := Expr.var 3
private def shortBody := Expr.id (.var 4) (.var 3) (.var 0)
private def shortWritten := Expr.app (.lam shortDomain shortBody) (.var 1)
private def shortReduced := Expr.id (.var 3) (.var 2) (.var 1)

private def checkConversion (proof : Proof) : IO Unit := do
  let .step (.core (.conversion (.transport e reduced written l))) (.cons atReduced (.cons symmetric .nil)) := leaf proof
    | throw (IO.userError "expected a transport at the method body")
  let .step (.core (.conversion (.typeSymm a b symLevel))) (.cons congruence .nil) := symmetric
    | throw (IO.userError "expected type symmetry below the transport")
  let .step (.core (.conversion (.codeCongr c d codeLevel))) (.cons formWritten (.cons formReduced (.cons beta .nil))) :=
      congruence | throw (IO.userError "expected code congruence below type symmetry")
  let .step (.core (.conversion (.piBeta A B t x domLevel codLevel)))
      (.cons domain (.cons codomain (.cons body (.cons argument .nil)))) := beta
    | throw (IO.userError "expected one product beta step as the code equality")
  require (decide (e = .var 0 ∧ reduced = shortReduced ∧ written = shortWritten ∧ l = i ∧
    a = written ∧ b = reduced ∧ symLevel = i ∧ c = written ∧ d = reduced ∧ codeLevel = i ∧
    A = shortDomain ∧ B = u ∧ t = shortBody ∧ x = .var 1 ∧ domLevel = i ∧ codLevel = i.succ))
    "incorrect raw parameters in the result conversion"
  let ctx := shortDomains.foldl Context.withTerm ⟨[], [], []⟩
  let .step (.core (.var 1 (.var 1))) (.cons context .nil) := argument
    | throw (IO.userError "expected the certificate for argument y")
  let otherArgument := Proof.node (.core (.var 2 (.var 0))) [context]
  require (kernel.verify (.hasType ctx (.var 2) shortDomain) otherArgument)
    "replacement argument x failed at its own typing goal"
  let wrongBeta := Proof.node (.core (.conversion (.piBeta A B t x domLevel codLevel)))
    [domain, codomain, body, otherArgument]
  let wrongCongr := Proof.node (.core (.conversion (.codeCongr c d codeLevel))) [formWritten, formReduced, wrongBeta]
  let wrongSymm := Proof.node (.core (.conversion (.typeSymm a b symLevel))) [wrongCongr]
  let forged := Proof.node (.core (.conversion (.transport e reduced written l))) [atReduced, wrongSymm]
  require (!kernel.verify (.hasType ctx e shortWritten) forged)
    "accepted a valid argument certificate for the wrong point under the unchanged beta rule"

private def shortChecks : IO Unit := do
  let result := "([λ (z:A), [Id A x z]] y)"
  let src := declaration shortTel result "p"
  let r ← accept src.toUTF8
  let span := r.decl.result.span
  require (r.claim == raw shortDomains shortWritten (.var 0) && r.level == i.succ &&
      src.toUTF8.extract span.start span.stop == result.toUTF8)
    "incorrect written result, local body or source span"
  checkConversion r.bodyProof
  let exact ← accept (declaration shortTel "[Id A x y]" "p").toUTF8
  require (exact.claim == raw shortDomains shortReduced (.var 0)) "incorrect exact result control"
  let .step (.core (.var 0 _)) (.cons _ .nil) := leaf exact.bodyProof
    | throw (IO.userError "an exact result unexpectedly needed a conversion")
  let wrongReduct := declaration shortTel "([λ (z:A), [Id A x z]] x)" "p"
  let wrongArgument := declaration shortTel "([λ (z:A), [Id A x z]] p)" "p"
  let twoSteps := declaration shortTel "([λ (z:A), ([λ (w:A), [Id A x w]] z)] y)" "p"
  let differs := "result conversion: beta reduct differs from inferred type"
  reject wrongReduct differs (wrongReduct.utf8ByteSize - 1)
  reject wrongArgument "application argument type mismatch" (span.stop - "p)".utf8ByteSize)
  reject twoSteps differs (twoSteps.utf8ByteSize - 1)
  let renamed := "def method [i] : Π " ++ shortTel ++ ", " ++ result ++
    " := λ (T:U i)(x0:T)(y0:T)(h:[Id T x0 y0]), h"
  let higher ← accept renamed.toUTF8 1
  require (higher.claim == raw shortDomains shortWritten (.var 0)) "renaming changed the dependent beta result"
  reject renamed "type scope or universe bound failed" 12 1 2
  let isolated := declaration "(A:U i)(x:A)" "([λ (z:A), A] x)" "x"
  let .error _ := parseProfile .functions isolated.toUTF8
    | throw (IO.userError "a family redex leaked into the functions profile")
  let .error _ := RzkSource.parse isolated.toUTF8
    | throw (IO.userError "a family redex leaked into the legacy profile")
  let unchanged := declaration "(A:U i)(x:A)" "A" "x"
  let .ok _ := checkFile unchanged.toUTF8 0 3
    | throw (IO.userError "ordinary functions stopped accepting exact result types")
  let .ok _ := RzkSource.checkFile unchanged.toUTF8 0 3
    | throw (IO.userError "legacy declarations stopped accepting exact result types")

private def checkMethod (filename name : String) (domains : List Expr) (inner term : Expr) : IO Unit := do
  let input ← IO.FS.readBinFile filename
  let r ← accept input
  let written := Expr.app (.lam (.id (.var 5) (.var 3) (.var 3)) inner) (.refl (.var 3))
  require (r.decl.name.text == name && r.claim == raw domains written term && r.level == i.succ)
    s!"incorrect outer context, written beta redex or body in {filename}"
  let .step (.core (.conversion (.transport ..))) _ := leaf r.bodyProof
    | throw (IO.userError s!"expected checked transport in {filename}")

def main : IO Unit := do
  shortChecks
  checkMethod "tests/source/finality/concat-method.rzk" "concatMethod"
    [u, .var 0, .var 1, .var 2, .id (.var 3) (.var 2) (.var 1), .id (.var 4) (.var 2) (.var 1)]
    (.id (.var 6) (.var 5) (.var 4)) (.var 1)
  let point := Expr.app (.var 2) (.var 4)
  checkMethod "tests/source/finality/ap-method.rzk" "apMethod"
    [u, u, .var 1, .var 2, .pi (.var 3) (.var 3), .id (.var 4) (.var 2) (.var 1)]
    (.id (.var 5) point point) (.refl (.app (.var 1) (.var 3)))
  IO.println "Method beta transport, dependent result, exact result and one-step rejection controls passed"
