import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def u := Expr.univ i
private def j := i.succ
private def kernel := checker (RzkSource.limits 0 3)

private def raw (domains : List Expr) (result term : Expr) : RzkSource.Claim :=
  ⟨domains.foldr Expr.pi result, domains.foldr Expr.lam term⟩

private def reflType (A t : Expr) := Expr.id A t t

private def accept (b : ByteArray) : IO (ProfileChecked .paths b 0 3) := do
  match ok : checkProfile .paths b 0 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkProfile_sound ok
    return r

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def reject (s reason : String) (pos : Nat) : IO Unit := do
  let .ok d := parseProfile .paths s.toUTF8 | throw (IO.userError "mutation failed parsing")
  let .ok _ := resolve d | throw (IO.userError "mutation failed resolution")
  let .error e := checkProfile .paths s.toUTF8 0 3 | throw (IO.userError s!"accepted {s}")
  require (e.message == reason && e.offset == pos) s!"expected {reason} at byte {pos}, got {repr e}"

private def declaration (tel result term : String) :=
  s!"def test [i] : Π {tel}, {result} := λ {tel}, {term}"

private def mutateReflexivity (f : Expr → Expr → Level → Proof → Proof → IO Proof) : Proof → IO Proof
  | .step (.core (.lam A B t l k)) (.cons domain (.cons family (.cons body .nil))) => do
    return .node (.core (.lam A B t l k)) [domain, family, ← mutateReflexivity f body]
  | .step (.core (.refl A t l)) (.cons carrier (.cons point .nil)) => f A t l carrier point
  | _ => throw (IO.userError "expected a chain of abstractions ending in reflexivity")

-- Use a certificate of B's formation for the carrier child and a certificate of x:A
-- for the point child. Check both replacements in exactly the context of the original node.
private def wrongChild (replaceCarrier : Bool) (A t : Expr) (l : Level)
    (carrier point : Proof) : IO Proof := do
  let .step (.core (.var 2 (.var 1))) (.cons context .nil) := point
    | throw (IO.userError "expected the certificate for the point a")
  let ctx : Context := ⟨[], [], [.var 2, .var 2, .var 1, u, u].map (Modality.id, ·)⟩
  require (decide (A = .var 4 ∧ t = .var 2 ∧ l = i)) "unexpected reflexivity rule arguments"
  let otherCarrier := Proof.node (.core (.decode (.var 3) i)) [.node (.core (.var 3 u)) [context]]
  let otherPoint := Proof.node (.core (.var 1 (.var 2))) [context]
  if replaceCarrier then
    require (kernel.verify (.isType ctx (.var 3) i) otherCarrier) "alternative carrier proof invalid"
    return .node (.core (.refl A t l)) [otherCarrier, point]
  else
    require (kernel.verify (.hasType ctx (.var 1) (.var 4)) otherPoint) "alternative point proof invalid"
    return .node (.core (.refl A t l)) [carrier, otherPoint]

private def exchangeChecks : IO Unit := do
  let tel := "(A:U i)(B:U i)(a:A)(x:A)(y:B)"
  let r ← accept (declaration tel "[Id A a a]" "[refl a]").toUTF8
  let expected := raw [u, u, .var 1, .var 2, .var 2] (reflType (.var 4) (.var 2)) (.refl (.var 2))
  require (r.claim == expected) "incorrect binding in the proof substitution control"
  for replaceCarrier in [true, false] do
    let edited ← mutateReflexivity (wrongChild replaceCarrier) r.bodyProof
    require (!kernel.verify expected.typing edited) "accepted a replacement child of the reflexivity rule"

private def motiveTel := "(A:U i)(a:A)(C:Π(z:A),Π(q:[Id A a z]),U i)"
private def pathBinder := "(p:[Id A a x])"

-- Compare the six annotations only. The result A and body a keep the declaration a local diagnostic.
private def methodChecks : IO Unit := do
  let method := "(d:((C a) [refl a]))"
  let input := declaration (motiveTel ++ method ++ "(x:A)" ++ pathBinder) "A" "a"
  let r ← accept input.toUTF8
  let C := Expr.pi (.var 1) (.pi (.id (.var 2) (.var 1) (.var 0)) u)
  let d := Expr.app (.app (.var 0) (.var 1)) (.refl (.var 1))
  let domains := [u, .var 0, C, d, .var 3, .id (.var 4) (.var 3) (.var 0)]
  require (r.claim == raw domains (.var 5) (.var 4)) "incorrect raw terms in the method telescope"
  -- Put x in scope before the method, so the edited proof resolves and fails on its endpoints.
  let shorter := motiveTel ++ "(x:A)"
  let control := declaration (shorter ++ method) "A" "a"
  let _ ← accept control.toUTF8
  let wrong := control.replace "[refl a]" "[refl x]"
  let atProof := wrong.utf8ByteSize - "[refl x])), a".utf8ByteSize
  reject wrong "application argument type mismatch" atProof

def main : IO Unit := do
  let b ← IO.FS.readBinFile "tests/source/reflexivity.rzk"
  let some src := String.fromUTF8? b | throw (IO.userError "invalid UTF-8 fixture")
  let r ← accept b
  let expected := raw [u, .var 0, .var 1] (reflType (.var 2) (.var 1)) (.refl (.var 1))
  let slot := [i, Level.max i i, i]
  let inventory := [j, Level.max j i, j] ++ slot ++ slot ++ [i, i]
  require (r.claim == expected && r.level == j && r.levels == inventory)
    "incorrect raw reflexivity judgment or level inventory"
  let proofSpan := r.decl.term.span
  require (b.extract proofSpan.start proofSpan.stop == "[refl a]".toUTF8) "incorrect reflexivity span"
  let wrong := src.replace "[refl a]" "[refl x]"
  reject wrong "local term does not have the declared result type" proofSpan.start
  let other ← accept (wrong.replace "[Id A a a]" "[Id A x x]").toUTF8
  let otherExpected := raw [u, .var 0, .var 1] (reflType (.var 2) (.var 0)) (.refl (.var 0))
  require (other.claim == otherExpected) "incorrect control at the alternate point"
  require (!kernel.verify (expected.formation j) other.typeProof &&
      !kernel.verify otherExpected.typing r.bodyProof)
    "accepted a stale reflexivity certificate"
  exchangeChecks
  let call ← accept (declaration "(A:U i)(a:A)(f:Π(x:A),A)" "[Id A (f a) (f a)]" "[refl (f a)]").toUTF8
  let point := Expr.app (.var 0) (.var 1)
  require (call.claim == raw [u, .var 0, .pi (.var 1) (.var 2)] (reflType (.var 2) point) (.refl point))
    "incorrect application below reflexivity"
  let unsupported := declaration "(A:U i)" "[Id U i A A]" "[refl A]"
  reject unsupported "unsupported reflexivity carrier: expected a local type variable"
    (unsupported.utf8ByteSize - "[refl A]".utf8ByteSize)
  let isolated := declaration "(A:U i)(a:A)" "A" "[refl a]"
  let .error noRefl := parseProfile .functions isolated.toUTF8
    | throw (IO.userError "bracketed reflexivity leaked into the functions profile")
  require (noRefl.offset == isolated.utf8ByteSize - "[refl a]".utf8ByteSize)
    "functions profile rejected before the reflexivity term"
  let bare := declaration "(A:U i)(refl:A)" "A" "refl"
  for profile in [Profile.functions, Profile.paths] do
    let .ok named := checkProfile profile bare.toUTF8 0 3
      | throw (IO.userError "refl became a reserved bare name")
    require (named.claim == raw [u, .var 0] (.var 1) (.var 0)) "wrong resolution of the bare name refl"
  methodChecks
  IO.println "Local reflexivity, proof substitution and method annotation controls passed"
