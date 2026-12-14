import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions
open RzkSource (Claim limits)

private def accepted (input : ByteArray) : IO (Checked input 0 3) := do
  match ok : checkFile input 0 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkFile_sound ok
    return r

private def expectArgumentMismatch (input : ByteArray) (expectedType : Expr) (offset : Nat) : IO Unit := do
  let .ok d := parse input | throw (IO.userError "argument edit failed parsing")
  let .ok c := resolve d | throw (IO.userError "argument edit failed resolution")
  unless c.val.type = expectedType do throw (IO.userError "argument edit changed the declared type")
  let .error e := checkFile input 0 3 | throw (IO.userError "accepted mismatched argument")
  unless e.message = "application argument type mismatch" ∧ e.offset = offset do
    throw (IO.userError s!"expected application mismatch at byte {offset}, got {repr e}")

private def swapPrefix : String :=
  let telescope := "(A:U i)(B:U i)(C:U i)" ++
    "(swap:Π(X:U i),Π(Y:U i),Π(Z:U i),Π(h:Π(x:X),Π(y:Y),Z),Π(y:Y),Π(x:X),Z)" ++
    "(f:Π(x:A),Π(y:B),C)(a:A)(b:B)"
  s!"def doubleSwap [i] : Π {telescope}, C := λ {telescope}, "

private def dependentPrefix : String :=
  "def use [i] : Π (A:U i)(B:U i)(f:Π(T:U i),Π(w:T),T)(a:A)(b:B), A := " ++
  "λ (A:U i)(B:U i)(f:Π(T:U i),Π(w:T),T)(a:A)(b:B), "

private def renamedPrefix : String :=
  "def renamed [j] : Π (A:U j)(B:U j)(f:Π(T:U j),Π(w:T),T)(a:A)(b:B), A := " ++
  "λ (X:U j)(Y:U j)(g:Π(S:U j),Π(z:S),S)(x:X)(y:Y), "

private def expectedDependent : Claim :=
  let u := Expr.univ (.var 0)
  let domains := [u, u, .pi u (.pi (.var 0) (.var 1)), .var 2, .var 2]
  ⟨domains.foldr Expr.pi (.var 4),
    domains.foldr Expr.lam (.app (.app (.var 2) (.var 4)) (.var 1))⟩

private def editUnderLambdas (edit : Proof → IO Proof) : Nat → Proof → IO Proof
  | 0, proof => edit proof
  | n + 1, .step (.core (.lam A B t l k)) (.cons domain (.cons family (.cons body .nil))) => do
    return .node (.core (.lam A B t l k)) [domain, family, ← editUnderLambdas edit n body]
  | _, _ => throw (IO.userError "missing generated lambda")

private def appParts : Proof → IO (Rule × Proof × Proof)
  | .step (.core (.app A B f x)) (.cons fn (.cons arg .nil)) =>
    pure (.core (.app A B f x), fn, arg)
  | _ => throw (IO.userError "missing generated application")

/-- Exchange the two same-universe argument proofs under the original
application rules of the outer swap. -/
private def reorderSwap (proof : Proof) : IO Proof := do
  let (bRule, head, b) ← appParts proof
  let (aRule, head, a) ← appParts head
  let (fRule, head, f) ← appParts head
  let (cRule, head, c) ← appParts head
  let (secondRule, head, second) ← appParts head
  let (firstRule, swap, first) ← appParts head
  let .core (.app _ _ (.var 3) (.var 5)) := firstRule
    | throw (IO.userError "expected B as the first outer swap argument")
  let .core (.app _ _ (.app (.var 3) (.var 5)) (.var 6)) := secondRule
    | throw (IO.userError "expected A as the second outer swap argument")
  let forged := Proof.node secondRule [.node firstRule [swap, second], first]
  return [(cRule, c), (fRule, f), (aRule, a), (bRule, b)].foldl
    (fun p (rule, arg) => .node rule [p, arg]) forged

/-- Capture X from the surrounding context in place of both occurrences of
the bound S. At g X the result is still Π(z:X),X. -/
private def captureTypeArgument (proof : Proof) : IO Proof := do
  let (outer, head, arg) ← appParts proof
  let (inner, fn, typeArg) ← appParts head
  let .core (.app A family (.var 2) (.var 4)) := inner
    | throw (IO.userError "expected generated application g X")
  let captured := Expr.pi (.var 5) (.var 6)
  unless family = .pi (.var 0) (.var 1) ∧
      family.substTerm [] (.single (.var 4)) = captured.substTerm [] (.single (.var 4)) do
    throw (IO.userError "capture forgery changed the instantiated family")
  return .node outer [.node (.core (.app A captured (.var 2) (.var 4))) [fn, typeArg], arg]

def main : IO Unit := do
  -- The local swap parameter is used at both argument orders of #1366.
  let inner := "((((swap A) B) C) f)"
  let correct := swapPrefix ++ "((((((swap B) A) C) " ++ inner ++ ") a) b)"
  let wrongPrefix := swapPrefix ++ "((((((swap A) B) C) "
  -- The last two arguments fit the repeated A B instance's output B → A → C.
  let wrong := wrongPrefix ++ inner ++ ") b) a)"
  let swap ← accepted correct.toUTF8
  expectArgumentMismatch wrong.toUTF8 swap.claim.type wrongPrefix.toUTF8.size
  let reordered ← editUnderLambdas reorderSwap 7 swap.bodyProof
  let kernel := checker (limits 0 3)
  if kernel.verify swap.claim.typing reordered then
    throw (IO.userError "accepted reordered swap argument certificates")

  let original ← accepted (dependentPrefix ++ "((f A) a)").toUTF8
  let renamed ← accepted (renamedPrefix ++ "((g X) x)").toUTF8
  unless original.claim = expectedDependent ∧ renamed.claim = expectedDependent do
    throw (IO.userError "renaming changed the dependent application")
  let changedPrefix := renamedPrefix ++ "((g X) "
  expectArgumentMismatch (changedPrefix ++ "y)").toUTF8 renamed.claim.type changedPrefix.toUTF8.size
  let captured ← editUnderLambdas captureTypeArgument 5 renamed.bodyProof
  if kernel.verify renamed.claim.typing captured then
    throw (IO.userError "accepted captured type argument certificate")
  IO.println "Function swap and dependent argument controls passed"
