import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def u := Expr.univ i
private def kernel := checker (RzkSource.limits 0 3)

private def motive := Expr.pi (.var 1) (.pi (.id (.var 2) (.var 1) (.var 0)) u)
private def method := Expr.app (.app (.var 0) (.var 1)) (.refl (.var 1))
private def domains : List Expr := [u, .var 0, motive, method, .var 3, .id (.var 4) (.var 3) (.var 0)]
private def family := Expr.app (.app (.var 5) (.var 1)) (.var 0)
private def result := Expr.app (.app (.var 3) (.var 1)) (.var 0)
private def elimination := Expr.idElim (.var 5) (.var 4) family (.var 2) (.var 1) (.var 0)
private def expected : RzkSource.Claim :=
  ⟨domains.foldr Expr.pi result, domains.foldr Expr.lam elimination⟩

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def accept (input : ByteArray) (v : Nat) : IO (ProfileChecked .paths input v 3) := do
  match ok : checkProfile .paths input v 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkProfile_sound ok
    require (r.claim == expected && r.level == i.succ) "incorrect raw based elimination or its level"
    return r

private def reject (s reason : String) (pos : Nat) (v := 0) (h := 3) : IO Unit := do
  let .ok d := parseProfile .paths s.toUTF8 | throw (IO.userError "mutation failed parsing")
  let .ok _ := resolve d | throw (IO.userError "mutation failed resolution")
  let .error e := checkProfile .paths s.toUTF8 v h | throw (IO.userError s!"accepted {s}")
  require (e.message == reason && e.offset == pos) s!"expected {reason} at byte {pos}, got {repr e}"

private def checkPremises : Proof → IO Unit
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => checkPremises body
  | .step (.core (.idElim A a B d x p l k))
      (.cons carrier (.cons start (.cons binder (.cons motive (.cons method (.cons finish (.cons path .nil))))))) => do
    require (Expr.idElim A a B d x p == elimination && l == i && k == i)
      "unexpected parameters on the kernel J rule"
    let ctx := domains.foldl Context.withTerm ⟨[], [], []⟩
    let withEndpoint := ctx.withTerm (.var 5)
    let pathDomain := Expr.id (.var 6) (.var 5) (.var 0)
    let withPath := withEndpoint.withTerm pathDomain
    let methodType := Expr.app (.app (.var 3) (.var 4)) (.refl (.var 4))
    let premises : List (Judgment × Proof) := [
      (.isType ctx (.var 5) i, carrier),
      (.hasType ctx (.var 4) (.var 5), start),
      (.isType withEndpoint pathDomain i, binder),
      (.isType withPath family i, motive),
      (.hasType ctx (.var 2) methodType, method),
      (.hasType ctx (.var 1) (.var 5), finish),
      (.hasType ctx (.var 0) (.id (.var 5) (.var 4) (.var 1)), path)]
    for ((goal, proof), index) in premises.zipIdx do
      require (kernel.verify goal proof) s!"J premise {index + 1} does not verify at its raw goal"
    -- The start proves a:A in this context. It cannot serve as the proof of x:A.
    let forged := Proof.node (.core (.idElim A a B d x p l k))
      [carrier, start, binder, motive, method, start, path]
    require (!kernel.verify (.hasType ctx elimination result) forged) "accepted the start as the J endpoint"
  | _ => throw (IO.userError "expected a chain of abstractions ending in a seven-premise J")

private def telescope :=
  "(A:U i)(a:A)(C:Π(z:A),Π(q:[Id A a z]),U i)(d:((C a) [refl a]))(x:A)(p:[Id A a x])"

private def shortDeclaration (tel term : String) :=
  s!"def test [i] : Π {tel}, A := λ {tel}, {term}"

private def rejectsSyntax (input : String) : IO Unit := do
  let .error _ := parseProfile .paths input.toUTF8 | throw (IO.userError s!"parsed malformed J: {input}")

def main : IO Unit := do
  let input ← IO.FS.readBinFile "tests/source/finality/ind-path.rzk"
  let some src := String.fromUTF8? input | throw (IO.userError "invalid UTF-8 fixture")
  let r ← accept input 0
  let term := r.decl.term.span
  require (r.decl.name.text == "indPath" && input.extract term.start term.stop == "[J A a C d x p]".toUTF8)
    "incorrect local declaration spelling or J span"
  checkPremises r.bodyProof
  let renamedTel :=
    "(T:U i)(s:T)(F:Π(y:T),Π(e:[Id T s y]),U i)(m:((F s) [refl s]))(t:T)(q:[Id T s t])"
  let renamed := "def indPath [i] : Π " ++ telescope ++ ", ((C x) p) := λ " ++ renamedTel ++ ", [J T s F m t q]"
  let _ ← accept renamed.toUTF8 1
  reject renamed "type scope or universe bound failed" 13 1 2
  reject (src.replace "[J A a C d x p]" "[J A a C a x p]") "J: method type mismatch"
    (term.start + "[J A a C ".utf8ByteSize)
  for edited in ["[J A a C d x a]", "[J A a C d a p]"] do
    reject (src.replace "[J A a C d x p]" edited) "J: path type mismatch"
      (term.start + "[J A a C d x ".utf8ByteSize)
  let wrongMotiveTel := telescope.replace "(a:A)" "(a:A)(b:A)"
  let wrongMotive := "def indPath [i] : Π " ++ wrongMotiveTel ++ ", ((C x) p) := λ " ++
    wrongMotiveTel ++ ", [J A b C d x p]"
  reject wrongMotive "J: motive type mismatch" (wrongMotive.utf8ByteSize - "C d x p]".utf8ByteSize)
  -- Recheck a nonvariable start under the fresh binder, with a reflexive path.
  let args := "(A:U i)(a:A)(f:Π(w:A),A)(C:Π(z:A),Π(q:[Id A (f a) z]),U i)" ++
    "(d:((C (f a)) [refl (f a)]))"
  let compound := "def use [i] : Π " ++ args ++ ", ((C (f a)) [refl (f a)]) := λ " ++
    args ++ ", [J A (f a) C d (f a) [refl (f a)]]"
  let .ok _ := checkProfile .paths compound.toUTF8 0 3
    | throw (IO.userError "failed to lift a compound start or specialize the path")
  let isolated := shortDeclaration "(A:U i)(a:A)" "[J A a C d x p]"
  let .error noJ := parseProfile .functions isolated.toUTF8
    | throw (IO.userError "bracketed J leaked into the functions profile")
  let .error noLegacyJ := RzkSource.parse isolated.toUTF8
    | throw (IO.userError "bracketed J leaked into the legacy profile")
  let jStart := isolated.utf8ByteSize - "[J A a C d x p]".utf8ByteSize
  require (noJ.offset == jStart && noLegacyJ.offset == jStart)
    "an older profile failed before the J term"
  for malformed in ["[J A a C d x]", "[J A a C d x p p]", "[J (A A) a C d x p]",
      "[J A a (C x) d x p]"] do
    rejectsSyntax (src.replace "[J A a C d x p]" malformed)
  let bare := shortDeclaration "(A:U i)(J:A)" "J"
  let .ok _ := RzkSource.checkFile bare.toUTF8 0 3
    | throw (IO.userError "J became a reserved bare name in the legacy profile")
  for profile in [Profile.functions, Profile.paths] do
    let .ok named := checkProfile profile bare.toUTF8 0 3
      | throw (IO.userError "J became a reserved bare name")
    require (decide (named.claim.body = .lam u (.lam (.var 0) (.var 0)))) "wrong bare J resolution"
  IO.println "Based J judgment, seven premises, child replacement and diagnostic controls passed"
