import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def U := Expr.univ i
private def limits := RzkSource.limits 0 3
private def domains : List Expr := [U, U, .pi (.var 1) (.var 1), .pi (.var 2) (.var 2)]
private def A := Expr.var 3
private def B (right : Nat) := Expr.id (.var 3)
  (.app (.var 2) (.var 0)) (.app (.var right) (.var 0))

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

private def leaf : Proof → IO (Expr × Proof × Proof × Proof)
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => leaf body
  | .step (.core (.encode code l)) (.cons (p@(.step (.core (.pi _ _ j k m))
      (.cons a (.cons b .nil)))) .nil) => do
    require (l == i && j == i && k == i && m == i) "unexpected product levels"
    return (code, p, a, b)
  | _ => throw (IO.userError "expected product formation under encode")

private def accept (bytes : ByteArray) (v := 0) : IO (ProfileChecked .paths bytes v 3) := do
  match ok : checkProfile .paths bytes v 3 with
  | .error e => throw (IO.userError s!"unexpected rejection {repr e}")
  | .ok r =>
    have ⟨_, _, _⟩ := checkProfile_sound ok
    return r

private def reject (src reason : String) (offset : Nat) : IO Unit := do
  let .ok d := parseProfile .paths src.toUTF8 | throw (IO.userError "failed before resolution")
  let .ok _ := resolve d | throw (IO.userError "failed before checking")
  let .error e := checkProfile .paths src.toUTF8 0 3 | throw (IO.userError "unexpected success")
  require (e.message == reason && e.offset == offset) s!"wrong diagnostic {repr e}"

def main : IO Unit := do
  let src ← IO.FS.readFile "tests/source/finality/homotopy.rzk"
  let r ← accept src.toUTF8
  let code := Expr.pi A (B 1)
  let expected : RzkSource.Claim := ⟨domains.foldr Expr.pi U, domains.foldr Expr.lam code⟩
  let span := r.decl.term.span
  require (r.decl.name.text == "homotopy" && r.claim == expected && r.level == i.succ &&
    src.toUTF8.extract span.start span.stop == "[Π (a:A), [Id B (f a) (g a)]]".toUTF8)
    "changed name, product, domain order, level or span"
  require (codeLevels code i == [i, .max i i, i, i, i]) "wrong product inventory"
  let atOne ← accept src.toUTF8 1
  require (atOne.claim == expected) "assignment changed the raw judgment"
  let empty : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[], []⟩⟩
  require (decide (ContextReplay.footprint limits [] false expected.typing r.bodyProof = some empty))
    "unexpected proof or conversion use"
  reject (src.replace "(a:A)" "(a:f)") "product code: expected a domain in a universe" 131
  reject (src.replace "[Id B (f a) (g a)]" "(f a)")
    "product code: expected a codomain in the same universe" 135
  reject (src.replace "(g a)" "a") "identity code: right endpoint type mismatch" 147

  -- The alternate product forms in the same context. Only its right
  -- endpoint differs. Neither the inner nor outer child is interchangeable.
  let other ← accept (src.replace "(g a)" "(f a)").toUTF8
  let (term, formed, domain, _) ← leaf r.bodyProof
  let (term', formed', _, codomain') ← leaf other.bodyProof
  let ctx := domains.foldl Context.withTerm ⟨[], [], []⟩
  let verify := ContextReplay.check limits
  require (term == code && term' == .pi A (B 2) &&
    verify (.isType ctx code i) formed && verify (.isType ctx term' i) formed' &&
    verify (.isType (ctx.withTerm A) (B 2) i) codomain') "invalid positive formation control"
  let forged := Proof.node (.core (.pi A (B 1) i i i)) [domain, codomain']
  require (!verify (.isType ctx code i) forged &&
    !verify (.hasType ctx code U) (.node (.core (.encode code i)) [formed']))
    "formation proof reused at a different endpoint"

  let nested := "def nested [i] : Π (T:U i), U i := λ (T:U i), [Π (x:T), [Π (y:T), [Id T x y]]]"
  let n ← accept nested.toUTF8
  let body := Expr.pi (.var 0) (.pi (.var 1) (.id (.var 2) (.var 1) (.var 0)))
  require (n.claim.body == .lam U body &&
    codeLevels body i == [i, .max i i, i, i, .max i i, i, i, i]) "nested scope or inventory"
  IO.println "Dependent product codes, homotopy, inventories and swapped proof controls passed"
