import RzkSource.Functions.Check

open RzkCore RzkCore.FullVerify RzkSource.Functions

private def i := Level.var 0
private def U := Expr.univ i
private def limits := RzkSource.limits 0 3

-- Profiles write one universe. Challenge the underlying relation with two
-- different levels even when one particular valuation could identify them.
example {l k : Level} (ne : l ≠ k) (T : Expr) :
    ¬ Has [.univ l, .univ k] (.sigma (.var 0) (.var 2)) T := by
  intro h
  obtain ⟨j, d, c, _⟩ := Has.sigmaCode_iff.mp h
  have domain : Has [.univ l, .univ k] (.var 0) (.univ l) := .var (A := .univ l) rfl
  have family : Has [.var 0, .univ l, .univ k] (.var 2) (.univ k) := .var (A := .univ k) rfl
  exact ne (Expr.univ.inj ((domain.unique d).trans (c.unique family)))

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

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

private def leaf : Proof → IO (Proof × Proof × Proof)
  | .step (.core (.lam ..)) (.cons _ (.cons _ (.cons body .nil))) => leaf body
  | .step (.core (.encode _ l)) (.cons (p@(.step (.core (.sigma _ _ j k m))
      (.cons a (.cons b .nil)))) .nil) => do
    require (l == i && j == i && k == i && m == i) "unexpected sum levels"
    return (p, a, b)
  | _ => throw (IO.userError "expected sum formation under encode")

-- In the body the ordinary parameters are A, B, f, comp, homotopy, identity.
-- Under the sum binder, the candidate is 0 and f is 4.
private def domain := Expr.pi (.var 4) (.var 6)
private def family (isSection : Bool) : Expr :=
  let A := Expr.var 6
  let B := Expr.var 5
  let f := Expr.var 4
  let inverse := Expr.var 0
  let X := if isSection then B else A
  let args := if isSection then [B, A, B, f, inverse] else [A, B, A, inverse, f]
  let composite := args.foldl Expr.app (.var 3)
  [X, X, composite, .app (.var 1) X].foldl Expr.app (.var 2)

def main : IO Unit := do
  let src ← IO.FS.readFile "tests/source/finality/has-section-open.rzk"
  let ret ← IO.FS.readFile "tests/source/finality/has-retraction-open.rzk"
  let comp ← accept (← IO.FS.readBinFile "tests/source/finality/comp.rzk")
  let hom ← accept (← IO.FS.readBinFile "tests/source/finality/homotopy.rzk")
  let ident ← accept (← IO.FS.readBinFile "tests/source/identity.rzk")
  let domains := [U, U, Expr.pi (.var 1) (.var 1), comp.claim.type, hom.claim.type, ident.claim.type]
  let empty : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[], []⟩⟩
  for (s, isSection) in [(src, true), (ret, false)] do
    let r ← accept s.toUTF8
    let other ← accept s.toUTF8 1
    let code := Expr.sigma domain (family isSection)
    let expected : RzkSource.Claim := ⟨domains.foldr Expr.pi U, domains.foldr Expr.lam code⟩
    require (r.claim == expected && other.claim == expected && r.level == i.succ)
      "wrong annotations, composition, identity or level"
    require (codeLevels code i == [i, .max i i, i, i, .max i i, i, i]) "sum inventory"
    require (decide (ContextReplay.footprint limits [] false expected.typing r.bodyProof = some empty))
      "local parameters must not create earlier uses"

  reject (src.replace "[Π (y:B), A]" "f") "sum code: expected a domain in a universe" 489
  reject (src.replace "((((homotopy B) B) (((((comp B) A) B) f) s)) (identity B))" "s")
    "sum code: expected a codomain in the same universe" 505
  reject (src.replace "B) f) s" "B) s) f") "application argument type mismatch" 543
  reject (src.replace "identity B" "identity A") "application argument type mismatch" 550

  -- Both families are valid in the very same context. Only the proof for
  -- the requested composite may appear beneath its sum and encoding.
  let (ps, a, _) ← leaf (← accept src.toUTF8).bodyProof
  let (pr, _, b) ← leaf (← accept ret.toUTF8).bodyProof
  let ctx := domains.foldl Context.withTerm ⟨[], [], []⟩
  let verify := ContextReplay.check limits
  let S := Expr.sigma domain (family true)
  let R := Expr.sigma domain (family false)
  require (S != R && verify (.isType ctx S i) ps && verify (.isType ctx R i) pr &&
    verify (.isType (ctx.withTerm domain) (family false) i) b) "invalid swap controls"
  let forged := Proof.node (.core (.sigma domain (family true) i i i)) [a, b]
  require (!verify (.isType ctx S i) forged &&
    !verify (.hasType ctx S U) (.node (.core (.encode S i)) [pr])) "swapped family accepted"
  IO.println "Dependent sum codes, both inverse conditions, inventories and swapped proofs passed"
