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

-- Both x and y have type A. At the fixed argument x of appCongr, a
-- certificate of y is valid on its own and invalid in that child slot.
private def checkLift (proof : Proof) : IO Unit := do
  let .step (.core (.conversion (.transport _ _ written _))) (.cons _ (.cons symm .nil)) := leaf proof
    | throw (IO.userError "expected transport at the motive")
  let .step (.core (.conversion (.typeSymm ..))) (.cons eq .nil) := symm
    | throw (IO.userError "expected symmetry")
  let .step (.core (.conversion (.codeCongr ..))) (.cons _ (.cons _ (.cons chain .nil))) := eq
    | throw (IO.userError "expected code congruence")
  let .step (.core (.conversion (.termTrans a mid c T))) (.cons lifted (.cons last .nil)) := chain
    | throw (IO.userError "expected transitivity")
  let .step (.core (.conversion (.appCongr A B f g x))) (.cons first (.cons arg .nil)) := lifted
    | throw (IO.userError "expected appCongr")
  let .step (.core (.var 2 (.var 0))) (.cons context .nil) := arg
    | throw (IO.userError "expected the second argument x")
  let .step (.core (.conversion (.piBeta ..))) _ := first
    | throw (IO.userError "expected first beta step")
  let .step (.core (.conversion (.piBeta ..))) _ := last
    | throw (IO.userError "expected terminal beta step")
  require (decide (a = written ∧ a = .app f x ∧ mid = .app g x ∧ c = shortReduced ∧
    A = shortDomain ∧ B = u ∧ x = .var 2 ∧ T = u)) "incorrect intermediate comparison"
  let ctx := shortDomains.foldl Context.withTerm ⟨[], [], []⟩
  let goal := Judgment.termEq ctx a mid T
  let other := Proof.node (.core (.var 1 (.var 1))) [context]
  let forged := Proof.node (.core (.conversion (.appCongr A B f g x))) [first, other]
  require (kernel.verify goal lifted && kernel.verify (.hasType ctx (.var 1) A) other &&
      !kernel.verify goal forged) "appCongr failed to distinguish valid children for x and y"

private def motiveChecks : IO Unit := do
  let result := "(([λ (z:A), [λ (w:A), [Id A x z]]] y) x)"
  let src := declaration shortTel result "p"
  let r ← accept src.toUTF8
  let written := Expr.app (.app (.lam shortDomain (.lam (.var 4)
    (.id (.var 5) (.var 4) (.var 1)))) (.var 1)) (.var 2)
  require (r.claim == raw shortDomains written (.var 0)) "lost the written motive"
  checkLift r.bodyProof
  let wrong := declaration shortTel (result.replace " y)" " x)") "p"
  reject wrong "result conversion: motive reduct differs from inferred type" (wrong.utf8ByteSize - 1)
  let bad := declaration shortTel (result.replace " y)" " p)") "p"
  reject bad "application argument type mismatch" (r.decl.result.span.stop - "p) x)".utf8ByteSize)
  let second := declaration shortTel (result.replace " x)" " p)") "p"
  reject second "application argument type mismatch" (r.decl.result.span.stop - 2)
  let renamed := "def method [i] : Π " ++ shortTel ++ ", " ++ result ++
    " := λ (T:U i)(a:T)(b:T)(h:[Id T a b]), h"
  let higher ← accept renamed.toUTF8 1
  require (higher.claim == r.claim) "renaming changed the motive"
  reject renamed "type scope or universe bound failed" 12 1 2
  let .error _ := parseProfile .functions src.toUTF8
    | throw (IO.userError "a motive leaked into the functions profile")
  let .error _ := RzkSource.parse src.toUTF8
    | throw (IO.userError "a motive leaked into the legacy profile")
  -- The second substitution matters independently of the lifted step.
  let varies := "(([λ (z:A), [λ (w:A), [Id A x w]]] x) y)"
  let _ ← accept (declaration shortTel varies "p").toUTF8
  let other := declaration shortTel (varies.replace " y)" " x)") "p"
  reject other "result conversion: motive reduct differs from inferred type" (other.utf8ByteSize - 1)
  for name in ["concat", "ap"] do
    let applied ← accept (← IO.FS.readBinFile s!"tests/source/finality/{name}-applied.rzk")
    let specialized ← accept (← IO.FS.readBinFile s!"tests/source/finality/{name}-method.rzk")
    require (applied.claim.body == specialized.claim.body && applied.claim.type != specialized.claim.type)
      s!"expected an unchanged method and distinct written motive for {name}"

private def methodSlot (point : String) (res := "Π(t:A),A") (dom := "((C a) [refl a])") :=
  let family := "Π(z:A),Π(w:[Id A z z]),U i"
  let use := s!"Π(a:A),Π(C:{family}),Π(d:{dom}),Π(v:A),A"
  declaration s!"(A:U i)(x:A)(y:A)(use:{use})" res
    s!"(((use x) [λ(z:A), [λ(w:[Id A z z]), A]]) {point})"

private def slotChecks : IO Unit := do
  let s := methodSlot "x"
  let r ← accept s.toUTF8
  let other ← accept (methodSlot "y").toUTF8
  let .lam A (.lam X (.lam Y (.lam U (.app f x)))) := r.claim.body
    | throw (IO.userError "expected the original four binders and application")
  let ctx := [A, X, Y, U].foldl Context.withTerm ⟨[], [], []⟩
  let .step (.core (.app D B g a)) (.cons fn (.cons method .nil)) := leaf r.bodyProof
    | throw (IO.userError "expected final application")
  let .step (.core (.conversion (.transport z R T _))) _ := method
    | throw (IO.userError "expected conversion at the method")
  let .step (.core (.app ..)) (.cons _ (.cons alternate .nil)) := leaf other.bodyProof
    | throw (IO.userError "expected second application")
  let .app (.app _ start) M := f | throw (IO.userError "missing family")
  require (decide (x = .var 2 ∧ f = g ∧ x = a ∧ z = x ∧ R = .var 3 ∧
    start = .var 2 ∧ T = D ∧ D = atStart M 2)) "method or domain changed"
  let goal := Judgment.hasType ctx (.app f x) (B.substTerm [] (.single x))
  let forged := Proof.node (.core (.app D B g a)) [fn, alternate]
  require (kernel.verify goal (leaf r.bodyProof) && kernel.verify (.hasType ctx (.var 1) D) alternate &&
    !kernel.verify goal forged) "accepted a valid converted y in the slot for x"
  let exact ← accept (methodSlot "x" "Π(t:A),A" "A").toUTF8
  let .step (.core (.app ..)) (.cons _ (.cons (.step (.core (.var ..)) _) .nil)) := leaf exact.bodyProof
    | throw (IO.userError "the exact method should stay direct")
  let renamed ← accept (s.replace "use" "consume").toUTF8 1
  require (renamed.claim == r.claim) "changed local consumer after renaming"
  reject s "type scope or universe bound failed" 12 1 2
  let wrong := methodSlot "x" "Π(t:A),[Id A x t]"
  reject wrong "application result differs from the declared type" r.decl.result.span.start
  let .error _ := parseProfile .functions s.toUTF8 | throw (IO.userError "leaked into functions")
  let .error _ := RzkSource.parse s.toUTF8 | throw (IO.userError "leaked into legacy")

-- The carrier proof populates the cache for Γ. Change just the context
-- child under the second endpoint, keeping its judgment and parent.
private def contextChecks : IO Unit := do
  let base := Proof.node (.core .base)
  let a := Proof.node (.core (.extend u i.succ)) [base, Proof.node (.core (.universe i)) [base]]
  let decode (n : Nat) (c : Proof) :=
    Proof.node (.core (.decode (.var n) i)) [Proof.node (.core (.var n u)) [c]]
  let ctx := Proof.node (.core (.extend (.var 0) i)) [a, decode 0 a]
  let point (c : Proof) := Proof.node (.core (.var 0 (.var 0))) [c]
  let tree (c : Proof) := Proof.node (.core (.id (.var 1) (.var 0) (.var 0) i))
    [decode 1 ctx, point ctx, point c]
  let Γ := ((Context.mk [] [] []).withTerm u).withTerm (.var 0)
  let goal := Judgment.isType Γ (.id (.var 1) (.var 0) (.var 0)) i
  let check := ContextReplay.check (RzkSource.limits 0 3) goal
  let fresh := Proof.node (.core .faces) [ctx]
  for (c, expected) in [(ctx, true), (fresh, true), (a, false), (base, false)] do
    require (kernel.verify goal (tree c) == expected && check (tree c) == expected)
      "a cached success changed the answer on an alternate context proof"

private def callChecks : IO Unit := do
  let src ← IO.FS.readFile "tests/source/finality/concat-call.rzk"
  let r ← accept src.toUTF8
  let higher ← accept (src.replace "ind" "elim").toUTF8 1
  require (r.claim == higher.claim) "changing the consumer name changed the resolved call"
  let _ ← accept (← IO.FS.readBinFile "tests/source/finality/ap-call.rzk")
  let mismatch := "application argument type mismatch"
  let bad (tailCall : String) := src.replace " p) z) q)" tailCall
  reject (bad " p) x) q)") mismatch 517
  reject (bad " p) z) p)") mismatch 517
  reject (bad " q) z) q)") "result conversion: motive reduct differs from inferred type" 511
  let result := "application result differs from the declared type"
  reject (src.replace "]]] z) q)" "]]] y) [refl y])") result 204
  let _ ← accept ((bad " p) y) [refl y])").replace "]]] z) q)" "]]] y) [refl y])").toUTF8
  reject src "type scope or universe bound failed" r.decl.level.span.start 1 2
  let .error _ := parseProfile .functions src.toUTF8 | throw (IO.userError "leaked into functions")
  let .error _ := RzkSource.parse src.toUTF8 | throw (IO.userError "leaked into legacy")

  let .step (.core (.app D B f q)) (.cons fn (.cons path .nil)) := leaf r.bodyProof
    | throw (IO.userError "missing final path application")
  let .step (.core (.var 1 _)) (.cons ctx .nil) := path
    | throw (IO.userError "expected q at index 1")
  let .step (.core (.app _ _ _ (.var 3))) (.cons slot (.cons _ .nil)) := fn
    | throw (IO.userError "expected z at index 3")
  let .step (.core (.app ..)) (.cons _ (.cons (.step (.core (.conversion (.transport ..))) _) .nil)) := slot
    | throw (IO.userError "expected converted method under the endpoint and path")
  let .lam A (.lam X (.lam Y (.lam Z (.lam P (.lam Q (.lam I _)))))) := r.claim.body
    | throw (IO.userError "missing binders")
  let Γ := [A, X, Y, Z, P, Q, I].foldl Context.withTerm ⟨[], [], []⟩
  let expected := Expr.id (.var 6) (.var 4) (.var 3)
  require (D == expected && q == .var 1) "the final domain did not specialize at z"
  let alt := Proof.node (.core (.var 2 P)) [ctx]
  let wrong := Proof.node (.core (.app D B f q)) [fn, alt]
  let goal := Judgment.hasType Γ (.app f q) (B.substTerm [] (.single q))
  let check := ContextReplay.check (RzkSource.limits 0 3)
  require (check goal (leaf r.bodyProof) &&
    check (.hasType Γ (.var 2) (.id (.var 6) (.var 5) (.var 4))) alt && !check goal wrong)
    "accepted the valid proof of p in the slot of q"

private def returnChecks : IO Unit := do
  let src ← IO.FS.readFile "tests/source/finality/concat-result.rzk"
  let r ← accept src.toUTF8
  let higher ← accept (src.replace "ind" "elim").toUTF8 1
  require (r.claim == higher.claim) "changing the consumer name changed the returned type"
  let ap ← IO.FS.readFile "tests/source/finality/ap-result.rzk"
  let mapped ← accept ap.toUTF8
  let old ← accept (← IO.FS.readBinFile "tests/source/finality/ap-call.rzk")
  require (mapped.claim.body == old.claim.body && mapped.claim.type != old.claim.type)
    "the return conversion changed the application"
  let mismatch := "application result differs from the declared type"
  -- Even another well-typed family on the same path domain cannot
  -- take over the return conversion from an earlier checked method.
  let extra ← IO.FS.readFile "tests/source/finality/second-family.rzk"
  let _ ← accept extra.toUTF8
  reject (extra.replace "(([λ (u:A), [λ (r:[Id A x u]), [Id A u u]]] z) q)"
    "[Id A z z]") mismatch 228
  reject (src.replace "[Id A x z]" "[Id A z x]") mismatch 206
  reject (src.replace "[Id A x z]" "[Id A x y]") mismatch 206
  reject (ap.replace "[Id B (f x) (f y)]" "[Id B (f y) (f x)]") mismatch 203
  -- For a constant family both applications reduce to the same identity.
  -- Still require the actual endpoint and path in the inferred application.
  let fixed := (src.replace "[Id A x z1]" "[Id A x y]").replace "[Id A x z]" "[Id A x y]"
  let _ ← accept fixed.toUTF8
  reject (fixed.replace "((C v) s)" "((C a) [refl a])") mismatch
    (206 + "((C a) [refl a])".utf8ByteSize - "((C v) s)".utf8ByteSize)
  reject src "type scope or universe bound failed" r.decl.level.span.start 1 2
  let .error _ := parseProfile .functions src.toUTF8 | throw (IO.userError "leaked into functions")
  let .error _ := RzkSource.parse src.toUTF8 | throw (IO.userError "leaked into legacy")

  let .lam A (.lam X (.lam Y (.lam Z (.lam P (.lam Q (.lam I t)))))) := r.claim.body
    | throw (IO.userError "missing binders")
  let Γ := [A, X, Y, Z, P, Q, I].foldl Context.withTerm ⟨[], [], []⟩
  let .app (.app (.app (.app _ M) _) z) q := t | throw (IO.userError "missing call")
  let .step (.core (.conversion (.transport e lhs rhs l))) (.cons call (.cons eq .nil)) := leaf r.bodyProof
    | throw (IO.userError "missing return transport")
  let .step (.core (.conversion (.codeCongr a b k))) (.cons left (.cons right (.cons chain .nil))) := eq
    | throw (IO.userError "missing forward code congruence")
  let .step (.core (.conversion (.termTrans ..))) (.cons liftStep (.cons last .nil)) := chain
    | throw (IO.userError "missing comparison chain")
  let .step (.core (.conversion (.appCongr ..))) (.cons first (.cons _ .nil)) := liftStep
    | throw (IO.userError "missing lifted step")
  let .step (.core (.conversion (.piBeta ..))) _ := first | throw (IO.userError "missing first step")
  let .step (.core (.conversion (.piBeta ..))) _ := last | throw (IO.userError "missing second step")
  let .step (.core (.app ..)) (.cons fn (.cons _ .nil)) := call | throw (IO.userError "missing path")
  let .step (.core (.app ..)) (.cons slot (.cons _ .nil)) := fn | throw (IO.userError "missing endpoint")
  let .step (.core (.app ..)) (.cons _ (.cons (.step (.core (.conversion (.transport ..))) _) .nil)) := slot
    | throw (IO.userError "missing method transport")
  require (decide (e = t ∧ lhs = .app (.app M z) q ∧ rhs = .id (.var 6) (.var 5) (.var 3) ∧
    l = i ∧ a = lhs ∧ b = rhs ∧ k = i)) "incorrect return comparison"
  let check := ContextReplay.check (RzkSource.limits 0 3)
  let goal := Judgment.hasType Γ e rhs
  let wrongEq := Proof.node (.core (.conversion (.codeCongr a b k))) [left, left, chain]
  let forged := Proof.node (.core (.conversion (.transport e lhs rhs l))) [call, wrongEq]
  require (check goal (leaf r.bodyProof) && check (.isType Γ lhs l) left &&
    check (.isType Γ rhs l) right && !check goal forged)
    "accepted the raw formation proof in the slot of the written identity"

def main : IO Unit := do
  returnChecks
  callChecks
  contextChecks
  slotChecks
  motiveChecks
  shortChecks
  checkMethod "tests/source/finality/concat-method.rzk" "concatMethod"
    [u, .var 0, .var 1, .var 2, .id (.var 3) (.var 2) (.var 1), .id (.var 4) (.var 2) (.var 1)]
    (.id (.var 6) (.var 5) (.var 4)) (.var 1)
  let point := Expr.app (.var 2) (.var 4)
  checkMethod "tests/source/finality/ap-method.rzk" "apMethod"
    [u, u, .var 1, .var 2, .pi (.var 3) (.var 3), .id (.var 4) (.var 2) (.var 1)]
    (.id (.var 5) point point) (.refl (.app (.var 1) (.var 3)))
  IO.println "Return conversion, continued applications, context replay, method argument, motive application congruence, method beta transport, dependent result, exact result and one-step rejection controls passed"
