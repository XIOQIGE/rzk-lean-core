import RzkSource.Functions.Judgment

/-!
# Syntax of explicit local functions

The grammar gives each production a token prefix and an unconsumed suffix.
A complete definition uses the G0.1 lexer and has an empty suffix.
-/

namespace RzkSource.Functions

open RzkSource.Grammar (Mark Name Rule)

namespace Grammar

inductive TypeExpr : Rule Ty where
  | ref {ts name rest} : Name ts name rest → TypeExpr ts (.ref name) rest
  | univ {ts u mid level rest} : Mark "U" ts u mid → Name mid level rest →
      TypeExpr ts (.univ u level) rest
  | pi {ts k s₁ l s₂ name s₃ colon s₄ domain s₅ r s₆ comma s₇ family rest} :
      Mark "Π" ts k s₁ → Mark "(" s₁ l s₂ → Name s₂ name s₃ → Mark ":" s₃ colon s₄ →
      TypeExpr s₄ domain s₅ → Mark ")" s₅ r s₆ → Mark "," s₆ comma s₇ →
      TypeExpr s₇ family rest → TypeExpr ts (.pi k name domain family) rest

inductive TermExpr : Rule Term where
  | ref {ts name rest} : Name ts name rest → TermExpr ts (.ref name) rest
  | app {ts l s₁ fn s₂ arg s₃ r rest} :
      Mark "(" ts l s₁ → TermExpr s₁ fn s₂ → TermExpr s₂ arg s₃ →
      Mark ")" s₃ r rest → TermExpr ts (.app l fn arg r) rest

inductive Binder : Rule Binding where
  | mk {ts l s₁ name s₂ colon s₃ domain s₄ r rest} :
      Mark "(" ts l s₁ → Name s₁ name s₂ → Mark ":" s₂ colon s₃ →
      TypeExpr s₃ domain s₄ → Mark ")" s₄ r rest →
      Binder ts ⟨name, domain, ⟨l.span.start, r.span.stop⟩⟩ rest

inductive Binders : Rule (List Binding) where
  | one {ts b rest} : Binder ts b rest → Binders ts [b] rest
  | cons {ts b mid bs rest} : Binder ts b mid → Binders mid bs rest →
      Binders ts (b :: bs) rest

inductive Decl : Rule Definition where
  | mk {ts k s₁ name s₂ l s₃ level s₄ r s₅ colon s₆ p s₇ domains s₈ comma₁ s₉
      result s₁₀ assign s₁₁ lam s₁₂ binders s₁₃ comma₂ s₁₄ term rest} :
      Mark "def" ts k s₁ → Name s₁ name s₂ → Mark "[" s₂ l s₃ → Name s₃ level s₄ →
      Mark "]" s₄ r s₅ → Mark ":" s₅ colon s₆ → Mark "Π" s₆ p s₇ →
      Binders s₇ domains s₈ → Mark "," s₈ comma₁ s₉ → TypeExpr s₉ result s₁₀ →
      Mark ":=" s₁₀ assign s₁₁ → Mark "λ" s₁₁ lam s₁₂ → Binders s₁₂ binders s₁₃ →
      Mark "," s₁₃ comma₂ s₁₄ → TermExpr s₁₄ term rest →
      Decl ts ⟨name, level, domains, result, binders, term,
        ⟨p.span.start, result.span.stop⟩, ⟨lam.span.start, term.span.stop⟩,
        ⟨k.span.start, term.span.stop⟩⟩ rest

end Grammar

/-- The original bytes lex to one complete definition. -/
def Source (input : ByteArray) (d : Definition) : Prop :=
  ∃ ts, Lexes input ts ∧ Grammar.Decl ts d []

open RzkSource.Functions.Grammar (TypeExpr TermExpr Binders Decl)

private def expected (eof : Nat) (wanted : String) (ts : List Token) : Diagnostic :=
  match ts with
  | [] => ⟨eof, s!"expected {wanted} at end of input"⟩
  | t :: _ => ⟨t.span.start, s!"expected {wanted}, found '{t.text}'"⟩

-- Each recursive expression starts after consuming at least one token.
-- The initial token count bounds the depth of each branch.
private def readType (eof : Nat) : Nat → Reader TypeExpr
  | 0, ts => .error (expected eof "type" ts)
  | fuel + 1, ts => do
    if ts.head?.map Token.text == some "Π" then
      let k ← readMark eof "Π" ts
      let l ← readMark eof "(" k.rest
      let x ← readName eof l.rest
      let colon ← readMark eof ":" x.rest
      let a ← readType eof fuel colon.rest
      let r ← readMark eof ")" a.rest
      let comma ← readMark eof "," r.rest
      let b ← readType eof fuel comma.rest
      return ⟨.pi k.value x.value a.value b.value, b.rest,
        .pi k.valid l.valid x.valid colon.valid a.valid r.valid comma.valid b.valid⟩
    else if ts.head?.map Token.text == some "U" then
      let u ← readMark eof "U" ts
      let i ← readName eof u.rest
      return ⟨.univ u.value i.value, i.rest, .univ u.valid i.valid⟩
    else
      let x ← readName eof ts
      return ⟨.ref x.value, x.rest, .ref x.valid⟩

private def readTerm (eof : Nat) : Nat → Reader TermExpr
  | 0, ts => .error (expected eof "term" ts)
  | fuel + 1, ts => do
    if ts.head?.map Token.text == some "(" then
      let l ← readMark eof "(" ts
      let fn ← readTerm eof fuel l.rest
      let arg ← readTerm eof fuel fn.rest
      let r ← readMark eof ")" arg.rest
      return ⟨.app l.value fn.value arg.value r.value, r.rest,
        .app l.valid fn.valid arg.valid r.valid⟩
    else
      let x ← readName eof ts
      return ⟨.ref x.value, x.rest, .ref x.valid⟩

private def readBinder (eof fuel : Nat) : Reader Grammar.Binder := fun ts => do
  let l ← readMark eof "(" ts
  let x ← readName eof l.rest
  let colon ← readMark eof ":" x.rest
  let a ← readType eof fuel colon.rest
  let r ← readMark eof ")" a.rest
  return ⟨⟨x.value, a.value, ⟨l.value.span.start, r.value.span.stop⟩⟩, r.rest,
    .mk l.valid x.valid colon.valid a.valid r.valid⟩

-- Each binder consumes its opening parenthesis before reading its type.
private def readBinders (eof : Nat) : Nat → Reader Binders
  | 0, ts => .error (expected eof "annotated binder" ts)
  | fuel + 1, ts => do
    let b ← readBinder eof fuel ts
    if b.rest.head?.map Token.text == some "(" then
      let bs ← readBinders eof fuel b.rest
      return ⟨b.value :: bs.value, bs.rest, .cons b.valid bs.valid⟩
    else
      return ⟨[b.value], b.rest, .one b.valid⟩

private def readDecl (eof : Nat) : Reader Decl := fun ts => do
  let k ← readMark eof "def" ts
  let name ← readName eof k.rest
  let l ← readMark eof "[" name.rest
  let level ← readName eof l.rest
  let r ← readMark eof "]" level.rest
  let colon ← readMark eof ":" r.rest
  let p ← readMark eof "Π" colon.rest
  let domains ← readBinders eof p.rest.length p.rest
  let comma₁ ← readMark eof "," domains.rest
  let result ← readType eof comma₁.rest.length comma₁.rest
  let assign ← readMark eof ":=" result.rest
  let lam ← readMark eof "λ" assign.rest
  let binders ← readBinders eof lam.rest.length lam.rest
  let comma₂ ← readMark eof "," binders.rest
  let term ← readTerm eof comma₂.rest.length comma₂.rest
  return ⟨⟨name.value, level.value, domains.value, result.value, binders.value, term.value,
    ⟨p.value.span.start, result.value.span.stop⟩, ⟨lam.value.span.start, term.value.span.stop⟩,
    ⟨k.value.span.start, term.value.span.stop⟩⟩, term.rest,
    .mk k.valid name.valid l.valid level.valid r.valid colon.valid p.valid domains.valid
      comma₁.valid result.valid assign.valid lam.valid binders.valid comma₂.valid term.valid⟩

private def parseTokens (eof : Nat) (ts : List Token) :
    Except Diagnostic {d : Definition // Decl ts d []} := do
  let d ← readDecl eof ts
  if done : d.rest = [] then
    return ⟨d.value, done ▸ d.valid⟩
  else
    throw (expected eof "end of input after one definition" d.rest)

/-- Parse a single G0.2 definition from the original input bytes. -/
def parse (input : ByteArray) : Except Diagnostic Definition :=
  match lex input with
  | .error e => .error e
  | .ok ts =>
    match parseTokens input.size ts with
    | .error e => .error e
    | .ok d => .ok d.val

theorem parse_sound {input : ByteArray} {d : Definition} (ok : parse input = .ok d) :
    Source input d := by
  unfold parse at ok
  split at ok
  · contradiction
  next ts h =>
    split at ok
    · contradiction
    next parsed _ =>
      cases ok
      exact ⟨ts, lex_sound h, parsed.property⟩

end RzkSource.Functions
