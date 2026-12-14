import RzkSource.Functions.Judgment

/-!
# Syntax of explicit local functions

The grammar gives each production a token prefix and an unconsumed suffix.
A complete definition uses the G0.1 lexer and has an empty suffix.
-/

namespace RzkSource.Functions

open RzkSource.Grammar (Mark Name Rule)

namespace Grammar

inductive TermExpr (profile : Profile) : Rule Term where
  | piCode {ts l s₁ k s₂ lp s₃ x s₄ colon s₅ A s₆ rp s₇ comma s₈ b s₉ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "Π" s₁ k s₂ →
      Mark "(" s₂ lp s₃ → Name s₃ x s₄ → Mark ":" s₄ colon s₅ →
      TermExpr profile s₅ A s₆ → Mark ")" s₆ rp s₇ → Mark "," s₇ comma s₈ →
      TermExpr profile s₈ b s₉ → Mark "]" s₉ r rest →
      TermExpr profile ts (.piCode l k x A b r) rest
  | sigmaCode {ts l s₁ k s₂ lp s₃ x s₄ colon s₅ A s₆ rp s₇ comma s₈ b s₉ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "Σ" s₁ k s₂ →
      Mark "(" s₂ lp s₃ → Name s₃ x s₄ → Mark ":" s₄ colon s₅ →
      TermExpr profile s₅ A s₆ → Mark ")" s₆ rp s₇ → Mark "," s₇ comma s₈ →
      TermExpr profile s₈ b s₉ → Mark "]" s₉ r rest →
      TermExpr profile ts (.sigmaCode l k x A b r) rest
  | family {ts l s₁ k s₂ lp s₃ x s₄ colon s₅ A s₆ rp s₇ comma s₈ b s₉ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "λ" s₁ k s₂ →
      Mark "(" s₂ lp s₃ → Name s₃ x s₄ → Mark ":" s₄ colon s₅ →
      TermExpr profile s₅ A s₆ → Mark ")" s₆ rp s₇ → Mark "," s₇ comma s₈ →
      TermExpr profile s₈ b s₉ → Mark "]" s₉ r rest →
      TermExpr profile ts (.family l k x A b r) rest
  | based {ts l s₁ k s₂ A s₃ a s₄ C s₅ d s₆ y s₇ p s₈ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "J" s₁ k s₂ → Name s₂ A s₃ →
      TermExpr profile s₃ a s₄ → Name s₄ C s₅ → TermExpr profile s₅ d s₆ →
      TermExpr profile s₆ y s₇ → TermExpr profile s₇ p s₈ → Mark "]" s₈ r rest →
      TermExpr profile ts (.based l k A a C d y p r) rest
  | idCode {ts l s₁ k s₂ A s₃ x s₄ y s₅ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "Id" s₁ k s₂ → Name s₂ A s₃ →
      TermExpr profile s₃ x s₄ → TermExpr profile s₄ y s₅ → Mark "]" s₅ r rest →
      TermExpr profile ts (.idCode l k A x y r) rest
  | refl {ts l s₁ k s₂ x s₃ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "refl" s₁ k s₂ →
      TermExpr profile s₂ x s₃ → Mark "]" s₃ r rest → TermExpr profile ts (.refl l k x r) rest
  | ref {ts name rest} : Name ts name rest → TermExpr profile ts (.ref name) rest
  | app {ts l s₁ fn s₂ arg s₃ r rest} :
      Mark "(" ts l s₁ → TermExpr profile s₁ fn s₂ → TermExpr profile s₂ arg s₃ →
      Mark ")" s₃ r rest → TermExpr profile ts (.app l fn arg r) rest

inductive TypeExpr (profile : Profile) : Rule Ty where
  | app {ts l s₁ fn s₂ arg s₃ r rest} :
      profile = .paths → Mark "(" ts l s₁ → TermExpr profile s₁ fn s₂ → TermExpr profile s₂ arg s₃ →
      Mark ")" s₃ r rest → TypeExpr profile ts (.app l fn arg r) rest
  | ref {ts name rest} : Name ts name rest → TypeExpr profile ts (.ref name) rest
  | univ {ts u mid level rest} : Mark "U" ts u mid → Name mid level rest →
      TypeExpr profile ts (.univ u level) rest
  | pi {ts k s₁ l s₂ name s₃ colon s₄ domain s₅ r s₆ comma s₇ family rest} :
      Mark "Π" ts k s₁ → Mark "(" s₁ l s₂ → Name s₂ name s₃ → Mark ":" s₃ colon s₄ →
      TypeExpr profile s₄ domain s₅ → Mark ")" s₅ r s₆ → Mark "," s₆ comma s₇ →
      TypeExpr profile s₇ family rest → TypeExpr profile ts (.pi k name domain family) rest
  | id {ts l s₁ k s₂ carrier s₃ x s₄ y s₅ r rest} :
      profile = .paths → Mark "[" ts l s₁ → Mark "Id" s₁ k s₂ →
      TypeExpr profile s₂ carrier s₃ → TermExpr profile s₃ x s₄ → TermExpr profile s₄ y s₅ →
      Mark "]" s₅ r rest → TypeExpr profile ts (.id l k carrier x y r) rest

inductive Binder (profile : Profile) : Rule Binding where
  | mk {ts l s₁ name s₂ colon s₃ domain s₄ r rest} :
      Mark "(" ts l s₁ → Name s₁ name s₂ → Mark ":" s₂ colon s₃ →
      TypeExpr profile s₃ domain s₄ → Mark ")" s₄ r rest →
      Binder profile ts ⟨name, domain, ⟨l.span.start, r.span.stop⟩⟩ rest

inductive Binders (profile : Profile) : Rule (List Binding) where
  | one {ts b rest} : Binder profile ts b rest → Binders profile ts [b] rest
  | cons {ts b mid bs rest} : Binder profile ts b mid → Binders profile mid bs rest →
      Binders profile ts (b :: bs) rest

inductive Decl (profile : Profile) : Rule Definition where
  | mk {ts k s₁ name s₂ l s₃ level s₄ r s₅ colon s₆ p s₇ domains s₈ comma₁ s₉
      result s₁₀ assign s₁₁ lam s₁₂ binders s₁₃ comma₂ s₁₄ term rest} :
      Mark "def" ts k s₁ → Name s₁ name s₂ → Mark "[" s₂ l s₃ → Name s₃ level s₄ →
      Mark "]" s₄ r s₅ → Mark ":" s₅ colon s₆ → Mark "Π" s₆ p s₇ →
      Binders profile s₇ domains s₈ → Mark "," s₈ comma₁ s₉ → TypeExpr profile s₉ result s₁₀ →
      Mark ":=" s₁₀ assign s₁₁ → Mark "λ" s₁₁ lam s₁₂ → Binders profile s₁₂ binders s₁₃ →
      Mark "," s₁₃ comma₂ s₁₄ → TermExpr profile s₁₄ term rest →
      Decl profile ts ⟨name, level, domains, result, binders, term,
        ⟨p.span.start, result.span.stop⟩, ⟨lam.span.start, term.span.stop⟩,
        ⟨k.span.start, term.span.stop⟩⟩ rest

end Grammar

/-- The original bytes lex to one complete definition. -/
def ProfileSource (profile : Profile) (input : ByteArray) (d : Definition) : Prop :=
  ∃ ts, Lexes input ts ∧ Grammar.Decl profile ts d []

abbrev Source := ProfileSource .functions

open RzkSource.Functions.Grammar (TypeExpr TermExpr Binders Decl)

private def expected (eof : Nat) (wanted : String) (ts : List Token) : Diagnostic :=
  match ts with
  | [] => ⟨eof, s!"expected {wanted} at end of input"⟩
  | t :: _ => ⟨t.span.start, s!"expected {wanted}, found '{t.text}'"⟩

-- Each recursive expression starts after consuming at least one token.
-- The initial token count bounds the depth of each branch.
private def readTerm (profile : Profile) (eof : Nat) : Nat → Reader (TermExpr profile)
  | 0, ts => .error (expected eof "term" ts)
  | fuel + 1, ts => do
    if enabled : profile = .paths ∧ ts.head?.map Token.text = some "[" then
      let l ← readMark eof "[" ts
      let isProduct := l.rest.head?.map Token.text == some "Π"
      let isSum := l.rest.head?.map Token.text == some "Σ"
      if isProduct || isSum || l.rest.head?.map Token.text == some "λ" then
        let k ← readMark eof (if isProduct then "Π" else if isSum then "Σ" else "λ") l.rest
        let lp ← readMark eof "(" k.rest
        let x ← readName eof lp.rest
        let colon ← readMark eof ":" x.rest
        let A ← readTerm profile eof fuel colon.rest
        let rp ← readMark eof ")" A.rest
        let comma ← readMark eof "," rp.rest
        let b ← readTerm profile eof fuel comma.rest
        let r ← readMark eof "]" b.rest
        if product : isProduct then
          return ⟨.piCode l.value k.value x.value A.value b.value r.value, r.rest,
            .piCode enabled.1 l.valid (by simpa only [ite_eq_left product] using k.valid)
              lp.valid x.valid colon.valid A.valid rp.valid comma.valid b.valid r.valid⟩
        else if sum : isSum then
          return ⟨.sigmaCode l.value k.value x.value A.value b.value r.value, r.rest,
            .sigmaCode enabled.1 l.valid
              (by simpa only [ite_eq_right product, ite_eq_left sum] using k.valid)
              lp.valid x.valid colon.valid A.valid rp.valid comma.valid b.valid r.valid⟩
        else
          return ⟨.family l.value k.value x.value A.value b.value r.value, r.rest,
            .family enabled.1 l.valid (by simpa only [ite_eq_right product, ite_eq_right sum] using k.valid)
              lp.valid x.valid colon.valid A.valid rp.valid comma.valid b.valid r.valid⟩
      else if l.rest.head?.map Token.text == some "J" then
        let k ← readMark eof "J" l.rest
        let A ← readName eof k.rest
        let a ← readTerm profile eof fuel A.rest
        let C ← readName eof a.rest
        let d ← readTerm profile eof fuel C.rest
        let y ← readTerm profile eof fuel d.rest
        let p ← readTerm profile eof fuel y.rest
        let r ← readMark eof "]" p.rest
        return ⟨.based l.value k.value A.value a.value C.value d.value y.value p.value r.value,
          r.rest, .based enabled.1 l.valid k.valid A.valid a.valid C.valid d.valid y.valid p.valid r.valid⟩
      else if l.rest.head?.map Token.text == some "Id" then
        let k ← readMark eof "Id" l.rest
        let A ← readName eof k.rest
        let x ← readTerm profile eof fuel A.rest
        let y ← readTerm profile eof fuel x.rest
        let r ← readMark eof "]" y.rest
        return ⟨.idCode l.value k.value A.value x.value y.value r.value, r.rest,
          .idCode enabled.1 l.valid k.valid A.valid x.valid y.valid r.valid⟩
      else
        let k ← readMark eof "refl" l.rest
        let x ← readTerm profile eof fuel k.rest
        let r ← readMark eof "]" x.rest
        return ⟨.refl l.value k.value x.value r.value, r.rest,
          .refl enabled.1 l.valid k.valid x.valid r.valid⟩
    else if ts.head?.map Token.text == some "(" then
      let l ← readMark eof "(" ts
      let fn ← readTerm profile eof fuel l.rest
      let arg ← readTerm profile eof fuel fn.rest
      let r ← readMark eof ")" arg.rest
      return ⟨.app l.value fn.value arg.value r.value, r.rest,
        .app l.valid fn.valid arg.valid r.valid⟩
    else
      let x ← readName eof ts
      return ⟨.ref x.value, x.rest, .ref x.valid⟩

private def readType (profile : Profile) (eof : Nat) : Nat → Reader (TypeExpr profile)
  | 0, ts => .error (expected eof "type" ts)
  | fuel + 1, ts => do
    if enabled : profile = .paths ∧ ts.head?.map Token.text = some "[" then
      let l ← readMark eof "[" ts
      let k ← readMark eof "Id" l.rest
      let a ← readType profile eof fuel k.rest
      let x ← readTerm profile eof fuel a.rest
      let y ← readTerm profile eof fuel x.rest
      let r ← readMark eof "]" y.rest
      return ⟨.id l.value k.value a.value x.value y.value r.value, r.rest,
        .id enabled.1 l.valid k.valid a.valid x.valid y.valid r.valid⟩
    else if enabled : profile = .paths ∧ ts.head?.map Token.text = some "(" then
      let l ← readMark eof "(" ts
      let fn ← readTerm profile eof fuel l.rest
      let arg ← readTerm profile eof fuel fn.rest
      let r ← readMark eof ")" arg.rest
      return ⟨.app l.value fn.value arg.value r.value, r.rest,
        .app enabled.1 l.valid fn.valid arg.valid r.valid⟩
    else if ts.head?.map Token.text == some "Π" then
      let k ← readMark eof "Π" ts
      let l ← readMark eof "(" k.rest
      let x ← readName eof l.rest
      let colon ← readMark eof ":" x.rest
      let a ← readType profile eof fuel colon.rest
      let r ← readMark eof ")" a.rest
      let comma ← readMark eof "," r.rest
      let b ← readType profile eof fuel comma.rest
      return ⟨.pi k.value x.value a.value b.value, b.rest,
        .pi k.valid l.valid x.valid colon.valid a.valid r.valid comma.valid b.valid⟩
    else if ts.head?.map Token.text == some "U" then
      let u ← readMark eof "U" ts
      let i ← readName eof u.rest
      return ⟨.univ u.value i.value, i.rest, .univ u.valid i.valid⟩
    else
      let x ← readName eof ts
      return ⟨.ref x.value, x.rest, .ref x.valid⟩

private def readBinder (profile : Profile) (eof fuel : Nat) :
    Reader (Grammar.Binder profile) := fun ts => do
  let l ← readMark eof "(" ts
  let x ← readName eof l.rest
  let colon ← readMark eof ":" x.rest
  let a ← readType profile eof fuel colon.rest
  let r ← readMark eof ")" a.rest
  return ⟨⟨x.value, a.value, ⟨l.value.span.start, r.value.span.stop⟩⟩, r.rest,
    .mk l.valid x.valid colon.valid a.valid r.valid⟩

-- Each binder consumes its opening parenthesis before reading its type.
private def readBinders (profile : Profile) (eof : Nat) : Nat → Reader (Binders profile)
  | 0, ts => .error (expected eof "annotated binder" ts)
  | fuel + 1, ts => do
    let b ← readBinder profile eof fuel ts
    if b.rest.head?.map Token.text == some "(" then
      let bs ← readBinders profile eof fuel b.rest
      return ⟨b.value :: bs.value, bs.rest, .cons b.valid bs.valid⟩
    else
      return ⟨[b.value], b.rest, .one b.valid⟩

private def readDecl (profile : Profile) (eof : Nat) : Reader (Decl profile) := fun ts => do
  let k ← readMark eof "def" ts
  let name ← readName eof k.rest
  let l ← readMark eof "[" name.rest
  let level ← readName eof l.rest
  let r ← readMark eof "]" level.rest
  let colon ← readMark eof ":" r.rest
  let p ← readMark eof "Π" colon.rest
  let domains ← readBinders profile eof p.rest.length p.rest
  let comma₁ ← readMark eof "," domains.rest
  let result ← readType profile eof comma₁.rest.length comma₁.rest
  let assign ← readMark eof ":=" result.rest
  let lam ← readMark eof "λ" assign.rest
  let binders ← readBinders profile eof lam.rest.length lam.rest
  let comma₂ ← readMark eof "," binders.rest
  let term ← readTerm profile eof comma₂.rest.length comma₂.rest
  return ⟨⟨name.value, level.value, domains.value, result.value, binders.value, term.value,
    ⟨p.value.span.start, result.value.span.stop⟩, ⟨lam.value.span.start, term.value.span.stop⟩,
    ⟨k.value.span.start, term.value.span.stop⟩⟩, term.rest,
    .mk k.valid name.valid l.valid level.valid r.valid colon.valid p.valid domains.valid
      comma₁.valid result.valid assign.valid lam.valid binders.valid comma₂.valid term.valid⟩

/-- Consume one complete declaration from a token suffix, retaining the original spans. -/
def parseTokens (profile : Profile) (eof : Nat) (ts : List Token) :
    Except Diagnostic {d : Definition // Decl profile ts d []} := do
  let d ← readDecl profile eof ts
  if done : d.rest = [] then
    return ⟨d.value, done ▸ d.valid⟩
  else
    throw (expected eof "end of input after one definition" d.rest)

/-- Parse one definition in the requested profile from the original input bytes. -/
def parseProfile (profile : Profile) (input : ByteArray) : Except Diagnostic Definition :=
  match lex input with
  | .error e => .error e
  | .ok ts =>
    match parseTokens profile input.size ts with
    | .error e => .error e
    | .ok d => .ok d.val

theorem parseProfile_sound {profile} {input : ByteArray} {d : Definition}
    (ok : parseProfile profile input = .ok d) : ProfileSource profile input d := by
  unfold parseProfile at ok
  split at ok
  · contradiction
  next ts h =>
    split at ok
    · contradiction
    next parsed _ =>
      cases ok
      exact ⟨ts, lex_sound h, parsed.property⟩

abbrev parse := parseProfile .functions

theorem parse_sound {input : ByteArray} {d : Definition} (ok : parse input = .ok d) :
    Source input d := parseProfile_sound ok

end RzkSource.Functions
