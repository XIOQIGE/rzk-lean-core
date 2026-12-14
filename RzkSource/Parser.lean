import RzkSource.Syntax

/-!
# Parsing one annotated definition

Each successful step returns its unconsumed tokens together with a derivation
of the corresponding grammar rule. The final check requires the empty suffix.
-/

namespace RzkSource

open Grammar

structure ReadResult {α : Type} (rule : Rule α) (ts : List Token) where
  value : α
  rest : List Token
  valid : rule ts value rest

abbrev Reader {α : Type} (rule : Rule α) :=
  (ts : List Token) → Except Diagnostic (ReadResult rule ts)

private def expected (eof : Nat) (wanted : String) (ts : List Token) : Diagnostic :=
  match ts with
  | [] => ⟨eof, s!"expected {wanted} at end of input"⟩
  | t :: _ => ⟨t.span.start, s!"expected {wanted}, found '{t.text}'"⟩

def readMark (eof : Nat) (s : String) : Reader (Mark s)
  | [] => .error (expected eof s [])
  | t :: ts =>
    if h : t.text = s then .ok ⟨t, ts, .here h⟩
    else .error (expected eof s (t :: ts))

def readName (eof : Nat) : Reader Name
  | [] => .error (expected eof "identifier" [])
  | t :: ts =>
    if h : identifier t.text then .ok ⟨t, ts, .here h⟩
    else .error (expected eof "identifier" (t :: ts))

private def expression (eof : Nat) : Reader Expression := fun ts => do
  if ts.head?.map Token.text == some "Σ" then
    let s ← readMark eof "Σ" ts
    let l ← readMark eof "(" s.rest
    let x ← readName eof l.rest
    let c ← readMark eof ":" x.rest
    let A ← readName eof c.rest
    let r ← readMark eof ")" A.rest
    let k ← readMark eof "," r.rest
    let B ← readName eof k.rest
    return ⟨.sigma s.value x.value A.value B.value, B.rest,
      .sigma s.valid l.valid x.valid c.valid A.valid r.valid k.valid B.valid⟩
  else if ts.head?.map Token.text == some "U" then
    let u ← readMark eof "U" ts
    let i ← readName eof u.rest
    return ⟨.univ u.value i.value, i.rest, .univ u.valid i.valid⟩
  else
    let x ← readName eof ts
    return ⟨.ref x.value, x.rest, .ref x.valid⟩

private def binding (eof : Nat) : Reader Binding := fun ts => do
  let l ← readMark eof "(" ts
  let x ← readName eof l.rest
  let c ← readMark eof ":" x.rest
  let a ← expression eof c.rest
  let r ← readMark eof ")" a.rest
  return ⟨⟨x.value, a.value, ⟨l.value.span.start, r.value.span.stop⟩⟩, r.rest,
    .mk l.valid x.valid c.valid a.valid r.valid⟩

-- Every successful binder consumes at least its opening parenthesis.
-- The input token count thus bounds the number of iterations.
private def bindings (eof : Nat) : Nat → Reader Bindings
  | 0, ts => .error (expected eof "annotated binder" ts)
  | fuel + 1, ts => do
    let b ← binding eof ts
    if b.rest.head?.map Token.text == some "(" then
      let bs ← bindings eof fuel b.rest
      return ⟨b.value :: bs.value, bs.rest, .cons b.valid bs.valid⟩
    else
      return ⟨[b.value], b.rest, .one b.valid⟩

private def telescope (eof : Nat) (s : String) : Reader (Abstract s) := fun ts => do
  let k ← readMark eof s ts
  let bs ← bindings eof k.rest.length k.rest
  let c ← readMark eof "," bs.rest
  let a ← expression eof c.rest
  return ⟨⟨bs.value, a.value, ⟨k.value.span.start, a.value.span.stop⟩⟩, a.rest,
    .mk k.valid bs.valid c.valid a.valid⟩

/-- A project client extends the result atom with explicit application
arguments. The caller is responsible for consuming the entire suffix. -/
def parsePrefix (eof : Nat) (ts : List Token) :
    Except Diagnostic (ReadResult Definition ts) := do
  let k ← readMark eof "def" ts
  let id ← readName eof k.rest
  let l ← readMark eof "[" id.rest
  let i ← readName eof l.rest
  let r ← readMark eof "]" i.rest
  let c ← readMark eof ":" r.rest
  let ty ← telescope eof "Π" c.rest
  let assign ← readMark eof ":=" ty.rest
  let body ← telescope eof "λ" assign.rest
  return ⟨⟨id.value, i.value, ty.value, body.value, ⟨k.value.span.start, body.value.span.stop⟩⟩,
    body.rest, .mk k.valid id.valid l.valid i.valid r.valid c.valid ty.valid assign.valid body.valid⟩

def parseTokens (eof : Nat) (ts : List Token) :
    Except Diagnostic {d : Declaration // Definition ts d []} := do
  let d ← parsePrefix eof ts
  if done : d.rest = [] then
    return ⟨d.value, done ▸ d.valid⟩
  else
    throw (expected eof "end of input after one declaration" d.rest)

end RzkSource
