import RzkSource.C1.YonedaSource
import RzkSource.Lexer

/-!
# Reader and independent validation for Examples 0.1 Y

Only the three single-file layouts and capture-free local renamings
are in scope. A failure is about this correspondence. It does not show
that the changed program is ill typed. All spans use the original bytes.
-/

namespace RzkSource.C1.Yoneda.Source

abbrev Stage := Section.Stage
abbrev Failure := Section.Failure

private def next (c : Char) (cs : List Char) : String × List Char :=
  match c, cs with
  | '=', '=' :: '=' :: rest => ("===", rest)
  | '|', '-' :: '>' :: rest => ("|->", rest)
  | '-', '>' :: rest => ("->", rest)
  | '=', '>' :: rest => ("=>", rest)
  | ':', '=' :: rest => (":=", rest)
  | _, _ =>
    if wordStart c || c == '#' || c == 'φ' || c.isDigit then
      let keep := fun d => wordRest d || d == '-' || d == 'φ'
      (String.ofList (c :: cs.takeWhile keep), cs.dropWhile keep)
    else (String.singleton c, cs)

private def scan : Nat → Nat → List Char → List Token → Except Failure (List Token)
  | 0, n, _, _ => .error ⟨.timeout, ⟨n,n⟩⟩
  | _ + 1, _, [], acc => .ok acc.reverse
  | fuel + 1, n, c :: cs, acc =>
    if [' ', '\t', '\r', '\n'].contains c then
      scan fuel (n + c.utf8Size) cs acc
    else
      let (w, rest) := next c cs
      let stop := n + w.utf8ByteSize
      scan fuel stop rest (⟨w, ⟨n, stop⟩⟩ :: acc)

def lex (bytes : ByteArray) : Except Failure (List Token) := do
  let some s := String.fromUTF8? bytes
    | let n := invalidUTF8Offset bytes 0
      throw ⟨.encoding, ⟨n, n+1⟩⟩
  scan (bytes.size + 1) 0 s.toList []

private def spelling (ts : List Token) (i : Nat) : String :=
  (ts[i]?.map Token.text).getD ""

private def inferNames (ts : List Token) : Written :=
  let w := spelling ts
  let style : Style := if w 22 == "<" then .ascii else if w 23 == "Pi" then .mixed else .unicode
  ⟨style, ⟨w 3, w 9, w 14, w 25⟩, ⟨w 47, w 53, w 65⟩, ⟨w 74, w 80, w 85, w 93, w 97⟩⟩

private def pinpoint (ts : List Token) (eof i : Nat) : Span :=
  (ts[i]?.map Token.span).getD ⟨eof, eof⟩

private def classify (i : Nat) : Stage :=
  if [6,20,50,77,90].contains i then .level
  else if [58,102,117].contains i then .dependency
  else if [32,34,36,38,40,42,60,61,70,104,105,108,111,112].contains i then .expected
  else if [115,116,118,119,120].contains i then .argument
  else if references.any (·.1 == i) then .scope
  else .syntax

private def resolve (ts : List Token) (eof i : Nat) : Except Failure (Nat × Nat) :=
  match candidates ts i with
  | [b] => .ok (i, b.site)
  | _ => .error ⟨.scope, pinpoint ts eof i⟩

private def freshNames (ts : List Token) (eof : Nat) : Except Failure Unit := do
  for sites in [[3,9,14,25], [47,53,65], [74,80,85,93,97]] do
    let mut used := []
    for i in sites do
      let w := spelling ts i
      if !legal w || used.contains w then throw ⟨.scope, pinpoint ts eof i⟩
      used := w :: used

/-- The producer gets the use sites from the grammar. Only lookup in
the actual token stream chooses which binding to propose at each use. -/
def read (bytes : ByteArray) : Except Failure Evidence := do
  let ts ← lex bytes
  let s := inferNames ts
  let pos := pinpoint ts bytes.size
  if ts.length == 121 then freshNames ts bytes.size
  let words := s.words
  for (actual, i) in ts.zipIdx do
    if words[i]? != some actual.text then throw ⟨classify i, actual.span⟩
  if ts.length != 121 then throw ⟨.syntax, pos ts.length⟩
  let refs ← references.mapM fun r => resolve ts bytes.size r.1
  return ⟨origin, bytes, s, ts, refs, ledger⟩

/-- The validator does not call lex, inferNames, freshNames or read.
In particular, a forged proposal cannot choose its own token boundaries,
dependency graph, revision, or sequence of inserted conversions. -/
instance (bytes : ByteArray) (e : Evidence) : Decidable (WrittenAt bytes e) :=
  decidable_of_iff
    (e.file = origin ∧ e.revision = bytes ∧ e.source.bytes = bytes ∧
     e.tokens = e.source.tokens ∧ e.tokens.length = 121 ∧ e.source.Fresh ∧
     e.refs = references ∧ (∀ r ∈ e.refs, Resolved e.tokens r) ∧ e.steps = ledger)
    ⟨fun ⟨f,b,s,t,n,a,r,l,i⟩ => ⟨f,b,s,t,n,a,r,l,i⟩,
     fun h => ⟨h.file,h.revision,h.spelling,h.tokens,h.length,h.fresh,h.names,
               h.resolved,h.insertions⟩⟩

def validate (bytes : ByteArray) (e : Evidence) : Bool := decide (WrittenAt bytes e)

theorem validate_iff {bytes e} : validate bytes e = true ↔ WrittenAt bytes e :=
  decide_eq_true_iff

end RzkSource.C1.Yoneda.Source
