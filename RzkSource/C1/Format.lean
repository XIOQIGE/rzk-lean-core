import RzkSource.C1.SelectorSource
import RzkSource.Literate

/-!
# Untrusted mRsk notation formatter (Hub #2185)

The formatter has a small concrete syntax reader of its own. It classifies
built-ins in context and copies gaps from the original byte array. No syntax
accepted here confers a C1 judgment. Selector v1 is checked on its own bytes.
-/

namespace RzkSource.C1.Format

inductive Style where
  | unicode
  | ascii
  deriving BEq, Repr

/-- The two spellings of a recognized built-in, or a verbatim token.
A name such as Pi in a binder keeps its spelling in either style. -/
inductive Piece where
  | verbatim (text : String)
  | builtin (unicode ascii : String)
  deriving BEq, Repr

def Piece.print (style : Style) : Piece → String
  | .verbatim text => text
  | .builtin u a => if style == .unicode then u else a

structure Document where
  revision : ByteArray
  tokens : Array Token
  /-- The concrete parse in source order, including all delimiters, with
  spelling alternatives collapsed only in their grammatical positions. -/
  canonical : Array Piece

private def space (c : Char) := [' ', '\t', '\r', '\n'].contains c

private def initial (c : Char) : Bool :=
  wordStart c || ("αβγδεζηθικμνξοπρςστυφχψωΓΔΘΛΞΦΨΩ".toList.contains c)

private def wordChar (c : Char) : Bool := initial c || c.isDigit || c == '\''

private def wordTail : List Char → List Char → List Char × List Char
  | acc, '-' :: c :: cs =>
    if initial c then wordTail (c :: '-' :: acc) cs else (acc.reverse, '-' :: c :: cs)
  | acc, c :: cs =>
    if wordChar c then wordTail (c :: acc) cs else (acc.reverse, c :: cs)
  | acc, [] => (acc.reverse, [])

private def quoted (start : Nat) : List Char → List Char → Except Diagnostic (List Char × List Char)
  | acc, '"' :: rest => .ok (('"' :: acc).reverse, rest)
  | acc, '\\' :: c :: rest => quoted start (c :: '\\' :: acc) rest
  | acc, c :: rest =>
    if c == '\n' || c == '\r' then .error ⟨start, "newline in string"⟩
    else quoted start (c :: acc) rest
  | _, [] => .error ⟨start, "unterminated string"⟩

private def comment (start : Nat) : Nat → Nat → List Char → Except Diagnostic (Nat × List Char)
  | depth, pos, '{' :: '-' :: cs => comment start (depth + 1) (pos + 2) cs
  | depth, pos, '-' :: '}' :: cs =>
    if depth == 1 then .ok (pos + 2, cs) else comment start (depth - 1) (pos + 2) cs
  | depth, pos, c :: cs => comment start depth (pos + c.utf8Size) cs
  | _, _, [] => .error ⟨start, "unterminated block comment"⟩

-- Prefer the entire boundary arrow over the separator, and the entire
-- tagged closing delimiter over its plain version.
private def symbols : List String :=
  ["|->", "===", ">^m", ">^f", "⟩ᵐ", "⟩ᶠ", ":=", "=>", "->", "<=", "\\/", "/\\",
   "(", ")", "[", "]", ",", ":", "|", "@", "<", ">", "\\", "Π", "λ", "Σ", "⇒",
   "→", "⟨", "⟩", "𝕀", "≤", "≡", "↦", "∨", "∧"]

private def next (pos : Nat) (input : List Char) : Except Diagnostic (List Char × List Char) :=
  match input with
  | [] => .error ⟨pos, "expected token"⟩
  | '"' :: cs => quoted pos ['"'] cs
  | c :: cs =>
    if initial c || c == '#' || c.isDigit then .ok (wordTail [c] cs)
    else
      match symbols.find? (fun s => s.toList.isPrefixOf input) with
      | none => .error ⟨pos, s!"unexpected character '{c}'"⟩
      | some s => .ok (s.toList, input.drop s.length)

private def scan : Nat → Nat → List Char → Array Token → Except Diagnostic (Array Token)
  | 0, pos, _, _ => .error ⟨pos, "exhausted token budget"⟩
  | _ + 1, _, [], out => .ok out
  | n + 1, pos, '-' :: '-' :: cs, out =>
    let body := cs.takeWhile (fun c => c != '\n' && c != '\r')
    scan n (pos + 2 + (String.ofList body).utf8ByteSize) (cs.drop body.length) out
  | n + 1, pos, '{' :: '-' :: cs, out => do
    let (stop, rest) ← comment pos 1 (pos + 2) cs
    scan n stop rest out
  | n + 1, pos, c :: cs, out => do
    if space c then scan n (pos + c.utf8Size) cs out
    else
      let (word, rest) ← next pos (c :: cs)
      let text := String.ofList word
      let stop := pos + text.utf8ByteSize
      scan n stop rest (out.push ⟨text, ⟨pos, stop⟩⟩)

private structure Reader where
  input : Array Token
  eof : Nat
  pieces : Array Piece := #[]

private abbrev Read := StateT Reader (Except Diagnostic)

private def peek (ahead : Nat := 0) : Read String := do
  let s ← get
  return (s.input[s.pieces.size + ahead]?.map Token.text).getD ""

private def failHere {α : Type} (msg : String) : Read α := do
  let s ← get
  let offset := (s.input[s.pieces.size]?.map (·.span.start)).getD s.eof
  throw ⟨offset, msg⟩

private def takePiece (p : Piece) : Read Unit :=
  modify fun s => {s with pieces := s.pieces.push p}

private def literal (wanted : String) : Read Unit := do
  unless (← peek) == wanted do failHere s!"expected '{wanted}'"
  takePiece (.verbatim wanted)

private def aliasToken (unicode ascii : String) : Read Unit := do
  let t ← peek
  unless t == unicode || t == ascii do failHere s!"expected '{unicode}' or '{ascii}'"
  takePiece (.builtin unicode ascii)

private def isName (t : String) : Bool :=
  (t.toList.head?.any initial) && t != "U" && t != "def"

private def name : Read Unit := do
  let t ← peek
  unless isName t do failHere "expected identifier"
  takePiece (.verbatim t)

private def binder (expr : Read Unit) : Read Unit := do
  if (← peek) == "(" then
    literal "("
    name
    literal ":"
    expr
    literal ")"
  else
    literal "["
    name
    if (← peek) == ":" then
      literal ":"
      aliasToken "𝕀" "II"
      if (← peek) == "|" then
        literal "|"
        expr
    else
      aliasToken "≤" "<="
      expr
    literal "]"

-- Pi and Sigma outside a binder head remain ordinary user identifiers.
private def binderHead : Read Bool := do
  let t ← peek
  if ["Π", "Σ", "λ", "\\"].contains t then return true
  unless t == "Pi" || t == "Sigma" do return false
  let left ← peek 1
  let sep ← peek 3
  return (left == "(" && sep == ":") || (left == "[" && [":", "≤", "<="].contains sep)

private def telescope (expr : Read Unit) : Read Unit := do
  let t ← peek
  let lam := t == "λ" || t == "\\"
  if lam then aliasToken "λ" "\\"
  else if t == "Π" || t == "Pi" then aliasToken "Π" "Pi"
  else aliasToken "Σ" "Sigma"
  binder expr
  for _ in [:(← get).input.size] do
    unless ["(", "["].contains (← peek) do break
    binder expr
  if lam then aliasToken "⇒" "=>" else literal ","
  expr

private def extensionForm (expr : Read Unit) : Read Unit := do
  aliasToken "⟨" "<"
  unless ["Π", "Pi"].contains (← peek) && (← peek 1) == "[" do
    failHere "expected a shape product"
  telescope expr
  if (← peek) == "|" then
    literal "|"
    for _ in [:(← get).input.size] do
      expr
      aliasToken "↦" "|->"
      expr
      unless (← peek) == "," do break
      literal ","
  match ← peek with
  | "⟩" | ">" => aliasToken "⟩" ">"
  | _ =>
    if ["⟩ᶠ", ">^f"].contains (← peek) then aliasToken "⟩ᶠ" ">^f"
    else aliasToken "⟩ᵐ" ">^m"
    if (← peek) == "(" && ["↦", "|->"].contains (← peek 2) then
      literal "("
      name
      aliasToken "↦" "|->"
      expr
      literal ")"

private def infixes : List (String × String) :=
  [("→", "->"), ("≡", "==="), ("≤", "<="), ("∨", "\\/"), ("∧", "/\\")]

/-- Concrete notation only. Delimiters and application order are retained.
The formatter assigns no meaning to a mix of operators. -/
private def expression : Nat → Read Unit
  | 0 => failHere "expression nesting limit"
  | depth + 1 => do
    let sub := expression depth
    let mut needOperand := true
    for _ in [:(← get).input.size + 1] do
      let t ← peek
      if t.startsWith "#" || ["", ":=", ")", "]", ">", ">^f", ">^m", "⟩", "⟩ᶠ", "⟩ᵐ",
          ",", "|", "↦", "|->"].contains t then break
      if let some (u, a) := infixes.find? (fun (u, a) => t == u || t == a) then
        if needOperand then failHere "expected left operand"
        aliasToken u a
        needOperand := true
      else if t == "@" then
        if needOperand then failHere "expected section before '@'"
        literal "@"
        needOperand := true
      else if t == "[" then
        if needOperand then failHere "expected term before substitution"
        literal "["
        name
        aliasToken "↦" "|->"
        sub
        literal "]"
      else
        if ← binderHead then telescope sub
        else if t == "⟨" || t == "<" then extensionForm sub
        else if t == "(" then
          literal "("
          sub
          literal ")"
        else if t == "U" then
          literal "U"
          let l ← peek
          if l.toNat?.isSome then literal l else name
        else if t == "0" || t == "1" || t.startsWith "\"" then literal t
        else name
        needOperand := false
    if needOperand then failHere "expected expression"

private def document : Read Unit := do
  let expr := expression 128
  if (← peek).startsWith "#" then
    for _ in [:(← get).input.size] do
      let intro ← peek
      if intro == "" then break
      unless ["#define", "#theorem", "#assume", "#variable"].contains intro do
        failHere "unsupported declaration"
      literal intro
      name
      for _ in [:(← get).input.size] do
        unless ["(", "["].contains (← peek) do break
        binder expr
      literal ":"
      expr
      if intro == "#define" || intro == "#theorem" then
        literal ":="
        expr
  else expr
  unless (← peek) == "" do failHere "unexpected trailing token"

/-- For Markdown, G0.1 masks inactive bytes one-for-one. The raw revision
and token offsets always refer to the unmasked file. -/
def parse (bytes : ByteArray) (markdown := false) : Except Diagnostic Document := do
  let code ← if markdown then literate bytes else pure bytes
  let some text := String.fromUTF8? code
    | throw ⟨invalidUTF8Offset code 0, "invalid UTF-8"⟩
  let tokens ← scan (code.size + 1) 0 text.toList #[]
  let (_, s) ← document.run ⟨tokens, bytes.size, #[]⟩
  return ⟨bytes, tokens, s.pieces⟩

private def render (style : Style) (doc : Document) : ByteArray := Id.run do
  let mut cursor := 0
  let mut output := ByteArray.empty
  let mut wordEnd : Option Nat := none
  for t in doc.tokens, piece in doc.canonical do
    if let .builtin _ ascii := piece then
      output := output ++ doc.revision.extract cursor t.span.start
      -- In fΠ(x:A),B the glyph delimits a new token but the word Pi
      -- would fuse with f. Normalize the gap in both styles.
      if wordEnd == some t.span.start && ascii.toList.head?.any initial then
        output := output.push 32
      output := output ++ (piece.print style).toUTF8
      cursor := t.span.stop
    -- The m/f in a closing tag belongs to the operator. Consult its
    -- grammatical role so that the decision is independent of style.
    wordEnd := match piece with
      | .verbatim text => if wordChar text.back then some t.span.stop else none
      | .builtin .. => none
  return output ++ doc.revision.extract cursor doc.revision.size

-- Only the complete, comment-free selector profile has a canonical layout.
-- Keep leading and trailing whitespace, including an original CRLF or EOF.
private def layout (bytes : ByteArray) (e : Selector.Source.Evidence) : ByteArray :=
  let A := e.code.text
  let text := s!"#define {e.name.text} ({A} : U 0) ({e.first.text} : {A}) " ++
    s!"({e.second.text} : {A}) : {A} := {e.body.text}"
  bytes.extract 0 (e.token 0).span.start ++ text.toUTF8 ++ bytes.extract e.body.span.stop bytes.size

/-- Parse the rendered revision and check the complete sequence of grammatical
roles. Recheck a selector from the new bytes. Never return or copy a certificate. -/
def format (style : Style) (bytes : ByteArray) (markdown := false) : Except Diagnostic ByteArray := do
  let src ← parse bytes markdown
  let out ← if !markdown && src.tokens.size == 22 then do
      match Selector.Source.check bytes with
      | .ok e =>
        let printed := layout bytes e
        let .ok _ := Selector.Source.check printed
          | throw ⟨0, "formatted selector failed rechecking"⟩
        pure printed
      | .error _ => pure (render style src)
    else pure (render style src)
  let .ok dst := parse out markdown
    | throw ⟨0, "could not reparse formatted output"⟩
  unless src.canonical == dst.canonical do
    throw ⟨0, "formatting changed the concrete syntax"⟩
  unless render style dst == out do
    throw ⟨0, "formatted token boundaries are unstable"⟩
  return out

end RzkSource.C1.Format
