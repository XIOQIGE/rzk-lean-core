import RzkSource.Functions.Check

/-! One explicit import followed by one local paths declaration. -/

namespace RzkSource.Functions.PathProject
open RzkSource.Grammar (Mark Name Rule)

structure Header where
  moduleName : Token
  exportName : Token
  level : Token
  slot : Token

inductive Import : Rule Header where
  | mk {ts k s₁ m s₂ f s₃ l s₄ i s₅ r s₆ a s₇ x rest} :
      Mark "import" ts k s₁ → Name s₁ m s₂ → Name s₂ f s₃ →
      Mark "[" s₃ l s₄ → Name s₄ i s₅ → Mark "]" s₅ r s₆ →
      Mark "as" s₆ a s₇ → Name s₇ x rest → Import ts ⟨m, f, i, x⟩ rest

/-- The entire active code lexes once, with no gap between header and
declaration and no unconsumed tokens after the definition. -/
def ClientSource (code : ByteArray) (header : Header) (d : Definition) : Prop :=
  ∃ ts rest, Lexes code ts ∧ Import ts header rest ∧ Grammar.Decl .paths rest d []

private def readHeader (eof : Nat) : Reader Import := fun ts => do
  let k ← readMark eof "import" ts
  let m ← readName eof k.rest
  let f ← readName eof m.rest
  let l ← readMark eof "[" f.rest
  let i ← readName eof l.rest
  let r ← readMark eof "]" i.rest
  let a ← readMark eof "as" r.rest
  let x ← readName eof a.rest
  return ⟨⟨m.value, f.value, i.value, x.value⟩, x.rest,
    .mk k.valid m.valid f.valid l.valid i.valid r.valid a.valid x.valid⟩

/-- Local checking before resolution against the earlier file. -/
structure Client (code : ByteArray) (v h : Nat) where
  header : Header
  localFile : ProfileChecked .paths code v h (fun bytes => ClientSource bytes header)

def checkClient (code : ByteArray) (v h : Nat) : Except Diagnostic (Client code v h) :=
  match scanned : lex code with
  | .error e => .error e
  | .ok ts => do
    let header ← readHeader code.size ts
    let d ← parseTokens .paths code.size header.rest
    have source : ClientSource code header.value d.val :=
      ⟨ts, header.rest, lex_sound scanned, header.valid, d.property⟩
    return ⟨header.value, ← checkDefinition d.val source⟩

end RzkSource.Functions.PathProject
