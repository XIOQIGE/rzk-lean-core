import RzkSource.Basic

/-!
# Annotated declarations, provisional J0.1 syntax

The grammar below relates a token stream, its syntax tree and the unused
suffix. It does not refer to the parser. Names here are written occurrences,
including unbound ones. Scope, level assignments and typing belong to later
stages.
-/

namespace RzkSource

inductive Atom where
  | ref (name : Token)
  | univ (keyword level : Token)
  | sigma (keyword binder domain family : Token)
  deriving Repr, DecidableEq

def Atom.span : Atom → Span
  | .ref t => t.span
  | .univ u i => ⟨u.span.start, i.span.stop⟩
  | .sigma s _ _ b => ⟨s.span.start, b.span.stop⟩

structure Binder where
  name : Token
  annotation : Atom
  span : Span
  deriving Repr, DecidableEq

/-- A nonempty sequence of written binders and its final expression.
The enclosing declaration determines whether this is a Π or a λ. -/
structure Telescope where
  binders : List Binder
  result : Atom
  span : Span
  deriving Repr, DecidableEq

structure Declaration where
  name : Token
  level : Token
  type : Telescope
  body : Telescope
  span : Span
  deriving Repr, DecidableEq

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => wordStart c && cs.all wordRest && s != "def" && s != "U"

namespace Grammar

abbrev Rule (α : Type) := List Token → α → List Token → Prop

inductive Mark (text : String) : Rule Token where
  | here {t ts} (spelling : Token.text t = text) : Mark text (t :: ts) t ts

inductive Name : Rule Token where
  | here {t ts} (valid : identifier (Token.text t) = true) : Name (t :: ts) t ts

inductive Expression : Rule Atom where
  | ref {ts t rest} : Name ts t rest → Expression ts (.ref t) rest
  | univ {ts u mid i rest} : Mark "U" ts u mid → Name mid i rest →
      Expression ts (.univ u i) rest
  | sigma {ts s a l b x c colon d A e r f comma g B rest} :
      Mark "Σ" ts s a → Mark "(" a l b → Name b x c → Mark ":" c colon d →
      Name d A e → Mark ")" e r f → Mark "," f comma g → Name g B rest →
      Expression ts (.sigma s x A B) rest

inductive Binding : Rule Binder where
  | mk {ts l s₁ name s₂ colon s₃ a s₄ r rest} :
      Mark "(" ts l s₁ → Name s₁ name s₂ → Mark ":" s₂ colon s₃ →
      Expression s₃ a s₄ → Mark ")" s₄ r rest →
      Binding ts ⟨name, a, ⟨l.span.start, r.span.stop⟩⟩ rest

inductive Bindings : Rule (List Binder) where
  | one {ts b rest} : Binding ts b rest → Bindings ts [b] rest
  | cons {ts b mid bs rest} : Binding ts b mid → Bindings mid bs rest →
      Bindings ts (b :: bs) rest

inductive Abstract (symbol : String) : Rule Telescope where
  | mk {ts k s₁ bs s₂ comma s₃ a rest} :
      Mark symbol ts k s₁ → Bindings s₁ bs s₂ → Mark "," s₂ comma s₃ →
      Expression s₃ a rest →
      Abstract symbol ts ⟨bs, a, ⟨k.span.start, a.span.stop⟩⟩ rest

inductive Definition : Rule Declaration where
  | mk {ts k s₁ name s₂ l s₃ level s₄ r s₅ colon s₆ ty s₇ assign s₈ body rest} :
      Mark "def" ts k s₁ → Name s₁ name s₂ → Mark "[" s₂ l s₃ → Name s₃ level s₄ →
      Mark "]" s₄ r s₅ → Mark ":" s₅ colon s₆ → Abstract "Π" s₆ ty s₇ →
      Mark ":=" s₇ assign s₈ → Abstract "λ" s₈ body rest →
      Definition ts ⟨name, level, ty, body, ⟨k.span.start, body.span.stop⟩⟩ rest

end Grammar
end RzkSource
