import RzkSource.Syntax
import RzkCore.Syntax

/-! Name resolution for the explicit J0.1 fragment. The two lists of ordinary
binders have independent scopes. The result records the original occurrences
in the syntax tree and their corresponding de Bruijn indices in each expression. -/

namespace RzkSource
open RzkCore

/-- The sole level lives outside the ordinary context, newest ordinary name first. -/
inductive ResolvesAtom (level : String) (names : List String) : Atom → Expr → Prop where
  | var {t i} : names[i]? = some t.text → ResolvesAtom level names (.ref t) (.var i)
  | univ {u t} : t.text = level → ResolvesAtom level names (.univ u t) (.univ (.var 0))
  | sigma {s x A B i j} : x.text ∉ names → names[i]? = some A.text →
      (x.text :: names)[j]? = some B.text →
      ResolvesAtom level names (.sigma s x A B) (.sigma (.var i) (.var j))

/-- An annotation sees only older variables. No shadowing in either telescope. -/
inductive ResolvesScope (level : String) (bind : Expr → Expr → Expr) (last : Atom) :
    List String → List Binder → Expr → Prop where
  | result {names e} : ResolvesAtom level names last e → ResolvesScope level bind last names [] e
  | binder {names b bs A e} : b.name.text ∉ names →
      ResolvesAtom level names b.annotation A →
      ResolvesScope level bind last (b.name.text :: names) bs e →
      ResolvesScope level bind last names (b :: bs) (bind A e)

structure Claim where
  type : Expr
  body : Expr
  deriving Repr, DecidableEq

structure Resolves (d : Declaration) (c : Claim) : Prop where
  typeArity : d.type.binders.length = 2
  bodyArity : d.body.binders.length = 2
  type : ResolvesScope d.level.text .pi d.type.result [] d.type.binders c.type
  body : ResolvesScope d.level.text .lam d.body.result [] d.body.binders c.body

private def lookup (names : List String) (t : Token) :
    Except Diagnostic {i : Nat // names[i]? = some t.text} :=
  let i := names.idxOf t.text
  if h : names[i]? = some t.text then .ok ⟨i, h⟩
  else .error ⟨t.span.start, s!"unresolved variable '{t.text}'"⟩

private def resolveAtom (level : String) (names : List String) (a : Atom) :
    Except Diagnostic {e // ResolvesAtom level names a e} :=
  match a with
  | .ref t => do
    let i ← lookup names t
    return ⟨.var i.val, .var i.property⟩
  | .univ _ t =>
    if h : t.text = level then .ok ⟨.univ (.var 0), .univ h⟩
    else .error ⟨t.span.start, s!"unresolved level '{t.text}'"⟩
  | .sigma _ x A B => do
    if fresh : x.text ∉ names then
      let i ← lookup names A
      let j ← lookup (x.text :: names) B
      return ⟨.sigma (.var i.val) (.var j.val), .sigma fresh i.property j.property⟩
    else throw ⟨x.span.start, s!"duplicate binder '{x.text}'"⟩

private def resolveScope (level : String) (bind : Expr → Expr → Expr) (last : Atom)
    (names : List String) (bs : List Binder) :
    Except Diagnostic {e // ResolvesScope level bind last names bs e} :=
  match bs with
  | [] => do
    let e ← resolveAtom level names last
    return ⟨e.val, .result e.property⟩
  | b :: rest => do
    if fresh : b.name.text ∉ names then
      let A ← resolveAtom level names b.annotation
      let e ← resolveScope level bind last (b.name.text :: names) rest
      return ⟨bind A.val e.val, .binder fresh A.property e.property⟩
    else throw ⟨b.name.span.start, s!"duplicate binder '{b.name.text}'"⟩

def resolve (d : Declaration) : Except Diagnostic {c // Resolves d c} := do
  if ht : d.type.binders.length = 2 then
    if hb : d.body.binders.length = 2 then
      let ty ← resolveScope d.level.text .pi d.type.result [] d.type.binders
      let tm ← resolveScope d.level.text .lam d.body.result [] d.body.binders
      return ⟨⟨ty.val, tm.val⟩, ht, hb, ty.property, tm.property⟩
    else throw ⟨d.body.span.start, "unsupported λ telescope: expected two binders"⟩
  else throw ⟨d.type.span.start, "unsupported Π telescope: expected two binders"⟩

end RzkSource
