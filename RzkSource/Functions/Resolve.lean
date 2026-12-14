import RzkSource.Functions.Judgment

/-! Resolve the two function telescopes independently, with the written level
outside both local contexts. -/

namespace RzkSource.Functions
open RzkCore

private def lookup (names : List String) (token : Token) :
    Except Diagnostic {i : Nat // names[i]? = some token.text} :=
  let i := names.idxOf token.text
  if h : names[i]? = some token.text then .ok ⟨i, h⟩
  else .error ⟨token.span.start, s!"unresolved variable '{token.text}'"⟩

private def resolveTerm (names : List String) (term : Term) :
    Except Diagnostic {e // TermAt names term e} :=
  match term with
  | .piCode _ _ name domain body _ => do
    if fresh : name.text ∉ names then
      let A ← resolveTerm names domain
      let b ← resolveTerm (name.text :: names) body
      return ⟨.pi A.val b.val, .piCode fresh A.property b.property⟩
    else throw ⟨name.span.start, s!"duplicate binder '{name.text}'"⟩
  | .sigmaCode _ _ name domain body _ => do
    if fresh : name.text ∉ names then
      let A ← resolveTerm names domain
      let b ← resolveTerm (name.text :: names) body
      return ⟨.sigma A.val b.val, .sigmaCode fresh A.property b.property⟩
    else throw ⟨name.span.start, s!"duplicate binder '{name.text}'"⟩
  | .family _ _ name domain body _ => do
    if fresh : name.text ∉ names then
      let A ← resolveTerm names domain
      let b ← resolveTerm (name.text :: names) body
      return ⟨.lam A.val b.val, .family fresh A.property b.property⟩
    else throw ⟨name.span.start, s!"duplicate binder '{name.text}'"⟩
  | .based _ _ carrier start motive method endpoint path _ => do
    let n ← lookup names carrier
    let a ← resolveTerm names start
    let c ← lookup names motive
    let d ← resolveTerm names method
    let y ← resolveTerm names endpoint
    let p ← resolveTerm names path
    return ⟨.idElim (.var n.val) a.val (openMotive c.val) d.val y.val p.val,
      .based n.property a.property c.property d.property y.property p.property⟩
  | .idCode _ _ carrier x y _ => do
    let n ← lookup names carrier
    let X ← resolveTerm names x
    let Y ← resolveTerm names y
    return ⟨.id (.var n.val) X.val Y.val, .idCode n.property X.property Y.property⟩
  | .refl _ _ point _ => do
    let x ← resolveTerm names point
    return ⟨.refl x.val, .refl x.property⟩
  | .ref token => do
    let i ← lookup names token
    return ⟨.var i.val, .var i.property⟩
  | .app _ fn arg _ => do
    let F ← resolveTerm names fn
    let X ← resolveTerm names arg
    return ⟨.app F.val X.val, .app F.property X.property⟩

private def resolveType (level : String) (names : List String) (ty : Ty) :
    Except Diagnostic {e // TypeAt level names ty e} :=
  match ty with
  | .app _ fn arg _ => do
    let F ← resolveTerm names fn
    let X ← resolveTerm names arg
    return ⟨.app F.val X.val, .app F.property X.property⟩
  | .ref token => do
    let i ← lookup names token
    return ⟨.var i.val, .var i.property⟩
  | .univ _ token =>
    if h : token.text = level then .ok ⟨.univ (.var 0), .univ h⟩
    else .error ⟨token.span.start, s!"unresolved level '{token.text}'"⟩
  | .pi _ name domain family => do
    if fresh : name.text ∉ names then
      let A ← resolveType level names domain
      let B ← resolveType level (name.text :: names) family
      return ⟨.pi A.val B.val, .pi fresh A.property B.property⟩
    else throw ⟨name.span.start, s!"duplicate binder '{name.text}'"⟩
  | .id _ _ a x y _ => do
    let A ← resolveType level names a
    let X ← resolveTerm names x
    let Y ← resolveTerm names y
    return ⟨.id A.val X.val Y.val, .id A.property X.property Y.property⟩

private def resolveScope (level : String) (bind : Expr → Expr → Expr)
    {leaf : List String → Expr → Prop}
    (resolveLeaf : (names : List String) → Except Diagnostic {e // leaf names e})
    (names : List String) (bindings : List Binding) :
    Except Diagnostic {e // ScopeAt level bind leaf names bindings e} :=
  match bindings with
  | [] => do
    let e ← resolveLeaf names
    return ⟨e.val, .result e.property⟩
  | b :: rest => do
    if fresh : b.name.text ∉ names then
      let A ← resolveType level names b.annotation
      let e ← resolveScope level bind resolveLeaf (b.name.text :: names) rest
      return ⟨bind A.val e.val, .binder fresh A.property e.property⟩
    else throw ⟨b.name.span.start, s!"duplicate binder '{b.name.text}'"⟩

def resolve (d : Definition) : Except Diagnostic {c // Resolved d c} := do
  if arity : d.domains.length = d.binders.length then
    let ty ← resolveScope d.level.text .pi (fun names => resolveType d.level.text names d.result)
      [] d.domains
    let tm ← resolveScope d.level.text .lam (fun names => resolveTerm names d.term) [] d.binders
    return ⟨⟨ty.val, tm.val⟩, arity, ty.property, tm.property⟩
  else throw ⟨d.bodySpan.start, "λ telescope must have the same arity as the Π telescope"⟩

-- Even a local abstraction needs its domain in the preceding scope.
private theorem noClosedTerm {t e} (h : TermAt [] t e) : False := by
  induction t generalizing e with
  | piCode _ _ _ _ _ _ ih _ =>
    cases h with
    | piCode _ domain _ => exact ih domain
  | sigmaCode _ _ _ _ _ _ ih _ =>
    cases h with
    | sigmaCode _ domain _ => exact ih domain
  | family _ _ _ _ _ _ ih _ =>
    cases h with
    | family _ domain _ => exact ih domain
  | based => cases h with | based found _ _ _ _ _ => cases found
  | idCode => cases h with | idCode found _ _ => cases found
  | refl _ _ _ _ ih => cases h with | refl point => exact ih point
  | ref => cases h with | var found => cases found
  | app _ _ _ _ ih _ => cases h with | app fn _ => exact ih fn

private theorem TypeAt.first_level {level : String} {ty : Ty} {e : Expr} {l ls}
    (res : TypeAt level [] ty e) (inv : Forms [] e l ls) : .succ (.var 0) ∈ ls := by
  induction ty generalizing e l ls with
  | app _ _ _ _ =>
    cases res with
    | app fn _ => exact (noClosedTerm fn).elim
  | ref name =>
    cases res with
    | var found => cases found
  | univ keyword name =>
    cases res
    cases inv
    exact List.mem_cons_self
  | pi keyword name domain family domainIH _ =>
    cases res with
    | pi _ resolvedDomain _ =>
      cases inv with
      | pi formedDomain _ =>
        exact List.mem_append_left _ (domainIH resolvedDomain formedDomain)
  | id _ _ _ _ _ _ ih =>
    cases res with
    | id carrier _ _ =>
      cases inv with
      | id formed _ _ => exact List.mem_append_left _ (ih carrier formed)

/-- The leftmost closed type annotation reaches the written universe, whose
successor is in the formation inventory. -/
theorem first_level {d : Definition} {c : Claim} {l ls}
    (res : Resolved d c) (inv : Forms [] c.type l ls) : RzkCore.Level.succ (.var 0) ∈ ls := by
  have resolvedType := res.type
  generalize d.domains = bindings at resolvedType
  generalize c.type = ty at resolvedType inv
  cases resolvedType with
  | result resolvedResult => exact resolvedResult.first_level inv
  | binder _ resolvedDomain _ =>
    cases inv with
    | pi formedDomain _ =>
      exact List.mem_append_left _ (resolvedDomain.first_level formedDomain)

end RzkSource.Functions
