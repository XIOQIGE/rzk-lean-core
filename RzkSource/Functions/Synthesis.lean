import RzkSource.Functions.Judgment

/-!
# Syntax-directed formation and application certificates

The generator records the local typing derivation alongside the proof
tree. The kernel must still verify both complete trees at the requested
assignment and height.
-/

namespace RzkSource.Functions
open RzkCore RzkCore.FullVerify RzkSource.Synthesis

/-- The emitted fragment contains no conversion, reference or placeholder
nodes. Empty dependency ledgers alone would not establish this. -/
inductive Allowed (m : Profile) : Proof → Prop where
  | base : Allowed m (core .base)
  | extend {A l p q} : Allowed m p → Allowed m q → Allowed m (core (.extend A l) [p, q])
  | univ {l p} : Allowed m p → Allowed m (core (.universe l) [p])
  | var {n A p} : Allowed m p → Allowed m (core (.var n A) [p])
  | decode {e l p} : Allowed m p → Allowed m (core (.decode e l) [p])
  | pi {A B l k j p q} : Allowed m p → Allowed m q → Allowed m (core (.pi A B l k j) [p, q])
  | lam {A B t l k p q r} : Allowed m p → Allowed m q → Allowed m r →
      Allowed m (core (.lam A B t l k) [p, q, r])
  | app {A B f x p q} : Allowed m p → Allowed m q → Allowed m (core (.app A B f x) [p, q])
  | refl {A x l p q} : m = .paths → Allowed m p → Allowed m q →
      Allowed m (core (.refl A x l) [p, q])
  | id {A x y l p q r} : m = .paths → Allowed m p → Allowed m q → Allowed m r →
      Allowed m (core (.id A x y l) [p, q, r])

abbrev Direct := Allowed .functions

variable {m : Profile}

structure Domain (m : Profile) (Γ : List Expr) (A : Expr) where
  level : Level
  levels : List Level
  proof : Proof
  formed : Forms Γ A level levels
  direct : Allowed m proof

private def product {Γ A B} (a : Domain m Γ A) (b : Domain m (A :: Γ) B) :
    Domain m Γ (.pi A B) :=
  let j := Ordinary.principal a.level b.level
  ⟨j, a.levels ++ .max a.level b.level :: j :: b.levels,
    core (.pi A B a.level b.level j) [a.proof, b.proof],
    .pi a.formed b.formed, .pi a.direct b.direct⟩

private def extend (s : Scope) {A} (a : Domain m s.types A) : Scope :=
  ⟨A :: s.types, core (.extend A a.level) [s.context, a.proof]⟩

structure Inferred (m : Profile) (Γ : List Expr) (e : Expr) where
  type : Expr
  proof : Proof
  typed : Has Γ e type
  direct : Allowed m proof

private def localCarrier (s : Scope) (ds : Allowed m s.context) (n : Nat)
    (l : Level) (found : s.types[n]? = some (.univ l)) : Domain m s.types (.var n) :=
  let p := core (.var n (.univ l)) [s.context]
  ⟨l, [l], core (.decode (.var n) l) [p], .var found, .decode (.var ds)⟩

/-- Infer each side from its own local occurrences. The first application
returns the substituted type used to check the next argument. -/
def inferLocal (s : Scope) (ds : Allowed m s.context) (tm : Term) (e : Expr) :
    Except Diagnostic (Inferred m s.types e) :=
  match tm, e with
  | .refl left _ point _, .refl x => do
    if enabled : m = .paths then
      let a ← inferLocal s ds point x
      match hx : a.type with
      | .var n =>
        match found : s.types[n]? with
        | some (.univ l) =>
          let A := localCarrier s ds n l found
          return ⟨.id (.var n) x x, core (.refl (.var n) x l) [A.proof, a.proof],
            .refl (hx ▸ a.typed) found, .refl enabled A.direct a.direct⟩
        | _ => throw ⟨left.span.start, "reflexivity carrier is not declared in a universe"⟩
      | _ => throw ⟨left.span.start, "unsupported reflexivity carrier: expected a local type variable"⟩
    else throw ⟨left.span.start, "reflexivity requires the paths profile"⟩
  | .ref t, .var n => do
    match found : s.types[n]? with
    | none => throw ⟨t.span.start, "variable outside telescope"⟩
    | some A => return ⟨A.renameTerm (· + (n + 1)), core (.var n A) [s.context],
        .var found, .var ds⟩
  | .app _ u v _, .app f x => do
    let fn ← inferLocal s ds u f
    match piEq : fn.type with
    | .pi A B =>
      let arg ← inferLocal s ds v x
      if matchArg : arg.type = A then
        return ⟨B.substTerm [] (.single x), core (.app A B f x) [fn.proof, arg.proof],
          .app (piEq ▸ fn.typed) (matchArg ▸ arg.typed), .app fn.direct arg.direct⟩
      else throw ⟨v.span.start, "application argument type mismatch"⟩
    | _ => throw ⟨u.span.start, "application requires a function"⟩
  | _, _ => throw ⟨tm.span.start, "expected a resolved local term"⟩

private def form (s : Scope) (ds : Allowed m s.context) (ty : Ty) (e : Expr) :
    Except Diagnostic (Domain m s.types e) :=
  match ty, e with
  | .app left fn arg right, .app f x => do
    if m = .paths then
      let app ← inferLocal s ds (.app left fn arg right) (.app f x)
      match h : app.type with
      | .univ l =>
        return ⟨l, [l], core (.decode (.app f x) l) [app.proof],
          .app (h ▸ app.typed), .decode app.direct⟩
      | _ => throw ⟨left.span.start, "type formation: application does not have a universe type"⟩
    else throw ⟨left.span.start, "applied types require the paths profile"⟩
  | .univ .., .univ l => do
    return ⟨.succ l, [.succ l], core (.universe l) [s.context], .univ, .univ ds⟩
  | .ref t, .var n => do
    match found : s.types[n]? with
    | some (.univ l) => return localCarrier s ds n l found
    | _ => throw ⟨t.span.start, "type formation: expected a variable declared in a universe"⟩
  | .pi _ _ u v, .pi A B => do
    let a ← form s ds u A
    let b ← form (extend s a) (.extend ds a.direct) v B
    return product a b
  | .id _ _ carrier x y _, .id A X Y => do
    if enabled : m = .paths then
      let a ← form s ds carrier A
      let left ← inferLocal s ds x X
      if hx : left.type = A then
        let right ← inferLocal s ds y Y
        if hy : right.type = A then
          return ⟨a.level, a.levels ++ [a.level],
            core (.id A X Y a.level) [a.proof, left.proof, right.proof],
            .id a.formed (hx ▸ left.typed) (hy ▸ right.typed),
            .id enabled a.direct left.direct right.direct⟩
        else throw ⟨y.span.start, "identity formation: right endpoint type mismatch"⟩
      else throw ⟨x.span.start, "identity formation: left endpoint type mismatch"⟩
    else throw ⟨ty.span.start, "identity formation requires the paths profile"⟩
  | _, _ => throw ⟨ty.span.start, "expected a resolved type"⟩

structure Evidence (m : Profile) (Γ : List Expr) (A e : Expr) where
  formation : Domain m Γ A
  proof : Proof
  typed : Has Γ e A
  direct : Allowed m proof

/-- Traverse the two telescopes together, comparing raw scoped domains.
The type of the final local expression must agree with the written result. -/
def synthesize (s : Scope) (ds : Allowed m s.context) (result : Ty) (term : Term)
    (bs : List Binding) (ty tm : Expr) : Except Diagnostic (Evidence m s.types ty tm) :=
  match bs, ty, tm with
  | [], A, e => do
    let a ← form s ds result A
    let r ← inferLocal s ds term e
    if h : r.type = A then return ⟨a, r.proof, h ▸ r.typed, r.direct⟩
    else throw ⟨term.span.start, "local term does not have the declared result type"⟩
  | b :: rest, .pi A B, .lam D t => do
    if eq : D = A then
      let a ← form s ds b.annotation A
      let body ← synthesize (extend s a) (.extend ds a.direct) result term rest B t
      let k := body.formation
      let proof := core (.lam A B t a.level k.level) [a.proof, k.proof, body.proof]
      return ⟨product a k, proof, by rw [eq]; exact .lam body.typed,
        .lam a.direct k.direct body.direct⟩
    else throw ⟨b.annotation.span.start, "lambda annotation disagrees with product"⟩
  | b :: _, _, _ => throw ⟨b.span.start, "expected matching product and lambda"⟩
termination_by structural bs

end RzkSource.Functions
