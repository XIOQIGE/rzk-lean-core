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
inductive Direct : Proof → Prop where
  | base : Direct (core .base)
  | extend {A l p q} : Direct p → Direct q → Direct (core (.extend A l) [p, q])
  | univ {l p} : Direct p → Direct (core (.universe l) [p])
  | var {n A p} : Direct p → Direct (core (.var n A) [p])
  | decode {e l p} : Direct p → Direct (core (.decode e l) [p])
  | pi {A B l k m p q} : Direct p → Direct q → Direct (core (.pi A B l k m) [p, q])
  | lam {A B t l k p q r} : Direct p → Direct q → Direct r →
      Direct (core (.lam A B t l k) [p, q, r])
  | app {A B f x p q} : Direct p → Direct q → Direct (core (.app A B f x) [p, q])

structure Domain (Γ : List Expr) (A : Expr) where
  level : Level
  levels : List Level
  proof : Proof
  formed : Forms Γ A level levels
  direct : Direct proof

private def product {Γ A B} (a : Domain Γ A) (b : Domain (A :: Γ) B) :
    Domain Γ (.pi A B) :=
  let m := Ordinary.principal a.level b.level
  ⟨m, a.levels ++ .max a.level b.level :: m :: b.levels,
    core (.pi A B a.level b.level m) [a.proof, b.proof],
    .pi a.formed b.formed, .pi a.direct b.direct⟩

private def extend (s : Scope) {A} (a : Domain s.types A) : Scope :=
  ⟨A :: s.types, core (.extend A a.level) [s.context, a.proof]⟩

private def form (s : Scope) (ds : Direct s.context) (ty : Ty) (e : Expr) :
    Except Diagnostic (Domain s.types e) :=
  match ty, e with
  | .univ .., .univ l => do
    return ⟨.succ l, [.succ l], core (.universe l) [s.context], .univ, .univ ds⟩
  | .ref t, .var n => do
    match found : s.types[n]? with
    | some (.univ l) =>
      let p := core (.var n (.univ l)) [s.context]
      return ⟨l, [l], core (.decode (.var n) l) [p], .var found, .decode (.var ds)⟩
    | _ => throw ⟨t.span.start, "type formation: expected a variable declared in a universe"⟩
  | .pi _ _ u v, .pi A B => do
    let a ← form s ds u A
    let b ← form (extend s a) (.extend ds a.direct) v B
    return product a b
  | _, _ => throw ⟨ty.span.start, "expected a resolved type"⟩

structure Inferred (Γ : List Expr) (e : Expr) where
  type : Expr
  proof : Proof
  typed : Has Γ e type
  direct : Direct proof

/-- Infer each side from its own local occurrences. The first application
returns the substituted type used to check the next argument. -/
def inferLocal (s : Scope) (ds : Direct s.context) (tm : Term) (e : Expr) :
    Except Diagnostic (Inferred s.types e) :=
  match tm, e with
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

structure Evidence (Γ : List Expr) (A e : Expr) where
  formation : Domain Γ A
  proof : Proof
  typed : Has Γ e A
  direct : Direct proof

/-- Traverse the two telescopes together, comparing raw scoped domains.
The type of the final local expression must agree with the written result. -/
def synthesize (s : Scope) (ds : Direct s.context) (result : Ty) (term : Term)
    (bs : List Binding) (ty tm : Expr) : Except Diagnostic (Evidence s.types ty tm) :=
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
