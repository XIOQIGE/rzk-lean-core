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
  | based {A a B d y p l k t u v w x z r} : m = .paths →
      Allowed m t → Allowed m u → Allowed m v → Allowed m w →
      Allowed m x → Allowed m z → Allowed m r →
      Allowed m (core (.idElim A a B d y p l k) [t, u, v, w, x, z, r])
  | piCode {A B l p q} : m = .paths → Allowed m p → Allowed m q →
      Allowed m (core (.encode (.pi A B) l) [core (.pi A B l l l)
        [core (.decode A l) [p], core (.decode B l) [q]]])
  | sigmaCode {A B l p q} : m = .paths → Allowed m p → Allowed m q →
      Allowed m (core (.encode (.sigma A B) l) [core (.sigma A B l l l)
        [core (.decode A l) [p], core (.decode B l) [q]]])
  | idCode {n x y l p q r} : m = .paths → Allowed m p → Allowed m q → Allowed m r →
      Allowed m (core (.encode (.id (.var n) x y) l) [core (.id (.var n) x y l) [p, q, r]])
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

/-- A product-typed variable cannot stand in for a local abstraction.
Keep its inferred codomain proof for the next outer binder only when
the entire family has been checked. -/
inductive FamilyInfo (m : Profile) (Γ : List Expr) (e T : Expr) where
  | other : (∀ A b, e ≠ .lam A b) → FamilyInfo m Γ e T
  | family : Domain m Γ T → LocalFamily Γ e T → FamilyInfo m Γ e T

structure Inferred (m : Profile) (Γ : List Expr) (e : Expr) where
  type : Expr
  proof : Proof
  typed : Has Γ e type
  direct : Allowed m proof
  family : FamilyInfo m Γ e type

theorem Inferred.localFamily {Γ A b} (r : Inferred m Γ (.lam A b)) :
    LocalFamily Γ (.lam A b) r.type := by
  cases r.family with
  | other h => exact (h A b rfl).elim
  | family _ h => exact h

private def localCarrier (s : Scope) (ds : Allowed m s.context) (n : Nat)
    (l : Level) (found : s.types[n]? = some (.univ l)) : Domain m s.types (.var n) :=
  let p := core (.var n (.univ l)) [s.context]
  ⟨l, [l], core (.decode (.var n) l) [p], .var found, .decode (.var ds)⟩

private def inferVar (s : Scope) (ds : Allowed m s.context) (pos n : Nat) :
    Except Diagnostic (Inferred m s.types (.var n)) :=
  match found : s.types[n]? with
  | none => .error ⟨pos, "variable outside telescope"⟩
  | some A => .ok ⟨A.renameTerm (· + (n + 1)), core (.var n A) [s.context],
      .var found, .var ds, .other (fun _ _ h => nomatch h)⟩

private def applyTo {Γ f x} (fn : Inferred m Γ f) (pos argPos : Nat)
    (argument : Unit → Except Diagnostic (Inferred m Γ x)) :
    Except Diagnostic (Inferred m Γ (.app f x)) := do
  match piEq : fn.type with
  | .pi A B =>
    let arg ← argument ()
    if matchArg : arg.type = A then
      return ⟨B.substTerm [] (.single x), core (.app A B f x) [fn.proof, arg.proof],
        .app (piEq ▸ fn.typed) (matchArg ▸ arg.typed), .app fn.direct arg.direct,
        .other (fun _ _ h => nomatch h)⟩
    else throw ⟨argPos, "application argument type mismatch"⟩
  | _ => throw ⟨pos, "application requires a function"⟩

private def Inferred.expect {Γ e} (a : Inferred m Γ e) (expected : Expr) (err : Diagnostic) :
    Except Diagnostic (PLift (a.type = expected)) :=
  if h : a.type = expected then .ok ⟨h⟩ else .error err

/-- Check the named family against the fixed start before inspecting the method. -/
private def motiveLevel {Γ c} (C : Inferred m Γ (.var c)) (pos : Nat) (A a : Expr) :
    Except Diagnostic {k // Has Γ (.var c) (.pi A (.pi (A.pathBinder a) (.univ k)))} := do
  let bad : Diagnostic := ⟨pos, "J: motive type mismatch"⟩
  let .pi _ (.pi _ (.univ k)) := C.type | throw bad
  if h : C.type = .pi A (.pi (A.pathBinder a) (.univ k)) then
    return ⟨k, h ▸ C.typed⟩
  else throw bad

/-- Recheck the motive in the actual extension by the endpoint and path.
The two fresh variables have indices 1 and 0 in that order. -/
private def formMotive (s : Scope) (ds : Allowed m s.context) (pos c : Nat) :
    Except Diagnostic (Domain m s.types (openMotive c)) := do
  let C ← inferVar s ds pos (c + 2)
  let f ← applyTo C pos pos (fun _ => inferVar s ds pos 1)
  let B ← applyTo f pos pos (fun _ => inferVar s ds pos 0)
  match h : B.type with
  | .univ k =>
    return ⟨k, [k], core (.decode (openMotive c) k) [B.proof],
      .app (h ▸ B.typed), .decode B.direct⟩
  | _ => throw ⟨pos, "J: motive application must have a universe type"⟩

/-- Build the path binder using the start rechecked under the fresh endpoint. -/
private def pathDomain (s : Scope) (ds : Allowed m s.context) (enabled : m = .paths)
    {n l a} (found : s.types[n]? = some (.univ l))
    (A : Domain m s.types (.var n))
    (start : Inferred m (extend s A).types (a.renameTerm Nat.succ))
    (h : start.type = .var (n + 1)) :
    Domain m (extend s A).types ((Expr.var n).pathBinder a) :=
  let dt : Allowed m (extend s A).context := .extend ds A.direct
  let carrier := localCarrier (extend s A) dt (n + 1) l (by simpa [extend] using found)
  let x := core (.var 0 (.var n)) [(extend s A).context]
  ⟨l, [l, l], core (.id (.var (n + 1)) (a.renameTerm Nat.succ) (.var 0) l)
      [carrier.proof, start.proof, x],
    .id carrier.formed (h ▸ start.typed) (.var (A := .var n) rfl),
    .id enabled carrier.direct start.direct (.var dt)⟩

private def Inferred.asDomain {Γ A} (a : Inferred m Γ A) (pos : Nat)
    (message := "family abstraction: expected a domain in a universe") :
    Except Diagnostic {d : Domain m Γ A // Has Γ A (.univ d.level)} :=
  match h : a.type with
  | .univ l => .ok ⟨⟨l, codeLevels A l, core (.decode A l) [a.proof],
      Has.code_formed (h ▸ a.typed), .decode a.direct⟩, h ▸ a.typed⟩
  | _ => .error ⟨pos, message⟩

private def familyResult (s : Scope) (ds : Allowed m s.context) {b}
    (body : Inferred m s.types b) (pos : Nat) :
    Except Diagnostic { _d : Domain m s.types body.type // LocalFamily s.types b body.type } :=
  match body.family with
  | .family d result => .ok ⟨d, result⟩
  | .other _ =>
    match h : body.type with
    | .univ l => .ok ⟨⟨.succ l, [.succ l], core (.universe l) [s.context],
        .univ, .univ ds⟩, .result (h ▸ body.typed)⟩
    | _ => .error ⟨pos, "family abstraction: expected a type-valued body"⟩

private def inferRefl (s : Scope) (ds : Allowed m s.context) (enabled : m = .paths)
    (pos : Nat) {x} (a : Inferred m s.types x) : Except Diagnostic (Inferred m s.types (.refl x)) := do
  match hx : a.type with
  | .var n =>
    match found : s.types[n]? with
    | some (.univ l) =>
      let A := localCarrier s ds n l found
      return ⟨.id (.var n) x x, core (.refl (.var n) x l) [A.proof, a.proof],
        .refl (hx ▸ a.typed) found, .refl enabled A.direct a.direct, .other (fun _ _ h => nomatch h)⟩
    | _ => throw ⟨pos, "reflexivity carrier is not declared in a universe"⟩
  | _ => throw ⟨pos, "unsupported reflexivity carrier: expected a local type variable"⟩

/-- Infer each side from its own local occurrences. The first application
returns the substituted type used to check the next argument. -/
def inferLocal (s : Scope) (ds : Allowed m s.context) (tm : Term) (e : Expr) :
    Except Diagnostic (Inferred m s.types e) :=
  match tm, e with
  | .piCode left _ _ domain body _, .pi A B => do
    if enabled : m = .paths then
      let code ← inferLocal s ds domain A
      let ⟨a, ha⟩ ← code.asDomain domain.span.start "product code: expected a domain in a universe"
      let result ← inferLocal (extend s a) (.extend ds a.direct) body B
      let l := a.level
      let hb ← result.expect (.univ l)
        ⟨body.span.start, "product code: expected a codomain in the same universe"⟩
      let b := core (.decode B l) [result.proof]
      let formed := core (.pi A B l l l) [core (.decode A l) [code.proof], b]
      return ⟨.univ l, core (.encode (.pi A B) l) [formed],
        .piCode ha (hb.down ▸ result.typed), .piCode enabled code.direct result.direct,
        .other (fun _ _ h => nomatch h)⟩
    else throw ⟨left.span.start, "product code requires the paths profile"⟩
  | .sigmaCode left _ _ domain body _, .sigma A B => do
    if enabled : m = .paths then
      let code ← inferLocal s ds domain A
      let ⟨a, ha⟩ ← code.asDomain domain.span.start "sum code: expected a domain in a universe"
      let result ← inferLocal (extend s a) (.extend ds a.direct) body B
      let l := a.level
      let hb ← result.expect (.univ l)
        ⟨body.span.start, "sum code: expected a codomain in the same universe"⟩
      let b := core (.decode B l) [result.proof]
      let formed := core (.sigma A B l l l) [core (.decode A l) [code.proof], b]
      return ⟨.univ l, core (.encode (.sigma A B) l) [formed],
        .sigmaCode ha (hb.down ▸ result.typed), .sigmaCode enabled code.direct result.direct,
        .other (fun _ _ h => nomatch h)⟩
    else throw ⟨left.span.start, "sum code requires the paths profile"⟩
  | .family left _ _ domain body _, .lam A b => do
    if m = .paths then
      let code ← inferLocal s ds domain A
      let ⟨a, ha⟩ ← code.asDomain domain.span.start
      let t := extend s a
      have dt : Allowed m t.context := .extend ds a.direct
      let result ← inferLocal t dt body b
      let ⟨k, hb⟩ ← familyResult t dt result body.span.start
      return ⟨.pi A result.type,
        core (.lam A result.type b a.level k.level) [a.proof, k.proof, result.proof],
        .lam result.typed, .lam a.direct k.direct result.direct,
        .family (product a k) (.binder ha hb)⟩
    else throw ⟨left.span.start, "family abstraction requires the paths profile"⟩
  | .based left _ carrier start motive method endpoint path _,
      .idElim (.var n) a (.app (.app (.var (c + 2)) (.var 1)) (.var 0)) d y p => do
    if enabled : m = .paths then
      match found : s.types[n]? with
      | some (.univ l) =>
        let A := localCarrier s ds n l found
        let base ← inferLocal s ds start a
        let ha ← base.expect (.var n) ⟨start.span.start, "J: start type mismatch"⟩
        let C ← inferVar s ds motive.span.start c
        let k ← motiveLevel C motive.span.start (.var n) a
        -- The path domain is formed under one binder, the motive under two.
        let t := extend s A
        have dt : Allowed m t.context := .extend ds A.direct
        let shifted ← inferLocal t dt start (a.renameTerm Nat.succ)
        let hs ← shifted.expect (.var (n + 1)) ⟨start.span.start, "J: start type mismatch under endpoint"⟩
        let P := pathDomain s ds enabled (a := a) found A shifted hs.down
        let B ← formMotive (extend t P) (.extend dt P.direct) motive.span.start c
        if B.level ≠ k.val then throw ⟨motive.span.start, "J: motive level mismatch"⟩
        -- The method, endpoint and path all live in the original telescope.
        let md ← inferLocal s ds method d
        let hd ← md.expect (.app (.app (.var c) a) (.refl a)) ⟨method.span.start, "J: method type mismatch"⟩
        let target ← inferLocal s ds endpoint y
        let hy ← target.expect (.var n) ⟨endpoint.span.start, "J: endpoint type mismatch"⟩
        let proof ← inferLocal s ds path p
        let hp ← proof.expect (.id (.var n) a y) ⟨path.span.start, "J: path type mismatch"⟩
        return ⟨.app (.app (.var c) y) p,
          core (.idElim (.var n) a (openMotive c) d y p l k.val)
            [A.proof, base.proof, P.proof, B.proof, md.proof, target.proof, proof.proof],
          .based found (ha.down ▸ base.typed) k.property (hd.down ▸ md.typed)
            (hy.down ▸ target.typed) (hp.down ▸ proof.typed),
          .based enabled A.direct base.direct P.direct B.direct md.direct target.direct proof.direct,
          .other (fun _ _ h => nomatch h)⟩
      | _ => throw ⟨carrier.span.start, "J: expected a local type variable"⟩
    else throw ⟨left.span.start, "J requires the paths profile"⟩
  | .idCode left _ carrier x y _, .id (.var n) X Y => do
    if enabled : m = .paths then
      match found : s.types[n]? with
      | some (.univ l) =>
        let A := localCarrier s ds n l found
        let a ← inferLocal s ds x X
        let hx ← a.expect (.var n) ⟨x.span.start, "identity code: left endpoint type mismatch"⟩
        let b ← inferLocal s ds y Y
        let hy ← b.expect (.var n) ⟨y.span.start, "identity code: right endpoint type mismatch"⟩
        let formation := core (.id (.var n) X Y l) [A.proof, a.proof, b.proof]
        return ⟨.univ l, core (.encode (.id (.var n) X Y) l) [formation],
          .idCode found (hx.down ▸ a.typed) (hy.down ▸ b.typed),
          .idCode enabled A.direct a.direct b.direct, .other (fun _ _ h => nomatch h)⟩
      | _ => throw ⟨carrier.span.start, "identity code: expected a local type variable"⟩
    else throw ⟨left.span.start, "identity code requires the paths profile"⟩
  | .refl left _ point _, .refl x => do
    if enabled : m = .paths then
      let a ← inferLocal s ds point x
      inferRefl s ds enabled left.span.start a
    else throw ⟨left.span.start, "reflexivity requires the paths profile"⟩
  | .ref t, .var n => inferVar s ds t.span.start n
  | .app _ u v _, .app f x => do
    let fn ← inferLocal s ds u f
    applyTo fn u.span.start v.span.start (fun _ => inferLocal s ds v x)
  | _, _ => throw ⟨tm.span.start, "expected a resolved local term"⟩

/-- Form a resolved type and record the levels and direct certificate. -/
def form (s : Scope) (ds : Allowed m s.context) (ty : Ty) (e : Expr) :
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

private def transportCode (lhs rhs t : Expr) (l : Level)
    (written reduced step value : Proof) : Proof :=
  let eq := core (.conversion (.codeCongr lhs rhs l)) [written, reduced, step]
  let back := core (.conversion (.typeSymm lhs rhs l)) [eq]
  core (.conversion (.transport t rhs lhs l)) [value, back]

/-- Keep both raw codes in the comparison. Reduction supplies the
right-hand formation proof by checked substitution at the same bounds.
Transport the original term to the written application, without a cast. -/
def betaCertificate (D b x t : Expr) (j l : Level)
    (domain codomain body argument written value : Proof) : Proof :=
  let lhs := Expr.app (.lam D b) x
  let rhs := b.substTerm [] (.single x)
  let kids := [domain, codomain, body, argument]
  let member := Proof.node (.letTerm D (.univ l) b x j l.succ) kids
  let reduced := core (.decode rhs l) [member]
  let step := core (.conversion (.piBeta D (.univ l) b x j l.succ)) kids
  transportCode lhs rhs t l written reduced step value

/-- Use the first β equality under the unchanged argument p. The second
β is checked at the substituted domain, with its own formation proof. -/
private def motiveStep (D E b : Expr) (n : Nat) (p : Expr) (j r k l : Level)
    (dom cod inner point specialized univProof body arg : Proof) : Proof :=
  let x := Expr.var n
  let F := E.substTerm [] (.single x)
  let c := b.substTerm [] (TermSubst.single x).lift
  let f := Expr.app (.lam D (.lam E b)) x
  let g := Expr.lam F c
  let lhs := Expr.app f p
  let mid := Expr.app g p
  let rhs := c.substTerm [] (.single p)
  let first := core (.conversion (.piBeta D (.pi E (.univ l)) (.lam E b) x j r))
    [dom, cod, inner, point]
  let lifted := core (.conversion (.appCongr F (.univ l) f g p)) [first, arg]
  let kids := [specialized, univProof, body, arg]
  let last := core (.conversion (.piBeta F (.univ l) c p k l.succ)) kids
  core (.conversion (.termTrans lhs mid rhs (.univ l))) [lifted, last]

/-- A method needs the reverse direction of the two-step comparison. -/
def motiveCertificate (D E b : Expr) (n : Nat) (p t : Expr) (j r k l : Level)
    (dom cod inner point specialized univProof body arg written value : Proof) : Proof :=
  let lhs := Expr.app (.app (.lam D (.lam E b)) (.var n)) p
  let F := E.substTerm [] (.single (.var n))
  let c := b.substTerm [] (TermSubst.single (.var n)).lift
  let rhs := c.substTerm [] (.single p)
  let kids := [specialized, univProof, body, arg]
  let step := motiveStep D E b n p j r k l dom cod inner point specialized univProof body arg
  let reduced := core (.decode rhs l) [Proof.node (.letTerm F (.univ l) c p k l.succ) kids]
  transportCode lhs rhs t l written reduced step value

/-- At the return, transport the complete application forward. Both
formation proofs come from the original checked expressions. -/
def returnCertificate (D E b : Expr) (n : Nat) (p t : Expr) (j r k l : Level)
    (dom cod inner point specialized univProof body arg raw written value : Proof) : Proof :=
  let lhs := Expr.app (.app (.lam D (.lam E b)) (.var n)) p
  let rhs := (b.substTerm [] (TermSubst.single (.var n)).lift).substTerm [] (.single p)
  let step := motiveStep D E b n p j r k l dom cod inner point specialized univProof body arg
  let eq := core (.conversion (.codeCongr lhs rhs l)) [raw, written, step]
  core (.conversion (.transport t lhs rhs l)) [value, eq]

/-- Below declaration lambdas a conversion can occur at the result
or in a method position. Subsequent argument proofs are direct.
In particular none of the β premises may themselves invoke conversion. -/
inductive ResultProof (m : Profile) : Proof → Prop where
  | same {p} : Allowed m p → ResultProof m p
  | lam {A B t l k p q r} : Allowed m p → Allowed m q → ResultProof m r →
      ResultProof m (core (.lam A B t l k) [p, q, r])
  | beta {D b x t j l u v w z p q} : m = .paths →
      Allowed m u → Allowed m v → Allowed m w → Allowed m z → Allowed m p → Allowed m q →
      ResultProof m (betaCertificate D b x t j l u v w z p q)
  | motive {D E b n p t j r k l d a f x u v w z q y} : m = .paths →
      Allowed m d → Allowed m a → Allowed m f → Allowed m x → Allowed m u →
      Allowed m v → Allowed m w → Allowed m z → Allowed m q → Allowed m y →
      ResultProof m (motiveCertificate D E b n p t j r k l d a f x u v w z q y)
  | returned {D E b n p t j r k l d a f x u v w z q y c} : m = .paths →
      Allowed m d → Allowed m a → Allowed m f → Allowed m x → Allowed m u →
      Allowed m v → Allowed m w → Allowed m z → Allowed m q → Allowed m y → ResultProof m c →
      ResultProof m (returnCertificate D E b n p t j r k l d a f x u v w z q y c)
  | method {g D E b n d B p q} : m = .paths → Allowed m p → ResultProof m q →
      ResultProof m (core (.app (atStart (.lam D (.lam E b)) n) B
        (.app (.app g (.var n)) (.lam D (.lam E b))) d) [p, q])
  | app {A B f x p q} : m = .paths → ResultProof m p → Allowed m q →
      ResultProof m (core (.app A B f x) [p, q])

theorem ResultProof.functions {p} (h : ResultProof .functions p) : Direct p := by
  induction h with
  | same a => exact a
  | lam a b _ ih => exact .lam a b ih
  | beta h => cases h
  | motive h => cases h
  | returned h => cases h
  | method h => cases h
  | app h => cases h

structure Evidence (m : Profile) (Γ : List Expr) (A e : Expr)
    (judges : Profile → List Expr → Expr → Expr → Prop := Checks) where
  formation : Domain m Γ A
  proof : Proof
  typed : judges m Γ e A
  direct : ResultProof m proof

private structure Reduction (m : Profile) (Γ : List Expr) (D E b : Expr)
    (n : Nat) (p : Expr) (l : Level) where
  j : Level
  r : Level
  k : Level
  dom : Proof
  cod : Proof
  inner : Proof
  point : Proof
  specialized : Proof
  universeProof : Proof
  body : Proof
  arg : Proof
  typed : MotiveReduction Γ D E b n p j k l
  direct : Allowed m dom ∧ Allowed m cod ∧ Allowed m inner ∧ Allowed m point ∧
    Allowed m specialized ∧ Allowed m universeProof ∧ Allowed m body ∧ Allowed m arg

/-- Check the common premises once, independently of transport direction. -/
private def checkReduction (s : Scope) (ds : Allowed m s.context)
    (dom inner dep body : Term) (pointPos argPos pos : Nat)
    {p} (u : Inferred m s.types p) (D E b : Expr) (n : Nat) (l : Level) :
    Except Diagnostic (Reduction m s.types D E b n p l) := do
  let mismatch := Diagnostic.mk pos "local term does not have the declared result type"
  let code ← inferLocal s ds dom D
  let ⟨d, hd⟩ ← code.asDomain dom.span.start
  let under := extend s d
  have du : Allowed m under.context := .extend ds d.direct
  let f ← inferLocal under du inner (.lam E b)
  let ⟨cod, localFam⟩ ← familyResult under du f inner.span.start
  let hf ← f.expect (.pi E (.univ l)) mismatch
  let x ← inferVar s ds pointPos n
  let hx ← x.expect D ⟨pointPos, "application argument type mismatch"⟩
  -- Substitution by a variable preserves the source constructors.
  -- Recheck the resolved expressions under the specialized binder.
  let F := E.substTerm [] (.single (.var n))
  let c := b.substTerm [] (TermSubst.single (.var n)).lift
  let specialized ← inferLocal s ds dep F
  let ⟨k, hk⟩ ← specialized.asDomain dep.span.start
  let ext := extend s k
  have de : Allowed m ext.context := .extend ds k.direct
  let v ← inferLocal ext de body c
  let hv ← v.expect (.univ l) mismatch
  let hu ← u.expect F ⟨argPos, "application argument type mismatch"⟩
  return ⟨d.level, cod.level, k.level, d.proof, cod.proof, f.proof, x.proof, k.proof,
    core (.universe l) [ext.context], v.proof, u.proof,
    ⟨hd, hf.down ▸ localFam, hx.down ▸ x.typed, hk, hv.down ▸ v.typed, (show Has s.types p F from hu.down ▸ u.typed)⟩,
    d.direct, cod.direct, f.direct, x.direct, k.direct, .univ de, v.direct, u.direct⟩

/-- Shared typed conversion for a written result and for a method whose
domain is obtained by specializing the actual function type. -/
private def checkMotive (s : Scope) (ds : Allowed m s.context) (enabled : m = .paths)
    (dom inner dep body : Term) (pointPos argPos pos : Nat)
    {e p} (value : Inferred m s.types e) (u : Inferred m s.types p) (D E b : Expr) (n : Nat)
    (a : Domain m s.types (.app (.app (.lam D (.lam E b)) (.var n)) p)) :
    Except Diagnostic (Evidence m s.types (.app (.app (.lam D (.lam E b)) (.var n)) p) e) := do
  let r ← checkReduction s ds dom inner dep body pointPos argPos pos u D E b n a.level
  let c := b.substTerm [] (TermSubst.single (.var n)).lift
  let eq ← value.expect (c.substTerm [] (.single p))
    ⟨pos, "result conversion: motive reduct differs from inferred type"⟩
  have t := r.typed
  let ⟨hd, hc, hf, hx, hk, hv, hb, hu⟩ := r.direct
  return ⟨a, motiveCertificate D E b n p e r.j r.r r.k a.level
      r.dom r.cod r.inner r.point r.specialized r.universeProof r.body r.arg a.proof value.proof,
    Checks.motive enabled t.domain t.family t.point t.specialized t.body t.argument
      (eq.down ▸ value.typed),
    .motive enabled hd hc hf hx hk hv hb hu a.direct value.direct⟩

/-- The declared type has already passed formation. Reconstruct the
β premises from its source terms in their respective contexts. -/
private def checkResult (s : Scope) (ds : Allowed m s.context) (ty : Ty)
    (pos : Nat) {e} (value : Inferred m s.types e) (T : Expr) (a : Domain m s.types T) :
    Except Diagnostic (Evidence m s.types T e) := do
  if h : value.type = T then
    return ⟨a, value.proof, .same (h ▸ value.typed), .same value.direct⟩
  let mismatch := Diagnostic.mk pos "local term does not have the declared result type"
  match ty, hT : T with
  | .app _ (.family _ _ _ domain body _) arg _, .app (.lam D b) x =>
    if enabled : m = .paths then
      let code ← inferLocal s ds domain D
      let ⟨d, hd⟩ ← code.asDomain domain.span.start
      let under := extend s d
      have du : Allowed m under.context := .extend ds d.direct
      let f ← inferLocal under du body b
      let hf ← f.expect (.univ a.level) ⟨body.span.start, "result conversion: expected a type-valued body"⟩
      let u ← inferLocal s ds arg x
      let hu ← u.expect D ⟨arg.span.start, "application argument type mismatch"⟩
      let eq ← value.expect (b.substTerm [] (.single x))
        ⟨pos, "result conversion: beta reduct differs from inferred type"⟩
      let codomain := core (.universe a.level) [under.context]
      return ⟨a, betaCertificate D b x e d.level a.level d.proof codomain f.proof u.proof
          a.proof value.proof,
        hT.symm ▸ Checks.beta enabled hd (hf.down ▸ f.typed)
          (hu.down ▸ u.typed) (eq.down ▸ value.typed),
        .beta enabled d.direct (.univ du) f.direct u.direct a.direct value.direct⟩
    else throw mismatch
  | .app _ (.app _ (.family _ _ _ dom (inner@(.family _ _ _ dep body _)) _) point _) arg _,
      .app (.app (.lam D (.lam E b)) (.var n)) p =>
    if enabled : m = .paths then
      let u ← inferLocal s ds arg p
      let r ← checkMotive s ds enabled dom inner dep body point.span.start arg.span.start pos
        value u D E b n (hT ▸ a)
      return ⟨a, r.proof, hT.symm ▸ r.typed, r.direct⟩
    else throw mismatch
  | _, _ => throw mismatch

private structure Call (m : Profile) (Γ : List Expr) (e : Expr) where
  type : Expr
  proof : Proof
  method : Expr
  origin : MethodAt m Γ method
  typed : Continued m Γ e type
  direct : ResultProof m proof

/-- The function and method each synthesize independently. Recover the
expected domain from the function. Its motive and start must be the
ones actually supplied. Return the actual residual product. -/
private def checkMethod (s : Scope) (ds : Allowed m s.context) (enabled : m = .paths)
    (fn point family dom inner dep body arg : Term) (g D E b d : Expr) (n : Nat)
    (err : Diagnostic) :
    Except Diagnostic (Call m s.types
      (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d)) := do
  let M := Expr.lam D (.lam E b)
  let f ← inferLocal s ds fn (.app (.app g (.var n)) M)
  let value ← inferLocal s ds arg d
  let .pi _ B := f.type | throw err
  let hf ← f.expect (.pi (atStart M n) B) err
  match result : B.substTerm [] (.single d) with
  | .pi A C =>
    let motive ← inferLocal s ds family M
    let x ← inferVar s ds point.span.start n
    let r ← inferRefl s ds enabled point.span.start x
    let first ← applyTo motive family.span.start point.span.start (fun _ => pure x)
    let code ← applyTo first family.span.start point.span.start (fun _ => pure r)
    let ⟨domain, _⟩ ← code.asDomain family.span.start
    let method ← checkMotive s ds enabled dom inner dep body point.span.start point.span.start
      arg.span.start value r D E b n domain
    return ⟨.pi A C, core (.app (atStart M n) B (.app (.app g (.var n)) M) d) [f.proof, method.proof],
      .app (.app (.app g (.var n)) M) d, .checked (hf.down ▸ f.typed) method.typed result,
      .method enabled (.method enabled (hf.down ▸ f.typed) method.typed result),
      .method enabled f.direct method.direct⟩
  | _ => throw err

/-- Locate the first failed application, then continue it with direct
arguments only. Never search for a different method if that check fails. -/
private def continueCall (s : Scope) (ds : Allowed m s.context) (enabled : m = .paths)
    (err : Diagnostic) (tm : Term) (e : Expr) : Except Diagnostic (Call m s.types e) :=
  match tm, e with
  | .app _ u v _, .app f x => do
    match inferLocal s ds u f with
    | .ok _ =>
      match u, hf : f with
      | .app _ (.app _ _ point _) (family@(.family _ _ _ dom
          (inner@(.family _ _ _ dep body _)) _)) _,
          .app (.app g (.var n)) (.lam D (.lam E b)) =>
        let r ← checkMethod s ds enabled u point family dom inner dep body v g D E b x n err
        return hf.symm ▸ r
      | _, _ => throw err
    | .error _ =>
      let fn ← continueCall s ds enabled err u f
      match h : fn.type with
      | .pi A B =>
        let arg ← inferLocal s ds v x
        let eq ← arg.expect A ⟨v.span.start, "application argument type mismatch"⟩
        return ⟨B.substTerm [] (.single x), core (.app A B f x) [fn.proof, arg.proof],
          fn.method, fn.origin, .app (h ▸ fn.typed) (eq.down ▸ arg.typed), .app enabled fn.direct arg.direct⟩
      | _ => throw ⟨u.span.start, "application requires a function"⟩
  | _, _ => throw err
termination_by structural tm

/-- Only a literal identity reduct of the very family and final two
arguments in the continued call can discharge this comparison. -/
private def checkReturn (s : Scope) (ds : Allowed m s.context) (enabled : m = .paths)
    (term : Term) (pos : Nat) (A e : Expr) (a : Domain m s.types A) (call : Call m s.types e) :
    Except Diagnostic (Evidence m s.types A e BodyChecks) := do
  let err := Diagnostic.mk pos "application result differs from the declared type"
  match term, he : e, hA : A with
  | .app _ (.app _ (.app _ (.app _ _ (family@(.family _ _ _ dom
       (inner@(.family _ _ _ dep body _)) _)) _) _ _) point _) arg _,
      .app (.app (.app (.app (.app g (.var start)) (.lam D (.lam E b))) d) (.var n)) p, .id T x y =>
    let M := Expr.lam D (.lam E b)
    if exactCall : call.method = .app (.app (.app g (.var start)) M) d ∧
        E = D.pathBinder (.var start) ∧ call.type = .app (.app M (.var n)) p then
      have h := exactCall.2.2
      let c := b.substTerm [] (TermSubst.single (.var n)).lift
      if reduced : c.substTerm [] (.single p) = .id T x y then
        let motive ← inferLocal s ds family M
        let first ← applyTo motive family.span.start point.span.start
          (fun _ => inferVar s ds point.span.start n)
        let u ← inferLocal s ds arg p
        let code ← applyTo first family.span.start arg.span.start (fun _ => pure u)
        let ⟨raw, _⟩ ← code.asDomain family.span.start
        unless raw.level = a.level do throw err
        let r ← checkReduction s ds dom inner dep body point.span.start arg.span.start pos u D E b n a.level
        let ⟨hd, hc, hf, hx, hk, hv, hb, hu⟩ := r.direct
        return ⟨a, returnCertificate D E b n p e r.j r.r r.k a.level
            r.dom r.cod r.inner r.point r.specialized r.universeProof r.body r.arg raw.proof a.proof call.proof,
          he.symm ▸ hA.symm ▸ BodyChecks.returned enabled (exactCall.1 ▸ call.origin)
            exactCall.2.1 (he ▸ h ▸ call.typed) r.typed reduced,
          .returned enabled hd hc hf hx hk hv hb hu raw.direct a.direct call.direct⟩
      else throw err
    else throw err
  | _, _, _ => throw err

private def checkLeaf (s : Scope) (ds : Allowed m s.context) (result : Ty) (term : Term)
    (A e : Expr) (a : Domain m s.types A) :
    Except Diagnostic (Evidence m s.types A e BodyChecks) := do
  match inferLocal s ds term e with
  | .ok r =>
    let out ← checkResult s ds result term.span.start r A a
    return ⟨a, out.proof, .checked out.typed, out.direct⟩
  | .error err =>
    if enabled : m = .paths then
      let call ← continueCall s ds enabled err term e
      if h : call.type = A then
        return ⟨a, call.proof, .continued enabled (h ▸ call.typed), call.direct⟩
      else checkReturn s ds enabled term result.span.start A e a call
    else throw err

/-- Traverse the two telescopes together, comparing raw scoped domains.
At the leaf, check the inferred type against the original written result. -/
def synthesize (s : Scope) (ds : Allowed m s.context) (result : Ty) (term : Term)
    (bs : List Binding) (ty tm : Expr) : Except Diagnostic (Evidence m s.types ty tm BodyChecks) :=
  match bs, ty, tm with
  | [], A, e => do
    let a ← form s ds result A
    checkLeaf s ds result term A e a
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
