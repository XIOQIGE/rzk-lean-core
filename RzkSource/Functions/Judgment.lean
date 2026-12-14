import RzkSource.Correspondence

/-!
# Explicit local functions

The separate G0.2 function profile uses the G0.1 lexer and J0.1 ordinary
binders. There is a single written level, no schematic prefix and no
imports. Both profiles allow nested products. The paths profile (G0.7) also
admits identity formation and encoding, local family decoding, reflexivity and
based elimination with a named local carrier and motive.
-/

namespace RzkSource.Functions
open RzkCore

inductive Profile where
  | functions
  | paths
  deriving DecidableEq

inductive Term where
  | based (left keyword carrier : Token) (start : Term) (motive : Token)
      (method endpoint path : Term) (right : Token)
  | idCode (left keyword carrier : Token) (x y : Term) (right : Token)
  | refl (left keyword : Token) (point : Term) (right : Token)
  | ref (name : Token)
  | app (left : Token) (fn arg : Term) (right : Token)
  deriving Repr, DecidableEq

def Term.span : Term → Span
  | .based l _ _ _ _ _ _ _ r => ⟨l.span.start, r.span.stop⟩
  | .idCode l _ _ _ _ r => ⟨l.span.start, r.span.stop⟩
  | .refl l _ _ r => ⟨l.span.start, r.span.stop⟩
  | .ref x => x.span
  | .app l _ _ r => ⟨l.span.start, r.span.stop⟩

inductive Ty where
  | app (left : Token) (fn arg : Term) (right : Token)
  | ref (name : Token)
  | univ (keyword level : Token)
  | pi (keyword name : Token) (domain family : Ty)
  | id (left keyword : Token) (carrier : Ty) (x y : Term) (right : Token)
  deriving Repr, DecidableEq

def Ty.span : Ty → Span
  | .app l _ _ r => ⟨l.span.start, r.span.stop⟩
  | .ref x => x.span
  | .univ u l => ⟨u.span.start, l.span.stop⟩
  | .pi k _ _ B => ⟨k.span.start, B.span.stop⟩
  | .id l _ _ _ _ r => ⟨l.span.start, r.span.stop⟩

structure Binding where
  name : Token
  annotation : Ty
  span : Span
  deriving Repr, DecidableEq

structure Definition where
  name : Token
  level : Token
  domains : List Binding
  result : Ty
  binders : List Binding
  term : Term
  typeSpan : Span
  bodySpan : Span
  span : Span
  deriving Repr, DecidableEq

/-- The endpoint is introduced first, then the path from the fixed start.
The motive variable shifts past both of these binders. -/
def openMotive (c : Nat) : Expr :=
  .app (.app (.var (c + 2)) (.var 1)) (.var 0)

inductive TermAt (Γ : List String) : Term → Expr → Prop where
  | based {l k A a C d y p r n c X D Y P} :
      Γ[n]? = some A.text → TermAt Γ a X → Γ[c]? = some C.text →
      TermAt Γ d D → TermAt Γ y Y → TermAt Γ p P →
      TermAt Γ (.based l k A a C d y p r) (.idElim (.var n) X (openMotive c) D Y P)
  | idCode {l k A x y r n X Y} : Γ[n]? = some A.text → TermAt Γ x X → TermAt Γ y Y →
      TermAt Γ (.idCode l k A x y r) (.id (.var n) X Y)
  | refl {l k x r X} : TermAt Γ x X → TermAt Γ (.refl l k x r) (.refl X)
  | var {x i} : Γ[i]? = some x.text → TermAt Γ (.ref x) (.var i)
  | app {l r f x F X} : TermAt Γ f F → TermAt Γ x X → TermAt Γ (.app l f x r) (.app F X)

/-- Resolve the family in the extended context. The name in a nested
product is local to that family. -/
inductive TypeAt (l : String) : List String → Ty → Expr → Prop where
  | app {Γ left right f x F X} : TermAt Γ f F → TermAt Γ x X →
      TypeAt l Γ (.app left f x right) (.app F X)
  | var {Γ x i} : Γ[i]? = some x.text → TypeAt l Γ (.ref x) (.var i)
  | univ {Γ u x} : x.text = l → TypeAt l Γ (.univ u x) (.univ (.var 0))
  | pi {Γ k x a b A B} : x.text ∉ Γ → TypeAt l Γ a A → TypeAt l (x.text :: Γ) b B →
      TypeAt l Γ (.pi k x a b) (.pi A B)
  | id {Γ left k a x y right A X Y} : TypeAt l Γ a A → TermAt Γ x X → TermAt Γ y Y →
      TypeAt l Γ (.id left k a x y right) (.id A X Y)

inductive ScopeAt (l : String) (bind : Expr → Expr → Expr)
    (leaf : List String → Expr → Prop) : List String → List Binding → Expr → Prop where
  | result {Γ t} : leaf Γ t → ScopeAt l bind leaf Γ [] t
  | binder {Γ b bs A t} : b.name.text ∉ Γ → TypeAt l Γ b.annotation A →
      ScopeAt l bind leaf (b.name.text :: Γ) bs t → ScopeAt l bind leaf Γ (b :: bs) (bind A t)

structure Resolved (d : Definition) (c : Claim) : Prop where
  arity : d.domains.length = d.binders.length
  type : ScopeAt d.level.text .pi (fun Γ => TypeAt d.level.text Γ d.result) [] d.domains c.type
  body : ScopeAt d.level.text .lam (fun Γ => TermAt Γ d.term) [] d.binders c.body

/-- Newest entry first. Each argument is checked after substitution of
all preceding arguments. No conversion or implicit insertion. -/
inductive Has : List Expr → Expr → Expr → Prop where
  | var {Γ n A} : Γ[n]? = some A → Has Γ (.var n) (A.renameTerm (· + (n + 1)))
  | lam {Γ A t B} : Has (A :: Γ) t B → Has Γ (.lam A t) (.pi A B)
  | app {Γ f x A B} : Has Γ f (.pi A B) → Has Γ x A →
      Has Γ (.app f x) (B.substTerm [] (.single x))
  | based {Γ n l a c k d y p} :
      Γ[n]? = some (.univ l) → Has Γ a (.var n) →
      Has Γ (.var c) (.pi (.var n) (.pi ((Expr.var n).pathBinder a) (.univ k))) →
      Has Γ d (.app (.app (.var c) a) (.refl a)) →
      Has Γ y (.var n) → Has Γ p (.id (.var n) a y) →
      Has Γ (.idElim (.var n) a (openMotive c) d y p) (.app (.app (.var c) y) p)
  | idCode {Γ n l x y} : Γ[n]? = some (.univ l) → Has Γ x (.var n) → Has Γ y (.var n) →
      Has Γ (.id (.var n) x y) (.univ l)
  | refl {Γ x n l} : Has Γ x (.var n) → Γ[n]? = some (.univ l) →
      Has Γ (.refl x) (.id (.var n) x x)

/-- No expected result can change an earlier application's domain. -/
theorem Has.unique {Γ e A B} (a : Has Γ e A) (b : Has Γ e B) : A = B := by
  induction a generalizing B with
  | var ha =>
    cases b with
    | var hb =>
      rw [ha] at hb
      cases Option.some.inj hb
      rfl
  | based => cases b; rfl
  | idCode found _ _ _ _ =>
    cases b with
    | idCode other _ _ =>
      rw [found] at other
      cases Option.some.inj other
      rfl
  | refl _ _ ih =>
    cases b with
    | refl point _ => rw [ih point]
  | lam _ ih =>
    cases b with
    | lam body => rw [ih body]
  | app _ _ ih _ =>
    cases b with
    | app fn _ =>
      obtain ⟨_, e⟩ := Expr.pi.inj (ih fn)
      rw [e]

/-- A local identity code has exactly the universe of its carrier.
Both endpoints must inhabit that same carrier before encoding. -/
theorem Has.idCode_iff {Γ n x y T} :
    Has Γ (.id (.var n) x y) T ↔
      ∃ l, Γ[n]? = some (.univ l) ∧ Has Γ x (.var n) ∧ Has Γ y (.var n) ∧ T = .univ l := by
  constructor
  · intro h
    cases h with
    | idCode A a b => exact ⟨_, A, a, b, rfl⟩
  · rintro ⟨_, A, a, b, rfl⟩
    exact .idCode A a b

/-- The kernel instantiates the very same open family for the method
and for the conclusion. -/
theorem openMotive_subst (c : Nat) (y p : Expr) :
    (openMotive c).substTerm [] (.forPath y p) = .app (.app (.var c) y) p := rfl

/-- Recover the source premises, independently of the emitted certificate.
In particular the method and conclusion use the same motive index. -/
theorem Has.based_iff {Γ n a c d y p T} :
    Has Γ (.idElim (.var n) a (openMotive c) d y p) T ↔
      ∃ l k, Γ[n]? = some (.univ l) ∧ Has Γ a (.var n) ∧
        Has Γ (.var c) (.pi (.var n) (.pi ((Expr.var n).pathBinder a) (.univ k))) ∧
        Has Γ d (.app (.app (.var c) a) (.refl a)) ∧
        Has Γ y (.var n) ∧ Has Γ p (.id (.var n) a y) ∧
        T = .app (.app (.var c) y) p := by
  constructor
  · intro h
    cases h with
    | based A x C m z q => exact ⟨_, _, A, x, C, m, z, q, rfl⟩
  · rintro ⟨_, _, A, x, C, m, z, q, rfl⟩
    exact .based A x C m z q

/-- The inferred identity repeats the actual point, at the carrier
inferred from that point alone. -/
theorem Has.refl_iff {Γ x T} :
    Has Γ (.refl x) T ↔ ∃ n l, Has Γ x (.var n) ∧ Γ[n]? = some (.univ l) ∧
      T = .id (.var n) x x := by
  constructor
  · intro h
    cases h with
    | refl a b => exact ⟨_, _, a, b, rfl⟩
  · rintro ⟨_, _, a, b, rfl⟩
    exact .refl a b

/-- The domain inventory precedes the maximum and the principal output.
For atomic domains this agrees with the G0.1 telescope order. -/
inductive Forms : List Expr → Expr → Level → List Level → Prop where
  | app {Γ f x l} : Has Γ (.app f x) (.univ l) → Forms Γ (.app f x) l [l]
  | univ {Γ l} : Forms Γ (.univ l) (.succ l) [.succ l]
  | var {Γ n l} : Γ[n]? = some (.univ l) → Forms Γ (.var n) l [l]
  | pi {Γ A B l k ls ks} : Forms Γ A l ls → Forms (A :: Γ) B k ks →
      Forms Γ (.pi A B) (Ordinary.principal l k)
        (ls ++ .max l k :: Ordinary.principal l k :: ks)
  | id {Γ A x y l ls} : Forms Γ A l ls → Has Γ x A → Has Γ y A →
      Forms Γ (.id A x y) l (ls ++ [l])

/-- The entire applied term must synthesize the universe used to
decode it. A partially applied function is insufficient. -/
theorem Forms.app_iff {Γ f x l ls} :
    Forms Γ (.app f x) l ls ↔ Has Γ (.app f x) (.univ l) ∧ ls = [l] := by
  constructor
  · intro h
    cases h with
    | app h => exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact .app h

/-- The raw type fixes the structural output and the whole inventory. -/
theorem Forms.unique {Γ A l k ls ks} (a : Forms Γ A l ls) (b : Forms Γ A k ks) :
    l = k ∧ ls = ks := by
  induction a generalizing k ks with
  | app ha =>
    cases b with
    | app hb =>
      cases Expr.univ.inj (ha.unique hb)
      exact ⟨rfl, rfl⟩
  | univ => cases b; exact ⟨rfl, rfl⟩
  | var ha =>
    cases b with
    | var hb =>
      rw [ha] at hb
      cases Expr.univ.inj (Option.some.inj hb)
      exact ⟨rfl, rfl⟩
  | pi _ _ ihA ihB =>
    cases b with
    | pi a b =>
      obtain ⟨rfl, rfl⟩ := ihA a
      obtain ⟨rfl, rfl⟩ := ihB b
      exact ⟨rfl, rfl⟩
  | id _ _ _ ih =>
    cases b with
    | id h _ _ =>
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

end RzkSource.Functions
