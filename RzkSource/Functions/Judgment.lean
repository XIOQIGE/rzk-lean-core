import RzkSource.Correspondence

/-!
# Explicit local functions

The separate G0.2 function profile uses the G0.1 lexer and J0.1 ordinary
binders. There is a single written level, no schematic prefix and no
imports. Both profiles allow nested products. The paths profile (G0.16) also
admits local type-valued abstraction, identity formation and encoding,
same-universe dependent product and sum codes,
local family decoding, reflexivity and based elimination with a named
local carrier and motive. Result checking permits one typed β step or the two
steps of a local motive applied to a variable and a fixed argument.
A method application can use this comparison and then take further
arguments that synthesize at the exact substituted domains. At the return,
the family applied to the last two arguments may reduce to the written
identity type.
-/

namespace RzkSource.Functions
open RzkCore

inductive Profile where
  | functions
  | paths
  deriving DecidableEq

inductive Term where
  | piCode (left keyword name : Token) (domain body : Term) (right : Token)
  | sigmaCode (left keyword name : Token) (domain body : Term) (right : Token)
  | family (left keyword name : Token) (domain body : Term) (right : Token)
  | based (left keyword carrier : Token) (start : Term) (motive : Token)
      (method endpoint path : Term) (right : Token)
  | idCode (left keyword carrier : Token) (x y : Term) (right : Token)
  | refl (left keyword : Token) (point : Term) (right : Token)
  | ref (name : Token)
  | app (left : Token) (fn arg : Term) (right : Token)
  deriving Repr, DecidableEq

def Term.span : Term → Span
  | .piCode l _ _ _ _ r | .sigmaCode l _ _ _ _ r | .family l _ _ _ _ r => ⟨l.span.start, r.span.stop⟩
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

inductive TermAt : List String → Term → Expr → Prop where
  | piCode {Γ l k name a b r A B} :
      name.text ∉ Γ → TermAt Γ a A → TermAt (name.text :: Γ) b B →
      TermAt Γ (.piCode l k name a b r) (.pi A B)
  | sigmaCode {Γ l k name a b r A B} :
      name.text ∉ Γ → TermAt Γ a A → TermAt (name.text :: Γ) b B →
      TermAt Γ (.sigmaCode l k name a b r) (.sigma A B)
  | family {Γ l k name a b r A B} :
      name.text ∉ Γ → TermAt Γ a A → TermAt (name.text :: Γ) b B →
      TermAt Γ (.family l k name a b r) (.lam A B)
  | based {Γ l k A a C d y p r n c X D Y P} :
      Γ[n]? = some A.text → TermAt Γ a X → Γ[c]? = some C.text →
      TermAt Γ d D → TermAt Γ y Y → TermAt Γ p P →
      TermAt Γ (.based l k A a C d y p r) (.idElim (.var n) X (openMotive c) D Y P)
  | idCode {Γ l k A x y r n X Y} : Γ[n]? = some A.text → TermAt Γ x X → TermAt Γ y Y →
      TermAt Γ (.idCode l k A x y r) (.id (.var n) X Y)
  | refl {Γ l k x r X} : TermAt Γ x X → TermAt Γ (.refl l k x r) (.refl X)
  | var {Γ x i} : Γ[i]? = some x.text → TermAt Γ (.ref x) (.var i)
  | app {Γ l r f x F X} : TermAt Γ f F → TermAt Γ x X → TermAt Γ (.app l f x r) (.app F X)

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
  | piCode {Γ A B l} : Has Γ A (.univ l) → Has (A :: Γ) B (.univ l) →
      Has Γ (.pi A B) (.univ l)
  | sigmaCode {Γ A B l} : Has Γ A (.univ l) → Has (A :: Γ) B (.univ l) →
      Has Γ (.sigma A B) (.univ l)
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
  | piCode _ _ ih _ =>
    cases b with
    | piCode domain _ => exact ih domain
  | sigmaCode _ _ ih _ =>
    cases b with
    | sigmaCode domain _ => exact ih domain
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

/-- The two codes must be in the same universe. Only the second
premise sees the newly bound point. -/
theorem Has.piCode_iff {Γ A B T} :
    Has Γ (.pi A B) T ↔
      ∃ l, Has Γ A (.univ l) ∧ Has (A :: Γ) B (.univ l) ∧ T = .univ l := by
  constructor
  · intro h
    cases h with
    | piCode a b => exact ⟨_, a, b, rfl⟩
  · rintro ⟨_, a, b, rfl⟩
    exact .piCode a b

/-- The two codes must be in the same universe. Only the second
premise sees the newly bound point. -/
theorem Has.sigmaCode_iff {Γ A B T} :
    Has Γ (.sigma A B) T ↔
      ∃ l, Has Γ A (.univ l) ∧ Has (A :: Γ) B (.univ l) ∧ T = .univ l := by
  constructor
  · intro h
    cases h with
    | sigmaCode a b => exact ⟨_, a, b, rfl⟩
  · rintro ⟨_, a, b, rfl⟩
    exact .sigmaCode a b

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
  | sigma {Γ A B l k ls ks} : Forms Γ A l ls → Forms (A :: Γ) B k ks →
      Forms Γ (.sigma A B) (Ordinary.principal l k)
        (ls ++ .max l k :: Ordinary.principal l k :: ks)
  | id {Γ A x y l ls} : Forms Γ A l ls → Has Γ x A → Has Γ y A →
      Forms Γ (.id A x y) l (ls ++ [l])

/-- Decoding a local binder annotation preserves the formation inventory
of the same expression in type position. -/
def codeLevels (A : Expr) (l : Level) : List Level :=
  match A with
  | .pi D C | .sigma D C => codeLevels D l ++ .max l l :: l :: codeLevels C l
  | .id .. => [l, l]
  | _ => [l]

theorem Has.code_formed {Γ A l} (h : Has Γ A (.univ l)) :
    Forms Γ A l (codeLevels A l) := by
  generalize e : Expr.univ l = T at h
  induction h generalizing l with
  | @var _ n B found =>
    cases B <;> simp [Expr.renameTerm] at e
    subst_vars
    exact .var found
  | lam => cases e
  | app f x _ _ => exact Forms.app (e.symm ▸ Has.app f x)
  | piCode _ _ ihA ihB =>
    cases e
    simpa [codeLevels, Ordinary.principal] using Forms.pi (ihA rfl) (ihB rfl)
  | sigmaCode _ _ ihA ihB =>
    cases e
    simpa [codeLevels, Ordinary.principal] using Forms.sigma (ihA rfl) (ihB rfl)
  | idCode found a b _ _ =>
    cases e
    exact Forms.id (.var found) a b
  | based => cases e
  | refl => cases e

/-- Each local binder is annotated by a universe member in the old
scope. Only the terminal body needs to synthesize a universe type. -/
inductive LocalFamily : List Expr → Expr → Expr → Prop where
  | result {Γ b l} : Has Γ b (.univ l) → LocalFamily Γ b (.univ l)
  | binder {Γ A l b B} : Has Γ A (.univ l) → LocalFamily (A :: Γ) b B →
      LocalFamily Γ (.lam A b) (.pi A B)

theorem LocalFamily.binder_iff {Γ A b T} :
    LocalFamily Γ (.lam A b) T ↔
      ∃ l B, Has Γ A (.univ l) ∧ LocalFamily (A :: Γ) b B ∧ T = .pi A B := by
  constructor
  · intro h
    cases h with
    | result h => cases h
    | binder a t => exact ⟨_, _, a, t, rfl⟩
  · rintro ⟨_, _, a, t, rfl⟩
    exact .binder a t

/-- The domain obtained after supplying a two-binder family and its start. -/
def atStart (M : Expr) (n : Nat) : Expr := .app (.app M (.var n)) (.refl (.var n))

/-- Synthesis (`Has`) stays exact. Only the final result under the
declaration binders or the method of the final application may be
checked against the expansion of its type.
All premises above the β steps are syntax-directed. -/
inductive Checks (m : Profile) : List Expr → Expr → Expr → Prop where
  | same {Γ t T} : Has Γ t T → Checks m Γ t T
  | lam {Γ A t B} : Checks m (A :: Γ) t B → Checks m Γ (.lam A t) (.pi A B)
  | beta {Γ D b x t j l} : m = .paths →
      Has Γ D (.univ j) → Has (D :: Γ) b (.univ l) → Has Γ x D →
      Has Γ t (b.substTerm [] (.single x)) →
      Checks m Γ t (.app (.lam D b) x)
  | motive {Γ D E b n p t j k l} : m = .paths →
      Has Γ D (.univ j) → LocalFamily (D :: Γ) (.lam E b) (.pi E (.univ l)) →
      Has Γ (.var n) D →
      Has Γ (E.substTerm [] (.single (.var n))) (.univ k) →
      Has (E.substTerm [] (.single (.var n)) :: Γ)
        (b.substTerm [] (TermSubst.single (.var n)).lift) (.univ l) →
      Has Γ p (E.substTerm [] (.single (.var n))) →
      Has Γ t ((b.substTerm [] (TermSubst.single (.var n)).lift).substTerm [] (.single p)) →
      Checks m Γ t (.app (.app (.lam D (.lam E b)) (.var n)) p)
  | method {Γ g n D E b d B A C} : m = .paths →
      Has Γ (.app (.app g (.var n)) (.lam D (.lam E b)))
        (.pi (atStart (.lam D (.lam E b)) n) B) →
      Checks m Γ d (atStart (.lam D (.lam E b)) n) →
      B.substTerm [] (.single d) = .pi A C →
      Checks m Γ (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d) (.pi A C)

theorem Checks.functions {Γ t T} (h : Checks .functions Γ t T) : Has Γ t T := by
  induction h with
  | same a => exact a
  | lam _ ih => exact .lam ih
  | beta h => cases h
  | motive h => cases h
  | method h => cases h

/-- At a redex, either the exact type already works or substitution
must yield the inferred type. No other result conversion is admissible. -/
theorem Checks.redex_iff {Γ D b x t} :
    Checks .paths Γ t (.app (.lam D b) x) ↔
      Has Γ t (.app (.lam D b) x) ∨
        (∃ j l, Has Γ D (.univ j) ∧ Has (D :: Γ) b (.univ l) ∧ Has Γ x D ∧
          Has Γ t (b.substTerm [] (.single x))) := by
  constructor
  · intro h
    cases h with
    | same a => exact .inl a
    | beta _ a f u v => exact .inr ⟨_, _, a, f, u, v⟩
  · rintro (h | ⟨_, _, a, f, u, v⟩)
    · exact .same h
    · exact .beta rfl a f u v

/-- For a two-binder motive at a variable, compare against the precise
capture-avoiding substitution, with the second argument kept fixed. -/
theorem Checks.motive_iff {Γ D E b n p t} :
    Checks .paths Γ t (.app (.app (.lam D (.lam E b)) (.var n)) p) ↔
      Has Γ t (.app (.app (.lam D (.lam E b)) (.var n)) p) ∨
      (∃ j k l, Has Γ D (.univ j) ∧ LocalFamily (D :: Γ) (.lam E b) (.pi E (.univ l)) ∧
        Has Γ (.var n) D ∧ Has Γ (E.substTerm [] (.single (.var n))) (.univ k) ∧
        Has (E.substTerm [] (.single (.var n)) :: Γ)
          (b.substTerm [] (TermSubst.single (.var n)).lift) (.univ l) ∧
        Has Γ p (E.substTerm [] (.single (.var n))) ∧
        Has Γ t ((b.substTerm [] (TermSubst.single (.var n)).lift).substTerm [] (.single p))) := by
  constructor
  · intro h
    cases h with
    | same a => exact .inl a
    | motive _ d f x u v w y => exact .inr ⟨_, _, _, d, f, x, u, v, w, y⟩
  · rintro (h | ⟨_, _, _, d, f, x, u, v, w, y⟩)
    · exact .same h
    · exact .motive rfl d f x u v w y

/-- The method can use the two-binder comparison exactly at the actual
domain. There is no conversion of the remaining product. -/
theorem Checks.method_iff {Γ g n D E b d A C} :
    Checks .paths Γ (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d) (.pi A C) ↔
      Has Γ (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d) (.pi A C) ∨
      (∃ B, Has Γ (.app (.app g (.var n)) (.lam D (.lam E b)))
          (.pi (atStart (.lam D (.lam E b)) n) B) ∧
        Checks .paths Γ d (atStart (.lam D (.lam E b)) n) ∧
        B.substTerm [] (.single d) = .pi A C) := by
  constructor
  · intro h
    cases h with
    | same a => exact .inl a
    | method _ f t eq => exact .inr ⟨_, f, t, eq⟩
  · rintro (h | ⟨_, f, t, eq⟩)
    · exact .same h
    · exact .method rfl f t eq

/-- Start at a checked method with a residual product. All later
arguments synthesize directly. This relation has no conversion rule. -/
inductive Continued (m : Profile) (Γ : List Expr) : Expr → Expr → Prop where
  | method {g n D E b d A C} : m = .paths →
      Checks m Γ (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d) (.pi A C) →
      Continued m Γ (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d) (.pi A C)
  | app {A B f x} : Continued m Γ f (.pi A B) → Has Γ x A →
      Continued m Γ (.app f x) (B.substTerm [] (.single x))

/-- Continuing an exact application cannot change its inferred type. -/
theorem Continued.compatible {m Γ t A B} (h : Continued m Γ t A) (b : Has Γ t B) :
    A = B := by
  induction h generalizing B with
  | method _ checked =>
    cases checked with
    | same a => exact a.unique b
    | method _ f _ eq =>
      cases b with
      | app g _ =>
        obtain ⟨_, rfl⟩ := Expr.pi.inj (f.unique g)
        exact eq.symm
  | app _ _ ih =>
    cases b with
    | app g _ =>
      obtain ⟨_, rfl⟩ := Expr.pi.inj (ih g)
      rfl

/-- Identify the very application whose method was checked, even if
more than one family occurs in the complete call. -/
inductive MethodAt (m : Profile) (Γ : List Expr) : Expr → Prop where
  | checked {g n D E b d B A C} :
      Has Γ (.app (.app g (.var n)) (.lam D (.lam E b)))
        (.pi (atStart (.lam D (.lam E b)) n) B) →
      Checks m Γ d (atStart (.lam D (.lam E b)) n) →
      B.substTerm [] (.single d) = .pi A C →
      MethodAt m Γ (.app (.app (.app g (.var n)) (.lam D (.lam E b))) d)

/-- The two substitutions used at the return of a continued call.
Keep the open family and its specialization checked independently. -/
structure MotiveReduction (Γ : List Expr) (D E b : Expr) (n : Nat) (p : Expr)
    (j k l : Level) : Prop where
  domain : Has Γ D (.univ j)
  family : LocalFamily (D :: Γ) (.lam E b) (.pi E (.univ l))
  point : Has Γ (.var n) D
  specialized : Has Γ (E.substTerm [] (.single (.var n))) (.univ k)
  body : Has (E.substTerm [] (.single (.var n)) :: Γ)
    (b.substTerm [] (TermSubst.single (.var n)).lift) (.univ l)
  argument : Has Γ p (E.substTerm [] (.single (.var n)))

/-- Preserve the original result and method comparisons independently
of continuing a call under the outer declaration lambdas. -/
inductive BodyChecks (m : Profile) : List Expr → Expr → Expr → Prop where
  | checked {Γ t A} : Checks m Γ t A → BodyChecks m Γ t A
  | continued {Γ t A} : m = .paths → Continued m Γ t A → BodyChecks m Γ t A
  | returned {Γ g a D E b d n p j k l A x y} : m = .paths →
      MethodAt m Γ (.app (.app (.app g (.var a)) (.lam D (.lam E b))) d) →
      E = D.pathBinder (.var a) →
      Continued m Γ (.app (.app (.app (.app (.app g (.var a)) (.lam D (.lam E b))) d) (.var n)) p)
        (.app (.app (.lam D (.lam E b)) (.var n)) p) →
      MotiveReduction Γ D E b n p j k l →
      (b.substTerm [] (TermSubst.single (.var n)).lift).substTerm [] (.single p) = .id A x y →
      BodyChecks m Γ (.app (.app (.app (.app (.app g (.var a)) (.lam D (.lam E b))) d) (.var n)) p) (.id A x y)
  | lam {Γ A t B} : BodyChecks m (A :: Γ) t B → BodyChecks m Γ (.lam A t) (.pi A B)

theorem BodyChecks.functions {Γ t T} (h : BodyChecks .functions Γ t T) : Has Γ t T := by
  induction h with
  | checked c => exact c.functions
  | continued h => cases h
  | returned h => cases h
  | lam _ ih => exact .lam ih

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
  | sigma _ _ ihA ihB =>
    cases b with
    | sigma a b =>
      obtain ⟨rfl, rfl⟩ := ihA a
      obtain ⟨rfl, rfl⟩ := ihB b
      exact ⟨rfl, rfl⟩
  | id _ _ _ ih =>
    cases b with
    | id h _ _ =>
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- The inventory of the encoded product is determined even if the
declared result of its enclosing definition is just a universe. -/
theorem Has.piCode_inventory {Γ A B l j levels}
    (code : Has Γ (.pi A B) (.univ l)) (formed : Forms Γ (.pi A B) j levels) :
    j = l ∧ levels = codeLevels A l ++ .max l l :: l :: codeLevels B l := by
  simpa only [codeLevels] using formed.unique code.code_formed

/-- The inventory of the encoded sum is determined even if the
declared result of its enclosing definition is just a universe. -/
theorem Has.sigmaCode_inventory {Γ A B l j levels}
    (code : Has Γ (.sigma A B) (.univ l)) (formed : Forms Γ (.sigma A B) j levels) :
    j = l ∧ levels = codeLevels A l ++ .max l l :: l :: codeLevels B l := by
  simpa only [codeLevels] using formed.unique code.code_formed

end RzkSource.Functions
