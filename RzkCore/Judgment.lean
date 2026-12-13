import RzkCore.ProductComparison
import RzkCore.UniverseBounds

/-!
# Declarative Judgments & Certifying Checker Contract

The trusted fragment checks contexts, universe formation, variables,
ordinary dependent functions and sums, and guarded shape functions at a fixed
level valuation and stack height. Cumulativity raises the classifier of
a type or a universe-valued term.
-/

namespace RzkCore

/-- Judgment forms of Stratified Rzk Core. -/
inductive Judgment where
  | isContext (ctx : Context)
  | isType (ctx : Context) (A : Expr) (l : Level)
  | hasType (ctx : Context) (t A : Expr)
  /-- A primitive comparison in the initial computational fragment. -/
  | convType (ctx : Context) (A B : Expr)
  | convTerm (ctx : Context) (t u A : Expr)
  /-- The typed closure of invariant comparison. -/
  | typeEq (ctx : Context) (A B : Expr) (level : Level)
  | termEq (ctx : Context) (t u A : Expr)
  /-- Proof-relevant coercive subtyping `ctx ⊢ A ≤_c B` (CCTT interface). -/
  | subType (ctx : Context) (A B c : Expr)
  deriving Repr, DecidableEq

/-- The scoped level variables, a fixed valuation, and finite stack height of a derivation. -/
structure UniverseLimits where
  arity : Nat
  valuation : Nat → Nat
  height : Nat

/-- A level expression denotes an available classifier. -/
def UniverseLimits.Allows (limits : UniverseLimits) (l : Level) : Prop :=
  l.WellScoped limits.arity ∧ l.eval limits.valuation < limits.height

/-- The principal level of a type in the initial universe fragment. A variable is a type
at level `l` when its declaration has the universe annotation `U_l`. -/
inductive PrincipalLevel (Γ : TyCtx) : Expr → Level → Prop where
  | univ (l : Level) : PrincipalLevel Γ (.univ l) (.succ l)
  | var {i : Nat} {l : Level} :
      Γ[i]? = some (.id, .univ l) → PrincipalLevel Γ (.var i) l

/-- A type can use its principal classifier or a higher classifier within the stack. -/
def UniverseType (limits : UniverseLimits) (Γ : TyCtx) (A : Expr) (l : Level) : Prop :=
  ∃ k, PrincipalLevel Γ A k ∧ limits.Allows k ∧ limits.Allows l ∧
    k.eval limits.valuation ≤ l.eval limits.valuation

/-- A principal classifier supplies a type at its own level. -/
theorem PrincipalLevel.universeType {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l : Level}
    (h : PrincipalLevel Γ A l) (hl : limits.Allows l) : UniverseType limits Γ A l :=
  ⟨l, h, hl, hl, Nat.le_refl _⟩

/-- Cumulativity retains the principal classifier and checks the new classifier's bound. -/
theorem UniverseType.lift {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l j : Level}
    (h : UniverseType limits Γ A l) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) : UniverseType limits Γ A j := by
  obtain ⟨k, hk, hbound, _, hkl⟩ := h
  exact ⟨k, hk, hbound, hj, Nat.le_trans hkl hle⟩

/-- Each telescope annotation must be a type over its older entries. The initial fragment
admits ordinary binders. Modal binders require their own lock and typing rules. -/
inductive CheckedTelescope (limits : UniverseLimits) : TyCtx → Prop where
  | nil : CheckedTelescope limits []
  | cons {Γ : TyCtx} {A : Expr} {l : Level} :
      CheckedTelescope limits Γ → UniverseType limits Γ A l → CheckedTelescope limits ((.id, A) :: Γ)

/-- Enter a shape binder and assume its guard. Old topes and ordinary
annotations are weakened along the new cube variable. -/
def Context.withCubeGuard (ctx : Context) (J : Cube) (guard : Tope) : Context :=
  let extended := ctx.substCube (CubeSubst.weaken J ctx.cubes)
  { extended with topes := guard :: extended.topes }

/-- Assume an ambient face without adjoining a cube variable. -/
def Context.withFace (ctx : Context) (φ : Tope) : Context :=
  { ctx with topes := φ :: ctx.topes }

/-- Add a variable whose annotation is scoped over the older telescope. -/
def Context.withTerm (ctx : Context) (A : Expr) : Context :=
  { ctx with types := (.id, A) :: ctx.types }

/-- Instantiate the newest ordinary variable, retaining the older indices. -/
def TermSubst.single (arg : Expr) : TermSubst
  | 0 => arg
  | i + 1 => .var i

/-- The path annotation in the context extended by the endpoint. -/
def Expr.pathBinder (A a : Expr) : Expr :=
  .id (A.renameTerm Nat.succ) (a.renameTerm Nat.succ) (.var 0)

def Context.withPath (ctx : Context) (A a : Expr) : Context :=
  (ctx.withTerm A).withTerm (A.pathBinder a)

/-- Instantiate a motive's endpoint and path, retaining its ambient context. -/
def TermSubst.forPath (y p : Expr) : TermSubst
  | 0 => p
  | 1 => y
  | i + 2 => .var i

theorem TermSubst.single_scoped {Ξ : CubeCtx} {n : Nat} {a : Expr}
    (hs : a.checkScope Ξ n = true) : (TermSubst.single a).Scoped Ξ (n + 1) n := by
  intro i hi
  cases i with
  | zero => exact hs
  | succ i => exact decide_eq_true (Nat.lt_of_succ_lt_succ hi)

/-- Heads used by unchanged-term conversion. Both substitutions preserve
these outer constructors. A variable could turn into a bare universe, so
variable and universe targets still require the explicit cast rule. -/
def Expr.transportTarget : Expr → Bool
  | .fst .. | .snd .. | .app .. | .pi .. | .sigma .. | .id ..
  | .shapePi .. | .restrict .. | .unitType => true
  | _ => false

theorem Expr.transportTarget_substTerm {A : Expr} (h : A.transportTarget = true)
    (Ξ : CubeCtx) (τ : TermSubst) : (A.substTerm Ξ τ).transportTarget = true := by
  cases A <;> first | rfl | contradiction

theorem Expr.transportTarget_substCube {A : Expr} (h : A.transportTarget = true)
    {Ξ Ξ'} (σ : CubeSubst Ξ' Ξ) : (A.substCube σ).transportTarget = true := by
  cases A <;> first | rfl | contradiction

/-- Bounded judgments in the initial universe fragment, with the existing subtyping forms. -/
inductive Derivable (limits : UniverseLimits) : Judgment → Prop where
  | boundedContext {ctx : Context} :
      ctx.topes.all (Tope.checkScope ctx.cubes) = true →
      CheckedTelescope limits ctx.types →
      Derivable limits (.isContext ctx)
  | extendContext {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isContext ctx) →
      Derivable limits (.isType ctx A l) →
      A.checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.isContext (ctx.withTerm A))
  | typeForm {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isContext ctx) → UniverseType limits ctx.types A l →
      Derivable limits (.isType ctx A l)
  | universeMember {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isContext ctx) → UniverseType limits ctx.types A l →
      Derivable limits (.hasType ctx A (.univ l))
  | typeLift {ctx : Context} {A : Expr} {l j : Level} :
      Derivable limits (.isType ctx A l) →
      limits.Allows j → l.eval limits.valuation ≤ j.eval limits.valuation →
      Derivable limits (.isType ctx A j)
  | typeOfMember {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.hasType ctx A (.univ l)) →
      limits.Allows l →
      Derivable limits (.isType ctx A l)
  | memberOfType {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType ctx A (.univ l))
  /-- Cumulativity of the classifier of a term, including a term produced by shape application. -/
  | memberLift {ctx : Context} {t : Expr} {l j : Level} :
      Derivable limits (.hasType ctx t (.univ l)) →
      limits.Allows j → l.eval limits.valuation ≤ j.eval limits.valuation →
      Derivable limits (.hasType ctx t (.univ j))
  /-- Move the annotation from the variable's older prefix into the full telescope. -/
  | var {ctx : Context} {i : Nat} {A : Expr} :
      Derivable limits (.isContext ctx) → ctx.types[i]? = some (.id, A) →
      Derivable limits (.hasType ctx (.var i) (A.renameTerm (fun j => j + (i + 1))))
  /-- Ordinary dependent function formation uses the maximum of the domain and family levels. -/
  | piForm {ctx : Context} {A B : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      limits.Allows (.max l k) →
      Derivable limits (.isType ctx (.pi A B) (.max l k))
  | piLam {ctx : Context} {A B body : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.hasType (ctx.withTerm A) body B) →
      Derivable limits (.hasType ctx (.lam A body) (.pi A B))
  | piApp {ctx : Context} {A B f arg : Expr} :
      Derivable limits (.hasType ctx f (.pi A B)) →
      Derivable limits (.hasType ctx arg A) →
      Derivable limits (.hasType ctx (.app f arg) (B.substTerm ctx.cubes (TermSubst.single arg)))
  | typeRefl {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      A.checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.convType ctx A A)
  | termRefl {ctx : Context} {t A : Expr} :
      Derivable limits (.hasType ctx t A) →
      Derivable limits (.convTerm ctx t t A)
  | piCongr {ctx : Context} {A A' B B' : Expr} {l k i : Level} :
      Derivable limits (.isType ctx A i) →
      Derivable limits (.isType ctx (.pi A B) l) →
      Derivable limits (.isType ctx (.pi A' B') k) →
      Derivable limits (.convType ctx A A') →
      Derivable limits (.convType (ctx.withTerm A) B B') →
      Derivable limits (.convType ctx (.pi A B) (.pi A' B'))
  | piBeta {ctx : Context} {A B body arg : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.hasType (ctx.withTerm A) body B) →
      Derivable limits (.hasType ctx arg A) →
      arg.checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.convTerm ctx (.app (.lam A body) arg)
        (body.substTerm ctx.cubes (TermSubst.single arg))
        (B.substTerm ctx.cubes (TermSubst.single arg)))
  | sigmaForm {ctx : Context} {A B : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      limits.Allows (.max l k) →
      Derivable limits (.isType ctx (.sigma A B) (.max l k))
  | sigmaPair {ctx : Context} {A B a b : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.hasType ctx b (B.substTerm ctx.cubes (TermSubst.single a))) →
      Derivable limits (.hasType ctx (.pair a b) (.sigma A B))
  | sigmaFst {ctx : Context} {A B p : Expr} :
      Derivable limits (.hasType ctx p (.sigma A B)) →
      Derivable limits (.hasType ctx (.fst p) A)
  | sigmaSnd {ctx : Context} {A B p : Expr} :
      Derivable limits (.hasType ctx p (.sigma A B)) →
      Derivable limits (.hasType ctx (.snd p) (B.substTerm ctx.cubes (TermSubst.single (.fst p))))
  | sigmaFstBeta {ctx : Context} {A B a b : Expr} :
      Derivable limits (.hasType ctx (.pair a b) (.sigma A B)) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.convTerm ctx (.fst (.pair a b)) a A)
  /-- A formed family respects a typed equality of its replacement terms. -/
  | familyCongr {ctx : Context} {A B a b : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.hasType ctx b A) →
      Derivable limits (.convTerm ctx a b A) →
      B.checkScope ctx.cubes (ctx.types.length + 1) = true →
      a.checkScope ctx.cubes ctx.types.length = true →
      b.checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.convType ctx (B.substTerm ctx.cubes (TermSubst.single a))
        (B.substTerm ctx.cubes (TermSubst.single b)))
  /-- Convert a pair's second component along the first projection's computation. -/
  | sigmaSndConvert {ctx : Context} {B a b : Expr} {k : Level} :
      Derivable limits (.hasType ctx b (B.substTerm ctx.cubes (TermSubst.single a))) →
      Derivable limits (.isType ctx (B.substTerm ctx.cubes (TermSubst.single (.fst (.pair a b)))) k) →
      Derivable limits (.convType ctx (B.substTerm ctx.cubes (TermSubst.single (.fst (.pair a b))))
        (B.substTerm ctx.cubes (TermSubst.single a))) →
      Derivable limits (.hasType ctx b (B.substTerm ctx.cubes (TermSubst.single (.fst (.pair a b)))))
  | sigmaSndBeta {ctx : Context} {A B a b : Expr} :
      Derivable limits (.hasType ctx (.pair a b) (.sigma A B)) →
      Derivable limits (.hasType ctx b (B.substTerm ctx.cubes (TermSubst.single (.fst (.pair a b))))) →
      Derivable limits (.convTerm ctx (.snd (.pair a b)) b
        (B.substTerm ctx.cubes (TermSubst.single (.fst (.pair a b)))))
  /-- A shape function has the level of its family on the guarded cube. -/
  | shapeForm {ctx : Context} {J : Cube} {guard : Tope} {A : Expr} {l : Level} :
      Derivable limits (.isContext ctx) →
      Derivable limits (.isType (ctx.withCubeGuard J guard) A l) →
      Derivable limits (.isType ctx (.shapePi J guard A) l)
  | shapeLam {ctx : Context} {J : Cube} {guard : Tope} {A body : Expr} {l : Level} :
      Derivable limits (.isContext ctx) →
      Derivable limits (.isType (ctx.withCubeGuard J guard) A l) →
      Derivable limits (.hasType (ctx.withCubeGuard J guard) body A) →
      Derivable limits (.hasType ctx (.shapeLam J guard body) (.shapePi J guard A))
  /-- Application needs a point of the cube and a proof of its instantiated guard. -/
  | shapeApp {ctx : Context} {J : Cube} {guard : Tope} {A f : Expr} {arg : CubeTerm}
      (sorted : CubeTyping ctx.cubes arg J) :
      Derivable limits (.hasType ctx f (.shapePi J guard A)) →
      TopeEntails ctx.cubes ctx.topes (guard.subst (CubeSubst.single sorted)) →
      Derivable limits (.hasType ctx (.shapeApp f arg) (A.substCube (CubeSubst.single sorted)))
  /-- Shape computation uses the same guard and substituted type as application. -/
  | shapeBeta {ctx : Context} {J : Cube} {guard : Tope} {A body : Expr} {l : Level} {arg : CubeTerm}
      (sorted : CubeTyping ctx.cubes arg J) :
      Derivable limits (.isContext ctx) →
      Derivable limits (.isType (ctx.withCubeGuard J guard) A l) →
      Derivable limits (.hasType (ctx.withCubeGuard J guard) body A) →
      TopeEntails ctx.cubes ctx.topes (guard.subst (CubeSubst.single sorted)) →
      Derivable limits (.convTerm ctx (.shapeApp (.shapeLam J guard body) arg)
        (body.substCube (CubeSubst.single sorted)) (A.substCube (CubeSubst.single sorted)))
  | subRefl {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.subType ctx A A (.lam A (.var 0)))
  | restrictForget {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.subType ctx (.restrict A φ a) A (.lam (.restrict A φ a) (.var 0)))
  /-- A restriction has the classifier of its underlying type. -/
  | restrictForm {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType (ctx.withFace φ) a A) →
      Derivable limits (.isType ctx (.restrict A φ a) l)
  /-- A section agrees with the boundary in the context assuming the face. -/
  | restrictIntro {ctx : Context} {A a t : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.hasType ctx t A) →
      Derivable limits (.convTerm (ctx.withFace φ) t a A) →
      Derivable limits (.hasType ctx t (.restrict A φ a))
  /-- Explicit application checks the coercion witness and the target type. -/
  | coerceApp {ctx : Context} {A B c t : Expr} {l : Level} :
      Derivable limits (.subType ctx A B c) →
      Derivable limits (.isType ctx B l) →
      Derivable limits (.hasType ctx t A) →
      Derivable limits (.hasType ctx (.coerce c B t) B)
  /-- Forgetting a restricted element at a face exposes its boundary. -/
  | restrictBoundary {ctx : Context} {A a t : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType (ctx.withFace φ) a A) →
      Derivable limits (.hasType ctx t (.restrict A φ a)) →
      TopeEntails ctx.cubes ctx.topes φ →
      Derivable limits (.convTerm ctx
        (.coerce (.lam (.restrict A φ a) (.var 0)) A t) a A)
  | unitForm {ctx : Context} :
      Derivable limits (.isContext ctx) →
      limits.Allows .zero →
      Derivable limits (.isType ctx .unitType .zero)
  | unitIntro {ctx : Context} :
      Derivable limits (.isContext ctx) →
      limits.Allows .zero →
      Derivable limits (.hasType ctx .unit .unitType)
  /-- A typed ordinary Unit expression computes to its canonical inhabitant. -/
  | unitEta {ctx : Context} {t : Expr} :
      Derivable limits (.hasType ctx t .unitType) →
      Derivable limits (.convTerm ctx t .unit .unitType)
  /-- Empty-face elimination checks the expected type in the local context. -/
  | recBot {ctx : Context} {A : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      TopeEntails ctx.cubes ctx.topes .bot →
      Derivable limits (.hasType ctx .recBot A)
  /-- Two typed sections agree on an empty domain. -/
  | termEqOfBot {ctx : Context} {A a b : Expr} :
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.hasType ctx b A) →
      TopeEntails ctx.cubes ctx.topes .bot →
      Derivable limits (.convTerm ctx a b A)
  /-- Check a common result type, the two local branches and their overlap. -/
  | recOr {ctx : Context} {A a b : Expr} {φ ψ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType (ctx.withFace φ) a A) →
      Derivable limits (.hasType (ctx.withFace ψ) b A) →
      Derivable limits (.convTerm ((ctx.withFace φ).withFace ψ) a b A) →
      TopeEntails ctx.cubes ctx.topes (.disj φ ψ) →
      Derivable limits (.hasType ctx (.recOr φ a ψ b) A)
  | recOrBetaLeft {ctx : Context} {A a b : Expr} {φ ψ : Tope} :
      Derivable limits (.hasType ctx (.recOr φ a ψ b) A) →
      Derivable limits (.hasType (ctx.withFace φ) a A) →
      TopeEntails ctx.cubes ctx.topes φ →
      Derivable limits (.convTerm ctx (.recOr φ a ψ b) a A)
  | recOrBetaRight {ctx : Context} {A a b : Expr} {φ ψ : Tope} :
      Derivable limits (.hasType ctx (.recOr φ a ψ b) A) →
      Derivable limits (.hasType (ctx.withFace ψ) b A) →
      TopeEntails ctx.cubes ctx.topes ψ →
      Derivable limits (.convTerm ctx (.recOr φ a ψ b) b A)
  | idForm {ctx : Context} {A a y : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.hasType ctx y A) →
      Derivable limits (.isType ctx (.id A a y) l)
  | idRefl {ctx : Context} {A a : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.hasType ctx (.refl a) (.id A a a))
  /-- The motive has its own permitted classifier, independent of the domain. -/
  | idElim {ctx : Context} {A a B d y p : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.isType (ctx.withTerm A) (A.pathBinder a) l) →
      Derivable limits (.isType (ctx.withPath A a) B k) →
      Derivable limits (.hasType ctx d (B.substTerm ctx.cubes (TermSubst.forPath a (.refl a)))) →
      Derivable limits (.hasType ctx y A) →
      Derivable limits (.hasType ctx p (.id A a y)) →
      Derivable limits (.hasType ctx (.idElim A a B d y p) (B.substTerm ctx.cubes (TermSubst.forPath y p)))
  | idBeta {ctx : Context} {A a B d : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.isType (ctx.withTerm A) (A.pathBinder a) l) →
      Derivable limits (.isType (ctx.withPath A a) B k) →
      Derivable limits (.hasType ctx d (B.substTerm ctx.cubes (TermSubst.forPath a (.refl a)))) →
      Derivable limits (.convTerm ctx (.idElim A a B d a (.refl a)) d
        (B.substTerm ctx.cubes (TermSubst.forPath a (.refl a))))


  | typeEqStep {ctx : Context} {A B : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) → Derivable limits (.isType ctx B l) →
      Derivable limits (.convType ctx A B) → Derivable limits (.typeEq ctx A B l)
  | termEqStep {ctx : Context} {a b A : Expr} :
      Derivable limits (.hasType ctx a A) → Derivable limits (.hasType ctx b A) →
      Derivable limits (.convTerm ctx a b A) → Derivable limits (.termEq ctx a b A)
  | typeSymm {ctx : Context} {A B : Expr} {l : Level} :
      Derivable limits (.typeEq ctx A B l) → Derivable limits (.typeEq ctx B A l)
  | typeTrans {ctx : Context} {A B C : Expr} {l : Level} :
      Derivable limits (.typeEq ctx A B l) → Derivable limits (.typeEq ctx B C l) →
      Derivable limits (.typeEq ctx A C l)
  | termSymm {ctx : Context} {a b A : Expr} :
      Derivable limits (.termEq ctx a b A) → Derivable limits (.termEq ctx b a A)
  | termTrans {ctx : Context} {a b c A : Expr} :
      Derivable limits (.termEq ctx a b A) → Derivable limits (.termEq ctx b c A) →
      Derivable limits (.termEq ctx a c A)
  /-- Equality of codes compares two formed types at a common classifier. -/
  | codeCongr {ctx : Context} {A B : Expr} {l : Level} :
      Derivable limits (.isType ctx A l) → Derivable limits (.isType ctx B l) →
      Derivable limits (.termEq ctx A B (.univ l)) →
      A.checkScope ctx.cubes ctx.types.length = true →
      B.checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.typeEq ctx A B l)
  | typeEqCodes {ctx : Context} {A B : Expr} {l : Level} :
      Derivable limits (.typeEq ctx A B l) →
      Derivable limits (.termEq ctx A B (.univ l))
  | typeEqLift {ctx : Context} {A B : Expr} {l k : Level} :
      Derivable limits (.typeEq ctx A B l) → limits.Allows k →
      l.eval limits.valuation ≤ k.eval limits.valuation →
      Derivable limits (.typeEq ctx A B k)
  | piTypeCongr {ctx : Context} {A A' B B' : Expr} {l k m : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType ctx (.pi A B) m) →
      Derivable limits (.isType ctx (.pi A' B') m) →
      Derivable limits (.typeEq ctx A A' l) →
      Derivable limits (.typeEq (ctx.withTerm A) B B' k) →
      Derivable limits (.typeEq ctx (.pi A B) (.pi A' B') m)
  | sigmaCongr {ctx : Context} {A A' B B' : Expr} {l k m : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType ctx (.sigma A B) m) →
      Derivable limits (.isType ctx (.sigma A' B') m) →
      Derivable limits (.typeEq ctx A A' l) →
      Derivable limits (.typeEq (ctx.withTerm A) B B' k) →
      Derivable limits (.typeEq ctx (.sigma A B) (.sigma A' B') m)
  /-- A family respects invariant equality of its ordinary argument. -/
  | familyTypeCongr {ctx : Context} {A B a b : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.termEq ctx a b A) →
      B.checkScope ctx.cubes (ctx.types.length + 1) = true →
      a.checkScope ctx.cubes ctx.types.length = true →
      b.checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.typeEq ctx (B.substTerm ctx.cubes (TermSubst.single a))
        (B.substTerm ctx.cubes (TermSubst.single b)) k)
  | shapeCongr {ctx : Context} {J : Cube} {φ : Tope} {A B : Expr} {l : Level} :
      Derivable limits (.isType ctx (.shapePi J φ A) l) →
      Derivable limits (.isType ctx (.shapePi J φ B) l) →
      Derivable limits (.typeEq (ctx.withCubeGuard J φ) A B l) →
      Derivable limits (.typeEq ctx (.shapePi J φ A) (.shapePi J φ B) l)
  | idCongr {ctx : Context} {A B a a' b b' : Expr} {l : Level} :
      Derivable limits (.isType ctx (.id A a b) l) →
      Derivable limits (.isType ctx (.id B a' b') l) →
      Derivable limits (.typeEq ctx A B l) →
      Derivable limits (.termEq ctx a a' A) →
      Derivable limits (.termEq ctx b b' A) →
      (.id A a b : Expr).checkScope ctx.cubes ctx.types.length = true →
      (.id B a' b' : Expr).checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.typeEq ctx (.id A a b) (.id B a' b') l)
  /-- Compare reflexivity at the left identity type. Any change of
  endpoints in the right typing needs its own invariant conversion. -/
  | reflCongr {ctx : Context} {A a b : Expr} :
      Derivable limits (.hasType ctx (.refl a) (.id A a a)) →
      Derivable limits (.hasType ctx (.refl b) (.id A a a)) →
      Derivable limits (.termEq ctx a b A) →
      Derivable limits (.termEq ctx (.refl a) (.refl b) (.id A a a))
  /-- The carrier, base and two-binder motive are fixed. The method is
  compared at reflexivity. Both paths and both eliminations must type at
  their respective left fibers before comparing their values. -/
  | idElimCongr {ctx : Context} {A a B d d' y y' p p' : Expr} :
      Derivable limits (.hasType ctx (.idElim A a B d y p)
        (B.substTerm ctx.cubes (.forPath y p))) →
      Derivable limits (.hasType ctx (.idElim A a B d' y' p')
        (B.substTerm ctx.cubes (.forPath y p))) →
      Derivable limits (.termEq ctx d d' (B.substTerm ctx.cubes (.forPath a (.refl a)))) →
      Derivable limits (.termEq ctx y y' A) →
      Derivable limits (.termEq ctx p p' (.id A a y)) →
      Derivable limits (.termEq ctx (.idElim A a B d y p) (.idElim A a B d' y' p')
        (B.substTerm ctx.cubes (.forPath y p)))
  | restrictCongr {ctx : Context} {A B a b : Expr} {φ ψ : Tope} {l : Level} :
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.isType ctx (.restrict B ψ b) l) →
      Derivable limits (.typeEq ctx A B l) →
      Derivable limits (.termEq ((ctx.withFace φ).withFace ψ) a b A) →
      TopeEntails ctx.cubes (ctx.withFace φ).topes ψ →
      TopeEntails ctx.cubes (ctx.withFace ψ).topes φ →
      (.restrict A φ a : Expr).checkScope ctx.cubes ctx.types.length = true →
      (.restrict B ψ b : Expr).checkScope ctx.cubes ctx.types.length = true →
      Derivable limits (.typeEq ctx (.restrict A φ a) (.restrict B ψ b) l)
  | lamCongr {ctx : Context} {A B a b : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.termEq (ctx.withTerm A) a b B) →
      Derivable limits (.termEq ctx (.lam A a) (.lam A b) (.pi A B))
  /-- Each pair is typed in its own fibers. Compare the second components
  at the fiber of the left first component. -/
  | pairCongr {ctx : Context} {A B a a' b b' : Expr} :
      Derivable limits (.hasType ctx (.pair a b) (.sigma A B)) →
      Derivable limits (.hasType ctx (.pair a' b') (.sigma A B)) →
      Derivable limits (.termEq ctx a a' A) →
      Derivable limits (.termEq ctx b b' (B.substTerm ctx.cubes (.single a))) →
      Derivable limits (.termEq ctx (.pair a b) (.pair a' b') (.sigma A B))
  | fstCongr {ctx : Context} {A B p q : Expr} :
      Derivable limits (.termEq ctx p q (.sigma A B)) →
      Derivable limits (.termEq ctx (.fst p) (.fst q) A)
  /-- Compare second projections in the left fiber. The unchanged right
  projection needs identical fibers or invariant transport. -/
  | sndCongr {ctx : Context} {A B p q : Expr} {l : Level} :
      Derivable limits (.termEq ctx p q (.sigma A B)) →
      Derivable limits (.typeEq ctx (B.substTerm ctx.cubes (.single (.fst q)))
        (B.substTerm ctx.cubes (.single (.fst p))) l) →
      (B.substTerm ctx.cubes (.single (.fst q)) = B.substTerm ctx.cubes (.single (.fst p)) ∨
        (B.substTerm ctx.cubes (.single (.fst p))).transportTarget = true) →
      Derivable limits (.termEq ctx (.snd p) (.snd q)
        (B.substTerm ctx.cubes (.single (.fst p))))
  /-- Compare applications in the left fiber. The right application is
  unchanged, so it must already inhabit that fiber or admit invariant
  transport into it. -/
  | appCongrAt {ctx : Context} {A B f g a b : Expr} {l : Level} :
      Derivable limits (.termEq ctx f g (.pi A B)) →
      Derivable limits (.termEq ctx a b A) →
      Derivable limits (.typeEq ctx (B.substTerm ctx.cubes (.single b))
        (B.substTerm ctx.cubes (.single a)) l) →
      (B.substTerm ctx.cubes (.single b) = B.substTerm ctx.cubes (.single a) ∨
        (B.substTerm ctx.cubes (.single a)).transportTarget = true) →
      Derivable limits (.termEq ctx (.app f a) (.app g b)
        (B.substTerm ctx.cubes (.single a)))
  | appCongr {ctx : Context} {A B f g a : Expr} :
      Derivable limits (.termEq ctx f g (.pi A B)) →
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.termEq ctx (.app f a) (.app g a)
        (B.substTerm ctx.cubes (TermSubst.single a)))
  /-- Typed ordinary sum η. The second projection inhabits the family
  at the first projection of the very same term. -/
  | sigmaEta {ctx : Context} {A B p : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.hasType ctx p (.sigma A B)) →
      Derivable limits (.termEq ctx (.pair (.fst p) (.snd p)) p (.sigma A B))
  /-- Judgmental comparison at the generic member of a dependent function's domain.
  An identity proof or pointwise homotopy cannot supply this premise. -/
  | piEta {ctx : Context} {A B f g : Expr} {l k : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType (ctx.withTerm A) B k) →
      Derivable limits (.hasType ctx f (.pi A B)) →
      Derivable limits (.hasType ctx g (.pi A B)) →
      Derivable limits (.termEq (ctx.withTerm A) f.atTermVar g.atTermVar B) →
      Derivable limits (.termEq ctx f g (.pi A B))
  /-- Compare in the entire guarded extension. The family and both applications
  are in the extended cube context, even when the guard has no global point. -/
  | shapeEta {ctx : Context} {J : Cube} {φ : Tope} {A f g : Expr} {l : Level} :
      Derivable limits (.isType (ctx.withCubeGuard J φ) A l) →
      Derivable limits (.hasType ctx f (.shapePi J φ A)) →
      Derivable limits (.hasType ctx g (.shapePi J φ A)) →
      Derivable limits (.termEq (ctx.withCubeGuard J φ)
        (f.atCubeVar J ctx.cubes) (g.atCubeVar J ctx.cubes) A) →
      Derivable limits (.termEq ctx f g (.shapePi J φ A))
  /-- Equal guarded functions agree at a common sorted point satisfying their guard. -/
  | shapeAppCongr {ctx : Context} {J : Cube} {guard : Tope} {A f g : Expr} {arg : CubeTerm}
      (sorted : CubeTyping ctx.cubes arg J) :
      Derivable limits (.termEq ctx f g (.shapePi J guard A)) →
      TopeEntails ctx.cubes ctx.topes (guard.subst (CubeSubst.single sorted)) →
      Derivable limits (.termEq ctx (.shapeApp f arg) (.shapeApp g arg)
        (A.substCube (CubeSubst.single sorted)))
  /-- Apply one guarded function at locally equal points. Without a conversion
  the fibers must coincide literally. Otherwise the right application is
  transported unchanged into the permitted left fiber at the given level.
  The recursive premise exposes the conversion to derivation induction. -/
  | shapeAppCongrAt {ctx : Context} {J : Cube} {φ : Tope} {A f : Expr} {r t : CubeTerm}
      (left : CubeTyping ctx.cubes r J) (right : CubeTyping ctx.cubes t J)
      (level : Option Level) :
      φ.checkScope (J :: ctx.cubes) = true →
      Derivable limits (.hasType ctx f (.shapePi J φ A)) →
      TopeEntails ctx.cubes ctx.topes (φ.subst (.single left)) →
      TopeEntails ctx.cubes ctx.topes (φ.subst (.single right)) →
      TopeEntails ctx.cubes ctx.topes (.eq r t) →
      (match level with
       | none => A.substCube (.single right) = A.substCube (.single left)
       | some _ => (A.substCube (.single left)).transportTarget = true) →
      (∀ l, level = some l → Derivable limits (.typeEq ctx
        (A.substCube (.single right)) (A.substCube (.single left)) l)) →
      Derivable limits (.termEq ctx (.shapeApp f r) (.shapeApp f t)
        (A.substCube (.single left)))
  /-- Canonical forgetting respects equality in the same restriction. -/
  | forgetCongr {ctx : Context} {A a t u : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.termEq ctx t u (.restrict A φ a)) →
      Derivable limits (.termEq ctx
        (.coerce (.lam (.restrict A φ a) (.var 0)) A t)
        (.coerce (.lam (.restrict A φ a) (.var 0)) A u) A)
  /-- A section already typed in the ambient type is unchanged by forgetting. -/
  | forgetIntro {ctx : Context} {A a t : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.hasType ctx t (.restrict A φ a)) →
      Derivable limits (.hasType ctx t A) →
      Derivable limits (.termEq ctx (.coerce (.lam (.restrict A φ a) (.var 0)) A t) t A)
  /-- Forgetting detects equality between two members of this very restriction. -/
  | restrictExt {ctx : Context} {A a t u : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.hasType ctx t (.restrict A φ a)) →
      Derivable limits (.hasType ctx u (.restrict A φ a)) →
      Derivable limits (.termEq ctx
        (.coerce (.lam (.restrict A φ a) (.var 0)) A t)
        (.coerce (.lam (.restrict A φ a) (.var 0)) A u) A) →
      Derivable limits (.termEq ctx t u (.restrict A φ a))
  | castCongr {ctx : Context} {A B a b : Expr} {l : Level} :
      Derivable limits (.typeEq ctx A B l) → Derivable limits (.termEq ctx a b A) →
      Derivable limits (.termEq ctx
        (.coerce (.lam A (.var 0)) B a) (.coerce (.lam A (.var 0)) B b) B)
  /-- A covered equality has a common ambient type and two local comparisons. -/
  | termCover {ctx : Context} {A a b : Expr} {φ ψ : Tope} :
      Derivable limits (.hasType ctx a A) → Derivable limits (.hasType ctx b A) →
      Derivable limits (.termEq (ctx.withFace φ) a b A) →
      Derivable limits (.termEq (ctx.withFace ψ) a b A) →
      TopeEntails ctx.cubes ctx.topes (.disj φ ψ) →
      Derivable limits (.termEq ctx a b A)
  /-- Invariant conversion permits an explicit identity coercion at a common classifier. -/
  | subConv {ctx : Context} {A B : Expr} {l : Level} :
      Derivable limits (.typeEq ctx A B l) →
      Derivable limits (.subType ctx A B (.lam A (.var 0)))
  /-- Preserve the submitted term when the two types are invariantly equal
  at a common classifier and the target head is stable under substitution. -/
  | transport {ctx : Context} {a A B : Expr} {l : Level} :
      Derivable limits (.hasType ctx a A) →
      Derivable limits (.typeEq ctx A B l) →
      B.transportTarget = true →
      Derivable limits (.hasType ctx a B)
  | restrictIntroEq {ctx : Context} {A a t : Expr} {φ : Tope} {l : Level} :
      Derivable limits (.isType ctx (.restrict A φ a) l) →
      Derivable limits (.hasType ctx t A) →
      Derivable limits (.termEq (ctx.withFace φ) t a A) →
      Derivable limits (.hasType ctx t (.restrict A φ a))
  | recOrEq {ctx : Context} {A a b : Expr} {φ ψ : Tope} {l : Level} :
      Derivable limits (.isType ctx A l) →
      Derivable limits (.hasType (ctx.withFace φ) a A) →
      Derivable limits (.hasType (ctx.withFace ψ) b A) →
      Derivable limits (.termEq ((ctx.withFace φ).withFace ψ) a b A) →
      TopeEntails ctx.cubes ctx.topes (.disj φ ψ) →
      Derivable limits (.hasType ctx (.recOr φ a ψ b) A)

/-- Cube sorts are intrinsically scoped. The judgment checks the topes and the telescope. -/
abbrev CheckedContext (limits : UniverseLimits) (ctx : Context) : Prop :=
  Derivable limits (.isContext ctx)

/-- Form `U_l` at the successor classifier in a checked context. -/
theorem Derivable.univForm {limits : UniverseLimits} {ctx : Context} {l : Level}
    (hctx : CheckedContext limits ctx) (h : limits.Allows (.succ l)) :
    Derivable limits (.isType ctx (.univ l) (.succ l)) :=
  .typeForm hctx ((PrincipalLevel.univ l).universeType h)

/-- Formation is stable under raising the result classifier. -/
theorem Derivable.liftType {limits : UniverseLimits} {ctx : Context} {A : Expr} {l j : Level}
    (h : Derivable limits (.isType ctx A l)) (hj : limits.Allows j)
    (hle : l.eval limits.valuation ≤ j.eval limits.valuation) :
    Derivable limits (.isType ctx A j) :=
  .typeLift h hj hle

/-- Contract for a certifying checker targeting `Derivable`. -/
structure CertifyingChecker (limits : UniverseLimits) (Cert : Type) where
  verify : Judgment → Cert → Bool
  sound : ∀ {j : Judgment} {c : Cert}, verify j c = true → Derivable limits j

end RzkCore
