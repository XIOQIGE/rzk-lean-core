import RzkCore.C1.Entails
import RzkCore.C1.Substitution

/-!
# Declarative C1 judgments in one directed root block

Common specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`. The rules use the prefix and open
premise convention of structural §§1–4. With no locks, all local guards apply
within a single block. Its extension types can use ordinary dependent
variables in the body, ordered patches and observer.

The fragment includes unit, the directed signature, universe formation,
quotation and decoding at each natural level, explicit lifts with both
round trips, dependent products with annotated abstraction, application
and beta, dependent sums with pairing,
projections and typed beta, homogeneous identity with reflexivity, based
elimination and reflexive computation, and directed extensions. Congruence
covers the line term, family type, a single insertion into a fixed family,
and ordinary application at a shared product annotation. Decoding congruence
keeps the code equality at the same universe.
Hub #1666 supplies the initial set of rules for explicit replay in
#1667. A `Checked` judgment pairs an open derivation with validity of its
ambient block. Executable verification and model interpretation are separate
obligations under #705 and #710.

The wider rule set tracked under #1590 still needs congruence for products, sums,
identity, lifts, extensions and their terms (including entailed equal tuples),
modal formation and box/open, and the equations for the missing constructors.
Flat and locked contexts and block maps, general functionality of equal
substitutions, context conversion and specified coercions (structural §§6–7)
are further work.
-/

namespace RzkCore.C1

instance : GuardAction Tope where
  subst := Tope.subst
  subst_id := Tope.subst_id
  subst_comp := Tope.subst_comp

namespace Judgment

abbrev root (k n : Nat) : Scope .directed := .root (.directed k) n

abbrev TypeAt (k n level : Nat) := Ty IntervalExpr Tope (root k n) level
abbrev Term (k n : Nat) := Tm IntervalExpr Tope (root k n)
abbrev Label (k n arity level : Nat) := Extension IntervalExpr Tope (root k n) arity level
abbrev PatchList (k n : Nat) := Patches IntervalExpr Tope (root k n)
abbrev Mark (k n : Nat) := Tag IntervalExpr Tope (root k n)
abbrev RawMap (k n l m : Nat) := Substitution Tope (root k n) (root l m)

section

variable {k n l m arity level : Nat}

/-- Use a shape tuple and retain every ordinary variable. -/
def shapeMap (σ : ShapeTuple l k) (n : Nat) : RawMap k n l n :=
  .root σ (fun i => Tm.var (scope := root l n) i)

private def telescopeShapes (σ : ShapeTuple l k) : {n : Nat} →
    Telescope IntervalExpr Tope (root k 0) n → Telescope IntervalExpr Tope (root l 0) n
  | _, .nil => .nil
  | _, .snoc earlier A => .snoc (telescopeShapes σ earlier) (A.subst (shapeMap σ _))

/-- A scoped directed root. Each declaration is written in its actual term prefix. -/
structure Block (k n : Nat) where
  guard : Tope k
  telescope : Telescope IntervalExpr Tope (root k 0) n

namespace Block

def empty (φ : Tope k) : Block k 0 := ⟨φ, .nil⟩

def snoc (Γ : Block k n) (A : TypeAt k n level) : Block k (n + 1) :=
  ⟨Γ.guard, Γ.telescope.snoc A⟩

def restrict (Γ : Block k n) (face : Tope k) : Block k n :=
  ⟨.and Γ.guard face, Γ.telescope⟩

def onShapes (Γ : Block k n) (σ : ShapeTuple l k) (φ : Tope l) : Block l n :=
  ⟨φ, telescopeShapes σ Γ.telescope⟩

def domain (Γ : Block k n) (arity : Nat) (ψ : Tope (k + arity)) : Block (k + arity) n :=
  Γ.onShapes (ShapeTuple.weaken k arity) (.and (Γ.guard.subst (ShapeTuple.weaken k arity)) ψ)

def toContext (Γ : Block k n) : Context IntervalExpr Tope (root k n) :=
  .root (.directed Γ.guard) Γ.telescope

def lookup (Γ : Block k n) (i : Fin n) : Declaration IntervalExpr Tope (root k n) :=
  Γ.toContext.lookup i

end Block

/-- Guard validity is independent of term images. -/
def Guarded (Γ : Block k n) (Δ : Block l m) (s : RawMap k n l m) : Prop :=
  Δ.guard.Entails (Γ.guard.subst s.shapeTuple)

/-- Ordered selection. Two equal formulas in a list can have distinct positions. -/
inductive PatchAt : {a : Scope .directed} →
    Patches IntervalExpr Tope a → Nat → Tope a.coords → Tm IntervalExpr Tope a → Prop
  | first : PatchAt (.cons face value rest) 0 face value
  | next : PatchAt rest i face value → PatchAt (.cons head term rest) (i + 1) face value

def instanceType (B : TypeAt (k + arity) n level) (tuple : ShapeTuple k arity) :
    TypeAt k n level :=
  B.subst (Substitution.insertShapes (scope := root k n) arity tuple)

def instanceTerm (value : Term (k + arity) n) (tuple : ShapeTuple k arity) : Term k n :=
  value.subst (Substitution.insertShapes (scope := root k n) arity tuple)

def observation (observer : Term k (n + 1)) (value : Term k n) : Term k n :=
  observer.subst (Substitution.single value)

/-- The path declaration over the fresh endpoint, with the base data weakened. -/
def pathBinder (A : TypeAt k n level) (a : Term k n) : TypeAt k (n + 1) level :=
  let weaken := Substitution.weakenTerm (root k n)
  .identity (A.subst weaken) (a.subst weaken) (.var (Fin.last n))

/-- Insert the endpoint while retaining the path variable, then insert the path. -/
def instantiateMotive (N : TypeAt k (n + 2) level) (b e : Term k n) : TypeAt k n level :=
  (N.subst (Substitution.single b).bind).subst (Substitution.single e)

def observationAt (observer : Term (k + arity) (n + 1)) (tuple : ShapeTuple k arity)
    (value : Term k n) : Term k n :=
  observation
    (observer.subst (Substitution.insertShapes (scope := root k (n + 1)) arity
      (by change ShapeTuple k arity; exact tuple)))
    value

/-- Pointwise shape equality under the guard, tested on whole chains. -/
def ShapeEqual (φ : Tope k) (a b : IntervalExpr k) : Prop :=
  φ.Entails (.le a b) ∧ φ.Entails (.le b a)

end

mutual

/-- Open formation. A validity proof for the ambient block is supplied at the public boundary. -/
inductive Form : {k n level : Nat} → Block k n → TypeAt k n level → Prop
  | unit : Form Γ .unit
  | marked : Form Γ .marked
  | universe : Form Γ (.universe u)
  | el : HasType Γ code (.universe level) → Form Γ (.el level code)
  | lift {A : TypeAt k n level} : Form Γ A → Form Γ (.lift A)
  | family : HasType Γ t .marked → Form Γ (.family t)
  | pi {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel} :
      Form Γ A → Form (Γ.snoc A) B → Form Γ (.pi (.mk A B))
  | sigma {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel} :
      Form Γ A → Form (Γ.snoc A) B → Form Γ (.sigma (.mk A B))
  | identity {A : TypeAt k n level} :
      Form Γ A → HasType Γ a A → HasType Γ b A → Form Γ (.identity A a b)
  | extension {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} :
      Form (Γ.domain arity ψ) B →
      (∀ {i face value}, PatchAt patches i face value →
        HasType ((Γ.domain arity ψ).restrict face) value B) →
      (∀ {i j face other value right}, i < j →
        PatchAt patches i face value → PatchAt patches j other right →
        TermEq (((Γ.domain arity ψ).restrict face).restrict other) value right B) →
      MarkForm (Γ.domain arity ψ) B tag →
      Form Γ (.extension (.mk arity ψ B patches tag))

/-- Each rule carries a smaller formation proof for the result. -/
inductive HasType : {k n level : Nat} → Block k n → Term k n → TypeAt k n level → Prop
  | var (i : Fin n) {Γ : Block k n} :
      Form Γ (Γ.lookup i).type → HasType Γ (.var i) (Γ.lookup i).type
  | star : Form Γ .unit → HasType Γ .star .unit
  | line : Form Γ .marked → HasType Γ (.line r) .marked
  | quote {A : TypeAt k n level} : Form Γ A → Form Γ (.universe level) →
      HasType Γ (.quote A) (.universe level)
  | up {A : TypeAt k n level} : Form Γ (.lift A) → HasType Γ t A →
      HasType Γ (.up A t) (.lift A)
  | down {A : TypeAt k n level} : Form Γ A → HasType Γ t (.lift A) →
      HasType Γ (.down A t) A
  | lam {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {body : Term k (n + 1)} :
      Form Γ (.pi (.mk A B)) → HasType (Γ.snoc A) body B →
      HasType Γ (.lam (.mk A B) body) (.pi (.mk A B))
  | app {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {f a : Term k n} :
      Form Γ (.pi (.mk A B)) → HasType Γ f (.pi (.mk A B)) → HasType Γ a A →
      Form Γ (B.subst (Substitution.single a)) →
      HasType Γ (.app (.mk A B) f a) (B.subst (Substitution.single a))
  | pair {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {a v : Term k n} :
      Form Γ (.sigma (.mk A B)) → HasType Γ a A →
      HasType Γ v (B.subst (Substitution.single a)) →
      HasType Γ (.pair (.mk A B) a v) (.sigma (.mk A B))
  | fst {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {p : Term k n} :
      Form Γ A → HasType Γ p (.sigma (.mk A B)) →
      HasType Γ (.fst (.mk A B) p) A
  | snd {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {p : Term k n} :
      HasType Γ p (.sigma (.mk A B)) →
      Form Γ (B.subst (Substitution.single (.fst (.mk A B) p))) →
      HasType Γ (.snd (.mk A B) p) (B.subst (Substitution.single (.fst (.mk A B) p)))
  | abs {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} {body} :
      Form Γ (.extension (.mk arity ψ B patches tag)) →
      HasType (Γ.domain arity ψ) body B →
      (∀ {i face value}, PatchAt patches i face value →
        TermEq ((Γ.domain arity ψ).restrict face) body value B) →
      MarkIntro Γ ψ tag body →
      HasType Γ (.abs (.mk arity ψ B patches tag) body) (.extension (.mk arity ψ B patches tag))
  | eval {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {s : Term k n} {tuple : ShapeTuple k arity} :
      Form Γ (.extension (.mk arity ψ B patches tag)) →
      HasType Γ s (.extension (.mk arity ψ B patches tag)) →
      Γ.guard.Entails (ψ.subst tuple.insert) →
      Form Γ (instanceType B tuple) →
      HasType Γ (.eval (.mk arity ψ B patches tag) s tuple) (instanceType B tuple)
  | convert : HasType Γ t A → TypeEq Γ A B → Form Γ B → HasType Γ t B
  | identityRefl {A : TypeAt k n level} :
      Form Γ (.identity A a a) → HasType Γ (.refl A a) (.identity A a a)
  | j {Γ : Block k n} {A : TypeAt k n carrierLevel} {N : TypeAt k (n + 2) motiveLevel}
      {a d b e : Term k n} :
      HasType Γ a A → Form (Γ.snoc A) (pathBinder A a) →
      Form ((Γ.snoc A).snoc (pathBinder A a)) N →
      HasType Γ d (instantiateMotive N a (.refl A a)) → HasType Γ b A →
      HasType Γ e (.identity A a b) → Form Γ (instantiateMotive N b e) →
      HasType Γ (.j A a N d b e) (instantiateMotive N b e)

/-- Both types are formed at the same indexed level. -/
inductive TypeEq : {k n level : Nat} → Block k n → TypeAt k n level → TypeAt k n level → Prop
  | refl : Form Γ A → TypeEq Γ A A
  | symm : Form Γ B → Form Γ A → TypeEq Γ A B → TypeEq Γ B A
  | trans : Form Γ A → Form Γ C → TypeEq Γ A B → TypeEq Γ B C → TypeEq Γ A C
  | family : Form Γ (.family t) → Form Γ (.family u) → TermEq Γ t u .marked →
      TypeEq Γ (.family t) (.family u)
  /-- One-entry functionality over the identical base map (structural §6).
  The family and its binder are shared literally, and both instances form. -/
  | singleInsertion {Γ : Block k n} {A : TypeAt k n domainLevel}
      {B : TypeAt k (n + 1) bodyLevel} {a b : Term k n} :
      Form Γ A → Form (Γ.snoc A) B → TermEq Γ a b A →
      Form Γ (B.subst (Substitution.single a)) → Form Γ (B.subst (Substitution.single b)) →
      TypeEq Γ (B.subst (Substitution.single a)) (B.subst (Substitution.single b))
  | elQuote {A : TypeAt k n level} : Form Γ (.el level (.quote A)) → Form Γ A →
      TypeEq Γ (.el level (.quote A)) A
  | el {c d : Term k n} : Form Γ (.el level c) → Form Γ (.el level d) →
      TermEq Γ c d (.universe level) → TypeEq Γ (.el level c) (.el level d)
  | falseGuard : Form Γ A → Form Γ B → Γ.guard.Entails .bot → TypeEq Γ A B

/-- Both terms are typed at the displayed common type, including on empty faces. -/
inductive TermEq : {k n level : Nat} →
    Block k n → Term k n → Term k n → TypeAt k n level → Prop
  | refl : HasType Γ t A → TermEq Γ t t A
  | symm : HasType Γ u A → HasType Γ t A → TermEq Γ t u A → TermEq Γ u t A
  | trans : HasType Γ t A → HasType Γ v A → TermEq Γ t u A → TermEq Γ u v A → TermEq Γ t v A
  | convert : HasType Γ t B → HasType Γ u B → TermEq Γ t u A → TypeEq Γ A B → TermEq Γ t u B
  | downUp {A : TypeAt k n level} :
      HasType Γ (.down A (.up A t)) A → HasType Γ t A → HasType Γ (.up A t) (.lift A) →
      TermEq Γ (.down A (.up A t)) t A
  | upDown {A : TypeAt k n level} :
      HasType Γ (.up A (.down A t)) (.lift A) → HasType Γ t (.lift A) → HasType Γ (.down A t) A →
      TermEq Γ (.up A (.down A t)) t (.lift A)
  | line {Γ : Block k n} {a b : IntervalExpr k} :
      HasType Γ (.line a) .marked → HasType Γ (.line b) .marked →
      ShapeEqual Γ.guard a b → TermEq Γ (.line a) (.line b) .marked
  /-- Fixed product annotation. The only changing slot is the body,
  compared in the extended block. Both abstractions are typed at that product. -/
  | lamCongr {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {t u : Term k (n + 1)} :
      HasType Γ (.lam (.mk A B) t) (.pi (.mk A B)) →
      HasType Γ (.lam (.mk A B) u) (.pi (.mk A B)) →
      TermEq (Γ.snoc A) t u B →
      TermEq Γ (.lam (.mk A B) t) (.lam (.mk A B) u) (.pi (.mk A B))
  /-- Fixed-binder application congruence. Both terms are typed at the left
  instance, including the conversion of the right result. -/
  | appCongr {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {f g a b : Term k n} :
      HasType Γ (.app (.mk A B) f a) (B.subst (Substitution.single a)) →
      HasType Γ (.app (.mk A B) g b) (B.subst (Substitution.single a)) →
      TermEq Γ f g (.pi (.mk A B)) → TermEq Γ a b A →
      TermEq Γ (.app (.mk A B) f a) (.app (.mk A B) g b) (B.subst (Substitution.single a))
  | piBeta {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {body : Term k (n + 1)} {a : Term k n} :
      HasType Γ (.app (.mk A B) (.lam (.mk A B) body) a) (B.subst (Substitution.single a)) →
      HasType Γ (body.subst (Substitution.single a)) (B.subst (Substitution.single a)) →
      HasType Γ (.lam (.mk A B) body) (.pi (.mk A B)) →
      HasType (Γ.snoc A) body B → HasType Γ a A →
      TermEq Γ (.app (.mk A B) (.lam (.mk A B) body) a)
        (body.subst (Substitution.single a)) (B.subst (Substitution.single a))
  | fstBeta {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {a v : Term k n} :
      HasType Γ (.fst (.mk A B) (.pair (.mk A B) a v)) A →
      HasType Γ a A → HasType Γ (.pair (.mk A B) a v) (.sigma (.mk A B)) →
      TermEq Γ (.fst (.mk A B) (.pair (.mk A B) a v)) a A
  | sndBeta {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {a v : Term k n} :
      HasType Γ (.snd (.mk A B) (.pair (.mk A B) a v))
        (B.subst (Substitution.single (.fst (.mk A B) (.pair (.mk A B) a v)))) →
      HasType Γ v (B.subst (Substitution.single (.fst (.mk A B) (.pair (.mk A B) a v)))) →
      HasType Γ (.pair (.mk A B) a v) (.sigma (.mk A B)) →
      TermEq Γ (.snd (.mk A B) (.pair (.mk A B) a v)) v
        (B.subst (Substitution.single (.fst (.mk A B) (.pair (.mk A B) a v))))
  | beta {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {body : Term (k + arity) n} {tuple : ShapeTuple k arity} :
      HasType Γ (.eval (.mk arity ψ B patches tag) (.abs (.mk arity ψ B patches tag) body) tuple)
        (instanceType B tuple) →
      HasType Γ (instanceTerm body tuple) (instanceType B tuple) →
      HasType Γ (.abs (.mk arity ψ B patches tag) body) (.extension (.mk arity ψ B patches tag)) →
      HasType (Γ.domain arity ψ) body B →
      Γ.guard.Entails (ψ.subst tuple.insert) →
      TermEq Γ (.eval (.mk arity ψ B patches tag) (.abs (.mk arity ψ B patches tag) body) tuple)
        (instanceTerm body tuple) (instanceType B tuple)
  | forced {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {s : Term k n} {tuple : ShapeTuple k arity}
      {i face value} :
      HasType Γ (.eval (.mk arity ψ B patches tag) s tuple) (instanceType B tuple) →
      HasType Γ (instanceTerm value tuple) (instanceType B tuple) →
      HasType Γ s (.extension (.mk arity ψ B patches tag)) →
      Γ.guard.Entails (ψ.subst tuple.insert) →
      PatchAt patches i face value →
      Γ.guard.Entails (face.subst tuple.insert) →
      TermEq Γ (.eval (.mk arity ψ B patches tag) s tuple) (instanceTerm value tuple) (instanceType B tuple)
  | falseGuard : HasType Γ t A → HasType Γ u A → Γ.guard.Entails .bot → TermEq Γ t u A
  | jBeta {Γ : Block k n} {A : TypeAt k n carrierLevel} {N : TypeAt k (n + 2) motiveLevel}
      {a d : Term k n} :
      HasType Γ (.j A a N d a (.refl A a)) (instantiateMotive N a (.refl A a)) →
      HasType Γ d (instantiateMotive N a (.refl A a)) →
      TermEq Γ (.j A a N d a (.refl A a)) d (instantiateMotive N a (.refl A a))

/-- Safety is a judgment on a term at the directed signature type. -/
inductive Safe : {k n : Nat} → Block k n → Term k n → Prop
  | line : HasType Γ (.line r) .marked → Safe Γ (.line r)
  | eq : HasType Γ u .marked → Safe Γ t → TermEq Γ t u .marked → Safe Γ u
  | movingEval {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {observer : Term (k + arity) (n + 1)}
      {s : Term k n} {tuple : ShapeTuple k arity} :
      HasType Γ (observationAt observer tuple (.eval (.mk arity ψ B patches (.moving observer)) s tuple))
        .marked →
      HasType Γ (.eval (.mk arity ψ B patches (.moving observer)) s tuple) (instanceType B tuple) →
      HasType Γ s (.extension (.mk arity ψ B patches (.moving observer))) →
      Γ.guard.Entails (ψ.subst tuple.insert) →
      Safe Γ (observationAt observer tuple (.eval (.mk arity ψ B patches (.moving observer)) s tuple))

inductive MarkForm : {k n level : Nat} → Block k n → TypeAt k n level → Mark k n → Prop
  | plain : MarkForm Γ B .plain
  | fixed {Γ : Block k n} {B : TypeAt k n level} {observer : Term k (n + 1)} :
      Form Γ B → HasType (Γ.snoc B) observer .marked → MarkForm Γ B (.fixed observer)
  | moving {Γ : Block k n} {B : TypeAt k n level} {observer : Term k (n + 1)} :
      Form Γ B → HasType (Γ.snoc B) observer .marked → MarkForm Γ B (.moving observer)

/-- Fixed sections can additionally use a constant observation from the base.
Both marked introduction premises are on the entire guarded domain. -/
inductive MarkIntro : {k n arity : Nat} →
    Block k n → Tope (k + arity) → Mark (k + arity) n → Term (k + arity) n → Prop
  | plain : MarkIntro Γ ψ .plain body
  | fixedSafe {Γ : Block k n} {ψ : Tope (k + arity)}
      {observer : Term (k + arity) (n + 1)} {body : Term (k + arity) n} :
      Safe (Γ.domain arity ψ) (observation observer body) →
      MarkIntro Γ ψ (.fixed observer) body
  | fixedConstant {Γ : Block k n} {ψ : Tope (k + arity)}
      {observer : Term (k + arity) (n + 1)} {body : Term (k + arity) n} :
      HasType Γ d .marked →
      TermEq (Γ.domain arity ψ) (observation observer body)
        (d.subst (Substitution.weakenShapes (root k n) arity)) .marked →
      MarkIntro Γ ψ (.fixed observer) body
  | moving {Γ : Block k n} {ψ : Tope (k + arity)}
      {observer : Term (k + arity) (n + 1)} {body : Term (k + arity) n} :
      Safe (Γ.domain arity ψ) (observation observer body) →
      MarkIntro Γ ψ (.moving observer) body

end

variable {k n l m arity level : Nat}

/-- Public validity checks all declarations at their original prefixes. -/
inductive Valid : {k n : Nat} → Block k n → Prop
  | empty : Valid (Block.empty φ)
  | snoc : Valid Γ → Form Γ A → Valid (Γ.snoc A)

/-- Open substitution typing substitutes into each active lookup. The prefix
agreement in `OpenMap.imagePrefix` identifies its exact input entries. -/
structure OpenMap (Γ : Block k n) (Δ : Block l m) (s : RawMap k n l m) : Prop where
  guard : Guarded Γ Δ s
  forms : ∀ i, Form Δ ((Γ.lookup i).type.subst s)
  images : ∀ i, HasType Δ (s.variables i) ((Γ.lookup i).type.subst s)

/-- Public formation in a checked ambient block. -/
structure CheckedForm (Γ : Block k n) (A : TypeAt k n level) : Prop where
  valid : Valid Γ
  derives : Form Γ A

structure CheckedTyping (Γ : Block k n) (t : Term k n) (A : TypeAt k n level) : Prop where
  valid : Valid Γ
  derives : HasType Γ t A

structure CheckedTypeEq (Γ : Block k n) (A B : TypeAt k n level) : Prop where
  valid : Valid Γ
  derives : TypeEq Γ A B

structure CheckedTermEq (Γ : Block k n) (t u : Term k n) (A : TypeAt k n level) : Prop where
  valid : Valid Γ
  derives : TermEq Γ t u A

structure CheckedSafe (Γ : Block k n) (t : Term k n) : Prop where
  valid : Valid Γ
  derives : Safe Γ t

/-- A typed environment from Δ to Γ acts on syntax from Γ into Δ. -/
structure TypedMap (Γ : Block k n) (Δ : Block l m) (s : RawMap k n l m) : Prop where
  codomainValid : Valid Γ
  domainValid : Valid Δ
  openMap : OpenMap Γ Δ s

theorem HasType.formation (h : HasType Γ t A) : Form Γ A := by
  cases h <;> assumption

-- Eliminate before specifying the result level, since product formation
-- computes its level from the two binder slots.
private theorem Form.constructorPremises {Γ : Block k n} {P : TypeAt k n level}
    (h : Form Γ P) :
    match P with
    | .pi (.mk A B) => Form Γ A ∧ Form (Γ.snoc A) B
    | .sigma (.mk A B) => Form Γ A ∧ Form (Γ.snoc A) B
    | .identity A a b => Form Γ A ∧ HasType Γ a A ∧ HasType Γ b A
    | .el u code => HasType Γ code (.universe u)
    | .lift A => Form Γ A
    | .extension (.mk arity ψ B patches _) =>
      ∀ {i j face other value right}, i < j →
        PatchAt patches i face value → PatchAt patches j other right →
        TermEq (((Γ.domain arity ψ).restrict face).restrict other) value right B
    | _ => True := by
  cases h
  case pi hA hB => exact ⟨hA, hB⟩
  case sigma hA hB => exact ⟨hA, hB⟩
  case identity hA ha hb => exact ⟨hA, ha, hb⟩
  case el hCode => exact hCode
  case lift hA => exact hA
  case extension _ _ hOverlaps _ => exact hOverlaps
  all_goals trivial

/-- Recover the domain and codomain formations in their respective prefixes. -/
theorem Form.piPremises {Γ : Block k n} {A : TypeAt k n domainLevel}
    {B : TypeAt k (n + 1) bodyLevel} (h : Form Γ (.pi (.mk A B))) :
    Form Γ A ∧ Form (Γ.snoc A) B :=
  h.constructorPremises

/-- The lift remembers the exact lower type. -/
theorem Form.liftPremise {Γ : Block k n} {A : TypeAt k n level} (h : Form Γ (.lift A)) :
    Form Γ A :=
  h.constructorPremises

/-- Recover the two formation premises of the shared sum annotation. -/
theorem Form.sigmaPremises {Γ : Block k n} {A : TypeAt k n domainLevel}
    {B : TypeAt k (n + 1) bodyLevel} (h : Form Γ (.sigma (.mk A B))) :
    Form Γ A ∧ Form (Γ.snoc A) B :=
  h.constructorPremises

/-- Recover the carrier formation and endpoint typings of an identity formation. -/
theorem Form.identityPremises {Γ : Block k n} {A : TypeAt k n level} {a b : Term k n}
    (h : Form Γ (.identity A a b)) :
    Form Γ A ∧ HasType Γ a A ∧ HasType Γ b A :=
  h.constructorPremises

theorem Form.elTyping {Γ : Block k n} {code : Term k n} (h : Form Γ (.el level code)) :
    HasType Γ code (.universe level) :=
  h.constructorPremises

theorem Form.extensionOverlaps {Γ : Block k n} {ψ : Tope (k + arity)}
    {B : TypeAt (k + arity) n level} {patches : PatchList (k + arity) n}
    {tag : Mark (k + arity) n} (h : Form Γ (.extension (.mk arity ψ B patches tag))) :
    ∀ {i j face other value right}, i < j →
      PatchAt patches i face value → PatchAt patches j other right →
      TermEq (((Γ.domain arity ψ).restrict face).restrict other) value right B :=
  h.constructorPremises

theorem TypeEq.formations (h : TypeEq Γ A B) : Form Γ A ∧ Form Γ B := by
  cases h <;> exact ⟨by assumption, by assumption⟩

/-- The two composites use the input typing for the formation of its own type.
The other formation is a written premise of the replay node. -/
theorem TermEq.computeDownUp {Γ : Block k n} {A : TypeAt k n level} {t : Term k n}
    (hL : Form Γ (.lift A)) (ht : HasType Γ t A) :
    TermEq Γ (.down A (.up A t)) t A :=
  let hu := HasType.up hL ht
  .downUp (.down ht.formation hu) ht hu

theorem TermEq.computeUpDown {Γ : Block k n} {A : TypeAt k n level} {t : Term k n}
    (hA : Form Γ A) (ht : HasType Γ t (.lift A)) :
    TermEq Γ (.up A (.down A t)) t (.lift A) :=
  let hd := HasType.down hA ht
  .upDown (.up ht.formation hd) ht hd

theorem TermEq.typings (h : TermEq Γ t u A) : HasType Γ t A ∧ HasType Γ u A := by
  cases h <;> exact ⟨by assumption, by assumption⟩

theorem Safe.typing (h : Safe Γ t) : HasType Γ t .marked := by
  cases h <;> assumption


section Lookup

variable {q r : Nat}

private def declImage (decl : Declaration IntervalExpr Tope (root k n))
    (s : RawMap k n l m) : Declaration IntervalExpr Tope (root l m) :=
  ⟨decl.level, decl.type.subst s⟩

private theorem declImage_comp (decl : Declaration IntervalExpr Tope (root k n))
    (s : RawMap k n l m) (t : RawMap l m q r) :
    declImage (declImage decl s) t = declImage decl (t.comp s) := by
  cases decl
  simp only [declImage, Ty.subst_comp]

private def declFormed (decl : Declaration IntervalExpr Tope (root k n))
    (Γ : Block k n) : Prop := Form Γ decl.type

private def declTyped (decl : Declaration IntervalExpr Tope (root k n))
    (Γ : Block k n) (t : Term k n) : Prop := HasType Γ t decl.type

private theorem Block.lookup_eq (Γ : Block k n) (i : Fin n) :
    Γ.lookup i = declImage (Γ.telescope.lookupPrefix i)
      (Substitution.prefixInclusion (root k n) i.val (Nat.le_of_lt i.isLt)) :=
  Context.lookup_subst_prefix Γ.toContext i

@[simp] theorem Block.lookup_last (Γ : Block k n) (A : TypeAt k n level) :
    (Γ.snoc A).lookup (Fin.last n) =
      ⟨level, A.subst (Substitution.weakenTerm (root k n))⟩ := by
  rw [Block.lookup_eq]
  change declImage ((Γ.telescope.snoc A).lookupPrefix (Fin.last n)) _ = _
  rw (config := { transparency := .default }) [Telescope.lookupPrefix_snoc_last]
  rfl

private theorem Block.lookup_earlier (Γ : Block k n) (A : TypeAt k n level) (i : Fin n) :
    (Γ.snoc A).lookup i.castSucc =
      declImage (Γ.lookup i) (Substitution.weakenTerm (root k n)) := by
  rw [Block.lookup_eq, Block.lookup_eq]
  change declImage ((Γ.telescope.snoc A).lookupPrefix i.castSucc) _ = _
  rw (config := { transparency := .default }) [Telescope.lookupPrefix_snoc_castSucc, declImage_comp]
  rfl

private theorem lookupPrefix_telescopeShapes (σ : ShapeTuple l k)
    (tel : Telescope IntervalExpr Tope (root k 0) n) (i : Fin n) :
    (telescopeShapes σ tel).lookupPrefix i = declImage (tel.lookupPrefix i) (shapeMap σ i.val) := by
  induction tel with
  | nil => exact i.elim0
  | snoc tel A ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ((telescopeShapes σ tel).snoc (A.subst (shapeMap σ _))).lookupPrefix (Fin.last _) = _
      rw [Telescope.lookupPrefix_snoc_last, Telescope.lookupPrefix_snoc_last]
      rfl
    · change ((telescopeShapes σ tel).snoc (A.subst (shapeMap σ _))).lookupPrefix j.castSucc = _
      rw [Telescope.lookupPrefix_snoc_castSucc, Telescope.lookupPrefix_snoc_castSucc]
      exact ih j

private theorem Block.lookup_onShapes (Γ : Block k n) (σ : ShapeTuple l k)
    (φ : Tope l) (i : Fin n) :
    (Γ.onShapes σ φ).lookup i = declImage (Γ.lookup i) (shapeMap σ n) := by
  rw [Block.lookup_eq, Block.lookup_eq]
  change declImage ((telescopeShapes σ Γ.telescope).lookupPrefix i) _ = _
  rw (config := { transparency := .default }) [lookupPrefix_telescopeShapes, declImage_comp, declImage_comp]
  congr 1
  apply Environment.root_ext
  · exact ShapeTuple.id_comp σ
  · intro
    rfl

private theorem Block.lookup_domain (Γ : Block k n) (ψ : Tope (k + arity)) (i : Fin n) :
    (Γ.domain arity ψ).lookup i =
      declImage (Γ.lookup i) (Substitution.weakenShapes (root k n) arity) :=
  Γ.lookup_onShapes _ _ i

@[simp] theorem Block.lookup_restrict (Γ : Block k n) (φ : Tope k) (i : Fin n) :
    (Γ.restrict φ).lookup i = Γ.lookup i := rfl

end Lookup

section Guards

private theorem entailsRefl (φ : Tope k) : φ.Entails φ :=
  fun _ _ h => h

private theorem entailsTrans {φ ψ χ : Tope k} (h₁ : φ.Entails ψ) (h₂ : ψ.Entails χ) :
    φ.Entails χ :=
  fun n c h => h₂ n c (h₁ n c h)

private theorem entailsAndLeft (φ ψ : Tope k) : (φ.and ψ).Entails φ :=
  fun _ _ h => (Bool.and_eq_true_iff.mp h).1

private theorem entailsAndRight (φ ψ : Tope k) : (φ.and ψ).Entails ψ :=
  fun _ _ h => (Bool.and_eq_true_iff.mp h).2

private theorem entailsAnd {φ ψ χ : Tope k} (h₁ : φ.Entails ψ) (h₂ : φ.Entails χ) :
    φ.Entails (ψ.and χ) :=
  fun n c h => Bool.and_eq_true_iff.mpr ⟨h₁ n c h, h₂ n c h⟩

theorem Guarded.entails {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
    (hs : Guarded Γ Δ s) {φ : Tope k} (h : Γ.guard.Entails φ) :
    Δ.guard.Entails (φ.subst s.shapeTuple) :=
  entailsTrans hs (h.subst s.shapeTuple)

private theorem Guarded.restrict {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
    (hs : Guarded Γ Δ s) (face : Tope k) :
    Guarded (Γ.restrict face) (Δ.restrict (face.subst s.shapeTuple)) s :=
  entailsAnd (entailsTrans (entailsAndLeft _ _) hs) (entailsAndRight _ _)

private theorem Guarded.domain {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
    (hs : Guarded Γ Δ s) (ψ : Tope (k + arity)) :
    Guarded (Γ.domain arity ψ) (Δ.domain arity (ψ.subst (s.extendShapes arity).shapeTuple))
      (s.extendShapes arity) := by
  have sq : (s.extendShapes arity).shapeTuple.comp (ShapeTuple.weaken k arity) =
      (ShapeTuple.weaken l arity).comp s.shapeTuple := by
    cases s
    exact ShapeTuple.extend_weaken arity _
  have h := hs.subst (ShapeTuple.weaken l arity)
  rw (config := { transparency := .default }) [← Tope.subst_comp, ← sq, Tope.subst_comp] at h
  exact entailsAnd (entailsTrans (entailsAndLeft _ _) h) (entailsAndRight _ _)

private theorem Guarded.insertEntails {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
    (hs : Guarded Γ Δ s) (φ : Tope (k + arity)) (tuple : ShapeTuple k arity)
    (h : Γ.guard.Entails (φ.subst tuple.insert)) :
    Δ.guard.Entails
      ((φ.subst (s.extendShapes arity).shapeTuple).subst (s.shapeTuple.comp tuple).insert) := by
  have sq : s.shapeTuple.comp tuple.insert =
      (s.shapeTuple.comp tuple).insert.comp (s.extendShapes arity).shapeTuple := by
    cases s
    exact ShapeTuple.insert_square _ _
  rw (config := { transparency := .default }) [← Tope.subst_comp, ← sq, Tope.subst_comp]
  exact hs.entails h

end Guards

section PatchAction

variable {a b : Scope .directed} {patches : Patches IntervalExpr Tope a}
  {s : Substitution Tope a b} {i : Nat}

theorem PatchAt.subst {face : Tope a.coords} {value : Tm IntervalExpr Tope a}
    (h : PatchAt patches i face value) :
    PatchAt (patches.subst s) i (face.subst s.shapeTuple) (value.subst s) := by
  induction h with
  | first => exact .first
  | next _ ih => exact .next ih

theorem PatchAt.of_subst {face : Tope b.coords} {value : Tm IntervalExpr Tope b}
    (h : PatchAt (patches.subst s) i face value) :
    ∃ f t, PatchAt patches i f t ∧ face = f.subst s.shapeTuple ∧ value = t.subst s := by
  generalize eq : patches.subst s = result at h
  induction h generalizing patches with
  | first =>
    cases patches with
    | nil => cases eq
    | cons f t tail =>
      have ⟨hf, ht, _⟩ := Patches.cons.inj eq
      exact ⟨f, t, .first, hf.symm, ht.symm⟩
  | next _ ih =>
    cases patches with
    | nil => cases eq
    | cons _ _ tail =>
      have ⟨_, _, htail⟩ := Patches.cons.inj eq
      obtain ⟨f, t, hi, hf, ht⟩ := ih htail
      exact ⟨f, t, .next hi, hf, ht⟩

end PatchAction


section RawSquares

theorem pathBinder_subst (A : TypeAt k n level) (a : Term k n) (s : RawMap k n l m) :
    (pathBinder A a).subst s.bind = pathBinder (A.subst s) (a.subst s) := by
  change Ty.identity ((A.subst _).subst _) ((a.subst _).subst _)
    ((Tm.var ((root k n).bound)).subst s.bind) = _
  rw (config := { transparency := .default })
    [← Ty.subst_comp, ← Tm.subst_comp, Substitution.weakenTerm_square,
      Ty.subst_comp, Tm.subst_comp, Tm.subst_var, Substitution.variables_bind_bound]
  rfl

theorem instantiateMotive_subst (N : TypeAt k (n + 2) level) (b e : Term k n)
    (s : RawMap k n l m) :
    (instantiateMotive N b e).subst s =
      instantiateMotive (N.subst s.bind.bind) (b.subst s) (e.subst s) := by
  unfold instantiateMotive
  rw (config := { transparency := .default }) [Ty.subst_single]
  apply congrArg (fun B : TypeAt l (m + 1) level => B.subst (Substitution.single (e.subst s)))
  rw (config := { transparency := .default }) [← Ty.subst_comp, ← Substitution.bind_comp,
    Substitution.single_square, Substitution.bind_comp, Ty.subst_comp]
  rfl

private theorem instanceType_subst {B : TypeAt (k + arity) n level}
    (s : RawMap k n l m) (tuple : ShapeTuple k arity) :
    (instanceType B tuple).subst s =
      instanceType (B.subst (s.extendShapes arity)) (s.shapeTuple.comp tuple) :=
  Ty.subst_insertShapes (a := root k n) (b := root l m) arity B s tuple

private theorem instanceTerm_subst {value : Term (k + arity) n}
    (s : RawMap k n l m) (tuple : ShapeTuple k arity) :
    (instanceTerm value tuple).subst s =
      instanceTerm (value.subst (s.extendShapes arity)) (s.shapeTuple.comp tuple) :=
  Tm.subst_insertShapes (a := root k n) (b := root l m) arity value s tuple

private theorem observation_subst {o : Term k (n + 1)} {v : Term k n}
    (s : RawMap k n l m) :
    (observation o v).subst s = observation (o.subst s.bind) (v.subst s) :=
  Tm.subst_single (a := root k n) (b := root l m) o s v

private theorem weakenTermShapeCommute (extra : Nat) :
    (Substitution.weakenShapes (Guard := Tope) (root k (n + 1)) extra).comp
        (Substitution.weakenTerm (root k n)) =
      (Substitution.weakenTerm (root (k + extra) n)).comp
        (Substitution.weakenShapes (root k n) extra) := by
  apply Environment.root_ext
  · exact (ShapeTuple.id_comp _).symm
  · intro
    rfl

private theorem bindExtendCommute (s : RawMap k n l m) (extra : Nat) :
    (s.bind.extendShapes extra) = (s.extendShapes extra).bind := by
  cases s with
  | root σ f =>
    apply Environment.root_ext
    · rfl
    intro i
    refine Fin.lastCases (motive := fun i =>
      (Substitution.extendShapes extra (Substitution.bind (.root σ f : RawMap k n l m))).variables i =
        (Substitution.bind (Substitution.extendShapes extra (.root σ f : RawMap k n l m))).variables i)
      ?_ (fun j => ?_) i
    · change
        ((Substitution.extendShapes extra (Substitution.bind (.root σ f : RawMap k n l m))).variables
          ((root k (n + 1)).shapeEarlier extra (root k n).bound)) =
        ((Substitution.bind (Substitution.extendShapes extra (.root σ f : RawMap k n l m))).variables
          (root (k + extra) n).bound)
      rw (config := { transparency := .default }) [Substitution.variables_extendShapes,
        Substitution.variables_bind_bound, Substitution.variables_bind_bound,
        Tm.reindex_var, Rename.variables_weakenShapes]
      rfl
    · change
        ((Substitution.extendShapes extra (Substitution.bind (.root σ f : RawMap k n l m))).variables
          ((root k (n + 1)).shapeEarlier extra ((root k n).earlier j))) =
        ((Substitution.bind (Substitution.extendShapes extra (.root σ f : RawMap k n l m))).variables
          ((root (k + extra) n).earlier ((root k n).shapeEarlier extra j)))
      rw (config := { transparency := .default }) [Substitution.variables_extendShapes,
        Substitution.variables_bind_earlier, Substitution.variables_bind_earlier,
        Substitution.variables_extendShapes, ← Tm.subst_ofRename, ← Tm.subst_ofRename,
        ← Tm.subst_ofRename, ← Tm.subst_ofRename, ← Tm.subst_comp, ← Tm.subst_comp]
      exact congrArg ((f j).subst) (weakenTermShapeCommute extra)

private theorem observationAt_subst {observer : Term (k + arity) (n + 1)} {v : Term k n}
    (s : RawMap k n l m) (tuple : ShapeTuple k arity) :
    (observationAt observer tuple v).subst s =
      observationAt (observer.subst (s.extendShapes arity).bind) (s.shapeTuple.comp tuple)
        (v.subst s) := by
  have shape : s.bind.shapeTuple = s.shapeTuple := by cases s; rfl
  have h := Tm.subst_insertShapes arity observer s.bind tuple
  rw (config := { transparency := .default }) [bindExtendCommute, shape] at h
  unfold observationAt
  rw (config := { transparency := .default }) [observation_subst, h]
  rfl

private theorem weakenShapes_subst (t : Term k n) (s : RawMap k n l m) (extra : Nat) :
    (t.subst (Substitution.weakenShapes (root k n) extra)).subst (s.extendShapes extra) =
      (t.subst s).subst (Substitution.weakenShapes (root l m) extra) := by
  rw [← Tm.subst_comp, ← Tm.subst_comp, Substitution.weakenShapes_square]

end RawSquares

/-- The same induction transports open trees first along literal variable renamings
and then along typed environments. A binder lift receives the already transported
formation of its new declaration. -/
private structure Transport where
  permitted : {k n l m : Nat} → Block k n → Block l m → RawMap k n l m → Prop
  guarded : ∀ {k n l m Γ Δ} {s : RawMap k n l m}, permitted Γ Δ s → Guarded Γ Δ s
  varImage : ∀ {k n l m Γ Δ} {s : RawMap k n l m} (i : Fin n),
    permitted Γ Δ s → Form Δ ((Γ.lookup i).type.subst s) →
      HasType Δ (s.variables i) ((Γ.lookup i).type.subst s)
  restrict : ∀ {k n l m Γ Δ} {s : RawMap k n l m} (face : Tope k),
    permitted Γ Δ s → permitted (Γ.restrict face) (Δ.restrict (face.subst s.shapeTuple)) s
  domain : ∀ {k n l m arity Γ Δ} {s : RawMap k n l m} (ψ : Tope (k + arity)),
    permitted Γ Δ s →
      permitted (Γ.domain arity ψ) (Δ.domain arity (ψ.subst (s.extendShapes arity).shapeTuple))
        (s.extendShapes arity)
  bind : ∀ {k n l m level Γ Δ} {s : RawMap k n l m} {A : TypeAt k n level},
    permitted Γ Δ s → Form Δ (A.subst s) → permitted (Γ.snoc A) (Δ.snoc (A.subst s)) s.bind


mutual

private theorem transportForm (T : Transport) {k n level : Nat} {Γ : Block k n}
    {A : TypeAt k n level} (h : Form Γ A)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    Form Δ (A.subst s) :=
  match h with
  | .unit => .unit
  | .marked => .marked
  | .«universe» => .universe
  | .el hc => .el (transportTyping T hc hs)
  | .lift hA => .lift (transportForm T hA hs)
  | .family ht => .family (transportTyping T ht hs)
  | .pi hA hB =>
    have hA' := transportForm T hA hs
    .pi hA' (transportForm T hB (T.bind hs hA'))
  | .sigma hA hB =>
    have hA' := transportForm T hA hs
    .sigma hA' (transportForm T hB (T.bind hs hA'))
  | .identity hA ha hb =>
    .identity (transportForm T hA hs) (transportTyping T ha hs) (transportTyping T hb hs)
  | .extension hB hP hO hM => by
    refine Form.extension (transportForm T hB (T.domain _ hs)) ?_ ?_
      (transportMarkForm T hM (T.domain _ hs))
    · intro i face value hp
      obtain ⟨f, v, old, rfl, rfl⟩ := hp.of_subst
      exact transportTyping T (hP old) (T.restrict f (T.domain _ hs))
    · intro i j face other value right lt hp hq
      obtain ⟨f, v, old, rfl, rfl⟩ := hp.of_subst
      obtain ⟨q, w, old', rfl, rfl⟩ := hq.of_subst
      exact transportTermEq T (hO lt old old') (T.restrict q (T.restrict f (T.domain _ hs)))
termination_by structural h

private theorem transportTyping (T : Transport) {k n level : Nat} {Γ : Block k n}
    {t : Term k n} {A : TypeAt k n level} (h : HasType Γ t A)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    HasType Δ (t.subst s) (A.subst s) :=
  match h with
  | .var i hA => T.varImage i hs (transportForm T hA hs)
  | .star hA => .star (transportForm T hA hs)
  | .line hA => .line (transportForm T hA hs)
  | .quote hA hU => .quote (transportForm T hA hs) (transportForm T hU hs)
  | .up hL ht => .up (transportForm T hL hs) (transportTyping T ht hs)
  | .down hA ht => .down (transportForm T hA hs) (transportTyping T ht hs)
  | .lam hProduct hb =>
    have hProduct' := transportForm T hProduct hs
    .lam hProduct' (transportTyping T hb (T.bind hs hProduct'.piPremises.1))
  | .app hProduct hf ha hB => by
    rw (config := { transparency := .default }) [Ty.subst_single]
    refine HasType.app (transportForm T hProduct hs) (transportTyping T hf hs)
      (transportTyping T ha hs) ?_
    have hB' := transportForm T hB hs
    rw (config := { transparency := .default }) [Ty.subst_single] at hB'
    exact hB'
  | .pair hS ha hv => by
    have hv' := transportTyping T hv hs
    rw (config := { transparency := .default }) [Ty.subst_single] at hv'
    exact .pair (transportForm T hS hs) (transportTyping T ha hs) hv'
  | .fst hA hp => .fst (transportForm T hA hs) (transportTyping T hp hs)
  | .snd hp hC => by
    rw (config := { transparency := .default }) [Ty.subst_single]
    have hC' := transportForm T hC hs
    rw (config := { transparency := .default }) [Ty.subst_single] at hC'
    exact .snd (transportTyping T hp hs) hC'
  | .abs hE hv hP hM => by
    refine HasType.abs (transportForm T hE hs) (transportTyping T hv (T.domain _ hs))
      ?_ (transportMarkIntro T hM hs)
    intro i face value hp
    obtain ⟨f, v, old, rfl, rfl⟩ := hp.of_subst
    exact transportTermEq T (hP old) (T.restrict f (T.domain _ hs))
  | .eval hE hv hψ hB => by
    rw (config := { transparency := .default }) [instanceType_subst]
    refine HasType.eval (transportForm T hE hs) (transportTyping T hv hs)
      ((T.guarded hs).insertEntails _ _ hψ) ?_
    have hh := transportForm T hB hs
    rw (config := { transparency := .default }) [instanceType_subst] at hh
    exact hh
  | .convert ht hAB hB => by
    exact .convert (transportTyping T ht hs) (transportTypeEq T hAB hs) (transportForm T hB hs)
  | .identityRefl h => .identityRefl (transportForm T h hs)
  | .j ha hPath hN hd hb he hResult => by
    rw (config := { transparency := .default }) [instantiateMotive_subst]
    have ha' := transportTyping T ha hs
    have hy := T.bind hs ha'.formation
    have hPath' := transportForm T hPath hy
    have hp := T.bind hy hPath'
    rw (config := { transparency := .default }) [pathBinder_subst] at hPath' hp
    have hd' := transportTyping T hd hs
    have hResult' := transportForm T hResult hs
    rw (config := { transparency := .default }) [instantiateMotive_subst] at hd' hResult'
    exact .j ha' hPath' (transportForm T hN hp) hd' (transportTyping T hb hs)
      (transportTyping T he hs) hResult'
termination_by structural h

private theorem transportTypeEq (T : Transport) {k n level : Nat} {Γ : Block k n}
    {A B : TypeAt k n level} (h : TypeEq Γ A B)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    TypeEq Δ (A.subst s) (B.subst s) :=
  match h with
  | .refl hA => .refl (transportForm T hA hs)
  | .symm hA hB hBA => by
    exact .symm (transportForm T hA hs) (transportForm T hB hs) (transportTypeEq T hBA hs)
  | .trans hA hC hAB hBC => by
    exact .trans (transportForm T hA hs) (transportForm T hC hs)
      (transportTypeEq T hAB hs) (transportTypeEq T hBC hs)
  | .family hA hB htu => by
    exact .family (transportForm T hA hs) (transportForm T hB hs) (transportTermEq T htu hs)
  | .singleInsertion hA hB hab hLeft hRight => by
    rw (config := { transparency := .default }) [Ty.subst_single, Ty.subst_single]
    have hA' := transportForm T hA hs
    have hLeft' := transportForm T hLeft hs
    have hRight' := transportForm T hRight hs
    rw (config := { transparency := .default }) [Ty.subst_single] at hLeft' hRight'
    exact .singleInsertion hA' (transportForm T hB (T.bind hs hA'))
      (transportTermEq T hab hs) hLeft' hRight'
  | .elQuote hEl hA => .elQuote (transportForm T hEl hs) (transportForm T hA hs)
  | .el hA hB hcd =>
    .el (transportForm T hA hs) (transportForm T hB hs) (transportTermEq T hcd hs)
  | .falseGuard hA hB empty => by
    exact .falseGuard (transportForm T hA hs) (transportForm T hB hs) ((T.guarded hs).entails empty)
termination_by structural h

private theorem transportTermEq (T : Transport) {k n level : Nat} {Γ : Block k n}
    {t u : Term k n} {A : TypeAt k n level} (h : TermEq Γ t u A)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    TermEq Δ (t.subst s) (u.subst s) (A.subst s) :=
  match h with
  | .refl ht => .refl (transportTyping T ht hs)
  | .symm ht hu hut => by
    exact .symm (transportTyping T ht hs) (transportTyping T hu hs) (transportTermEq T hut hs)
  | .trans ht hv htu huv => by
    exact .trans (transportTyping T ht hs) (transportTyping T hv hs)
      (transportTermEq T htu hs) (transportTermEq T huv hs)
  | .convert ht hu htu hAB => by
    exact .convert (transportTyping T ht hs) (transportTyping T hu hs)
      (transportTermEq T htu hs) (transportTypeEq T hAB hs)
  | .downUp hl hr hu =>
    .downUp (transportTyping T hl hs) (transportTyping T hr hs) (transportTyping T hu hs)
  | .upDown hl hr hd =>
    .upDown (transportTyping T hl hs) (transportTyping T hr hs) (transportTyping T hd hs)
  | .line ht hu heq => by
    exact .line (transportTyping T ht hs) (transportTyping T hu hs)
      ⟨(T.guarded hs).entails heq.1, (T.guarded hs).entails heq.2⟩
  | .lamCongr hl hr htu =>
    have hl' := transportTyping T hl hs
    .lamCongr hl' (transportTyping T hr hs)
      (transportTermEq T htu (T.bind hs hl'.formation.piPremises.1))
  | .appCongr hl hr hfg hab => by
    have hl' := transportTyping T hl hs
    have hr' := transportTyping T hr hs
    rw (config := { transparency := .default }) [Ty.subst_single] at hl' hr' ⊢
    exact TermEq.appCongr hl' hr' (transportTermEq T hfg hs) (transportTermEq T hab hs)
  | .piBeta hl hr hLam hBody hArg => by
    rw (config := { transparency := .default }) [Ty.subst_single, Tm.subst_single]
    have hArg' := transportTyping T hArg hs
    refine TermEq.piBeta ?_ ?_ (transportTyping T hLam hs)
      (transportTyping T hBody (T.bind hs hArg'.formation)) hArg'
    · have hl' := transportTyping T hl hs
      rw (config := { transparency := .default }) [Ty.subst_single] at hl'
      exact hl'
    · have hr' := transportTyping T hr hs
      rw (config := { transparency := .default }) [Ty.subst_single, Tm.subst_single] at hr'
      exact hr'
  | .fstBeta hl hr hp =>
    .fstBeta (transportTyping T hl hs) (transportTyping T hr hs) (transportTyping T hp hs)
  | .sndBeta hl hr hp => by
    rw (config := { transparency := .default }) [Ty.subst_single]
    have hl' := transportTyping T hl hs
    have hr' := transportTyping T hr hs
    rw (config := { transparency := .default }) [Ty.subst_single] at hl' hr'
    exact .sndBeta hl' hr' (transportTyping T hp hs)
  | .beta hl hr hAbs hBody hψ => by
    rw (config := { transparency := .default }) [instanceType_subst, instanceTerm_subst]
    refine TermEq.beta ?_ ?_ (transportTyping T hAbs hs)
      (transportTyping T hBody (T.domain _ hs)) ((T.guarded hs).insertEntails _ _ hψ)
    · have hh := transportTyping T hl hs
      rw (config := { transparency := .default }) [instanceType_subst] at hh
      exact hh
    · have hh := transportTyping T hr hs
      rw (config := { transparency := .default }) [instanceTerm_subst, instanceType_subst] at hh
      exact hh
  | .forced hl hr hv hψ hi hf => by
    rw (config := { transparency := .default }) [instanceType_subst, instanceTerm_subst]
    refine TermEq.forced ?_ ?_ (transportTyping T hv hs) ((T.guarded hs).insertEntails _ _ hψ)
      (hi.subst (s := s.extendShapes _)) ((T.guarded hs).insertEntails _ _ hf)
    · have hh := transportTyping T hl hs
      rw (config := { transparency := .default }) [instanceType_subst] at hh
      exact hh
    · have hh := transportTyping T hr hs
      rw (config := { transparency := .default }) [instanceTerm_subst, instanceType_subst] at hh
      exact hh
  | .falseGuard ht hu empty => by
    exact .falseGuard (transportTyping T ht hs) (transportTyping T hu hs) ((T.guarded hs).entails empty)
  | .jBeta hl hr => by
    rw (config := { transparency := .default }) [instantiateMotive_subst]
    have hl' := transportTyping T hl hs
    have hr' := transportTyping T hr hs
    rw (config := { transparency := .default }) [instantiateMotive_subst] at hl' hr'
    exact .jBeta hl' hr'
termination_by structural h

private theorem transportSafe (T : Transport) {k n : Nat} {Γ : Block k n}
    {t : Term k n} (h : Safe Γ t)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    Safe Δ (t.subst s) :=
  match h with
  | .line ht => .line (transportTyping T ht hs)
  | .eq hu ht heq => by
    exact .eq (transportTyping T hu hs) (transportSafe T ht hs) (transportTermEq T heq hs)
  | .movingEval ho he hv hψ => by
    rw (config := { transparency := .default }) [observationAt_subst]
    refine Safe.movingEval ?_ ?_ (transportTyping T hv hs) ((T.guarded hs).insertEntails _ _ hψ)
    · have hh := transportTyping T ho hs
      rw (config := { transparency := .default }) [observationAt_subst] at hh
      exact hh
    · have hh := transportTyping T he hs
      rw (config := { transparency := .default }) [instanceType_subst] at hh
      exact hh
termination_by structural h

private theorem transportMarkForm (T : Transport) {k n level : Nat} {Γ : Block k n}
    {A : TypeAt k n level} {tag : Mark k n} (h : MarkForm Γ A tag)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    MarkForm Δ (A.subst s) (tag.subst s) :=
  match h with
  | .plain => .plain
  | .fixed hB ho => by
    have b := transportForm T hB hs
    exact .fixed b (transportTyping T ho (T.bind hs b))
  | .moving hB ho => by
    have b := transportForm T hB hs
    exact .moving b (transportTyping T ho (T.bind hs b))
termination_by structural h

private theorem transportMarkIntro (T : Transport) {k n : Nat} {Γ : Block k n}
    {arity : Nat} {ψ : Tope (k + arity)}
    {tag : Mark (k + arity) n} {body : Term (k + arity) n} (h : MarkIntro Γ ψ tag body)
    {l m : Nat} {Δ : Block l m} {s : RawMap k n l m} (hs : T.permitted Γ Δ s) :
    MarkIntro Δ (ψ.subst (s.extendShapes arity).shapeTuple) (tag.subst (s.extendShapes arity))
      (body.subst (s.extendShapes arity)) :=
  match h with
  | .plain => .plain
  | .fixedSafe ho => by
    apply MarkIntro.fixedSafe
    have hh := transportSafe T ho (T.domain _ hs)
    rw (config := { transparency := .default }) [observation_subst] at hh
    exact hh
  | .fixedConstant hd heq => by
    refine MarkIntro.fixedConstant (transportTyping T hd hs) ?_
    have hh := transportTermEq T heq (T.domain _ hs)
    rw (config := { transparency := .default }) [observation_subst, weakenShapes_subst] at hh
    exact hh
  | .moving ho => by
    apply MarkIntro.moving
    have hh := transportSafe T ho (T.domain _ hs)
    rw (config := { transparency := .default }) [observation_subst] at hh
    exact hh
termination_by structural h

end



section Renaming

variable {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
  {A : TypeAt k n level}

private theorem bind_shapeTuple (s : RawMap k n l m) :
    s.bind.shapeTuple = s.shapeTuple := by cases s; rfl

private theorem declImage_id (decl : Declaration IntervalExpr Tope (root k n)) :
    declImage decl (Substitution.identity (root k n)) = decl := by
  cases decl
  simp only [declImage, Ty.subst_id]

private theorem lookupImage_bind_earlier (Γ : Block k n) (A : TypeAt k n level)
    (s : RawMap k n l m) (i : Fin n) :
    declImage ((Γ.snoc A).lookup i.castSucc) s.bind =
      declImage (declImage (Γ.lookup i) s) (Substitution.weakenTerm (root l m)) := by
  rw (config := { transparency := .default }) [Block.lookup_earlier, declImage_comp,
    Substitution.weakenTerm_square, ← declImage_comp]

private theorem lookupImage_bind_last (Γ : Block k n) (A : TypeAt k n level)
    (s : RawMap k n l m) :
    declImage ((Γ.snoc A).lookup (Fin.last n)) s.bind =
      ⟨level, (A.subst s).subst (Substitution.weakenTerm (root l m))⟩ := by
  rw [Block.lookup_last]
  change (⟨level, (A.subst (Substitution.weakenTerm (root k n))).subst s.bind⟩ :
    Declaration IntervalExpr Tope (root l (m + 1))) = _
  rw (config := { transparency := .default }) [← Ty.subst_comp, Substitution.weakenTerm_square,
    Ty.subst_comp]
  rfl

private theorem lookupImage_domain (Γ : Block k n) (ψ : Tope (k + arity))
    (s : RawMap k n l m) (i : Fin n) :
    declImage ((Γ.domain arity ψ).lookup i) (s.extendShapes arity) =
      declImage (declImage (Γ.lookup i) s) (Substitution.weakenShapes (root l m) arity) := by
  rw (config := { transparency := .default }) [Block.lookup_domain, declImage_comp,
    Substitution.weakenShapes_square, ← declImage_comp]

/-- A structural map has literal variable images and preserves active lookup. -/
private structure ScopedRename (Γ : Block k n) (Δ : Block l m) (s : RawMap k n l m) : Prop where
  guard : Guarded Γ Δ s
  lookup : ∀ (i : Fin n), ∃ j : Fin m,
    s.variables i = .var j ∧ Δ.lookup j = declImage (Γ.lookup i) s

private theorem ScopedRename.restrict (h : ScopedRename Γ Δ s) (face : Tope k) :
    ScopedRename (Γ.restrict face) (Δ.restrict (face.subst s.shapeTuple)) s :=
  ⟨h.guard.restrict face, h.lookup⟩

private theorem ScopedRename.domain (h : ScopedRename Γ Δ s) (ψ : Tope (k + arity)) :
    ScopedRename (Γ.domain arity ψ) (Δ.domain arity (ψ.subst (s.extendShapes arity).shapeTuple))
      (s.extendShapes arity) := by
  refine ⟨h.guard.domain ψ, fun i => ?_⟩
  obtain ⟨j, hj, ht⟩ := h.lookup i
  refine ⟨j, ?_, ?_⟩
  · change (s.extendShapes arity).variables ((root k n).shapeEarlier arity i) =
      .var ((root l m).shapeEarlier arity j)
    rw (config := { transparency := .default })
      [Substitution.variables_extendShapes, hj, Tm.reindex_var, Rename.variables_weakenShapes]
  · rw (config := { transparency := .default }) [Block.lookup_domain, ht, lookupImage_domain]

private theorem ScopedRename.bind (h : ScopedRename Γ Δ s) (A : TypeAt k n level) :
    ScopedRename (Γ.snoc A) (Δ.snoc (A.subst s)) s.bind := by
  refine ⟨?_, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · unfold Guarded
    rw (config := { transparency := .default }) [bind_shapeTuple]
    exact h.guard
  · refine ⟨Fin.last m, Substitution.variables_bind_bound s, ?_⟩
    rw (config := { transparency := .default }) [Block.lookup_last, lookupImage_bind_last]
    rfl
  · obtain ⟨j', hj, ht⟩ := h.lookup j
    refine ⟨j'.castSucc, ?_, ?_⟩
    · change s.bind.variables ((root k n).earlier j) = .var ((root l m).earlier j')
      rw (config := { transparency := .default })
        [Substitution.variables_bind_earlier, hj, Tm.reindex_var, Rename.variables_weakenTerm]
    · rw (config := { transparency := .default }) [Block.lookup_earlier, ht, lookupImage_bind_earlier]

private theorem ScopedRename.projectTerm (Γ : Block k n) (A : TypeAt k n level) :
    ScopedRename Γ (Γ.snoc A) (Substitution.weakenTerm (root k n)) := by
  refine ⟨?_, fun i => ⟨i.castSucc, rfl, Γ.lookup_earlier A i⟩⟩
  change Γ.guard.Entails (Γ.guard.subst (ShapeTuple.id k))
  rw [Tope.subst_id]
  exact entailsRefl _

private theorem ScopedRename.projectRestriction (Γ : Block k n) (φ : Tope k) :
    ScopedRename Γ (Γ.restrict φ) (Substitution.identity (root k n)) := by
  refine ⟨?_, fun i => ⟨i, rfl, (declImage_id _).symm⟩⟩
  change (Γ.guard.and φ).Entails (Γ.guard.subst (ShapeTuple.id k))
  rw [Tope.subst_id]
  exact entailsAndLeft _ _

private theorem ScopedRename.projectShapes (Γ : Block k n) (σ : ShapeTuple l k) (φ : Tope l)
    (h : φ.Entails (Γ.guard.subst σ)) :
    ScopedRename Γ (Γ.onShapes σ φ) (shapeMap σ n) :=
  ⟨h, fun i => ⟨i, rfl, Γ.lookup_onShapes σ φ i⟩⟩

private theorem ScopedRename.projectDomain (Γ : Block k n) (ψ : Tope (k + arity)) :
    ScopedRename Γ (Γ.domain arity ψ) (Substitution.weakenShapes (root k n) arity) :=
  projectShapes _ _ _ (entailsAndLeft _ _)

private def renameTransport : Transport where
  permitted := ScopedRename
  guarded h := h.guard
  varImage := by
    intro k n l m Γ Δ s i h hA
    obtain ⟨j, image, lookup⟩ := h.lookup i
    rw [image]
    change declTyped (declImage (Γ.lookup i) s) Δ (.var j)
    rw [← lookup]
    apply HasType.var
    change declFormed (Δ.lookup j) Δ
    rw [lookup]
    exact hA
  restrict face h := h.restrict face
  domain ψ h := h.domain ψ
  bind h _ := h.bind _

theorem Form.weakenTerm (h : Form Γ A) (B : TypeAt k n otherLevel) :
    Form (Γ.snoc B) (A.subst (Substitution.weakenTerm (root k n))) :=
  transportForm renameTransport h (ScopedRename.projectTerm Γ B)

theorem HasType.weakenTerm {t : Term k n} (h : HasType Γ t A) (B : TypeAt k n otherLevel) :
    HasType (Γ.snoc B) (t.subst (Substitution.weakenTerm (root k n)))
      (A.subst (Substitution.weakenTerm (root k n))) :=
  transportTyping renameTransport h (ScopedRename.projectTerm Γ B)

theorem Form.weakenShapes (h : Form Γ A) (ψ : Tope (k + arity)) :
    Form (Γ.domain arity ψ) (A.subst (Substitution.weakenShapes (root k n) arity)) :=
  transportForm renameTransport h (ScopedRename.projectDomain Γ ψ)

theorem HasType.weakenShapes {t : Term k n} (h : HasType Γ t A) (ψ : Tope (k + arity)) :
    HasType (Γ.domain arity ψ) (t.subst (Substitution.weakenShapes (root k n) arity))
      (A.subst (Substitution.weakenShapes (root k n) arity)) :=
  transportTyping renameTransport h (ScopedRename.projectDomain Γ ψ)

/-- Insert the new shape block before the coordinates already bound in a
domain. The weakening extends across the old coordinates, so occurrences
of those bound coordinates still refer to the last block. -/
theorem HasType.weakenBeforeShapes {ψ : Tope (k + arity)}
    {t : Term (k + arity) n} {B : TypeAt (k + arity) n level}
    (h : HasType (Γ.domain arity ψ) t B) (χ : Tope (k + extra)) :
    let s := (Substitution.weakenShapes (root k n) extra).extendShapes arity
    HasType ((Γ.domain extra χ).domain arity (ψ.subst s.shapeTuple)) (t.subst s) (B.subst s) :=
  transportTyping renameTransport h ((ScopedRename.projectDomain Γ χ).domain ψ)

theorem Form.restrict (h : Form Γ A) (φ : Tope k) : Form (Γ.restrict φ) A := by
  have h' := transportForm renameTransport h (ScopedRename.projectRestriction Γ φ)
  rw [Ty.subst_id] at h'
  exact h'

theorem HasType.restrict {t : Term k n} (h : HasType Γ t A) (φ : Tope k) :
    HasType (Γ.restrict φ) t A := by
  have h' := transportTyping renameTransport h (ScopedRename.projectRestriction Γ φ)
  rw [Tm.subst_id, Ty.subst_id] at h'
  exact h'

end Renaming


section TypedTransport

variable {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
  {A B : TypeAt k n level} {t u : Term k n}

private theorem OpenMap.ofImages (hg : Guarded Γ Δ s)
    (h : ∀ (i : Fin n), HasType Δ (s.variables i) ((Γ.lookup i).type.subst s)) :
    OpenMap Γ Δ s :=
  ⟨hg, fun i => (h i).formation, h⟩

theorem OpenMap.restrict (h : OpenMap Γ Δ s) (φ : Tope k) :
    OpenMap (Γ.restrict φ) (Δ.restrict (φ.subst s.shapeTuple)) s :=
  ⟨h.guard.restrict φ, fun i => (h.forms i).restrict _, fun i => (h.images i).restrict _⟩

theorem OpenMap.intoFace (h : OpenMap Γ Δ s) (φ : Tope k)
    (hf : Δ.guard.Entails (φ.subst s.shapeTuple)) :
    OpenMap (Γ.restrict φ) Δ s :=
  ⟨entailsAnd h.guard hf, h.forms, h.images⟩

theorem OpenMap.domain (h : OpenMap Γ Δ s) (ψ : Tope (k + arity)) :
    OpenMap (Γ.domain arity ψ) (Δ.domain arity (ψ.subst (s.extendShapes arity).shapeTuple))
      (s.extendShapes arity) := by
  refine ofImages (h.guard.domain ψ) fun i => ?_
  change declTyped (declImage ((Γ.domain arity ψ).lookup i) (s.extendShapes arity)) _
    ((s.extendShapes arity).variables ((root k n).shapeEarlier arity i))
  rw (config := { transparency := .default }) [lookupImage_domain,
    Substitution.variables_extendShapes, ← Tm.subst_ofRename]
  exact (h.images i).weakenShapes _

theorem OpenMap.bind (h : OpenMap Γ Δ s) (hA : Form Δ (A.subst s)) :
    OpenMap (Γ.snoc A) (Δ.snoc (A.subst s)) s.bind := by
  refine ofImages ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i)
  · unfold Guarded
    rw (config := { transparency := .default }) [bind_shapeTuple]
    exact h.guard
  · change declTyped (declImage ((Γ.snoc A).lookup (Fin.last n)) s.bind) _
      (s.bind.variables (root k n).bound)
    rw (config := { transparency := .default }) [lookupImage_bind_last, Substitution.variables_bind_bound]
    have ht := HasType.var (Γ := Δ.snoc (A.subst s)) (Fin.last m) (by
      change declFormed ((Δ.snoc (A.subst s)).lookup (Fin.last m)) _
      rw [Block.lookup_last]
      exact hA.weakenTerm _)
    change declTyped ((Δ.snoc (A.subst s)).lookup (Fin.last m)) _ (.var (Fin.last m)) at ht
    rw [Block.lookup_last] at ht
    exact ht
  · change declTyped (declImage ((Γ.snoc A).lookup j.castSucc) s.bind) _
      (s.bind.variables ((root k n).earlier j))
    rw (config := { transparency := .default }) [lookupImage_bind_earlier,
      Substitution.variables_bind_earlier, ← Tm.subst_ofRename]
    exact (h.images j).weakenTerm _

private def typedTransport : Transport where
  permitted := OpenMap
  guarded h := h.guard
  varImage i h _ := h.images i
  restrict face h := h.restrict face
  domain ψ h := h.domain ψ
  bind h hA := h.bind hA

theorem Form.subst (h : Form Γ A) (hs : OpenMap Γ Δ s) : Form Δ (A.subst s) :=
  transportForm typedTransport h hs

theorem HasType.subst (h : HasType Γ t A) (hs : OpenMap Γ Δ s) :
    HasType Δ (t.subst s) (A.subst s) :=
  transportTyping typedTransport h hs

theorem TypeEq.subst (h : TypeEq Γ A B) (hs : OpenMap Γ Δ s) :
    TypeEq Δ (A.subst s) (B.subst s) :=
  transportTypeEq typedTransport h hs

theorem TermEq.subst (h : TermEq Γ t u A) (hs : OpenMap Γ Δ s) :
    TermEq Δ (t.subst s) (u.subst s) (A.subst s) :=
  transportTermEq typedTransport h hs

theorem Safe.subst (h : Safe Γ t) (hs : OpenMap Γ Δ s) : Safe Δ (t.subst s) :=
  transportSafe typedTransport h hs

theorem MarkForm.subst {tag : Mark k n} (h : MarkForm Γ A tag) (hs : OpenMap Γ Δ s) :
    MarkForm Δ (A.subst s) (tag.subst s) :=
  transportMarkForm typedTransport h hs

theorem MarkIntro.subst {ψ : Tope (k + arity)}
    {tag : Mark (k + arity) n} {body : Term (k + arity) n}
    (h : MarkIntro Γ ψ tag body) (hs : OpenMap Γ Δ s) :
    MarkIntro Δ (ψ.subst (s.extendShapes arity).shapeTuple) (tag.subst (s.extendShapes arity))
      (body.subst (s.extendShapes arity)) :=
  transportMarkIntro typedTransport h hs

theorem OpenMap.comp {q r : Nat} {Ξ : Block q r} {v : RawMap l m q r}
    (hv : OpenMap Δ Ξ v) (hs : OpenMap Γ Δ s) : OpenMap Γ Ξ (v.comp s) := by
  refine ofImages ?_ fun i => ?_
  · unfold Guarded
    rw [Substitution.shapeTuple_comp]
    rw (config := { transparency := .default }) [Tope.subst_comp]
    exact hv.guard.entails hs.guard
  · rw (config := { transparency := .default }) [Substitution.variables_comp, Ty.subst_comp]
    exact (hs.images i).subst hv

end TypedTransport

section ContextValidity

variable {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
  {A B : TypeAt k n level} {t u : Term k n}

theorem Valid.lookup (h : Valid Γ) (i : Fin n) : Form Γ (Γ.lookup i).type := by
  induction h with
  | empty => exact i.elim0
  | snoc _ hA ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change declFormed (Block.lookup _ (Fin.last _)) _
      rw [Block.lookup_last]
      exact hA.weakenTerm _
    · change declFormed (Block.lookup _ j.castSucc) _
      rw [Block.lookup_earlier]
      exact (ih j).weakenTerm _

theorem Valid.variable (h : Valid Γ) (i : Fin n) : HasType Γ (.var i) (Γ.lookup i).type :=
  .var i (h.lookup i)

theorem Valid.restrict (h : Valid Γ) (φ : Tope k) : Valid (Γ.restrict φ) := by
  induction h with
  | empty => exact .empty
  | snoc _ hA ih => exact .snoc ih (hA.restrict _)

theorem Valid.onShapes (h : Valid Γ) (σ : ShapeTuple l k) (φ : Tope l)
    (hφ : φ.Entails (Γ.guard.subst σ)) : Valid (Γ.onShapes σ φ) := by
  induction h with
  | empty => exact .empty
  | snoc _ hA ih =>
    exact .snoc (ih hφ) (transportForm renameTransport hA (ScopedRename.projectShapes _ _ _ hφ))

theorem Valid.domain (h : Valid Γ) (ψ : Tope (k + arity)) : Valid (Γ.domain arity ψ) :=
  h.onShapes _ _ (entailsAndLeft _ _)

theorem OpenMap.identity (h : Valid Γ) : OpenMap Γ Γ (Substitution.identity (root k n)) := by
  refine ofImages ?_ fun i => ?_
  · change Γ.guard.Entails (Γ.guard.subst (ShapeTuple.id k))
    rw [Tope.subst_id]
    exact entailsRefl _
  · rw (config := { transparency := .default }) [Substitution.variables_identity, Ty.subst_id]
    exact h.variable i

end ContextValidity


section Insertions

variable {Γ : Block k n} {ψ : Tope (k + arity)} {A : TypeAt k n level} {t : Term k n}

private theorem singleProjection (t : Term k n) :
    (Substitution.single t).comp (Substitution.weakenTerm (root k n)) =
      Substitution.identity (root k n) := by
  apply Environment.root_ext
  · exact ShapeTuple.id_comp _
  · intro i
    change ((Substitution.single t).comp (Substitution.weakenTerm (root k n))).variables i = .var i
    rw [Substitution.variables_comp]
    change (Tm.var ((root k n).earlier i)).subst (Substitution.single t) = _
    rw [Tm.subst_var, Substitution.variables_single_earlier]

/-- After endpoint insertion, the retained path variable has the concrete
declaration from the original base to the inserted endpoint. -/
theorem pathBinder_single (A : TypeAt k n level) (a b : Term k n) :
    (pathBinder A a).subst (Substitution.single b) = .identity A a b := by
  change Ty.identity ((A.subst _).subst _) ((a.subst _).subst _)
    ((Tm.var ((root k n).bound)).subst (Substitution.single b)) = _
  rw (config := { transparency := .default })
    [← Ty.subst_comp, ← Tm.subst_comp, singleProjection, Ty.subst_id, Tm.subst_id,
      Tm.subst_var, Substitution.variables_single_bound]

theorem OpenMap.single (h : Valid Γ) (ht : HasType Γ t A) :
    OpenMap (Γ.snoc A) Γ (Substitution.single t) := by
  refine ofImages ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i)
  · change Γ.guard.Entails (Γ.guard.subst (ShapeTuple.id k))
    rw [Tope.subst_id]
    exact entailsRefl _
  · change declTyped (declImage ((Γ.snoc A).lookup (Fin.last n)) (Substitution.single t)) _
      ((Substitution.single t).variables (root k n).bound)
    rw (config := { transparency := .default }) [Block.lookup_last, Substitution.variables_single_bound]
    change HasType Γ t ((A.subst (Substitution.weakenTerm (root k n))).subst (Substitution.single t))
    rw [← Ty.subst_comp, singleProjection, Ty.subst_id]
    exact ht
  · change declTyped (declImage ((Γ.snoc A).lookup j.castSucc) (Substitution.single t)) _
      ((Substitution.single t).variables ((root k n).earlier j))
    rw (config := { transparency := .default }) [Block.lookup_earlier, declImage_comp, singleProjection,
      declImage_id, Substitution.variables_single_earlier]
    exact h.variable j

/-- In a valid block, a typed argument instantiates the product's codomain. -/
theorem HasType.apply {Γ : Block k n} {A : TypeAt k n domainLevel}
    {B : TypeAt k (n + 1) bodyLevel} {f a : Term k n}
    (hf : HasType Γ f (.pi (.mk A B))) (hΓ : Valid Γ) (ha : HasType Γ a A) :
    HasType Γ (.app (.mk A B) f a) (B.subst (Substitution.single a)) :=
  .app hf.formation hf ha (hf.formation.piPremises.2.subst (.single hΓ ha))

/-- The two body typings supply both abstractions at one and the same
dependent product. The binder and its annotations remain fixed. -/
theorem TermEq.abstractCongr {Γ : Block k n} {A : TypeAt k n domainLevel}
    {B : TypeAt k (n + 1) bodyLevel} {t u : Term k (n + 1)}
    (hPi : Form Γ (.pi (.mk A B))) (htu : TermEq (Γ.snoc A) t u B) :
    TermEq Γ (.lam (.mk A B) t) (.lam (.mk A B) u) (.pi (.mk A B)) :=
  .lamCongr (.lam hPi htu.typings.1) (.lam hPi htu.typings.2) htu

/-- Apply equal functions to equal arguments with the identical annotation.
The right result starts at B[b]. Single insertion converts it back to B[a]. -/
theorem TermEq.applyCongr {Γ : Block k n} {A : TypeAt k n domainLevel}
    {B : TypeAt k (n + 1) bodyLevel} {f g a b : Term k n}
    (hΓ : Valid Γ) (hfg : TermEq Γ f g (.pi (.mk A B))) (hab : TermEq Γ a b A) :
    TermEq Γ (.app (.mk A B) f a) (.app (.mk A B) g b) (B.subst (Substitution.single a)) := by
  have left := hfg.typings.1.apply hΓ hab.typings.1
  have right := hfg.typings.2.apply hΓ hab.typings.2
  have piParts := hfg.typings.1.formation.piPremises
  have same := TypeEq.singleInsertion piParts.1 piParts.2 hab left.formation right.formation
  have back := TypeEq.symm right.formation left.formation same
  exact .appCongr left (.convert right back left.formation) hfg hab

private theorem insertShapesProjection (tuple : ShapeTuple k arity) :
    (Substitution.insertShapes (Guard := Tope) (scope := root k n) arity tuple).comp
        (Substitution.weakenShapes (root k n) arity) =
      Substitution.identity (root k n) := by
  apply Environment.root_ext
  · exact ShapeTuple.insert_weaken _
  · intro
    rfl

theorem OpenMap.insertShapes {tuple : ShapeTuple k arity} (h : Valid Γ)
    (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) :
    OpenMap (Γ.domain arity ψ) Γ (Substitution.insertShapes (scope := root k n) arity tuple) := by
  refine ofImages ?_ fun i => ?_
  · change Γ.guard.Entails
      (.and ((Γ.guard.subst (ShapeTuple.weaken k arity)).subst tuple.insert) (ψ.subst tuple.insert))
    rw [← Tope.subst_comp, ShapeTuple.insert_weaken, Tope.subst_id]
    exact entailsAnd (entailsRefl _) hψ
  · change declTyped
      (declImage ((Γ.domain arity ψ).lookup i) (Substitution.insertShapes (scope := root k n) arity tuple))
      Γ (.var i)
    rw (config := { transparency := .default }) [Block.lookup_domain, declImage_comp,
      insertShapesProjection, declImage_id]
    exact h.variable i

theorem Form.atTuple {B : TypeAt (k + arity) n level} {tuple : ShapeTuple k arity}
    (h : Form (Γ.domain arity ψ) B) (hΓ : Valid Γ)
    (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) :
    Form Γ (instanceType B tuple) :=
  h.subst (OpenMap.insertShapes hΓ hψ)

/-- Evaluate any typed section, with result formation derived by tuple insertion. -/
theorem HasType.evaluate {B : TypeAt (k + arity) n level} {patches : PatchList (k + arity) n}
    {tag : Mark (k + arity) n} {tuple : ShapeTuple k arity}
    (h : HasType Γ t (.extension (.mk arity ψ B patches tag))) (hΓ : Valid Γ)
    (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) :
    HasType Γ (.eval (.mk arity ψ B patches tag) t tuple) (instanceType B tuple) := by
  have hE := h.formation
  refine HasType.eval hE h hψ ?_
  cases hE with
  | extension hB _ _ _ => exact hB.atTuple hΓ hψ

/-- A forced patch applies to any section. The patch endpoint is typed by the same
tuple in its face scope, and its position is part of the supplied selection. -/
theorem TermEq.forcePatch {B : TypeAt (k + arity) n level} {patches : PatchList (k + arity) n}
    {tag : Mark (k + arity) n} {tuple : ShapeTuple k arity}
    {i : Nat} {face : Tope (k + arity)} {value : Term (k + arity) n}
    (h : HasType Γ t (.extension (.mk arity ψ B patches tag))) (hΓ : Valid Γ)
    (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) (hi : PatchAt patches i face value)
    (hf : Γ.guard.Entails (face.subst tuple.insert)) :
    TermEq Γ (.eval (.mk arity ψ B patches tag) t tuple) (instanceTerm value tuple)
      (instanceType B tuple) := by
  refine .forced (h.evaluate hΓ hψ) ?_ h hψ hi hf
  cases h.formation with
  | extension _ hP _ _ =>
    exact (hP hi).subst ((OpenMap.insertShapes hΓ hψ).intoFace face hf)

end Insertions


section ShapeChange

variable {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}

theorem OpenMap.onShapes (h : Valid Γ) (σ : ShapeTuple l k) (φ : Tope l)
    (hφ : φ.Entails (Γ.guard.subst σ)) : OpenMap Γ (Γ.onShapes σ φ) (shapeMap σ n) := by
  refine ofImages hφ fun i => ?_
  change declTyped (declImage (Γ.lookup i) (shapeMap σ n)) (Γ.onShapes σ φ) (.var i)
  rw [← Block.lookup_onShapes]
  exact (h.onShapes σ φ hφ).variable i

/-- An image type uses the declaration's original prefix and only the corresponding
entries of the simultaneous environment. -/
theorem OpenMap.imagePrefix (hs : OpenMap Γ Δ s) (i : Fin n) :
    HasType Δ (s.variables i)
      ((Γ.telescope.lookupPrefix i).type.subst
        (s.comp (Substitution.prefixInclusion (root k n) i.val (Nat.le_of_lt i.isLt)))) := by
  change declTyped (declImage (Γ.telescope.lookupPrefix i) _) _ _
  rw (config := { transparency := .default }) [← declImage_comp, ← Block.lookup_eq]
  exact hs.images i

end ShapeChange

section PublicJudgments

variable {Γ : Block k n} {Δ : Block l m} {s : RawMap k n l m}
  {A B : TypeAt k n level} {t u : Term k n}

theorem CheckedTyping.formation (h : CheckedTyping Γ t A) : CheckedForm Γ A :=
  ⟨h.valid, h.derives.formation⟩

theorem CheckedTypeEq.formations (h : CheckedTypeEq Γ A B) : CheckedForm Γ A ∧ CheckedForm Γ B :=
  ⟨⟨h.valid, h.derives.formations.1⟩, ⟨h.valid, h.derives.formations.2⟩⟩

theorem CheckedTermEq.typings (h : CheckedTermEq Γ t u A) :
    CheckedTyping Γ t A ∧ CheckedTyping Γ u A :=
  ⟨⟨h.valid, h.derives.typings.1⟩, ⟨h.valid, h.derives.typings.2⟩⟩

theorem CheckedSafe.typing (h : CheckedSafe Γ t) : CheckedTyping Γ t .marked :=
  ⟨h.valid, h.derives.typing⟩

theorem CheckedForm.subst (h : CheckedForm Γ A) (hs : TypedMap Γ Δ s) :
    CheckedForm Δ (A.subst s) :=
  ⟨hs.domainValid, h.derives.subst hs.openMap⟩

theorem CheckedTyping.subst (h : CheckedTyping Γ t A) (hs : TypedMap Γ Δ s) :
    CheckedTyping Δ (t.subst s) (A.subst s) :=
  ⟨hs.domainValid, h.derives.subst hs.openMap⟩

theorem CheckedTypeEq.subst (h : CheckedTypeEq Γ A B) (hs : TypedMap Γ Δ s) :
    CheckedTypeEq Δ (A.subst s) (B.subst s) :=
  ⟨hs.domainValid, h.derives.subst hs.openMap⟩

theorem CheckedTermEq.subst (h : CheckedTermEq Γ t u A) (hs : TypedMap Γ Δ s) :
    CheckedTermEq Δ (t.subst s) (u.subst s) (A.subst s) :=
  ⟨hs.domainValid, h.derives.subst hs.openMap⟩

theorem CheckedSafe.subst (h : CheckedSafe Γ t) (hs : TypedMap Γ Δ s) : CheckedSafe Δ (t.subst s) :=
  ⟨hs.domainValid, h.derives.subst hs.openMap⟩

theorem TypedMap.identity (h : Valid Γ) : TypedMap Γ Γ (Substitution.identity (root k n)) :=
  ⟨h, h, .identity h⟩

theorem TypedMap.comp {q r : Nat} {Ξ : Block q r} {v : RawMap l m q r}
    (hv : TypedMap Δ Ξ v) (hs : TypedMap Γ Δ s) : TypedMap Γ Ξ (v.comp s) :=
  ⟨hs.codomainValid, hv.domainValid, hv.openMap.comp hs.openMap⟩

theorem TypedMap.restrict (hs : TypedMap Γ Δ s) (φ : Tope k) :
    TypedMap (Γ.restrict φ) (Δ.restrict (φ.subst s.shapeTuple)) s :=
  ⟨hs.codomainValid.restrict φ, hs.domainValid.restrict _, hs.openMap.restrict φ⟩

theorem TypedMap.domain (hs : TypedMap Γ Δ s) (ψ : Tope (k + arity)) :
    TypedMap (Γ.domain arity ψ) (Δ.domain arity (ψ.subst (s.extendShapes arity).shapeTuple))
      (s.extendShapes arity) :=
  ⟨hs.codomainValid.domain ψ, hs.domainValid.domain _, hs.openMap.domain ψ⟩

theorem TypedMap.bind (hs : TypedMap Γ Δ s) (hA : Form Γ A) :
    TypedMap (Γ.snoc A) (Δ.snoc (A.subst s)) s.bind :=
  let hA' := hA.subst hs.openMap
  ⟨hs.codomainValid.snoc hA, hs.domainValid.snoc hA', hs.openMap.bind hA'⟩

theorem TypedMap.onShapes (h : Valid Γ) (σ : ShapeTuple l k) (φ : Tope l)
    (hφ : φ.Entails (Γ.guard.subst σ)) : TypedMap Γ (Γ.onShapes σ φ) (shapeMap σ n) :=
  ⟨h, h.onShapes σ φ hφ, .onShapes h σ φ hφ⟩

theorem TypedMap.single (h : Valid Γ) (ht : HasType Γ t A) :
    TypedMap (Γ.snoc A) Γ (Substitution.single t) :=
  ⟨h.snoc ht.formation, h, .single h ht⟩

theorem TypedMap.insertShapes {ψ : Tope (k + arity)} {tuple : ShapeTuple k arity} (h : Valid Γ)
    (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) :
    TypedMap (Γ.domain arity ψ) Γ (Substitution.insertShapes (scope := root k n) arity tuple) :=
  ⟨h.domain ψ, h, .insertShapes h hψ⟩

end PublicJudgments


section Computation

/-- Compute with the shared product annotation at the instantiated codomain. -/
theorem TermEq.computeLam {Γ : Block k n} {A : TypeAt k n domainLevel}
    {B : TypeAt k (n + 1) bodyLevel} {body : Term k (n + 1)} {a : Term k n}
    (h : HasType Γ (.lam (.mk A B) body) (.pi (.mk A B)))
    (hb : HasType (Γ.snoc A) body B) (hΓ : Valid Γ) (ha : HasType Γ a A) :
    TermEq Γ (.app (.mk A B) (.lam (.mk A B) body) a)
      (body.subst (Substitution.single a)) (B.subst (Substitution.single a)) :=
  .piBeta (h.apply hΓ ha) (hb.subst (.single hΓ ha)) h hb ha

variable {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
  {patches : PatchList (k + arity) n} {tuple : ShapeTuple k arity}

theorem TermEq.computeAbs {tag : Mark (k + arity) n} {body : Term (k + arity) n}
    (h : HasType Γ (.abs (.mk arity ψ B patches tag) body) (.extension (.mk arity ψ B patches tag)))
    (hb : HasType (Γ.domain arity ψ) body B) (hΓ : Valid Γ)
    (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) :
    TermEq Γ (.eval (.mk arity ψ B patches tag) (.abs (.mk arity ψ B patches tag) body) tuple)
      (instanceTerm body tuple) (instanceType B tuple) :=
  .beta (h.evaluate hΓ hψ) (hb.subst (.insertShapes hΓ hψ)) h hb hψ

private theorem shapeMap_bind (σ : ShapeTuple l k) :
    (shapeMap σ n).bind = shapeMap σ (n + 1) := by
  apply Environment.root_ext
  · rfl
  · intro i
    let motive (j : Fin (n + 1)) :=
      ((shapeMap σ n).bind).variables (Fin.cast (by rfl) j) =
        (shapeMap σ (n + 1)).variables (Fin.cast (by rfl) j)
    change motive (Fin.cast (by rfl) i)
    refine Fin.lastCases (motive := motive) ?_ (fun j => ?_) _
    · exact Substitution.variables_bind_bound _
    · change (shapeMap σ n).bind.variables ((root k n).earlier j) = _
      rw (config := { transparency := .default }) [Substitution.variables_bind_earlier]
      rfl

/-- Evaluation of a moving section makes its instantiated observation safe.
The typing of the observation uses the shape lift under its ordinary binder,
followed by substitution of the evaluated term. -/
theorem Safe.evaluateMoving {observer : Term (k + arity) (n + 1)} {s : Term k n}
    (h : HasType Γ s (.extension (.mk arity ψ B patches (.moving observer))))
    (hΓ : Valid Γ) (hψ : Γ.guard.Entails (ψ.subst tuple.insert)) :
    Safe Γ (observationAt observer tuple (.eval (.mk arity ψ B patches (.moving observer)) s tuple)) := by
  have he := h.evaluate hΓ hψ
  refine Safe.movingEval ?_ he h hψ
  cases h.formation with
  | extension _ _ _ hObs =>
    cases hObs with
    | moving hB ho =>
      let sh := OpenMap.insertShapes hΓ hψ
      have obs := ho.subst (sh.bind (hB.subst sh))
      change
        HasType (Γ.snoc (instanceType B tuple))
          (observer.subst (shapeMap tuple.insert n).bind) .marked at obs
      rw (config := { transparency := .default }) [shapeMap_bind] at obs
      exact obs.subst (.single hΓ he)

end Computation

end Judgment
end RzkCore.C1
