import RzkBridge.OrdinalBasedJ
import RzkBridge.OrdinalShapeProduct
import RzkBridge.DirectActions

/-!
# Change of base for projected types, covers and restrictions

These invariants talk about the values of the evaluators. The
substitution data include cartesian changes of the named geometry.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Tests

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} (W : World μ L) (ctx : Context)

def ProjectionLaw (p : Expr) : Prop :=
  ∀ {Δ : TyCtx} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1} {keys : Hints},
    evaluated W ctx (here W ctx) G →
    Moves W.H ctx.types Δ G F t σ → Images W.H W.large keys G F Δ t σ →
    Aligned W.hints keys ctx.cubes ctx.types Δ t (.fst p) →
    Aligned W.hints keys ctx.cubes ctx.types Δ t (.snd p) →
    ∃ z : Entry μ G.1,
      Projected.read W.H W.large W.hints ctx.types G (.fst p) = some z.1 ∧
      run W.H W.large W.hints ctx.types G (.snd p) = some z ∧
      Projected.read W.H W.large keys Δ F ((Expr.fst p).substTerm ctx.cubes t) =
        some (pull σ z).1 ∧
      run W.H W.large keys Δ F ((Expr.snd p).substTerm ctx.cubes t) = some (pull σ z)

variable {W ctx} {p x y A a : Expr} {φ ψ : Tope} {l k : Level}

theorem projections (tel : Telescope W.H ctx.types)
    (hl : L.Allows l) (u : Form W.H ctx.types (.univ l) k)
    (d : Typing W.H W.hints ctx.cubes ctx.types p (.sigma (.univ l) (.var 0)))
    (left : W.hints ctx.types (.fst p) = some (.univ l, .var 0))
    (right : W.hints ctx.types (.snd p) = some (.univ l, .var 0)) :
    ProjectionLaw W ctx p := by
  intro Δ G F t σ keys e m images fst snd
  obtain ⟨G', e', _, _, vars⟩ := tel.compute (hμ := W.large) (here W ctx)
  have eq := Option.some.inj (e'.symm.trans e)
  subst G'
  exact Projected.action hl u d left right vars m images fst snd

section Paste

open Horizontal

def PasteLaw (W : World μ L) (ctx : Context) (φ ψ : Tope) (x y A : Expr) : Prop :=
  ∀ {Δ : TyCtx} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1} {keys : Hints}
    {other : Atlas μ} {c : Cover G.1} {d : Cover F.1},
    evaluated W ctx (here W ctx) G →
    Moves W.H ctx.types Δ G F t σ → Images W.H W.large keys G F Δ t σ →
    Aligned W.hints keys ctx.cubes ctx.types Δ t x →
    Aligned W.hints keys ctx.cubes ctx.types Δ t y →
    select W.atlas ctx G φ ψ = some c →
    select other (ctx.retype Δ) F φ ψ = some d → Change c d σ →
    ∃ (X : RealizedTable μ μ G.1) (s : Section (ordinalSplit μ) X),
      evaluate W.H W.large ctx.types G A = some X ∧
      evaluateOr W.H W.large W.hints W.atlas ctx G X φ x ψ y = some s ∧
      evaluate W.H W.large Δ F (A.substTerm ctx.cubes t) = some (X.reindex σ) ∧
      evaluateOr W.H W.large keys other (ctx.retype Δ) F (X.reindex σ)
        φ (x.substTerm ctx.cubes t) ψ (y.substTerm ctx.cubes t) =
          some ((ordinalComprehension μ).reindex σ s)

theorem pastes (r : Rule W.H W.hints ctx φ ψ x y A l)
    (q : Placed W.H W.large W.hints W.atlas (here W ctx) ctx φ ψ x y A) :
    PasteLaw W ctx φ ψ x y A := by
  intro Δ G F t σ keys other c d e m images hx hy hit next change
  exact r.action (base := W.base) (atlas' := other) q e m images hx hy hit next change

/-- The second atlas is constructed from the given one on this
test. No global atlas closed under every change of base is assumed. -/
theorem PasteLaw.tests (t : ContextLaw W ctx) (a : PasteLaw W ctx φ ψ x y A)
    (q : Placed W.H W.large W.hints W.atlas (here W ctx) ctx φ ψ x y A)
    {D : BisimplicialSet.{u}} (g : D ⟶ here W ctx) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (p : G.1 ⟶ here W ctx) (r : F.1 ⟶ D)
      (c : Cover G.1) (other : Atlas μ),
      evaluated W ctx (here W ctx) G ∧ evaluated W ctx D F ∧
      Projects _ G p ∧ Projects _ F r ∧ σ ≫ p = r ≫ g ∧
      select W.atlas ctx G φ ψ = some c ∧
      select other ctx F φ ψ = some (c.pullbackCover σ) ∧
      ∃ (X : RealizedTable μ μ G.1) (s : Section (ordinalSplit μ) X),
        evaluate W.H W.large ctx.types G A = some X ∧
        evaluateOr W.H W.large W.hints W.atlas ctx G X φ x ψ y = some s ∧
        evaluate W.H W.large ctx.types F A = some (X.reindex σ) ∧
        evaluateOr W.H W.large W.hints other ctx F (X.reindex σ)
          φ x ψ y = some ((ordinalComprehension μ).reindex σ s) := by
  obtain ⟨G, F, σ, p, r, e, f, s, u, h, ren, m⟩ := t g
  obtain ⟨c, hit, _⟩ := q e
  obtain ⟨points, _, left, right⟩ := selected hit
  let d := c.pullbackCover σ
  let change := c.comparison σ
  let other := atCover ctx φ ψ F (points.pull σ) d
  have next : select other ctx F φ ψ = some d :=
    atCover_eq (left.pull change.leftExact) (right.pull change.rightExact)
  have law := a (other := other) (d := d) e m (Images.renaming ren)
    (Aligned.refl _ _ _ _) (Aligned.refl _ _ _ _) hit next change
  simp only [Expr.substTerm_id] at law
  exact ⟨G, F, σ, p, r, c, other, e, f, s, u, h, hit, next, law⟩

end Paste

section Restrictions

open Restricted Restricted.Extension

local notation "P" => ordinalComprehension μ

def RestrictionLaw (W : World μ L) (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) : Prop :=
  ∀ {Δ : TyCtx} {G F : Tel μ} {t : TermSubst} {σ : F.1 ⟶ G.1} {keys : Hints}
    {other : Horizontal.Atlas μ} {faces : Faces other}
    {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    {c : Cut W.atlas ctx G φ} {d : Cut other (ctx.retype Δ) F φ} {k : d.F.1 ⟶ c.F.1},
    evaluated W ctx (here W ctx) G →
    W.faces ctx G φ = some c → faces (ctx.retype Δ) F φ = some d →
    telescope W.H W.large (base ctx.cubes (φ :: ctx.topes)) Δ = some d.F →
    IsPullback k d.i c.i σ →
    Moves W.H ctx.types Δ G F t σ → Moves W.H ctx.types Δ c.F d.F t k →
    Images W.H W.large keys c.F d.F Δ t k →
    Compatible W.hints keys (ctx.withFace φ) Δ t W.atlas other c.F d.F k a →
    ∃ o : Output G,
      build W.H W.large W.hints W.faces W.base ctx G A φ a = some o ∧
      build W.H W.large keys faces base (ctx.retype Δ) F (A.substTerm ctx.cubes t)
        φ (a.substTerm ctx.cubes t) = some (o.reindex (F := F) σ)

theorem restrictions (r : Rule W.H W.large W.hints W.faces W.base ctx A φ a l) :
    RestrictionLaw W ctx A φ a := by
  intro Δ G F t σ keys other faces base c d k e hit next target square m n images compat
  exact r.action (faces' := faces) (base' := base) e hit next target square m n images compat

variable {atlas : Horizontal.Atlas μ} {G : Tel μ} (c : Cut atlas ctx G φ)
    (X : RealizedTable μ μ G.1) (v : Section (ordinalSplit μ) (X.reindex c.i))

attribute [local instance] Cut.mono

def CartesianLaw : Prop :=
  ∀ {D S : BisimplicialSet.{u}} {σ : D ⟶ G.1} {j : S ⟶ D} {k : S ⟶ c.F.1}
    (face : IsPullback k j c.i σ),
    letI := face.mono_snd_of_mono
    let b := (c.trace X v).pull face (X.display_reindex σ)
    let h := c.pull_reedy (X := X) (v := v) face
    ∃ e : (c.table X v).reindex σ = (X.reindex σ).restriction b h,
      ((c.forget X v).reindex σ).transport e rfl = (X.reindex σ).restrictionForget b h ∧
      ∀ z : Section (ordinalSplit μ) (c.table X v),
        ((X.reindex σ).restrictionSections b h (((P).reindex σ z).transport e)).val =
          (P).reindex σ ((P).mapSection (c.forget X v) z)

def BoundaryLaw : Prop :=
  ∀ {D : BisimplicialSet.{u}} (f : D ⟶ (full c X v).1) (p : D ⟶ c.F.1),
    f ≫ drop c X v = p ≫ c.i →
    pull f (μ := μ) ⟨_, value c X v⟩ = pull p ⟨_, v⟩

/-- Factor the actual test through the face extension. This also
identifies the tables at the two ends of the square, before quotienting
values by universe lifts. -/
theorem boundary : BoundaryLaw c X v := by
  intro D f p h
  obtain ⟨g, hg, hf⟩ := ((P).square c.i (c.table X v)).lift p f h
  change g ≫ project c X v = p at hg
  change g ≫ inc c X v = f at hf
  rw [← hf, ← hg, pull_comp, pull_comp, face_entry]

/-- Compare on every further generalized test of any section of the
restriction. A section of the original restriction is never required. -/
theorem tested {D S : BisimplicialSet.{u}} (σ : D ⟶ G.1)
    (z : Section (ordinalSplit μ) ((c.table X v).reindex σ))
    (j : S ⟶ D) (k : S ⟶ c.F.1) (eq : j ≫ σ = k ≫ c.i) :
    let f := ((P).pair σ (c.table X v) z).val
    pull j (pull f (μ := μ) ⟨_, value c X v⟩) = pull k ⟨_, v⟩ := by
  let f := (P).pair σ (c.table X v) z
  have proj : f.val ≫ drop c X v = σ := f.property
  exact (pull_comp _ _ _).symm.trans (boundary c X v _ k (by rw [Category.assoc, proj, eq]))

private theorem along {D : BisimplicialSet.{u}} (f : D ⟶ (full c X v).1)
    (σ : D ⟶ G.1) (z : Section (ordinalSplit μ) ((c.table X v).reindex σ))
    (eq : f ≫ drop c X v = σ) (hit : pull f (top (c.table X v)) = ⟨_, z⟩) :
    pull f (μ := μ) ⟨_, value c X v⟩ =
      ⟨_, (P).mapSection ((c.forget X v).reindex σ) z⟩ := by
  subst σ
  have same : (P).reindex f ((P).generic (c.table X v)) = z := eq_of_heq (Sigma.mk.inj hit).2
  rw [RealizedTable.Hom.reindex_comp, ← same]
  exact pack rfl (((c.forget X v).reindex (drop c X v)).mapSection_reindex f _)

def ArgumentLaw : Prop :=
  ∀ {D : BisimplicialSet.{u}} (σ : D ⟶ G.1)
    (z : Section (ordinalSplit μ) ((c.table X v).reindex σ)),
    pull ((P).pair σ (c.table X v) z).val (μ := μ) ⟨_, value c X v⟩ =
      ⟨_, (P).mapSection ((c.forget X v).reindex σ) z⟩

/-- Substituting an arbitrary argument for the newest variable computes
the actual action of the pulled-back coercion on that argument. -/
theorem arguments : ArgumentLaw c X v :=
  fun σ z => along c X v _ σ z ((P).pair σ (c.table X v) z).property (top_pair _ _ _)

def ExtendedLaw (W : World μ L) (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) : Prop :=
  RestrictionLaw W ctx A φ a ∧
  ∃ (G : Tel μ) (c : Cut W.atlas ctx G φ) (X : RealizedTable μ μ G.1)
    (v : Section (ordinalSplit μ) (X.reindex c.i)),
    evaluated W ctx (here W ctx) G ∧ W.faces ctx G φ = some c ∧
    build W.H W.large W.hints W.faces W.base ctx G A φ a = some (c.output X v) ∧
    Restricted.boundary W.H W.large W.hints W.atlas (ctx.withFace φ) c.F (X.reindex c.i) a =
      some v ∧ CartesianLaw c X v ∧ BoundaryLaw c X v ∧ ArgumentLaw c X v

theorem extendedLaw (r : Rule W.H W.large W.hints W.faces W.base ctx A φ a l) :
    ExtendedLaw W ctx A φ a := by
  obtain ⟨G, ok, _, _⟩ := r.tel.ready (base := W.base) (hμ := W.large) r.scope
  obtain ⟨_, c, X, v, _, hit, _, _, b, _, _, y, _⟩ := r.compute ok.1
  exact ⟨restrictions r, G, c, X, v, ok.1, hit, b, y,
    fun s => c.natural (X := X) (v := v) s, boundary c X v, arguments c X v⟩

end Restrictions

end
end RzkBridge.Direct.Tests

/-!
# Direct compatible-section soundness

Each step has a raw judgment and a concrete substitution law. The
induction computes both. Erasure concerns the Core judgment relation;
no claim about acceptance by a certificate checker is required.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct

open Formation Substitution Terms Tests
open Restricted.Extension

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits}

/-- The rule tag distinguishes different synthesis and comparison
rules with the same erasure. -/
inductive Step where
  | context (ctx : Context)
  | form (ctx : Context) (A : Expr) (l : Level)
  | member (ctx : Context) (A : Expr) (l : Level)
  | term (ctx : Context) (a A : Expr)
  | equal (ctx : Context) (a b A : Expr)
  | projected (ctx : Context) (p : Expr)
  | projectedBeta (ctx : Context) (a b : Expr)
  | paste (ctx : Context) (φ ψ : Tope) (x y A : Expr) (l : Level)
  | left (ctx : Context) (φ ψ : Tope) (x y A : Expr) (l : Level)
  | right (ctx : Context) (φ ψ : Tope) (x y A : Expr) (l : Level)
  | prescribe (ctx : Context) (a A : Expr)
  | restrict (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) (l : Level)
  | forget (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) (l : Level)
  | cast (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) (l : Level)
  | boundary (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) (l : Level)

def Step.raw : Step → Judgment
  | .context ctx => .isContext ctx
  | .form ctx A l => .isType ctx A l
  | .member ctx A l => .hasType ctx A (.univ l)
  | .term ctx a A => .hasType ctx a A
  | .equal ctx a b A => .termEq ctx a b A
  | .projected ctx p => .hasType ctx (.snd p) (.fst p)
  | .projectedBeta ctx a b => .termEq ctx (.snd (.pair a b)) b (.fst (.pair a b))
  | .paste ctx φ ψ x y A _ => .hasType ctx (.recOr φ x ψ y) A
  | .left ctx φ ψ x y A _ => .convTerm ctx (.recOr φ x ψ y) x A
  | .right ctx φ ψ x y A _ => .convTerm ctx (.recOr φ x ψ y) y A
  | .prescribe ctx a A => .hasType ctx a A
  | .restrict ctx A φ a l => .isType ctx (.restrict A φ a) l
  | .forget ctx A φ a _ => .subType ctx (.restrict A φ a) A (.lam (.restrict A φ a) (.var 0))
  | .cast ctx A φ a _ => .hasType (extended ctx A φ a) (castVar A φ a) (weak A)
  | .boundary ctx A φ a _ =>
      .convTerm ((extended ctx A φ a).withFace φ) (castVar A φ a) (weak a) (weak A)

variable (W : World μ L) (ctx : Context)

def Located (φ : Tope) : Prop :=
  ∀ ⦃G : Tel μ⦄, evaluated W ctx (here W ctx) G →
    ∃ c, W.faces ctx G φ = some c ∧
      evaluated W ctx (W.base ctx.cubes (φ :: ctx.topes)) c.F

/-- Both keys must select the program computed for this very cut
and this very restriction. -/
def Installed (A : Expr) (φ : Tope) (a : Expr) : Prop :=
  ∀ ⦃G : Tel μ⦄ ⦃c : Restricted.Cut W.atlas ctx G φ⦄
    ⦃X : RealizedTable μ μ G.1⦄ ⦃v : Section (ordinalSplit μ) (X.reindex c.i)⦄,
    evaluated W ctx (here W ctx) G → W.faces ctx G φ = some c →
    Restricted.build W.H W.large W.hints W.faces W.base ctx G A φ a = some (c.output X v) →
    Restricted.boundary W.H W.large W.hints W.atlas (ctx.withFace φ) c.F (X.reindex c.i) a =
      some v →
    let δ := extended ctx A φ a
    let Q := program W.H W.large W.hints c X v A a
    W.charts δ = Q δ ∧ W.charts (δ.withFace φ) = Q (δ.withFace φ)

abbrev Scoped := ctx.topes.all (Tope.checkScope ctx.cubes) = true

inductive Derivation : Step → Prop where
  | context {ctx : Context} :
      Telescope W.H ctx.types → Scoped ctx → W.charts ctx = none →
      Derivation (.context ctx)
  | form {ctx : Context} {A : Expr} {l : Level} :
      Derivation (.context ctx) → Form W.H ctx.types A l → Derivation (.form ctx A l)
  | member {ctx : Context} {A : Expr} {l : Level} :
      Derivation (.form ctx A l) → Derivation (.member ctx A l)
  | term {ctx : Context} {a A : Expr} :
      Derivation (.context ctx) → Typing W.H W.hints ctx.cubes ctx.types a A →
      Derivation (.term ctx a A)
  | equal {ctx : Context} {a b A : Expr} :
      Derivation (.context ctx) → Comparison W.H W.hints ctx.cubes ctx.types a b A →
      Derivation (.equal ctx a b A)
  | projected {ctx : Context} {l k : Level} {p : Expr} :
      Derivation (.term ctx p (.sigma (.univ l) (.var 0))) →
      L.Allows l → Form W.H ctx.types (.univ l) k →
      W.hints ctx.types (.fst p) = some (.univ l, .var 0) →
      W.hints ctx.types (.snd p) = some (.univ l, .var 0) →
      Derivation (.projected ctx p)
  | projectedBeta {ctx : Context} {l k : Level} {a b : Expr} :
      Derivation (.term ctx a (.univ l)) → Derivation (.term ctx b a) →
      L.Allows l → Form W.H ctx.types (.univ l) k → Admissible ctx.types (.univ l) a →
      a.checkScope ctx.cubes ctx.types.length = true →
      b.checkScope ctx.cubes ctx.types.length = true →
      W.hints ctx.types (.pair a b) = some (.univ l, .var 0) →
      W.hints ctx.types (.fst (.pair a b)) = some (.univ l, .var 0) →
      W.hints ctx.types (.snd (.pair a b)) = some (.univ l, .var 0) →
      Derivation (.projectedBeta ctx a b)
  | paste {ctx : Context} {φ ψ : Tope} {x y A : Expr} {l : Level} :
      Derivation (.form ctx A l) → Derivation (.term ctx x A) → Derivation (.term ctx y A) →
      φ.checkScope ctx.cubes = true → ψ.checkScope ctx.cubes = true →
      TopeEntails ctx.cubes ctx.topes (.disj φ ψ) →
      Horizontal.Placed W.H W.large W.hints W.atlas (here W ctx) ctx φ ψ x y A →
      Derivation (.paste ctx φ ψ x y A l)
  | left {ctx : Context} {φ ψ : Tope} {x y A : Expr} {l : Level} :
      Derivation (.paste ctx φ ψ x y A l) → TopeEntails ctx.cubes ctx.topes φ →
      Derivation (.left ctx φ ψ x y A l)
  | right {ctx : Context} {φ ψ : Tope} {x y A : Expr} {l : Level} :
      Derivation (.paste ctx φ ψ x y A l) → TopeEntails ctx.cubes ctx.topes ψ →
      Derivation (.right ctx φ ψ x y A l)
  | plain {ctx : Context} {a A : Expr} :
      Derivation (.term ctx a A) → Derivation (.prescribe ctx a A)
  | covered {ctx : Context} {φ ψ : Tope} {x y A : Expr} {l : Level} :
      Derivation (.paste ctx φ ψ x y A l) → Derivation (.prescribe ctx (.recOr φ x ψ y) A)
  | restrict {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivation (.form ctx A l) → Derivation (.prescribe (ctx.withFace φ) a A) →
      φ.checkScope ctx.cubes = true → Located W ctx φ → Derivation (.restrict ctx A φ a l)
  | forget {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivation (.restrict ctx A φ a l) → Derivation (.forget ctx A φ a l)
  | cast {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivation (.forget ctx A φ a l) →
      (Expr.restrict A φ a).checkScope ctx.cubes ctx.types.length = true →
      Installed W ctx A φ a → Derivation (.cast ctx A φ a l)
  | boundary {ctx : Context} {A a : Expr} {φ : Tope} {l : Level} :
      Derivation (.cast ctx A φ a l) → Derivation (.boundary ctx A φ a l)

abbrev OnBase :=
  Telescope W.H ctx.types ∧ Scoped ctx ∧ W.charts ctx = none ∧ ContextLaw W ctx

abbrev OnCover (φ ψ : Tope) (x y A : Expr) (l : Level) :=
  Horizontal.Rule W.H W.hints ctx φ ψ x y A l ∧
  Horizontal.Placed W.H W.large W.hints W.atlas (here W ctx) ctx φ ψ x y A ∧
  PasteLaw W ctx φ ψ x y A ∧ SectionLaw W ctx x A ∧ SectionLaw W ctx y A

def AtFace (a A : Expr) : Prop :=
  Restricted.Prescription W.H W.large W.hints W.atlas W.base ctx A a ∧
    (SectionLaw W ctx a A ∨ ∃ φ ψ x y, a = .recOr φ x ψ y ∧ PasteLaw W ctx φ ψ x y A)

abbrev OnCut (A : Expr) (φ : Tope) (a : Expr) (l : Level) :=
  Restricted.Rule W.H W.large W.hints W.faces W.base ctx A φ a l ∧
  ExtendedLaw W ctx A φ a ∧ FamilyLaw W ctx A l ∧
  OnBase W (ctx.withFace φ) ∧ AtFace W (ctx.withFace φ) a A

def Stable : Step → Prop
  | .context γ => OnBase W γ
  | .form γ A l | .member γ A l =>
    OnBase W γ ∧ Form W.H γ.types A l ∧ FamilyLaw W γ A l
  | .term γ a A =>
    OnBase W γ ∧ Typing W.H W.hints γ.cubes γ.types a A ∧ SectionLaw W γ a A
  | .equal γ a b A => OnBase W γ ∧ EqualityLaw W γ a b A
  | .projected γ p => OnBase W γ ∧ ProjectionLaw W γ p
  | .projectedBeta γ a b =>
    OnBase W γ ∧ ProjectionLaw W γ (.pair a b) ∧ SectionLaw W γ b a
  | .paste γ φ ψ x y A l | .left γ φ ψ x y A l | .right γ φ ψ x y A l =>
    OnBase W γ ∧ OnCover W γ φ ψ x y A l
  | .prescribe γ a A => OnBase W γ ∧ AtFace W γ a A
  | .restrict γ A φ a l | .forget γ A φ a l => OnBase W γ ∧ OnCut W γ A φ a l
  | .cast γ A φ a l | .boundary γ A φ a l =>
    OnBase W γ ∧ OnCut W γ A φ a l ∧ Installed W γ A φ a ∧
      (Expr.restrict A φ a).checkScope γ.cubes γ.types.length = true

variable {W ctx} {A a : Expr} {φ : Tope} {l : Level}

theorem install (r : Restricted.Rule W.H W.large W.hints W.faces W.base ctx A φ a l)
    (empty : W.charts (extended ctx A φ a) = none)
    (face : W.charts ((extended ctx A φ a).withFace φ) = none) :
    ∃ Q : Program μ, (∀ j, W.model.Valid j → (W.add Q).model.Valid j) ∧
      Installed (W.add Q) ctx A φ a ∧ Q ctx = none ∧ Q (ctx.withFace φ) = none := by
  obtain ⟨_, G, c, X, v, e, hit, build, b, _⟩ := extendedLaw r
  let Q := program W.H W.large W.hints c X v A a
  have prior (γ : Context) (eq : γ.types = ctx.types) : Q γ = none := by
    unfold Q program
    split
    · subst γ
      have h := congrArg List.length eq
      simp [extended, Context.withTerm] at h
    split
    · subst γ
      have h := congrArg List.length eq
      simp [extended, Context.withTerm, Context.withFace] at h
    rfl
  refine ⟨Q, fun _ h => World.preserve_extension h, ?_, prior ctx rfl, prior _ rfl⟩
  intro F d Y z f next built read
  have eq := Option.some.inj (e.symm.trans f)
  subst F
  have eq := Option.some.inj (hit.symm.trans next)
  subst d
  have eq : X = Y := congrArg Restricted.Output.ambient (Option.some.inj (build.symm.trans built))
  subst Y
  have eq := Option.some.inj (b.symm.trans read)
  subst z
  simp [World.add, empty, face, Q]

theorem Installed.sound (r : Restricted.Rule W.H W.large W.hints W.faces W.base ctx A φ a l)
    (scope : (Expr.restrict A φ a).checkScope ctx.cubes ctx.types.length = true)
    (i : Installed W ctx A φ a) :
    let t := (Step.cast ctx A φ a l).raw
    let b := (Step.boundary ctx A φ a l).raw
    (Derivable L t ∧ W.model.Valid t) ∧ (Derivable L b ∧ W.model.Valid b) := by
  obtain ⟨G, c, X, v, e, hit, b, q, ⟨dt, t⟩, ⟨du, u⟩, _⟩ := Restricted.Extension.sound r scope
  obtain ⟨full, face⟩ := i e hit b q
  let Q := program W.H W.large W.hints c X v A a
  have f : (Q (extended ctx A φ a)).isSome := by simp [Q, program]
  have h : (Q ((extended ctx A φ a).withFace φ)).isSome := by
    unfold Q program
    split <;> simp
  exact ⟨⟨dt, (World.same_chart full f rfl).mpr t⟩,
    du, (World.same_chart face h rfl).mpr u⟩

private theorem viaFallback {j : Judgment} (h : W.charts j.context = none)
    (v : W.main.Valid j) : W.model.Valid j :=
  (World.ordinary_at h).mpr v

/-- Simultaneous induction for the annotated ordinary and horizontal
rules. On each branch the unannotated judgment, shared interpretation
and change-of-base law are proved together. -/
theorem Derivation.sound {s : Step} (d : Derivation W s) :
    Derivable L s.raw ∧ W.model.Valid s.raw ∧ Stable W s := by
  induction d with
  | @context γ t scope free =>
    obtain ⟨G, ready, _⟩ := t.ready (ctx := γ) (base := W.base) (hμ := W.large) scope
    exact ⟨ready.2.1, viaFallback free ⟨G, ready⟩, t, scope, free, contexts t⟩
  | @form γ A l _ u ih =>
    obtain ⟨_, _, t, scope, free, tests⟩ := ih
    have h := (u.sound (ctx := γ) (base := W.base) (hμ := W.large) t scope).1
    exact ⟨h.1, viaFallback free (World.lift_form h.2), ⟨t, scope, free, tests⟩, u, families u⟩
  | @member γ A l _ ih =>
    obtain ⟨raw, _, base, u, law⟩ := ih
    have h := (u.sound (ctx := γ) (base := W.base) (hμ := W.large) base.1 base.2.1).2
    exact ⟨.memberOfType raw, viaFallback base.2.2.1 (World.lift_form h.2), base, u, law⟩
  | @term γ a A _ u ih =>
    have b := ih.2.2
    have h := u.sound (ctx := γ) (base := W.base) (hμ := W.large) b.1 b.2.1
    exact ⟨h.1, viaFallback b.2.2.1 (World.lift_term h.2), b, u, sections b.1 u⟩
  | @equal γ a b A _ u ih =>
    have c := ih.2.2
    have h := u.sound (ctx := γ) (base := W.base) (hμ := W.large) c.1 rfl rfl c.2.1
    exact ⟨h.1, viaFallback c.2.2.1 (World.lift_term h.2), c, comparisons c.1 c.2.1 u⟩
  | @projected γ l k p _ hl u left right ih =>
    obtain ⟨_, _, b, d, _⟩ := ih
    have h := Projected.snd (ctx := γ) (base := W.base) (hμ := W.large)
      (atlas := W.atlas) b.1 b.2.1 hl d left right
    exact ⟨h.1, viaFallback b.2.2.1 (Restricted.lifted h.2), b,
      projections b.1 hl u d left right⟩
  | @projectedBeta γ l k a b _ _ hl u adm sa sb both left right ia ib =>
    obtain ⟨_, _, c, da, _⟩ := ia
    obtain ⟨_, _, _, db, act⟩ := ib
    have h := Projected.sndBeta (ctx := γ) (base := W.base) (hμ := W.large)
      (atlas := W.atlas) c.1 c.2.1 hl u da db sa sb both left right
    have w : Form W.H ((.id, .univ l) :: γ.types) (.var 0) l :=
      .basic ((PrincipalLevel.var rfl).universeType hl)
    exact ⟨h.1, viaFallback c.2.2.1 (Restricted.lifted h.2), c,
      projections c.1 hl u (.pair u w da db adm both) left right, act⟩

  | @paste γ φ ψ x y A l _ _ _ sx sy ent placed i ix iy =>
    obtain ⟨_, _, b, u, _⟩ := i
    obtain ⟨_, _, _, dx, ax⟩ := ix
    obtain ⟨_, _, _, dy, ay⟩ := iy
    have r : Horizontal.Rule W.H W.hints γ φ ψ x y A l :=
      ⟨b.1, b.2.1, u, dx, dy, sx, sy, ent⟩
    have h := r.sound (base := W.base) placed
    exact ⟨h.1, viaFallback b.2.2.1 (World.lift_paste h.2), b, r, placed, pastes r placed, ax, ay⟩
  | left _ ent ih =>
    obtain ⟨_, _, b, q⟩ := ih
    have h := q.1.betaLeft (base := W.base) q.2.1 ent
    exact ⟨h.1, viaFallback b.2.2.1 (World.lift_paste h.2), b, q⟩
  | right _ ent ih =>
    obtain ⟨_, _, b, q⟩ := ih
    have h := q.1.betaRight (base := W.base) q.2.1 ent
    exact ⟨h.1, viaFallback b.2.2.1 (World.lift_paste h.2), b, q⟩
  | plain _ ih =>
    obtain ⟨raw, valid, b, t, law⟩ := ih
    exact ⟨raw, valid, b, .term t, .inl law⟩
  | covered _ ih =>
    obtain ⟨raw, valid, b, r, p, law, _⟩ := ih
    exact ⟨raw, valid, b, .paste r p, .inr ⟨_, _, _, _, rfl, law⟩⟩
  | @restrict γ A a φ l _ _ guard located i j =>
    obtain ⟨raw, _, b, u, law⟩ := i
    obtain ⟨term, _, base, v⟩ := j
    have r : Restricted.Rule W.H W.large W.hints W.faces W.base γ A φ a l :=
      ⟨b.1, b.2.1, guard, u, v.1, located⟩
    exact ⟨.restrictForm raw term, viaFallback b.2.2.1 r.sound.1.2, b, r, extendedLaw r, law, base, v⟩
  | forget _ ih =>
    obtain ⟨raw, _, b, q⟩ := ih
    exact ⟨.restrictForget raw, viaFallback b.2.2.1 q.1.sound.2.2, b, q⟩
  | cast _ scope installed ih =>
    obtain ⟨_, _, b, q⟩ := ih
    have h := (installed.sound q.1 scope).1
    exact ⟨h.1, h.2, b, q, installed, scope⟩
  | boundary _ ih =>
    obtain ⟨_, _, b, q, i, scope⟩ := ih
    have h := (i.sound q.1 scope).2
    exact ⟨h.1, h.2, b, q, i, scope⟩

theorem Derivation.ofRule (r : Restricted.Rule W.H W.large W.hints W.faces W.base ctx A φ a l)
    (empty : W.charts ctx = none) (face : W.charts (ctx.withFace φ) = none) :
    Derivation W (.restrict ctx A φ a l) := by
  have t : Derivation W (.context ctx) := .context r.tel r.scope empty
  have f : Derivation W (.context (ctx.withFace φ)) := by
    refine .context r.tel ?_ face
    change (φ :: ctx.topes).all (Tope.checkScope ctx.cubes) = true
    simp [r.scope, r.guard]
  refine .restrict (.form t r.form) ?_ r.guard r.placed
  cases r.prescribed with
  | term d => exact .plain (.term f d)
  | paste d p =>
    exact .covered (.paste (.form f d.form) (.term f d.left) (.term f d.right)
      d.scopeLeft d.scopeRight d.entails p)

/-- Extend an existing derivation in the same world, with fresh keys
for both new contexts. Existing valid judgments remain valid. -/
theorem Derivation.extend (d : Derivation W (.restrict ctx A φ a l))
    (scope : (Expr.restrict A φ a).checkScope ctx.cubes ctx.types.length = true)
    (empty : W.charts (extended ctx A φ a) = none)
    (face : W.charts ((extended ctx A φ a).withFace φ) = none) :
    ∃ Q : Program μ, (∀ j, W.model.Valid j → (W.add Q).model.Valid j) ∧
      Derivation (W.add Q) (.cast ctx A φ a l) ∧
      Derivation (W.add Q) (.boundary ctx A φ a l) := by
  obtain ⟨_, _, base, rule, _, _, oldFace, _⟩ := d.sound
  obtain ⟨Q, keep, fresh, a, b⟩ := install rule empty face
  have cut : Derivation (W.add Q) (.restrict ctx A φ _ l) :=
    ofRule rule (by simp [World.add, base.2.2.1, a]) (by simp [World.add, oldFace.2.2.1, b])
  have applied := Derivation.cast (.forget cut) scope fresh
  exact ⟨Q, keep, applied, .boundary applied⟩

/-! ## Extension points

A further derivation can include `Derivation W` as a constructor and
reuse `Derivation.sound`. The semantic operations below use exactly
the same comprehension and size witness as the induction. They do
not yet interpret the corresponding raw rules.
-/

namespace SlotsFor

variable (W : World μ L)

abbrev identity : IdentityTypes (ordinalComprehension μ) := ordinalIdentityTypes W.large

abbrev basedJ : BasedElimination (identity W) := ordinalBasedElimination W.large

variable {Γ E S : BisimplicialSet.{u}} {K U : SSet.{u}} {p : E ⟶ Γ}
    {m : U ⟶ K} [Mono m] {j : S ⟶ E} {s : S ⟶ verticallyDiscrete.obj U}

abbrev shape (P : HorizontalShape μ K p) (B : RealizedTable μ μ E) :=
  P.shapePi B W.large

abbrev guardedShape (P : HorizontalShape μ K p) (B : RealizedTable μ μ E)
    (w : IsPullback s j (verticallyDiscrete.map m) P.coord) (a : TypedBoundary j B.display.proj) :=
  P.extension B W.large w a

end SlotsFor

end
end RzkBridge.Direct

/-!
# The original face of the bounded interval telescope

The fourth slot is introduced after evaluating the prescription.
Pull the original three slots back to both endpoints, read the
prescribed raw section there, and compare it to the weakened one.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
namespace RzkBridge.Direct.PrefixFace

open RzkBridge.IntervalObstruction RzkBridge.IntervalTelescope

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

local notation "P" => ordinalComprehension μ

abbrev key := Γ.withFace face
abbrev changeBase := IntervalCoercionFace.prefixChange K

abbrev Change := OrdinalTelescope.BaseChange (IntervalObstruction.telescope K) HorizontalEnds.ends

variable (F : Change K)

abbrev tel : Tel μ := ⟨F.obj, F.telescope⟩
abbrev σ := F.map
abbrev ambient := (lookupTy K).reindex (σ K F)

theorem cartesian :
    IsPullback (σ K F) F.toBase (interval K) HorizontalEnds.ends := by
  have eq : OrdinalTelescope.projection (IntervalObstruction.telescope K) = interval K := by
    change dropSecond K ≫ (dropFirst K ≫ (dropCode K ≫ 𝟙 HorizontalEnds.H)) = _
    simp [interval, toCode, Category.assoc]
  exact eq ▸ F.square

def overFace : (tel K F).1 ⟶ IntervalBoundary.face K :=
  (IntervalBoundary.faceSquare K).lift F.toBase (σ K F) (cartesian K F).w.symm

theorem overFace_inc : overFace K F ≫ IntervalBoundary.inc K = σ K F :=
  (IntervalBoundary.faceSquare K).lift_snd _ _ _

private def pulledSlot {D : BisimplicialSet.{0}} (F : Tel μ)
    (g : F.1 ⟶ D) (c : K.Code D 0)
    (hit : F.2.lookup (P) 2 = some ((SectionValues.tagged (P)).pull g ⟨_, c⟩)) :
    Slot L K F 2 .zero where
  allowed := zero
  code := K.subst g c
  lookup := hit.trans (congrArg some
    (Substitution.pack (a := (P).reindex g c) ((K.family 0).stable g) rfl))

private def fromLookup {D : BisimplicialSet.{0}} (T : InterpretedTelescope (ordinalSplit μ) D)
    {B : BisimplicialSet.{0}} (F : InterpretedTelescope (ordinalSplit μ) B)
    (g : B ⟶ D) (c : K.Code D 0)
    (e : T.lookup (P) 2 = some ⟨_, c⟩)
    (h : F.lookup (P) 2 = (T.lookup (P) 2).map ((SectionValues.tagged (P)).pull g)) :
    Slot L K ⟨B, F⟩ 2 .zero :=
  pulledSlot K ⟨B, F⟩ g c (by rw [e] at h; exact h)

def slot : Slot L K (tel K F) 2 .zero :=
  fromLookup K (IntervalObstruction.telescope K) F.telescope
    F.map (lookupCode K) (lookup_A K) (F.lookup 2)

def ty := evalType L K key.types (tel K F)

theorem ambient_type : ty K F A = some (ambient K F) := by
  have e := (slot K F).eval (Γ := key.types) rfl
  have h : K.decode 0 (K.subst (σ K F) (lookupCode K)) = ambient K F := by
    rw [K.decode_subst, decode_lookup]
  exact e.trans (congrArg some h)

def value (v : IntervalRecOr.Result K) : Section (ordinalSplit μ) (ambient K F) :=
  (P).unpair (σ K F) (lookupTy K) ⟨overFace K F ≫ v.val, by
    change (overFace K F ≫ v.val) ≫ (lookupTy K).display.proj = _
    rw [Category.assoc, TypedBoundary.over, overFace_inc]⟩

theorem paired (v : IntervalRecOr.Result K) :
    ((P).pair (σ K F) (lookupTy K) (value K F v)).val = overFace K F ≫ v.val :=
  congrArg Subtype.val ((P).pair_unpair _ _ _)

variable (hμ : μ.IsInaccessible)

/-- Evaluate ordinary expressions in the pulled telescope itself.
Only the horizontal disjunction uses the endpoint evaluator. -/
def ops : LocalOps (tel K F) where
  ty := Formation.evaluate (L := L) K hμ key.types (tel K F)
  term X e := match e with
    | .recOr .. => (IntervalRecOr.evaluate K e).bind fun v =>
      check X ⟨ambient K F, value K F v⟩
    | _ => (Terms.model (L := L) K hμ (fun _ _ => none) (fun _ _ => F.obj)).interpOtherTerm
        key (tel K F) X e
  hom _ _ _ := none

theorem read_b :
    (ops K F hμ).term (ambient K F) b = some (value K F (IntervalBoundary.recOr K)) := by
  change (IntervalRecOr.evaluate K b).bind _ = _
  rw [IntervalRecOr.original, Option.bind_some, check_ok]

def program : Program μ := fun ctx =>
  if ctx = key then some ⟨tel K F, ops K F hμ⟩ else none

theorem select : Selected L (program K F hμ) key (ops K F hμ) :=
  ⟨by simp [program], IntervalObstruction.boundary.checkedContext,
    F.depth.trans (depth K)⟩

theorem valid : (interpret L K (program K F hμ)).Valid (.hasType key b A) :=
  (select K F hμ).typed (A := A) (t := b) _ (ambient_type K F) trivial (read_b K F hμ)


private theorem slots : Slots L K key.types (tel K F) := by
  intro i l h
  change [(Modality.id, Expr.var 1), (Modality.id, Expr.var 0), (Modality.id, Expr.univ .zero)][i]? =
    some (Modality.id, Expr.univ l) at h
  match i with
  | 0 | 1 => cases h
  | 2 =>
    have e : Level.zero = l := (Expr.univ.inj (congrArg Prod.snd (Option.some.inj h)))
    subst l
    exact ⟨slot K F⟩
  | n + 3 => cases h

section General
variable {B : Tel μ} {H : OrdinalHierarchy μ L.height}
    {Q : Program μ} {c : LocalOps B} {γ : Context}

private theorem denotes (s : Selected L Q γ c)
    (terms : ∀ X e, (∀ φ x ψ y, e ≠ Expr.recOr φ x ψ y) →
      c.term X e = (Terms.model H hμ (fun _ _ => none) (fun _ _ => B.1)).interpOtherTerm γ B X e)
    {X : RealizedTable μ μ B.1} {e : Expr} {v : Section (ordinalSplit μ) X}
    (a : (Formation.model H hμ (fun _ _ => B.1)).TermDenotes γ B X e v) :
    (interpret L H Q).TermDenotes γ B X e v := by
  cases e with
  | var => exact a
  | recOr => cases a
  | _ =>
    apply (s.term (H := H) X _).trans
    apply (terms X _ (by intros; intro eq; cases eq)).trans
    first | exact a | cases a

private theorem liftMember (s : Selected L Q γ c)
    (types : c.ty = Formation.evaluate H hμ γ.types B)
    (terms : ∀ X e, (∀ φ x ψ y, e ≠ Expr.recOr φ x ψ y) →
      c.term X e = (Terms.model H hμ (fun _ _ => none) (fun _ _ => B.1)).interpOtherTerm γ B X e)
    (codes : Slots L H γ.types B)
    {e : Expr} {l : Level} (f : Formation.Form H γ.types e l) :
    Derivable L (.hasType γ e (.univ l)) ∧
    (interpret L H Q).Valid (.hasType γ e (.univ l)) := by
  obtain ⟨hl, v, _, a, _⟩ := f.classify (ctx := γ) (hμ := hμ)
    (base := fun _ _ => B.1) codes
  have u : c.ty (.univ l) = some ((H.family (index L l hl)).U B.1) := by
    rw [types]
    exact eval_univ (Γ := γ.types) hl
  exact ⟨.memberOfType (f.erase s.checked rfl), B, s.ready, _,
    (s.type (H := H) _).trans u, v, denotes hμ s terms a⟩

end General

theorem member {e : Expr} {l : Level} (f : Formation.Form (L := L) K key.types e l) :
    Derivable L (.hasType key e (.univ l)) ∧
    (interpret L K (program K F hμ)).Valid (.hasType key e (.univ l)) := by
  refine liftMember hμ (H := K) (select K F hμ) rfl ?_ (slots K F) f
  intro X e h
  cases e <;> first | rfl | exact (h _ _ _ _ rfl).elim

/-- Forget z by the universal property, for any cartesian choice of prefix. -/
def drop : IntervalCoercionFace.context K ⟶ (tel K F).1 :=
  (cartesian K F).lift (IntervalCoercionFace.toTerms K) (IntervalCoercionFace.toEndpoints K)
    (by rw [IntervalCoercionFace.toTerms, Category.assoc]
        exact (IntervalCoercionFace.endpointsSquare K).w)

theorem drop_σ : drop K F ≫ σ K F = IntervalCoercionFace.toTerms K :=
  (cartesian K F).lift_fst _ _ _

theorem drop_base : drop K F ≫ F.toBase = IntervalCoercionFace.toEndpoints K :=
  (cartesian K F).lift_snd _ _ _

theorem overFace_vertex : overFace K F ≫ IntervalBoundary.vertex K = F.toBase :=
  (IntervalBoundary.faceSquare K).lift_fst _ _ _

theorem drop_overFace : drop K F ≫ overFace K F = IntervalCoercionFace.toBoundary K := by
  apply (IntervalBoundary.faceSquare K).hom_ext
  · rw [Category.assoc, overFace_vertex, drop_base]
    exact (IntervalCoercionFace.toBoundary_vertex K).symm
  · rw [Category.assoc, overFace_inc, drop_σ]
    exact (IntervalCoercionFace.toBoundary_inc K).symm

theorem weaken_value :
    drop K F ≫ ((P).pair (σ K F) (lookupTy K) (value K F (IntervalBoundary.recOr K))).val =
    ((P).pair (IntervalCoercionFace.toTerms K) (lookupTy K) (IntervalCoercionFace.glued K)).val := by
  rw [paired, ← Category.assoc, drop_overFace, IntervalCoercionFace.glued_pair]

section Read

variable (W : World μ L)

def read {D : BisimplicialSet.{0}} (g : D ⟶ (tel K F).1) :
    Option (D ⟶ (lookupTy K).display.total) :=
  (W.model.interpOtherTerm key (tel K F) (ambient K F) b).map fun a =>
    g ≫ ((P).pair (σ K F) (lookupTy K) a).val

theorem at_test (h : W.charts key = program K F W.large key)
    {D : BisimplicialSet.{0}} (g : D ⟶ (tel K F).1) :
    read K F W g = IntervalRecOr.test K b (g ≫ overFace K F) := by
  have live : (program K F W.large key).isSome := by rw [(select K F W.large).found]; rfl
  have e := (World.term_at (W := W) («P» := program K F W.large) (ctx := key)
    (G := tel K F) (X := ambient K F) (a := b) h live).trans
    (((select K F W.large).term (G := tel K F) (H := W.H) (ambient K F) b).trans (read_b K F W.large))
  rw [read, e, Option.map_some, paired, IntervalRecOr.test, IntervalRecOr.original,
    Option.map_some, Category.assoc]

end Read

theorem natural (W : World μ L) (h : W.charts key = program K F W.large key)
    {D E : BisimplicialSet.{0}} (g : D ⟶ (tel K F).1) (f : E ⟶ D) :
    read K F W (f ≫ g) = (read K F W g).map (f ≫ ·) := by
  rw [at_test K F W h, at_test K F W h, Category.assoc, IntervalRecOr.natural]

theorem weaken (W : World μ L) (h : W.charts key = program K F W.large key)
    {D : BisimplicialSet.{0}} (g : D ⟶ IntervalCoercionFace.context K) :
    read K F W (g ≫ drop K F) =
      some (g ≫ ((P).pair (IntervalCoercionFace.toTerms K) (lookupTy K)
        (IntervalCoercionFace.glued K)).val) := by
  rw [at_test K F W h, IntervalRecOr.test, IntervalRecOr.original, Option.map_some,
    ← weaken_value K F, paired, Category.assoc, Category.assoc]

/-- Every test on the original face has a lift to the selected chart.
This does not require a section of the fourth slot. -/
def lift : IntervalBoundary.face K ⟶ (tel K F).1 :=
  (cartesian K F).lift (IntervalBoundary.inc K) (IntervalBoundary.vertex K)
    (IntervalBoundary.faceSquare K).w.symm

theorem lift_overFace : lift K F ≫ overFace K F = 𝟙 _ := by
  apply (IntervalBoundary.faceSquare K).hom_ext
  · rw [Category.assoc, overFace_vertex, Category.id_comp]
    exact (cartesian K F).lift_snd _ _ _
  · rw [Category.assoc, overFace_inc, Category.id_comp]
    exact (cartesian K F).lift_fst _ _ _

theorem overFace_lift : overFace K F ≫ lift K F = 𝟙 _ := by
  have e : lift K F ≫ σ K F = IntervalBoundary.inc K := (cartesian K F).lift_fst _ _ _
  have v : lift K F ≫ F.toBase = IntervalBoundary.vertex K := (cartesian K F).lift_snd _ _ _
  apply (cartesian K F).hom_ext
  · rw [Category.assoc, e, overFace_inc, Category.id_comp]
  · rw [Category.assoc, v, overFace_vertex, Category.id_comp]

theorem assigned (W : World μ L) (h : W.charts key = program K F W.large key) (u v : Bool) :
    read K F W (IntervalBoundary.onFace K u v ≫ lift K F) =
      some ((DecodedInterval.boundary K u v).val ≫ IntervalBoundary.ambientMap K u v) := by
  rw [at_test K F W h, Category.assoc, lift_overFace, Category.comp_id,
    IntervalRecOr.test, IntervalRecOr.original, Option.map_some, IntervalBoundary.boundary_map]

end
end RzkBridge.Direct.PrefixFace

/-!
# Bounded derivations in a shared interpretation

At the replay height the ordinary induction can also use the computed
interval and pointed charts. They are selected by exact program
equality. Their entry, application and conversion rules below expose
the particular syntax read by those charts. They extend actual ordinary
prefixes from the shared induction.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.IntervalCoercion RzkBridge.IntervalTelescope

namespace RzkBridge.Direct.Mounted

open PointedDomain

noncomputable section

variable {μ : Cardinal.{0}} (W : World μ PointedSyntax.L)

local notation "Ord" => ordinalComprehension μ

abbrev tower : OrdinalHierarchy μ 3 := W.H

abbrev source := Interval.full (tower W)
abbrev target := Interval.ends (tower W)

def Input : Prop := W.charts Γz = Interval.program (tower W) Γz
def Face : Prop := W.charts Interval.onFace = Interval.program (tower W) Interval.onFace
def Point (C : BisimplicialSet.{0}) : Prop :=
  W.charts PointedSyntax.Γ = World.pointedProgram (tower W) W.large C PointedSyntax.Γ

abbrev fullRead :=
  W.model.interpOtherTerm Γz (source W).G (source W).ambient cz

def faceRead {D : BisimplicialSet.{0}} (e : Expr) (g : D ⟶ IntervalCoercionFace.context (tower W)) :
    Option (D ⟶ (lookupTy (tower W)).display.total) :=
  (W.model.interpOtherTerm Interval.onFace (target W).G (target W).ambient e).map fun a =>
    g ≫ ((Ord).pair (IntervalCoercionFace.toTerms (tower W)) (lookupTy (tower W)) a).val

def read {D : BisimplicialSet.{0}} (g : D ⟶ extended (tower W)) :
    Option (D ⟶ (lookupTy (tower W)).display.total) :=
  (fullRead W).map fun a =>
    g ≫ ((Ord).pair (drop (tower W)) (lookupTy (tower W)) a).val

section Prefix

open IntervalObstruction Formation Substitution

/-- Put the ordinary prefix of the four-slot telescope over the
horizontal interval, and the empty ordinary context over C. -/
def replay (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0}) :
    World μ PointedSyntax.L :=
  { World.bounded K hμ C with
    charts := fun γ => if γ = PrefixFace.key then
        PrefixFace.program K (PrefixFace.changeBase K) hμ γ else World.joined K hμ C γ
    base := fun cubes _ => if cubes = [.interval] then HorizontalEnds.H else C }

abbrev initial : Tel μ := ⟨context (tower W), IntervalObstruction.telescope (tower W)⟩

abbrev intervalBase := Step.form Γ A .zero
abbrev pointBase := Step.context PointedSyntax.empty

variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0})

theorem oldForm : Derivation (replay K hμ C) intervalBase := by
  have n : Γ ≠ Γz := by decide
  have e : Γ ≠ Interval.onFace := by decide
  have d : Γ ≠ PointedSyntax.Γ := by decide
  have free : (replay K hμ C).charts Γ = none := by
    change World.joined K hμ C Γ = none
    simp [World.joined, Interval.program, World.pointedProgram, Application.program, n, e, d]
  have t : Telescope (L := L) K Γ.types :=
    .extend (.extend (.extend .nil (.basic ((PrincipalLevel.univ .zero).universeType
      PointedSyntax.allowed))) (.basic ((PrincipalLevel.var (i := 0) rfl).universeType zero)))
        (.basic ((PrincipalLevel.var (i := 1) rfl).universeType zero))
  exact .form (.context t rfl free) (.basic ((PrincipalLevel.var (i := 2) rfl).universeType zero))

theorem oldPoint : Derivation (replay K hμ C) pointBase := by
  have a : PointedSyntax.empty ≠ Γz := by decide
  have b : PointedSyntax.empty ≠ Interval.onFace := by decide
  have c : PointedSyntax.empty ≠ PointedSyntax.Γ := by decide
  refine .context .nil rfl ?_
  change World.joined K hμ C PointedSyntax.empty = none
  simp [World.joined, Interval.program, World.pointedProgram, Application.program, a, b, c]

private theorem pushEval {γ : TyCtx} {a : Expr} {G : Tel μ} {X : RealizedTable μ μ G.1}
    (h : Formation.telescope (L := L) W.H W.large HorizontalEnds.H γ = some G)
    (p : Formation.evaluate (L := L) W.H W.large γ G a = some X) :
    Formation.telescope (L := L) W.H W.large HorizontalEnds.H ((.id, a) :: γ) =
      some (push G X) := by
  rw [Formation.telescope, h, Option.bind_some, p, Option.map_some]

private theorem evalU (G : Tel μ) :
    Formation.evaluate (L := L) W.H W.large [] G IntervalObstruction.U =
      some (((tower W).family 0).U G.1) := eval_univ IntervalObstruction.zero

private abbrev G₀ : Tel μ := ⟨HorizontalEnds.H, .base (M := ordinalSplit μ) HorizontalEnds.H⟩
private abbrev G₁ := push (G₀ (μ := μ)) (universeTy (tower W))
private abbrev G₂ := push (G₁ W) (firstTy (tower W))
private abbrev γ₁ : TyCtx := [(.id, IntervalObstruction.U)]
private abbrev γ₂ : TyCtx := (.id, .var 0) :: γ₁

private def slotU : Slot L (tower W) (G₁ W) 0 .zero :=
  ⟨zero, IntervalTelescope.genericCode (tower W), congrArg some
    (Substitution.pack (a := (ordinalComprehension μ).generic (universeTy (tower W)))
      (((tower W).family 0).stable (dropCode (tower W))) rfl)⟩

private theorem evalA :
    Formation.evaluate (L := L) W.H W.large γ₁ (G₁ W) (.var 0) = some (firstTy (tower W)) :=
  (slotU W).eval (Γ := γ₁) rfl

private theorem evalB :
    Formation.evaluate (L := L) W.H W.large γ₂ (G₂ W) (.var 1) = some (secondTy (tower W)) :=
  (slotU W).eval_weaken (Γ := γ₁) (A := .var 0) (firstTy (tower W)) rfl

private theorem first :
    Formation.telescope (L := L) W.H W.large HorizontalEnds.H γ₁ = some (G₁ W) :=
  pushEval W (γ := []) rfl (evalU W G₀)

private theorem second :
    Formation.telescope (L := L) W.H W.large HorizontalEnds.H γ₂ = some (G₂ W) :=
  pushEval W (first W) (evalA W)

theorem prefixEval :
    Formation.telescope (L := L) W.H W.large HorizontalEnds.H Γ.types = some (initial W) :=
  pushEval W (second W) (evalB W)

private def slotOld : Slot L (tower W) (initial W) 2 .zero :=
  ⟨zero, lookupCode (tower W), lookup_A (tower W)⟩

theorem readOld :
    Formation.evaluate (L := L) W.H W.large Γ.types (initial W) A = some (lookupTy (tower W)) := by
  have v : UniverseType L Γ.types A .zero := (PrincipalLevel.var (i := 2) rfl).universeType zero
  rw [basic_eval v]
  have t := (slotOld W).eval (Γ := Γ.types) rfl
  exact t.trans (congrArg some (decode_lookup (tower W)))

def PrefixLaw : Prop :=
  Stable W intervalBase ∧ W.model.Valid intervalBase.raw ∧
  W.model.interpCtx Γ = some (initial W) ∧
  W.model.interpType Γ (initial W) A = some (lookupTy (tower W))

theorem prefixLaw (e : Tests.here W Γ = HorizontalEnds.H)
    (h : W.model.Valid intervalBase.raw) (s : Stable W intervalBase) : PrefixLaw W := by
  have free : W.charts Γ = none := s.1.2.2.1
  have m : Tests.evaluated W Γ (Tests.here W Γ) (initial W) := by
    rw [e]
    exact prefixEval W
  refine ⟨s, h, ?_, ?_⟩
  · change (W.atContext Γ).interpCtx Γ = _
    rw [World.atContext, free]
    exact m
  · change (W.atContext Γ).interpType Γ _ A = _
    rw [World.atContext, free]
    exact Restricted.keep (ctx := Γ) (base := W.base) (faces := W.faces) (hints := W.hints)
      (readOld W)

def PointBaseLaw (B : BisimplicialSet.{0}) : Prop :=
  Stable W pointBase ∧ W.model.Valid pointBase.raw ∧
  W.model.interpCtx PointedSyntax.empty = some ⟨B, .base (M := ordinalSplit μ) B⟩

theorem pointLaw {B : BisimplicialSet.{0}} (e : Tests.here W PointedSyntax.empty = B)
    (h : W.model.Valid pointBase.raw) (s : Stable W pointBase) : PointBaseLaw W B := by
  refine ⟨s, h, ?_⟩
  have free : W.charts PointedSyntax.empty = none := s.2.2.1
  change (W.atContext PointedSyntax.empty).interpCtx PointedSyntax.empty = _
  rw [World.atContext, free]
  change Tests.evaluated W PointedSyntax.empty (Tests.here W PointedSyntax.empty) _
  rw [e]
  rfl

end Prefix

abbrev prefixFace := PrefixFace.changeBase (tower W)

def Original : Prop :=
  W.charts PrefixFace.key = PrefixFace.program (tower W) (prefixFace W) W.large PrefixFace.key

def OriginalLaw : Prop :=
  Original W ∧ PrefixLaw W ∧
  (∀ {D : BisimplicialSet.{0}} (g : D ⟶ (prefixFace W).obj),
    PrefixFace.read (tower W) (prefixFace W) W g =
      IntervalRecOr.test (tower W) IntervalObstruction.b
        (g ≫ PrefixFace.overFace (tower W) (prefixFace W))) ∧
  ∀ {D E : BisimplicialSet.{0}} (g : D ⟶ (prefixFace W).obj) (f : E ⟶ D),
    PrefixFace.read (tower W) (prefixFace W) W (f ≫ g) =
      (PrefixFace.read (tower W) (prefixFace W) W g).map (f ≫ ·)

def WeakeningLaw : Prop :=
  OriginalLaw W ∧
  ∀ {D : BisimplicialSet.{0}} (g : D ⟶ IntervalCoercionFace.context (tower W)),
    PrefixFace.read (tower W) (prefixFace W) W
      (g ≫ PrefixFace.drop (tower W) (prefixFace W)) = faceRead W bz g

theorem replay_full {K : OrdinalHierarchy μ 3} {hμ : μ.IsInaccessible} {C : BisimplicialSet.{0}}
    {q : Judgment} (e : q.context = Γz) :
    (replay K hμ C).model.Valid q ↔
      (interpret PointedSyntax.L K (Interval.program K)).Valid q :=
  World.same_chart (W := replay K hμ C) (ctx := Γz) (World.joined_full K hμ C)
    (by rw [(Interval.select_full K).found]; rfl) e

theorem replay_pointed {K : OrdinalHierarchy μ 3} {hμ : μ.IsInaccessible} {C : BisimplicialSet.{0}}
    {q : Judgment} (e : q.context = PointedSyntax.Γ) :
    (replay K hμ C).model.Valid q ↔ (Pointed.model K hμ C).Valid q :=
  World.same_chart (W := replay K hμ C) (ctx := PointedSyntax.Γ) (World.joined_pointed K hμ C)
    (by simp [Application.program]) e

def CastLaw : Prop :=
  Input W ∧
  (∀ {D : BisimplicialSet.{0}} (f : D ⟶ extended (tower W)), read W f = test (tower W) cz f) ∧
  (∀ {D E : BisimplicialSet.{0}} (f : D ⟶ extended (tower W)) (g : E ⟶ D),
    read W (g ≫ f) = (read W f).map (g ≫ ·)) ∧
  ∀ {D : BisimplicialSet.{0}} (σ : D ⟶ IntervalTelescope.context (tower W))
    (v : EvaluateRestriction.Element (tower W) (IntervalBoundary.recOr (tower W)) σ),
    read W ((Ord).pair σ (table (tower W)) (v.transport (EvaluateRestriction.decode_test (tower W) _ σ))).val =
      some (EvaluateRestriction.forgetTerm (tower W) _ σ v).val

def BoundaryLaw : Prop :=
  CastLaw W ∧ Face W ∧
  (∀ {D : BisimplicialSet.{0}} (f : D ⟶ extended (tower W)) (p : D ⟶ IntervalBoundary.face (tower W)),
    f ≫ drop (tower W) = p ≫ IntervalBoundary.inc (tower W) → read W f = weakTest (tower W) bz p) ∧
  ∀ {D : BisimplicialSet.{0}} (g : D ⟶ IntervalCoercionFace.context (tower W)),
    faceRead W bz g = faceRead W cz g ∧
    faceRead W cz g = read W (g ≫ IntervalCoercionFace.forget (tower W))

variable {W}

theorem Input.castLaw (h : Input W) : CastLaw W := by
  have live : (Interval.program (tower W) Γz).isSome := by
    rw [(Interval.select_full (tower W)).found]
    rfl
  have e : fullRead W = some (weakenedSection (tower W)) := by
    unfold fullRead
    rw [World.term_at h live]
    have a := (Interval.select_full (tower W)).term (L := PointedSyntax.L)
      (G := (source W).G) (H := (tower W)) (source W).ambient cz
    have b := ((source W).ops_term _ _).trans (source W).term_cz_pull
    have p := (Ord).reindex_id (weakenedSection (tower W))
    exact (a.trans b).trans (congrArg some p)
  have eq {D : BisimplicialSet.{0}} (f : D ⟶ extended (tower W)) :
      read W f = test (tower W) cz f := by
    rw [read, e, Option.map_some]
    exact (test_typed (tower W) f).symm
  refine ⟨h, fun f => eq f, ?_, ?_⟩
  · intro D E f g
    rw [eq, eq]
    exact natural _ _ _ _
  · intro D σ v
    rw [eq]
    exact substitute _ _ _

private theorem faceTerm (p : Face W) (e : Expr) :
    W.model.interpOtherTerm Interval.onFace (target W).G (target W).ambient e =
      (target W).term (target W).ambient e := by
  have live : (Interval.program (tower W) Interval.onFace).isSome := by
    rw [(Interval.select_face (tower W)).found]
    rfl
  exact (World.term_at (W := W) (P := Interval.program (tower W)) (ctx := Interval.onFace)
    (G := (target W).G) (X := (target W).ambient) (a := e) p live).trans
    (((Interval.select_face (tower W)).term (L := PointedSyntax.L) (G := (target W).G)
      (H := W.H) (target W).ambient e).trans ((target W).ops_term _ _))

theorem Original.valid (h : Original W) :
    W.model.Valid (.hasType PrefixFace.key IntervalObstruction.b IntervalObstruction.A) :=
  (World.same_chart (W := W) (ctx := PrefixFace.key)
    (P := PrefixFace.program (tower W) (prefixFace W) W.large) h
    (by rw [(PrefixFace.select _ _ _).found]; rfl) rfl).mpr (PrefixFace.valid _ _ _)

theorem OriginalLaw.weaken (h : OriginalLaw W) (q : Face W) : WeakeningLaw W := by
  refine ⟨h, ?_⟩
  intro D g
  have e := (faceTerm q bz).trans (Interval.glue_bz (tower W))
  rw [PrefixFace.weaken _ _ _ h.1, faceRead, e, Option.map_some]

theorem CastLaw.onFace (h : CastLaw W) (p : Face W) : BoundaryLaw W := by
  refine ⟨h, p, ?_, ?_⟩
  · intro D f a w
    exact (h.2.1 f).trans (boundary_test _ _ _ w)
  intro D g
  have c : W.model.interpOtherTerm Interval.onFace (target W).G (target W).ambient cz =
      some (IntervalCoercionFace.coerced (tower W)) :=
    (faceTerm p cz).trans (target W).term_cz_pull
  have b := (faceTerm p bz).trans (Interval.glue_bz (tower W))
  have common := c.trans (congrArg some (IntervalCoercionFace.coercion_boundary (tower W)))
  let run := Option.map (fun a : Section (ordinalSplit μ) (target W).ambient =>
    g ≫ ((Ord).pair (IntervalCoercionFace.toTerms (tower W)) (lookupTy (tower W)) a).val)
  refine ⟨congrArg run (b.trans common.symm), ?_⟩
  exact (congrArg run c).trans
    (((IntervalCoercionFace.test_coerced (tower W) g).symm).trans (h.2.1 _).symm)

section PointedTests

open PointedSyntax

variable (W) (C : BisimplicialSet.{0})

abbrev domain := X (tower W) W.large C
abbrev motive := Y (tower W) W.large C
abbrev answer := PointedDomain.body (tower W) W.large C
abbrev localTel := Pointed.telescope (tower W) W.large C

def ApplicationLaw : Prop :=
  Point W C ∧
  W.model.interpType PointedSyntax.Γ (localTel W C) B = some (motive W C) ∧
  W.model.interpOtherTerm PointedSyntax.Γ (localTel W C) (motive W C) applied =
    some (answer W C) ∧
  (∀ {c : (tower W).Code C 0} (v : Section (ordinalSplit μ) ((tower W).decode 0 c)),
    ((Ord).reindex (PointedDomain.argument (tower W) W.large c v).val
      (answer W C)).transport (motive_argument (tower W) W.large c v) = v) ∧
  ∀ {D E : BisimplicialSet.{0}} (σ : D ⟶ C)
    (a : Section (ordinalSplit μ) ((domain W C).reindex σ)) (g : E ⟶ D),
    let v := ((Ord).reindex g a).transport ((domain W C).reindex_comp σ g).symm
    let Y := motive W C
    let X := domain W C
    let b := answer W C
    ∃ e : (Application.result X Y σ a).reindex g = Application.result X Y (g ≫ σ) v,
      ((Ord).reindex g ((ordinalDependentProducts W.large).apply
        (Application.lam X Y W.large b σ) a)).transport e = Application.output X Y (g ≫ σ) v b

variable {W C}

theorem Point.law (p : Point W C) : ApplicationLaw W C := by
  have live : (World.pointedProgram (tower W) W.large C PointedSyntax.Γ).isSome := by
    simp [World.pointedProgram, Application.program]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · exact (World.type_at (W := W) (ctx := PointedSyntax.Γ) (G := localTel W C)
      (a := B) (P := World.pointedProgram (tower W) W.large C) p live).trans
        (Pointed.motive (tower W) W.large C)
  · exact (World.term_at (W := W) (ctx := PointedSyntax.Γ) (G := localTel W C)
      (X := motive W C) (a := applied) (P := World.pointedProgram (tower W) W.large C) p live).trans
        (Pointed.evaluate (tower W) W.large C)
  · exact fun v => body_argument _ _ _ v
  · intro D E σ a g
    refine ⟨Application.result_natural _ _ σ a g, ?_⟩
    rw [Application.beta]
    exact Application.output_natural _ _ _ _ _ _

end PointedTests

section Migrate
variable (W)
open Formation Substitution Terms Tests
open PrefixFace (key)

def prior (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (B : BisimplicialSet.{0}) :
    World μ PointedSyntax.L :=
  { World.bounded K hμ B with
    base := fun cubes _ => if cubes = [.interval] then HorizontalEnds.H else B }

variable (B : BisimplicialSet.{0})

local notation "V" => prior (tower W) W.large B
local notation "F" => PrefixFace.tel (tower W) (prefixFace W)
local notation "Q" => PrefixFace.program (tower W) (prefixFace W) W.large
local notation "I" => interpret PointedSyntax.L (tower W) (Q)

private theorem lookupMove {G D : Tel μ} {σ : D.1 ⟶ G.1}
    (l : ∀ i, slot D i = (slot G i).map ((SectionValues.tagged (ordinalComprehension μ)).pull σ)) :
    Renames G D id σ := by
  intro i a h
  rw [id, l i, h]
  rfl

private theorem moveSlots :
    Renames (initial W) (F) id (prefixFace W).map :=
  lookupMove (prefixFace W).lookup

private theorem movement (t : Telescope (V).H key.types) :
    Moves (V).H key.types key.types (initial W) (F) Expr.var (prefixFace W).map := by
  obtain ⟨G, e, _, s, _⟩ := t.compute (hμ := W.large) HorizontalEnds.H
  have eq := Option.some.inj (e.symm.trans (prefixEval W))
  subst G
  apply Moves.renaming (moveSlots W) s _ (fun _ _ h => h)
  intro i l h
  change [(Modality.id, Expr.var 1), (Modality.id, Expr.var 0), (Modality.id, Expr.univ .zero)][i]? =
    some (Modality.id, Expr.univ l) at h
  match i with
  | 0 | 1 => cases h
  | 2 =>
    have e : Level.zero = l := Expr.univ.inj (congrArg Prod.snd (Option.some.inj h))
    subst l
    exact ⟨PrefixFace.slot _ _⟩
  | n + 3 => cases h

private theorem readTerm {a A : Expr} {z : Entry μ (F).1}
    (u : Computes (V).H W.large (V).hints key.types (F) a A z) :
    (I).TermDenotes key (F) z.1 a z.2 := by
  have h := u.denotes (ctx := key) (base := fun _ _ => (F).1)
  cases a with
  | var => exact h
  | recOr => have q := u.term; cases q
  | _ =>
    apply ((PrefixFace.select (tower W) (prefixFace W) W.large).term
      (H := tower W) z.1 _).trans
    exact h

private theorem pullTyping {G D : Tel μ} {σ : D.1 ⟶ G.1} {a A : Expr}
    (eval : evaluated W key (here W key) G) (r : Renames G D id σ)
    (m : Moves W.H key.types key.types G D Expr.var σ)
    (p : SectionLaw W key a A) :
    ∃ z, Computes W.H W.large W.hints key.types D a A z := by
  obtain ⟨z, _, c⟩ := p eval m (Images.renaming (keys := W.hints) r) (Aligned.refl _ _ _ _)
  simp only [Expr.substTerm_id] at c
  exact ⟨_, c⟩

private theorem pullEqual {G D : Tel μ} {σ : D.1 ⟶ G.1} {a b A : Expr}
    (eval : evaluated W key (here W key) G) (r : Renames G D id σ)
    (m : Moves W.H key.types key.types G D Expr.var σ)
    (p : EqualityLaw W key a b A) :
    ∃ z, Computes W.H W.large W.hints key.types D a A z ∧
      Computes W.H W.large W.hints key.types D b A z := by
  obtain ⟨⟨l⟩, ⟨q⟩, u⟩ := p
  obtain ⟨z, _, _, c, d⟩ := u l q eval m (Images.renaming (keys := W.hints) r)
    (Fits.id (W := W) l) (Fits.id (W := W) q)
  simp only [Expr.substTerm_id] at c d
  exact ⟨_, c, d⟩

private theorem readTable {A : Expr} {X : RealizedTable μ μ (F).1}
    (x : evaluate (V).H W.large key.types (F) A = some X) :
    (I).interpType key (F) A = some X := by
  apply ((PrefixFace.select (tower W) (prefixFace W) W.large).type (H := tower W) A).trans
  exact x

private theorem readTyping {a A : Expr} (t : Telescope (V).H key.types)
    (u : Typing (V).H (V).hints key.cubes key.types a A) :
    (I).Valid (.hasType key a A) := by
  obtain ⟨z, c⟩ := pullTyping (V) (prefixEval W) (moveSlots W) (movement W B t)
    (sections (W := V) (ctx := key) t u)
  have s := PrefixFace.select (tower W) (prefixFace W) W.large
  exact ⟨F, s.ready, z.1, readTable W B c.type, z.2, readTerm W B (A := A) (a := a) (z := z) c⟩

private theorem readEqual {a b A : Expr} (t : Telescope (V).H key.types)
    (e : EqualityLaw (V) key a b A) :
    (I).Valid (.termEq key a b A) := by
  obtain ⟨z, c, d⟩ := pullEqual (V) (prefixEval W) (moveSlots W) (movement W B t) e
  have s := PrefixFace.select (tower W) (prefixFace W) W.large
  exact ⟨F, s.ready, z.1, readTable W B c.type, z.2,
    readTerm W B (A := A) (a := a) (z := z) c, readTerm W B (A := A) (a := b) (z := z) d⟩

private theorem noCover {γ : Context} {φ ψ : Tope} {x y A : Expr}
    (t : Telescope (V).H γ.types)
    (p : Horizontal.Placed (V).H W.large (V).hints (V).atlas (here (V) γ) γ φ ψ x y A) :
    False := by
  obtain ⟨_, e, _⟩ := t.compute (hμ := W.large) (here (V) γ)
  obtain ⟨_, hit, _⟩ := p e
  cases hit

private theorem noCut {γ : Context} {φ : Tope} {A a : Expr} {l : Level}
    (d : Restricted.Rule (V).H W.large (V).hints (V).faces (V).base γ A φ a l) : False := by
  obtain ⟨_, e, _⟩ := d.tel.compute (hμ := W.large) (here (V) γ)
  obtain ⟨_, hit, _⟩ := d.placed e
  cases hit

private theorem atKey {s : Step} (d : Derivation (V) s) (e : s.raw.context = key) :
    (I).Valid s.raw := by
  have c := PrefixFace.select (tower W) (prefixFace W) W.large
  have a := d.sound.2.2
  cases d with
  | @context γ _ _ _ =>
    change γ = key at e
    subst γ
    exact ⟨F, c.ready⟩
  | @form γ A l _ u =>
    change γ = key at e
    subst γ
    obtain ⟨h, X, x, small⟩ := u.compute (hμ := W.large) (movement W B a.1.1).dst
    apply c.formed (H := tower W) (A := A) (X := X) h
    · exact x
    · exact small
  | @member γ _ _ _ =>
    change γ = key at e
    subst γ
    exact (PrefixFace.member (tower W) (prefixFace W) W.large a.2.1).2
  | @term γ _ _ _ u =>
    change γ = key at e
    subst γ
    exact readTyping W B a.1.1 u
  | @equal γ _ _ _ _ _ =>
    change γ = key at e
    subst γ
    exact readEqual W B a.1.1 a.2
  | projected _ _ _ hit _ | projectedBeta _ _ _ _ _ _ _ hit _ _ => cases hit
  | paste | left | right => exact (noCover W B a.1.1 a.2.2.1).elim
  | @plain γ _ _ t =>
    change γ = key at e
    subst γ
    exact readTyping W B a.1.1 t.sound.2.2.2.1
  | covered d =>
    have t := d.sound.2.2
    exact (noCover W B t.1.1 t.2.2.1).elim
  | restrict | forget => exact (noCut W B a.2.1).elim
  | cast | boundary => exact (noCut W B a.2.1.1).elim

/-- Pull every prior direct derivation at the newly selected key along
the endpoint inclusion. The old bounded replay has no covers, cuts or
binder hints. Only its actual derivations are transported. -/
theorem priorValid {s : Step} (h : Original W) (d : Derivation (V) s)
    (e : s.raw.context = key) : W.model.Valid s.raw :=
  (World.selected_chart (W := W) (P := Q) h
    (PrefixFace.select (tower W) (prefixFace W) W.large) e).mpr (atKey W B d e)

end Migrate

/-- Bounded instances add the chart-specific syntax whose evaluators
use the four-slot interval and the projected pointed family. -/
inductive Case where
  | shared (s : Step)
  | pulled (B : BisimplicialSet.{0}) (s : Step)
  | faceMember (a : Expr) (l : Level)
  | original | ambient | variableZ | forget | coerce | prescription | boundary
  | argument (C : BisimplicialSet.{0})
  | lam (C : BisimplicialSet.{0})
  | app (C : BisimplicialSet.{0})
  | beta (C : BisimplicialSet.{0})

def Case.raw : Case → Judgment
  | .shared s => s.raw
  | .pulled _ s => s.raw
  | .faceMember a l => .hasType PrefixFace.key a (.univ l)
  | .original => .hasType PrefixFace.key IntervalObstruction.b IntervalObstruction.A
  | .ambient => .isType Γz Az .zero
  | .variableZ => .hasType Γz z Tz
  | .forget => .subType Γz Tz Az (.lam Tz (.var 0))
  | .coerce => .hasType Γz cz Az
  | .prescription => .hasType Interval.onFace bz Az
  | .boundary => .convTerm Interval.onFace cz bz Az
  | .argument _ => .hasType PointedSyntax.Γ PointedSyntax.z PointedSyntax.A
  | .lam _ => .hasType PointedSyntax.Γ PointedSyntax.f (.pi PointedSyntax.A PointedSyntax.B)
  | .app _ => .hasType PointedSyntax.Γ PointedSyntax.applied PointedSyntax.B
  | .beta _ => .convTerm PointedSyntax.Γ PointedSyntax.applied PointedSyntax.d PointedSyntax.B

variable (W)

inductive Proof : Case → Prop where
  | shared {s : Step} : Derivation W s → Proof (.shared s)
  | pulled {B : BisimplicialSet.{0}} {s : Step} : Original W →
      Derivation (prior (tower W) W.large B) s → s.raw.context = PrefixFace.key →
      Proof (.pulled B s)
  | ambient : Input W → Tests.here W IntervalObstruction.Γ = HorizontalEnds.H →
      Proof (.shared intervalBase) → Proof .ambient
  | variableZ : Proof .ambient → Proof .variableZ
  | faceMember {a : Expr} {l : Level} : Original W →
      Formation.Form W.H PrefixFace.key.types a l → Proof (.faceMember a l)
  | original : Original W → Tests.here W IntervalObstruction.Γ = HorizontalEnds.H →
      Proof (.shared intervalBase) → Proof .original
  | prescription : Proof .ambient → Proof .original → Face W → Proof .prescription
  | forget : Proof .ambient → Proof .prescription → Proof .forget
  | coerce : Proof .forget → Proof .ambient → Proof .variableZ → Proof .coerce
  | boundary : Proof .ambient → Proof .variableZ → Proof .coerce → Proof .prescription →
      Proof .boundary
  | argument {C : BisimplicialSet.{0}} : Point W C → Tests.here W PointedSyntax.empty = C →
      Proof (.shared pointBase) → Proof (.argument C)
  | lam {C : BisimplicialSet.{0}} : Proof (.argument C) → Proof (.lam C)
  | app {C : BisimplicialSet.{0}} : Proof (.lam C) → Proof (.argument C) → Proof (.app C)
  | beta {C : BisimplicialSet.{0}} : Proof (.app C) → Proof (.argument C) → Proof (.beta C)

def FrameLaw : Prop :=
  Input W ∧ ∀ F : Interval.Frame (tower W),
    F.type Az = some F.ambient ∧ F.type Tz = some F.restricted ∧
    F.G.2.lookup (Ord) 0 = some ⟨F.restricted, F.variableZ⟩ ∧
    F.hom F.restricted F.ambient (.lam Tz (.var 0)) = some F.forget ∧
    F.term F.ambient cz = some ((Ord).reindex F.f (weakenedSection (tower W)))

def Action : Case → Prop
  | .shared s => Stable W s
  | .pulled B s => Original W ∧ Stable (prior (tower W) W.large B) s ∧
      Substitution.Renames (initial W) (PrefixFace.tel (tower W) (prefixFace W)) id (prefixFace W).map
  | .ambient | .variableZ | .forget => FrameLaw W ∧ PrefixLaw W
  | .coerce => CastLaw W ∧ PrefixLaw W
  | .faceMember a l => Original W ∧ Tests.FamilyLaw W PrefixFace.key a l
  | .original => OriginalLaw W
  | .prescription => BoundaryLaw W ∧ WeakeningLaw W
  | .boundary => BoundaryLaw W ∧ PrefixLaw W
  | .lam C | .argument C | .app C | .beta C =>
    ApplicationLaw W C ∧ PointBaseLaw W C

variable {W} {j : Judgment} {C : BisimplicialSet.{0}}

theorem Input.frame (p : Input W) : FrameLaw W :=
  ⟨p, fun F => ⟨F.ambient_type, F.restricted_type, F.lookup, F.hom_forget, F.term_cz_pull⟩⟩

private theorem atSource (p : Input W) (e : j.context = Γz)
    (h : (interpret PointedSyntax.L (tower W) (Interval.program (tower W))).Valid j) :
    W.model.Valid j :=
  (World.same_chart (W := W) (ctx := Γz) (P := Interval.program (tower W)) p
    (by rw [(Interval.select_full (tower W)).found]; rfl) e).mpr h

private theorem atTarget (p : Face W) (e : j.context = Interval.onFace)
    (h : (interpret PointedSyntax.L (tower W) (Interval.program (tower W))).Valid j) :
    W.model.Valid j :=
  (World.same_chart (W := W) (ctx := Interval.onFace) (P := Interval.program (tower W)) p
    (by rw [(Interval.select_face (tower W)).found]; rfl) e).mpr h

private theorem atPoint (p : Point W C) (e : j.context = PointedSyntax.Γ)
    (h : (Pointed.model (tower W) W.large C).Valid j) : W.model.Valid j :=
  (World.same_chart (W := W) (ctx := PointedSyntax.Γ)
    (P := World.pointedProgram (tower W) W.large C) p
    (by simp [World.pointedProgram, Application.program]) e).mpr h

theorem sound {s : Case} (d : Proof W s) :
    Derivable PointedSyntax.L s.raw ∧ W.model.Valid s.raw ∧ Action W s := by
  induction d with
  | shared d => exact d.sound
  | @pulled B s h d e =>
    exact ⟨d.sound.1, priorValid W B h d e, h, d.sound.2.2, moveSlots W⟩
  | ambient p e _ ih =>
    have d : Derivable PointedSyntax.L (.isType IntervalObstruction.Γ IntervalObstruction.A .zero) :=
      ih.1
    exact ⟨d.weakenTerm IntervalObstruction.formed rfl,
      atSource p rfl ((source W).ambient_formation (Interval.select_full _)),
      p.frame, prefixLaw W e ih.2.1 ih.2.2⟩
  | variableZ _ ia =>
    have p : Input W := ia.2.2.1.1
    exact ⟨zd, atSource p rfl ((source W).variable_valid (Interval.select_full _)), ia.2.2⟩
  | @faceMember a l h f =>
    have d := PrefixFace.member (tower W) (prefixFace W) W.large f
    have t := World.same_chart (W := W) (ctx := PrefixFace.key)
      (P := PrefixFace.program (tower W) (prefixFace W) W.large)
      (j := .hasType PrefixFace.key a (.univ l)) h
      (by rw [(PrefixFace.select _ _ _).found]; rfl) rfl
    exact ⟨d.1, t.mpr d.2, h, Tests.families f⟩
  | original h e _ ih =>
    exact ⟨IntervalObstruction.boundary, h.valid, h, prefixLaw W e ih.2.1 ih.2.2,
      fun g => PrefixFace.at_test _ _ _ h g, fun g f => PrefixFace.natural _ _ _ h g f⟩
  | prescription _ _ q ia ib =>
    have p : Input W := ia.2.2.1.1
    have d : Derivable PointedSyntax.L (.hasType PrefixFace.key IntervalObstruction.b
        IntervalObstruction.A) := ib.1
    have l : OriginalLaw W := ib.2.2
    exact ⟨d.weakenTerm (IntervalObstruction.formed.assumeFace (φ := IntervalObstruction.face) rfl) rfl,
      atTarget q rfl (Interval.prescribed _), p.castLaw.onFace q, l.weaken q⟩
  | forget _ _ ia ib =>
    obtain ⟨a, _, t⟩ := ia
    exact ⟨.restrictForget (.restrictForm a ib.1),
      atSource t.1.1 rfl ((source W).subtype (Interval.select_full _)), t⟩
  | coerce _ _ _ ih ia iz =>
    have p : Input W := ih.2.2.1.1
    exact ⟨.coerceApp ih.1 ia.1 iz.1, atSource p rfl ((source W).typed (Interval.select_full _)),
      p.castLaw, ih.2.2.2⟩
  | boundary _ _ _ _ ia iz ic ip =>
    have p : Face W := ip.2.2.1.2.1
    have c : CastLaw W := ic.2.2.1
    have a : Derivable PointedSyntax.L (.isType Γz Az .zero) := ia.1
    have b : Derivable PointedSyntax.L (.hasType Interval.onFace bz Az) := ip.1
    have z' : Derivable PointedSyntax.L (.hasType Γz z Tz) := iz.1
    exact ⟨.restrictBoundary (a.assumeFace (φ := IntervalObstruction.face) rfl)
      (b.assumeFace (φ := IntervalObstruction.face) rfl)
      (z'.assumeFace (φ := IntervalObstruction.face) rfl) (.assume (List.mem_cons_self ..)),
      atTarget p rfl (Interval.boundary _), c.onFace p, ic.2.2.2⟩
  | @argument C p e _ ih =>
    exact ⟨PointedSyntax.point ih.1, atPoint p rfl (Pointed.variable_valid _ _ C),
      p.law, pointLaw W e ih.2.1 ih.2.2⟩
  | @lam C _ ih =>
    have q : ApplicationLaw W C := ih.2.2.1
    have c : CheckedContext PointedSyntax.L PointedSyntax.empty :=
      ((show PointBaseLaw W C from ih.2.2.2).1.1).checked rfl ih.2.2.2.1.2.1
    exact ⟨PointedSyntax.lam (PointedSyntax.extend c),
      atPoint q.1 rfl (Pointed.abstraction_valid _ _ C), ih.2.2⟩
  | @app C _ _ f a =>
    have q : ApplicationLaw W C := a.2.2.1
    exact ⟨.piApp (A := PointedSyntax.A) (B := PointedSyntax.B) f.1 a.1,
      atPoint q.1 rfl (Pointed.pair_valid _ _ C).1.2, a.2.2⟩
  | @beta C _ _ ih arg =>
    have q : ApplicationLaw W C := ih.2.2.1
    have c : CheckedContext PointedSyntax.L PointedSyntax.empty :=
      ((show PointBaseLaw W C from ih.2.2.2).1.1).checked rfl ih.2.2.2.1.2.1
    have h := PointedSyntax.extend c
    exact ⟨.piBeta (A := PointedSyntax.A) (B := PointedSyntax.B) (body := PointedSyntax.d)
      (PointedSyntax.domain h) (PointedSyntax.family h) (PointedSyntax.second h) arg.1 rfl,
      atPoint q.1 rfl (Pointed.pair_valid _ _ C).2.2, ih.2.2⟩

/-- The final boundary judgment uses the same prescription as its
unextended predecessor, tested along the map forgetting z. -/
theorem Proof.boundary_weaken (d : Proof W .boundary) : WeakeningLaw W := by
  cases d with
  | boundary _ _ _ p => exact (sound p).2.2.2

section Instances

variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (B : BisimplicialSet.{0})

local notation "J" => replay K hμ B

/-- Move an ordinary membership derivation at the inserted key to the
selected endpoint telescope. The old generic context rule itself
requires an absent chart, so the new derivation uses the chart rule. -/
theorem replayMember {V : World μ PointedSyntax.L} {a : Expr} {l : Level}
    (d : Derivation V (.member PrefixFace.key a l)) (e : V.H = K) :
    Proof (J) (.faceMember a l) := by
  have f : Formation.Form V.H PrefixFace.key.types a l := d.sound.2.2.2.1
  rw [e] at f
  exact .faceMember rfl f

theorem replayPrior {s : Step} (d : Derivation (prior K hμ B) s)
    (e : s.raw.context = PrefixFace.key) : Proof (J) (.pulled B s) :=
  .pulled rfl d e

theorem original : Proof (J) .original :=
  .original rfl rfl (.shared (oldForm K hμ B))

theorem prescription : Proof (J) .prescription :=
  .prescription (.ambient (World.joined_full K hμ B) rfl (.shared (oldForm K hμ B)))
    (original K hμ B) (World.joined_face K hμ B)

theorem interval : Proof (J) .coerce ∧ Proof (J) .boundary := by
  have p : Input (J) := World.joined_full K hμ B
  have a := Proof.ambient p rfl (.shared (oldForm K hμ B))
  have b := prescription K hμ B
  have z' := Proof.variableZ a
  have d := Proof.coerce (.forget a b) a z'
  exact ⟨d, .boundary a z' d b⟩

theorem pointed : Proof (J) (.app B) ∧ Proof (J) (.beta B) := by
  have p : Point (J) B := World.joined_pointed K hμ B
  have a := Proof.argument p rfl (.shared (oldPoint K hμ B))
  have d := Proof.app (.lam a) a
  exact ⟨d, .beta d a⟩

end Instances

end
end RzkBridge.Direct.Mounted

/-!
# Composing restriction and binder formation

A type read first preserves a successful ordinary or chart computation.
At a missing binder it synthesizes the domain and then reads the family
over the extended telescope. A missing restriction on the actual interval
prefix uses the code evaluator on the ambient variable and the two branches.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.IntervalObstruction RzkBridge.IntervalTelescope

namespace RzkBridge.Direct.Composite

open Substitution Mounted
noncomputable section

variable {μ : Cardinal.{0}} (W : World μ L)

def resolve (γ : Context) (G : Tel μ) (e : Expr) : Option (RealizedTable μ μ G.1) := by
  classical
  exact if γ = Γ then
    if h : Mounted.initial W = G then
      h ▸ ((EvaluateRestriction.evaluate (tower W) (𝟙 (context (tower W))) e).map
        ((tower W).decode 0) : Option (RealizedTable μ μ (Mounted.initial W).1))
    else none
  else none

def prefer (γ : Context) (G : Tel μ) (e : Expr) (later : Option (RealizedTable μ μ G.1)) :=
  (W.model.interpType γ G e).orElse fun _ => later

def extra (γ : Context) (G : Tel μ) : Expr → Option (RealizedTable μ μ G.1)
  | .pi a b => (prefer W γ G a (extra γ G a)).bind fun X =>
      (prefer W (γ.withTerm a) (push G X) b (extra (γ.withTerm a) (push G X) b)).map
        fun Y => X.pi Y W.large
  | .sigma a b => (prefer W γ G a (extra γ G a)).bind fun X =>
      (prefer W (γ.withTerm a) (push G X) b (extra (γ.withTerm a) (push G X) b)).map
        fun Y => X.sigma Y W.large.isRegular
  | e@(.restrict ..) => resolve W γ G e
  | _ => none

def read (γ : Context) (G : Tel μ) (e : Expr) : Option (RealizedTable μ μ G.1) :=
  prefer W γ G e (extra W γ G e)

def model : PartialInterpretation (ordinary μ) L :=
  { W.model with interpType := read W }

variable {W} {γ : Context} {G : Tel μ} {a b : Expr} {X : RealizedTable μ μ G.1}

theorem keep (e : W.model.interpType γ G a = some X) : read W γ G a = some X := by
  rw [read, prefer, e]
  rfl

theorem preserve {j : Judgment} (h : W.model.Valid j) : (model W).Valid j := by
  cases j with
  | isContext => exact h
  | isType =>
    obtain ⟨G, ok, X, e, s⟩ := h
    exact ⟨G, ok, X, keep e, s⟩
  | hasType | termEq | convTerm =>
    obtain ⟨G, ok, X, e, r⟩ := h
    exact ⟨G, ok, X, keep e, r⟩
  | convType =>
    obtain ⟨G, ok, X, e, f⟩ := h
    exact ⟨G, ok, X, keep e, keep f⟩
  | typeEq =>
    obtain ⟨G, ok, X, e, f, s⟩ := h
    exact ⟨G, ok, X, keep e, keep f, s⟩
  | subType =>
    obtain ⟨G, ok, X, Y, e, f, m⟩ := h
    exact ⟨G, ok, X, Y, keep e, keep f, m⟩

theorem resolved (W : World μ L) :
    resolve W Γ (Mounted.initial W) T = some (IntervalCoercion.table (tower W)) := by
  simp only [resolve, ↓reduceIte]
  exact IntervalCoercion.evaluated _

theorem missing (d : PrefixLaw W) (none : ∀ γ G φ, W.faces γ G φ = Option.none) :
    W.model.interpType Γ (Mounted.initial W) T = Option.none := by
  have free : W.charts Γ = Option.none := d.1.1.2.2.1
  change (W.atContext Γ).interpType Γ _ T = _
  rw [World.atContext, free]
  change (Restricted.build W.H W.large W.hints W.faces W.base Γ (Mounted.initial W)
    A face IntervalObstruction.b).map Restricted.Output.restricted = _
  rw [Restricted.build, none]
  rfl

theorem compute (miss : W.model.interpType Γ (Mounted.initial W) T = none) :
    read W Γ (Mounted.initial W) T = some (IntervalCoercion.table (tower W)) := by
  rw [read, prefer, miss]
  exact resolved W

theorem pi_read {Y : RealizedTable μ μ X.display.total}
    (miss : W.model.interpType γ G (.pi a b) = none)
    (x : read W γ G a = some X) (y : read W (γ.withTerm a) (push G X) b = some Y) :
    read W γ G (.pi a b) = some (X.pi Y W.large) := by
  rw [read, prefer, miss]
  change (read W γ G a).bind (fun Z =>
    (read W (γ.withTerm a) (push G Z) b).map fun V => Z.pi V W.large) = _
  rw [x, Option.bind_some, y, Option.map_some]

theorem sigma_read {Y : RealizedTable μ μ X.display.total}
    (miss : W.model.interpType γ G (.sigma a b) = none)
    (x : read W γ G a = some X) (y : read W (γ.withTerm a) (push G X) b = some Y) :
    read W γ G (.sigma a b) = some (X.sigma Y W.large.isRegular) := by
  rw [read, prefer, miss]
  change (read W γ G a).bind (fun Z =>
    (read W (γ.withTerm a) (push G Z) b).map fun V => Z.sigma V W.large.isRegular) = _
  rw [x, Option.bind_some, y, Option.map_some]

section Tests

variable (W)
variable {D : BisimplicialSet.{0}}

def atEdge (γ : Context) (G : Tel μ) (σ : D ⟶ G.1) (e : Expr) :
    Option (RealizedTable μ μ D) := by
  classical
  exact if γ = Γ then
    if h : G = Mounted.initial W then
      (EvaluateRestriction.evaluate (tower W) (h ▸ σ : D ⟶ (Mounted.initial W).1) e).map
        ((tower W).decode 0)
    else none
  else none

private def preferTest (γ : Context) (G : Tel μ) (σ : D ⟶ G.1) (e : Expr)
    (next : Option (RealizedTable μ μ D)) :=
  ((W.model.interpType γ G e).map (·.reindex σ)).orElse fun _ => next

/-- At a missing binder the family is tested on the lifted substitution,
retaining the extra argument. At a missing restriction run the code
evaluator at the test itself. -/
def test {D : BisimplicialSet.{0}} (γ : Context) (G : Tel μ) (σ : D ⟶ G.1) : Expr → Option (RealizedTable μ μ D)
  | e@(.pi a b) => preferTest W γ G σ e <|
      (read W γ G a).bind fun X =>
        (test (γ.withTerm a) (push G X) (X.property.regular.reindexMap σ) b).map fun Y =>
          (X.reindex σ).pi Y W.large
  | e@(.sigma a b) => preferTest W γ G σ e <|
      (read W γ G a).bind fun X =>
        (test (γ.withTerm a) (push G X) (X.property.regular.reindexMap σ) b).map fun Y =>
          (X.reindex σ).sigma Y W.large.isRegular
  | e@(.restrict ..) => preferTest W γ G σ e (atEdge W γ G σ e)
  | e => (W.model.interpType γ G e).map (·.reindex σ)

variable {W}

theorem atEdge_natural (h : resolve W γ G a = some X) (σ : D ⟶ G.1) :
    atEdge W γ G σ a = some (X.reindex σ) := by
  unfold resolve at h
  split at h
  · subst γ
    split at h
    · subst G
      simp only [atEdge, ↓reduceIte]
      unfold EvaluateRestriction.evaluate at h ⊢
      cases eq : EvaluateRestriction.prescription (tower W) a with
      | none => rw [eq] at h; cases h
      | some v =>
        rw [eq, Option.map_some, Option.map_some, EvaluateRestriction.decode_test,
          RealizedTable.reindex_id, Option.some.injEq] at h
        subst X
        rw [Option.map_some, Option.map_some, EvaluateRestriction.decode_test]
        rfl
    · cases h
  · cases h

end Tests

/-- Every successful read, including nested binders, commutes with
testing. No decoding equation is required as a premise. -/
theorem natural {D : BisimplicialSet.{0}} (σ : D ⟶ G.1) (e : read W γ G a = some X) :
    test W γ G σ a = some (X.reindex σ) := by
  induction γ, G, σ, a using test.induct with
  | case1 γ G σ a b ih =>
    rw [test, preferTest]
    rw [read, prefer, extra] at e
    cases h : W.model.interpType γ G (.pi a b) <;> rw [h] at e
    · simp only [Option.map_none, Option.orElse_none] at e ⊢
      unfold read
      cases p : prefer W γ G a (extra W γ G a) with
      | none => rw [p] at e; cases e
      | some Z =>
        rw [p, Option.bind_some] at e
        erw [Option.bind_some]
        cases q : read W (γ.withTerm a) (push G Z) b with
        | none => unfold read at q; rw [q] at e; cases e
        | some Y =>
          erw [ih Z q, Option.map_some]
          unfold read at q
          rw [q, Option.map_some] at e
          have t := Option.some.inj e
          subst X
          exact congrArg some (RealizedTable.pi_reindex Z Y W.large σ).symm
    · have t := Option.some.inj e
      subst X
      rfl
  | case2 γ G σ a b ih =>
    rw [test, preferTest]
    rw [read, prefer, extra] at e
    cases h : W.model.interpType γ G (.sigma a b) <;> rw [h] at e
    · simp only [Option.map_none, Option.orElse_none] at e ⊢
      unfold read
      cases p : prefer W γ G a (extra W γ G a) with
      | none => rw [p] at e; cases e
      | some Z =>
        rw [p, Option.bind_some] at e
        erw [Option.bind_some]
        cases q : read W (γ.withTerm a) (push G Z) b with
        | none => unfold read at q; rw [q] at e; cases e
        | some Y =>
          erw [ih Z q, Option.map_some]
          unfold read at q
          rw [q, Option.map_some] at e
          have t := Option.some.inj e
          subst X
          exact congrArg some (RealizedTable.sigma_reindex Z Y W.large.isRegular σ).symm
    · have t := Option.some.inj e
      subst X
      rfl
  | case3 γ G σ a φ t =>
    rw [test, preferTest]
    rw [read, prefer, extra] at e
    cases h : W.model.interpType γ G (.restrict a φ t) <;> rw [h] at e
    · exact atEdge_natural (a := .restrict a φ t) e σ
    · have v := Option.some.inj e
      subst X
      rfl
  | case4 γ G σ a p q r =>
    rw [test]
    rw [read, prefer, extra] at e
    all_goals try assumption
    cases h : W.model.interpType γ G a <;> rw [h] at e
    · cases e
    · have v := Option.some.inj e
      subst X
      rfl

variable (W)

def Joined (γ : Context) (a : Expr) : Prop :=
  ∀ ⦃G : Tel μ⦄ ⦃X : RealizedTable μ μ G.1⦄,
    W.model.interpCtx γ = some G → read W γ G a = some X →
    W.model.interpCtx (γ.withTerm a) = some (push G X)

def Absent (γ : Context) (a : Expr) : Prop :=
  ∀ ⦃G : Tel μ⦄, W.model.interpCtx γ = some G → W.model.interpType γ G a = none

/-- A recursive binder must use exactly the context obtained by
extending the computed domain. No fresh value can replace an
existing read at the outer key. -/
inductive Form : Context → Expr → Level → Prop where
  | previous {s : Case} {γ : Context} {a : Expr} {l : Level} :
      Proof W s → s.raw = .isType γ a l → Form γ a l
  | intervalDomain : Proof W (.shared intervalBase) → Proof W .original →
      Tests.here W Γ = HorizontalEnds.H →
      W.model.interpType Γ (Mounted.initial W) T = none → Form Γ T .zero
  | pi {γ : Context} {a b : Expr} {l k : Level} :
      Form γ a l → Form (γ.withTerm a) b k →
      Joined W γ a → Absent W γ (.pi a b) →
      (h : L.Allows (.max l k)) → (W.H.size (index L _ h)).IsInaccessible →
      Form γ (.pi a b) (.max l k)
  | sigma {γ : Context} {a b : Expr} {l k : Level} :
      Form γ a l → Form (γ.withTerm a) b k →
      Joined W γ a → Absent W γ (.sigma a b) →
      (h : L.Allows (.max l k)) → (W.H.size (index L _ h)).IsRegular →
      Form γ (.sigma a b) (.max l k)

variable {W} {l k : Level}

theorem shared {s : Case} (d : Proof W s) :
    Derivable L s.raw ∧ (model W).Valid s.raw ∧ Action W s :=
  ⟨(sound d).1, preserve (sound d).2.1, (sound d).2.2⟩

private theorem unpack (v : (model W).Valid (.isType γ a l)) :
    ∃ (G : Tel μ) (X : RealizedTable μ μ G.1) (h : L.Allows l),
      W.model.ContextReady γ G ∧ read W γ G a = some X ∧ X.Small (W.H.size (index L _ h)) := by
  obtain ⟨G, ok, X, t, s, i, eq, sm⟩ := v
  have h : L.Allows l := ⟨s, eq ▸ i.isLt⟩
  have hi : i = index L _ h := Fin.ext eq
  subst i
  exact ⟨G, X, h, ok, t, sm⟩

private theorem domain (p : Proof W (.shared intervalBase)) (q : Proof W .original)
    (base : Tests.here W Γ = HorizontalEnds.H)
    (miss : W.model.interpType Γ (Mounted.initial W) T = none) :
    Derivable L (.isType Γ T .zero) ∧ (model W).Valid (.isType Γ T .zero) := by
  obtain ⟨raw, v, s⟩ := sound p
  have h := prefixLaw W base v s
  have r : W.model.ContextReady Γ (Mounted.initial W) :=
    ⟨h.2.2.1, raw.checkedContext, depth (tower W)⟩
  have small : (IntervalCoercion.table (tower W)).Small ((tower W).size 0) :=
    (lookupTy (tower W)).restriction_small (IntervalBoundary.recOr (tower W))
      (EvaluateRestriction.reedy_at _ _) (IntervalRestriction.lookup_small (tower W))
  exact ⟨.restrictForm raw (Mounted.sound q).1, Mounted.initial W, r, _,
    compute miss, zero.1, index L _ zero, rfl, small⟩

private theorem body (v : (model W).Valid (.isType (γ.withTerm a) b k))
    (j : Joined W γ a) (g : W.model.interpCtx γ = some G) (x : read W γ G a = some X) :
    ∃ (Y : RealizedTable μ μ X.display.total) (h : L.Allows k),
      read W (γ.withTerm a) (push G X) b = some Y ∧ Y.Small (W.H.size (index L _ h)) := by
  obtain ⟨F, Y, h, ok, y, sm⟩ := unpack v
  have t := Option.some.inj (ok.1.symm.trans (j g x))
  subst F
  exact ⟨Y, h, y, sm⟩

theorem Form.valid (d : Form W γ a l) :
    Derivable L (.isType γ a l) ∧ (model W).Valid (.isType γ a l) := by
  induction d with
  | previous p e =>
    rw [← e]
    exact ⟨(shared p).1, (shared p).2.1⟩
  | intervalDomain p q base miss => exact domain p q base miss
  | @pi γ a b l k _ _ j miss h hi i o =>
    obtain ⟨G, X, hl, ok, x, sx⟩ := unpack i.2
    obtain ⟨Y, hk, y, sy⟩ := body o.2 j ok.1 x
    exact ⟨.piForm i.1 o.1 h, G, ok, _, pi_read (miss ok.1) x y, h.1, index L _ h, rfl,
      X.pi_small Y W.large hi
        (sx.mono (W.H.mono (show index L l hl ≤ index L _ h from Nat.le_max_left _ _)))
        (sy.mono (W.H.mono (show index L k hk ≤ index L _ h from Nat.le_max_right _ _)))⟩
  | @sigma γ a b l k _ _ j miss h hi i o =>
    obtain ⟨G, X, hl, ok, x, sx⟩ := unpack i.2
    obtain ⟨Y, hk, y, sy⟩ := body o.2 j ok.1 x
    exact ⟨.sigmaForm i.1 o.1 h, G, ok, _, sigma_read (miss ok.1) x y, h.1, index L _ h, rfl,
      X.sigma_small Y W.large.isRegular hi
        (sx.mono (W.H.mono (show index L l hl ≤ index L _ h from Nat.le_max_left _ _)))
        (sy.mono (W.H.mono (show index L k hk ≤ index L _ h from Nat.le_max_right _ _)))⟩

theorem Form.sound (d : Form W γ a l) :
    Derivable L (.isType γ a l) ∧ (model W).Valid (.isType γ a l) ∧
    ∃ (G : Tel μ) (X : RealizedTable μ μ G.1),
      W.model.ContextReady γ G ∧ (model W).interpType γ G a = some X ∧
      ∀ {D : BisimplicialSet.{0}} (σ : D ⟶ G.1), test W γ G σ a = some (X.reindex σ) := by
  obtain ⟨r, v⟩ := d.valid
  obtain ⟨G, X, _, ok, x, _⟩ := unpack v
  exact ⟨r, v, G, X, ok, x, fun σ => natural σ x⟩

section IntervalInstance

open IntervalCoercion

variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0})

local notation "J" => replay K hμ C

theorem old : PrefixLaw (J) :=
  (Mounted.sound (interval K hμ C).1).2.2.2

theorem restriction : Form (J) Γ T .zero :=
  .intervalDomain (.shared (oldForm K hμ C)) (Mounted.original K hμ C) rfl
    (missing (old K hμ C) (fun _ _ _ => rfl))

theorem atPrefix :
    read (J) Γ (Mounted.initial (J)) T = some (table (tower (J))) :=
  compute (missing (old K hμ C) (fun _ _ _ => rfl))

theorem joinInterval : Joined (J) Γ T := by
  intro G X src hit
  have e := Option.some.inj (src.symm.trans (old K hμ C).2.2.1)
  subst G
  have q := Option.some.inj (hit.symm.trans (atPrefix K hμ C))
  subst X
  have v := (Mounted.sound (interval K hμ C).1).2.2.1.1
  have eq : (J).charts Γz = Interval.program (tower (J)) Γz := v
  have found := eq.trans (Interval.select_full (tower (J))).found
  change ((J).atContext Γz).interpCtx Γz = _
  rw [World.atContext, ite_eq_left (by rw [found]; rfl)]
  change ((J).charts Γz).map Sigma.fst = _
  rw [found]
  rfl

theorem after : Form (J) Γz Az .zero := by
  have p : Proof (J) .ambient :=
    .ambient (World.joined_full K hμ C) rfl (.shared (oldForm K hμ C))
  exact .previous p rfl

private theorem missingPi : Absent (J) Γ (.pi T Az) := by
  intro G _
  have free := (old K hμ C).1.1.2.2.1
  change ((J).atContext Γ).interpType Γ G (.pi T Az) = none
  rw [World.atContext, free]
  rfl

private theorem missingSigma : Absent (J) Γ (.sigma T Az) := by
  intro G _
  have free := (old K hμ C).1.1.2.2.1
  change ((J).atContext Γ).interpType Γ G (.sigma T Az) = none
  rw [World.atContext, free]
  rfl

theorem product (hi : (K.size 0).IsInaccessible) :
    Form (J) Γ (.pi T Az) (.max .zero .zero) :=
  .pi (restriction K hμ C) (after K hμ C) (joinInterval K hμ C) (missingPi K hμ C)
    ⟨⟨trivial, trivial⟩, by decide⟩ hi

theorem sum (reg : (K.size 0).IsRegular) :
    Form (J) Γ (.sigma T Az) (.max .zero .zero) :=
  .sigma (restriction K hμ C) (after K hμ C) (joinInterval K hμ C) (missingSigma K hμ C)
    ⟨⟨trivial, trivial⟩, by decide⟩ reg

theorem afterRead :
    read (J) Γz (push (Mounted.initial (J)) (table (tower (J)))) Az =
      some (Interval.full (tower (J))).ambient := by
  have p : Input (J) := World.joined_full K hμ C
  have found := Interval.select_full (tower (J))
  have live : (Interval.program (tower (J)) Γz).isSome := by
    rw [found.found]
    rfl
  apply keep
  change (J).model.interpType Γz (source (J)).G Az = _
  exact (World.type_at (W := J) (ctx := Γz) (G := (source (J)).G) (a := Az)
    (P := Interval.program (tower (J))) p live).trans
    ((found.type (L := L) (H := tower (J)) (G := (source (J)).G) Az).trans
      (((source (J)).ops_ty Az).trans (source (J)).ambient_type))

theorem productRead :
    read (J) Γ (Mounted.initial (J)) (.pi T Az) =
      some ((table (tower (J))).pi (source (J)).ambient hμ) :=
  pi_read (missingPi K hμ C (old K hμ C).2.2.1) (atPrefix K hμ C) (afterRead K hμ C)

theorem sumRead :
    read (J) Γ (Mounted.initial (J)) (.sigma T Az) =
      some ((table (tower (J))).sigma (source (J)).ambient hμ.isRegular) :=
  sigma_read (missingSigma K hμ C (old K hμ C).2.2.1) (atPrefix K hμ C) (afterRead K hμ C)

end IntervalInstance

end
end RzkBridge.Direct.Composite

/-!
# Iterated term extension across partial context reads

Reuse the chosen telescope at every previously interpreted prefix.
For a missing ordinary extension compute its parent first, then use
the same type reader as binder formation. An existing conflicting
child is never replaced.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Extensions

open IntervalObstruction IntervalCoercion Mounted Substitution
noncomputable section
variable {μ : Cardinal.{0}} (W : World μ L)

def old (γ : Context) : Option (Tel μ) := W.model.interpCtx γ

def extend (γ : Context) (a : Expr) (entry : Option (Tel μ)) : Option (Tel μ) :=
  entry.bind fun G => (Composite.read W γ G a).map (push G)

def collect (Ξ : CubeCtx) (Φ : TopeCtx) : TyCtx → Option (Tel μ)
  | (.id, a) :: Γ =>
    (old W ⟨Ξ, Φ, (.id, a) :: Γ⟩).orElse fun _ =>
      extend W ⟨Ξ, Φ, Γ⟩ a (collect Ξ Φ Γ)
  | Γ => old W ⟨Ξ, Φ, Γ⟩

def context (γ : Context) := collect W γ.cubes γ.topes γ.types

def model : PartialInterpretation (ordinary μ) L :=
  { Composite.model W with interpCtx := context W }

variable {W} {γ : Context} {a : Expr} {G : Tel μ} {X : RealizedTable μ μ G.1}

theorem keep (ok : W.model.interpCtx γ = some G) : context W γ = some G := by
  change old W γ = some G at ok
  obtain ⟨Ξ, Φ, Γ⟩ := γ
  cases Γ with
  | nil => exact ok
  | cons hd Γ =>
    obtain ⟨m, A⟩ := hd
    cases m <;> first | exact ok | simp only [context, collect, ok, Option.orElse_some]

theorem step (p : context W γ = some G) (t : Composite.read W γ G a = some X)
    (empty : W.model.interpCtx (γ.withTerm a) = none) :
    context W (γ.withTerm a) = some (push G X) := by
  have e : old W (γ.withTerm a) = none := empty
  obtain ⟨Ξ, Φ, Γ⟩ := γ
  unfold Context.withTerm at e
  change collect W Ξ Φ ((.id, a) :: Γ) = _
  rw [collect, e]
  change extend W ⟨Ξ, Φ, Γ⟩ a (context W ⟨Ξ, Φ, Γ⟩) = _
  rw [extend, p, Option.bind_some, t, Option.map_some]

theorem miss (p : context W γ = some G) (t : Composite.read W γ G a = none)
    (empty : W.model.interpCtx (γ.withTerm a) = none) :
    context W (γ.withTerm a) = none := by
  have e : old W (γ.withTerm a) = none := empty
  obtain ⟨Ξ, Φ, Γ⟩ := γ
  unfold Context.withTerm at e
  change collect W Ξ Φ ((.id, a) :: Γ) = _
  rw [collect, e]
  change extend W ⟨Ξ, Φ, Γ⟩ a (context W ⟨Ξ, Φ, Γ⟩) = _
  rw [extend, p, Option.bind_some, t, Option.map_none]

theorem ready (h : (Composite.model W).ContextReady γ G) :
    (model W).ContextReady γ G := ⟨keep h.1, h.2⟩

theorem preserve {j : Judgment} (h : (Composite.model W).Valid j) : (model W).Valid j := by
  cases j with
  | isContext =>
    obtain ⟨G, p⟩ := h
    exact ⟨G, ready p⟩
  | isType | hasType | convType | typeEq | termEq | convTerm | subType =>
    obtain ⟨G, p, rest⟩ := h
    exact ⟨G, ready p, rest⟩

variable (W)

def Fits (γ : Context) (a : Expr) : Prop :=
  W.model.interpCtx (γ.withTerm a) = none ∨
  ∀ ⦃G : Tel μ⦄ ⦃X : RealizedTable μ μ G.1⦄,
    context W γ = some G → Composite.read W γ G a = some X →
    W.model.interpCtx (γ.withTerm a) = some (push G X)

variable {W}

theorem Fits.join (h : Fits W γ a) (p : context W γ = some G)
    (t : Composite.read W γ G a = some X) : context W (γ.withTerm a) = some (push G X) :=
  h.elim (step p t) (fun e => keep (e p t))

theorem Fits.ofJoined (j : Composite.Joined W γ a)
    (p : (Composite.model W).Valid (.isContext γ)) : Fits W γ a := by
  obtain ⟨F, e, _⟩ := p
  right
  intro G X g t
  have eq := Option.some.inj ((keep (W := W) (γ := γ) e).symm.trans g)
  subst G
  exact j e t

local notation "P" => ordinalComprehension μ

/-- The new slot is generic at every test, and the old slots are
pulled back by projection. The lifted square keeps the last argument. -/
def Extension (γ : Context) (a : Expr) (G : Tel μ) (X : RealizedTable μ μ G.1)
    (W : World μ L) : Prop :=
  context W γ = some G ∧ Composite.read W γ G a = some X ∧
  (model W).ContextReady (γ.withTerm a) (push G X) ∧
  Renames G (push G X) Nat.succ X.display.proj ∧
  slot (push G X) 0 = some (top X) ∧
  (∀ {D : BisimplicialSet.{0}} (σ : D ⟶ G.1),
    Composite.test W γ G σ a = some (X.reindex σ) ∧
    pull ((P).square σ X).map (top X) = top (X.reindex σ) ∧
    ∀ v : Section (ordinalSplit μ) (X.reindex σ),
      pull ((P).pair σ X v).val (top X) = ⟨X.reindex σ, v⟩)

theorem build {l : Level} (d : Derivable L (.isType γ a l))
    (scope : a.checkScope γ.cubes γ.types.length = true)
    (p : (model W).ContextReady γ G) (t : Composite.read W γ G a = some X)
    (fit : Fits W γ a) : Extension γ a G X W := by
  have e : (push G X).2.depth = (γ.withTerm a).types.length := congrArg Nat.succ p.2.2
  exact ⟨p.1, t, ⟨fit.join p.1 t, .extendContext p.2.1 d scope, e⟩,
    Renames.drop G X, rfl, fun σ => ⟨Composite.natural σ t, top_square σ X, top_pair σ X⟩⟩

variable (W)

/-- Inputs to the extension rule are derived formations. The second
constructor uses restriction formation on the previously checked chart. -/
inductive Annotation : Context → Expr → Level → Prop where
  | formation {γ : Context} {a : Expr} {l : Level} :
      Composite.Form W γ a l → Annotation γ a l
  | weakened : Proof W .ambient → Proof W .prescription → Annotation Γz Tz .zero

variable {W} {l : Level}

theorem Annotation.sound (d : Annotation W γ a l) :
    Derivable L (.isType γ a l) ∧ (model W).Valid (.isType γ a l) := by
  cases d with
  | formation f => exact ⟨f.valid.1, preserve f.valid.2⟩
  | weakened a b =>
    have ha := Mounted.sound a
    have hb := Mounted.sound b
    have p : Mounted.Input W := ha.2.2.1.1
    have v := (source W).restricted_formation (Interval.select_full _)
    have hit := World.same_chart (W := W) (ctx := Γz)
      («P» := Interval.program (tower W)) (j := .isType Γz Tz .zero)
      p (by rw [(Interval.select_full _).found]; rfl) rfl
    exact ⟨.restrictForm ha.1 hb.1, preserve (Composite.preserve (hit.mpr v))⟩

theorem Annotation.extend (d : Annotation W γ a l)
    (scope : a.checkScope γ.cubes γ.types.length = true) (fit : Fits W γ a) :
    Derivable L (.isContext (γ.withTerm a)) ∧
    (model W).Valid (.isContext (γ.withTerm a)) ∧
    ∃ (G : Tel μ) (X : RealizedTable μ μ G.1), Extension γ a G X W := by
  obtain ⟨raw, G, p, X, t, _⟩ := d.sound
  have e := build (W := W) raw scope p t fit
  exact ⟨.extendContext p.2.1 raw scope, ⟨_, e.2.2.1⟩, G, X, e⟩

section Replay

variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0})

local notation "R" => replay K hμ C

private theorem free (γ : Context) (h : 5 ≤ γ.types.length) :
    (R).charts γ = none := by
  have u : γ ≠ Γz := fun e => (by subst γ; exact (by decide : ¬ (5 ≤ Γz.types.length)) h)
  have v : γ ≠ Interval.onFace := fun e => (by subst γ; exact (by decide : ¬ (5 ≤ Interval.onFace.types.length)) h)
  have w : γ ≠ PointedSyntax.Γ := fun e => (by subst γ; exact (by decide : ¬ (5 ≤ PointedSyntax.Γ.types.length)) h)
  have z : γ ≠ PrefixFace.key := fun e => (by subst γ; exact (by decide : ¬ (5 ≤ PrefixFace.key.types.length)) h)
  change (if γ = PrefixFace.key then PrefixFace.program K (PrefixFace.changeBase K) hμ γ
    else World.joined K hμ C γ) = none
  rw [ite_eq_right z]
  simp [World.joined, Interval.program, World.pointedProgram, Application.program, u, v, w]

theorem missing (a : Expr) :
    (R).model.interpCtx (Γz.withTerm a) = none := by
  change ((R).atContext (Γz.withTerm a)).interpCtx (Γz.withTerm a) = none
  rw [World.atContext, free K hμ C (Γz.withTerm a) (show 5 ≤ 5 from le_rfl)]
  change Formation.telescope (R).H (R).large HorizontalEnds.H
    ((.id, a) :: (.id, T) :: Γ.types) = none
  rw [Formation.telescope, Formation.telescope, prefixEval (R), Option.bind_some]
  rfl

theorem weakened : Annotation (R) Γz Tz .zero := by
  exact .weakened (.ambient (World.joined_full K hμ C) rfl (.shared (oldForm K hμ C)))
    (Mounted.prescription K hμ C)

theorem second :
    Derivable L (.isContext (Γz.withTerm Tz)) ∧
    (model (R)).Valid (.isContext (Γz.withTerm Tz)) ∧
    ∃ (G : Tel μ) (X : RealizedTable μ μ G.1), Extension Γz Tz G X (R) :=
  (weakened K hμ C).extend rfl (.inl (missing K hμ C Tz))

theorem slotType :
    Composite.read (R) Γz (source (R)).G Tz = some (source (R)).restricted := by
  have p : Input (R) := World.joined_full K hμ C
  have live : (Interval.program (tower (R)) Γz).isSome := by
    rw [(Interval.select_full _).found]
    rfl
  apply Composite.keep
  exact (World.type_at (W := R) («P» := Interval.program (tower (R))) (ctx := Γz)
    (G := (source (R)).G) (a := Tz) p live).trans
    (((Interval.select_full _).type (H := (R).H) Tz).trans
      (((source (R)).ops_ty Tz).trans (source (R)).restricted_type))

theorem secondRead :
    context (R) (Γz.withTerm Tz) = some (push (source (R)).G (source (R)).restricted) := by
  have p : (R).model.interpCtx Γz = some (source (R)).G :=
    Composite.joinInterval K hμ C (Composite.old K hμ C).2.2.1 (Composite.atPrefix K hμ C)
  exact step (keep p) (slotType K hμ C) (missing K hμ C Tz)

end Replay

/-- Ordinary annotations can follow a computed extension even when
the standard telescope reader cannot reconstruct the whole prefix. -/
inductive Tail (W : World μ L) : Context → Prop where
  | start {γ : Context} {a : Expr} {l : Level} :
      Annotation W γ a l → a.checkScope γ.cubes γ.types.length = true →
      Fits W γ a → (∀ ⦃G : Tel μ⦄, context W (γ.withTerm a) = some G →
        Slots L W.H (γ.withTerm a).types G) → Tail W (γ.withTerm a)
  | more {γ : Context} {a : Expr} {l : Level} :
      Tail W γ → W.charts γ = none → Formation.Form W.H γ.types a l →
      Fits W γ a → Tail W (γ.withTerm a)

def Last (W : World μ L) (δ : Context) : Prop :=
  ∃ (γ : Context) (a : Expr) (G : Tel μ) (X : RealizedTable μ μ G.1),
    δ = γ.withTerm a ∧ Extension γ a G X W

theorem Tail.sound (h : Tail W γ) :
    (model W).Valid (.isContext γ) ∧ Last W γ ∧
    ∀ ⦃G : Tel μ⦄, context W γ = some G → Slots L W.H γ.types G := by
  induction h with
  | start d scope fit s =>
    obtain ⟨_, v, G, X, e⟩ := d.extend scope fit
    exact ⟨v, ⟨_, _, G, X, rfl, e⟩, s⟩
  | @more γ a l _ free d fit ih =>
    obtain ⟨⟨G, p⟩, _, slot⟩ := ih
    have s : Slots L W.H γ.types G := slot p.1
    obtain ⟨_, X, t, _⟩ := d.compute (hμ := W.large) s
    have raw := d.erase p.2.1 rfl
    have r : Composite.read W γ G a = some X := by
      apply Composite.keep
      change (W.atContext γ).interpType γ G a = _
      rw [World.atContext, free]
      exact Restricted.keep (ctx := γ) (base := W.base) (faces := W.faces) (hints := W.hints) t
    have e := build raw (d.scope _) p r fit
    refine ⟨⟨_, e.2.2.1⟩, ⟨γ, a, G, X, rfl, e⟩, ?_⟩
    intro F f
    have eq := Option.some.inj ((fit.join p.1 r).symm.trans f)
    subst F
    intro i j entry
    exact Formation.extend_slots s t entry

section More
variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0})
local notation "R" => replay K hμ C

private theorem prefixSlots :
    Slots L (R).H Γ.types (Mounted.initial (R)) := by
  have t : Formation.Telescope (L := L) (R).H Γ.types :=
    .extend (.extend (.extend .nil (.basic ((PrincipalLevel.univ .zero).universeType
      PointedSyntax.allowed))) (.basic ((PrincipalLevel.var (i := 0) rfl).universeType zero)))
        (.basic ((PrincipalLevel.var (i := 1) rfl).universeType zero))
  obtain ⟨G, e, _, s, _⟩ := t.compute (hμ := hμ) HorizontalEnds.H
  have eq := Option.some.inj (e.symm.trans (prefixEval (R)))
  subst G
  intro i l h
  exact s h

theorem restrictedSlots {B : Tel μ} {δ : TyCtx} {t : Expr} {φ : Tope}
    {Y : RealizedTable μ μ B.1} (w : World μ L) (s : Slots L w.H δ B) (b : Expr) :
    Slots L w.H ((.id, .restrict t φ b) :: δ) (push B Y) := by
  intro i j h
  cases i with
  | zero => cases h
  | succ i =>
    obtain ⟨r⟩ := s (k := i) h
    exact ⟨r.weaken Y⟩

theorem secondTail : Tail (R) (Γz.withTerm Tz) := by
  apply Tail.start (weakened K hμ C) rfl (.inl (missing K hμ C Tz))
  intro G p
  have eq := Option.some.inj (p.symm.trans (secondRead K hμ C))
  subst G
  have s : Slots L (R).H Γz.types (source (R)).G := by
    intro i j h
    exact restrictedSlots (Y := table (tower (R))) (R) (prefixSlots K hμ C) b
      (t := A) (φ := face) h
  intro i j e
  exact restrictedSlots (Y := (source (R)).restricted) (R) s bz (t := Az) (φ := face) e

end More

section OlderVariable
variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0})
local notation "R" => replay K hμ C

abbrev two := Γz.withTerm Tz

theorem another :
    Tail (R) (two.withTerm (.var 4)) := by
  have f : Formation.Form (R).H two.types (.var 4) .zero :=
    .basic ((PrincipalLevel.var (i := 4) rfl).universeType zero)
  apply Tail.more (secondTail K hμ C) (free K hμ C two (by decide)) f
  left
  change ((R).atContext (two.withTerm (.var 4))).interpCtx (two.withTerm (.var 4)) = none
  rw [World.atContext, free K hμ C _ (by decide)]
  have e := missing K hμ C Tz
  change ((R).atContext two).interpCtx two = none at e
  rw [World.atContext, free K hμ C _ (by decide)] at e
  change Formation.telescope (R).H (R).large HorizontalEnds.H two.types = none at e
  change Formation.telescope (R).H (R).large HorizontalEnds.H ((.id, .var 4) :: two.types) = none
  rw [Formation.telescope, e, Option.bind_none]

end OlderVariable

end
end RzkBridge.Direct.Extensions

/-!
# Shifted annotations in an extended telescope

For a missing type read, invert a syntactic weakening and verify
the round trip. Read on the actual interpreted parent and pull the
table along the display projection only when the child is its push.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Weakened

open IntervalObstruction Substitution Extensions Restricted.Extension
noncomputable section

variable {μ : Cardinal.{0}} (W : World μ L)

def back (a : Expr) : Option Expr :=
  let b := a.renameTerm Nat.pred
  if weak b = a then some b else none

theorem back_weak (a : Expr) : back (weak a) = some a := by
  have eq : a.renameTerm id = a := by
    have h : TermRenaming.lift id = id := by funext i; cases i <;> rfl
    induction a <;> simp [Expr.renameTerm, *]
  have t : (weak a).renameTerm Nat.pred = a := (a.renameTerm_comp Nat.succ Nat.pred).trans eq
  simp only [back, t, ↓reduceIte]

def via (γ : Context) (a : Expr) (F : Tel μ) (e : Expr) :
    Option (RealizedTable μ μ F.1) := by
  classical
  exact (Extensions.context W γ).bind fun G =>
    (Composite.read W γ G a).bind fun X =>
      if h : push G X = F then
        (back e).bind fun b => (Composite.read W γ G b).map fun Y =>
          h ▸ (Y.reindex X.display.proj : RealizedTable μ μ (push G X).1)
      else none

def extra (γ : Context) (F : Tel μ) (e : Expr) : Option (RealizedTable μ μ F.1) :=
  match γ.types with
  | (.id, a) :: Γ => via W ⟨γ.cubes, γ.topes, Γ⟩ a F e
  | _ => none

def model : PartialInterpretation (ordinary μ) L :=
  { Extensions.model W with
    interpType γ F e := (Composite.read W γ F e).orElse fun _ => extra W γ F e }

variable {W} {γ : Context} {a b t : Expr} {G : Tel μ} {X Y : RealizedTable μ μ G.1}

theorem keep (e : (Extensions.model W).interpType γ G a = some X) :
    (model W).interpType γ G a = some X := by
  change Composite.read W γ G a = some X at e
  change (Composite.read W γ G a).orElse _ = _
  rw [e]
  rfl

theorem preserve {j : Judgment} (h : (Extensions.model W).Valid j) : (model W).Valid j := by
  cases j with
  | isContext => exact h
  | isType =>
    obtain ⟨G, ok, X, e, s⟩ := h
    exact ⟨G, ok, X, keep e, s⟩
  | hasType | termEq | convTerm =>
    obtain ⟨G, ok, X, e, r⟩ := h
    exact ⟨G, ok, X, keep e, r⟩
  | convType =>
    obtain ⟨G, ok, X, e, f⟩ := h
    exact ⟨G, ok, X, keep e, keep f⟩
  | typeEq =>
    obtain ⟨G, ok, X, e, f, s⟩ := h
    exact ⟨G, ok, X, keep e, keep f, s⟩
  | subType =>
    obtain ⟨G, ok, X, Y, e, f, m⟩ := h
    exact ⟨G, ok, X, Y, keep e, keep f, m⟩

def Available (γ : Context) (a b : Expr) (G : Tel μ) (X Y : RealizedTable μ μ G.1)
    (W : World μ L) : Prop :=
  Composite.read W (γ.withTerm a) (push G X) (weak b) = none ∨
  Composite.read W (γ.withTerm a) (push G X) (weak b) = some (Y.reindex X.display.proj)

theorem read (p : Extension γ a G X W) (b₀ : Composite.read W γ G b = some Y)
    (fit : Available γ a b G X Y W) :
    (model W).interpType (γ.withTerm a) (push G X) (weak b) = some (Y.reindex X.display.proj) := by
  rcases fit with miss | old
  · change (Composite.read W _ _ _).orElse (fun _ => via W γ a (push G X) (weak b)) = _
    rw [miss, Option.orElse_none]
    simp only [via, p.1, p.2.1, Option.bind_some,
      ↓reduceDIte, back_weak, b₀, Option.map_some]
  · exact keep old

theorem newest (p : Extension γ a G X W) (fit : Available γ a a G X X W) :
    let j := Judgment.hasType (γ.withTerm a) (.var 0) (weak a)
    Derivable L j ∧ (model W).Valid j := by
  exact ⟨.var (i := 0) (A := a) p.2.2.1.2.1 rfl,
    (model W).valid_variable (G := push G X) (A' := (top X).1) p.2.2.1 (read p p.2.1 fit) (a := (top X).2) rfl⟩

theorem previous {i : Nat} (p : Extension γ a G X W)
    (decl : γ.types[i]? = some (.id, b))
    (old : Composite.read W γ G (annotation b i) = some Y)
    {v : Section (ordinalSplit μ) Y} (e : slot G i = some ⟨Y, v⟩)
    (fit : Available γ a (annotation b i) G X Y W) :
    let j := Judgment.hasType (γ.withTerm a) (.var (i+1)) (weak (annotation b i))
    Derivable L j ∧ (model W).Valid j := by
  have r := (Renames.drop G X) e
  constructor
  · have eq : weak (annotation b i) = annotation b (i+1) := by
      rw [weak, annotation, Expr.renameTerm_comp]
      rfl
    rw [eq]
    exact .var (i := i + 1) (A := b) p.2.2.1.2.1 decl
  · exact (model W).valid_variable (G := push G X) (A' := Y.reindex X.display.proj)
      (a := (ordinalComprehension μ).reindex X.display.proj v) p.2.2.1 (read p old fit) r

open IntervalCoercion Mounted
variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (C : BisimplicialSet.{0})
local notation "R" => replay K hμ C
local notation "S" => source (R)

theorem oldMiss :
    Composite.read (R) two (push (S).G (S).restricted) (weak Tz) = none := by
  have free : (R).charts two = none := by
    change World.joined K hμ C two = none
    simp [World.joined, Interval.program, World.pointedProgram, Application.program,
      show two ≠ Γz by decide, show two ≠ Interval.onFace by decide,
      show two ≠ PointedSyntax.Γ by decide]
  have m : (R).model.interpType two (push (S).G (S).restricted) (weak Tz) = none := by
    change ((R).atContext two).interpType two (push (S).G (S).restricted) (weak Tz) = none
    rw [World.atContext, free]
    rfl
  rw [Composite.read, Composite.prefer, m]
  change Composite.resolve (R) two (push (S).G (S).restricted) (weak Tz) = none
  simp only [Composite.resolve, show two ≠ Γ by decide, ↓reduceIte]

theorem ext : Extension Γz Tz (S).G (S).restricted (R) := by
  have s := (weakened K hμ C).sound
  have p : (R).model.interpCtx Γz = some (S).G :=
    Composite.joinInterval K hμ C (Composite.old K hμ C).2.2.1 (Composite.atPrefix K hμ C)
  obtain ⟨G, ok, _⟩ := s.2
  have e := Option.some.inj (ok.1.symm.trans (Extensions.keep p))
  subst G
  exact Extensions.build s.1 rfl ok (slotType K hμ C) (.inl (Extensions.missing K hμ C Tz))

theorem repeated :
    let j := Judgment.hasType two (.var 0) (weak Tz)
    let k := Judgment.hasType two (.var 1) (weak Tz)
    (Derivable L j ∧ (model (R)).Valid j) ∧ (Derivable L k ∧ (model (R)).Valid k) :=
  ⟨newest (ext K hμ C) (.inl (oldMiss K hμ C)),
    previous (ext K hμ C) (i := 0) (b := T) rfl (slotType K hμ C)
      (v := (S).variableZ) (S).lookup (.inl (oldMiss K hμ C))⟩

theorem before : ¬ (Extensions.model (R)).Valid (.hasType two (.var 0) (weak Tz)) := by
  rintro ⟨G, ok, Y, e, _⟩
  have h := Option.some.inj (ok.1.symm.trans (secondRead K hμ C))
  subst G
  change Composite.read (R) two _ (weak Tz) = some Y at e
  rw [oldMiss K hμ C] at e
  cases e

section Assignment
local notation "P" => ordinalComprehension μ

theorem assign {D : BisimplicialSet.{0}} {i : Nat} {u : Entry μ G.1}
    (s : slot G i = some u) (σ : D ⟶ G.1) (v : Section (ordinalSplit μ) (X.reindex σ)) :
    let H := push G X
    let f := ((P).pair σ X v).val
    (slot H 0).map (pull f) = some ⟨X.reindex σ, v⟩ ∧
    (slot H (i+1)).map (pull f) = some (pull σ u) := by
  let f := ((P).pair σ X v).val
  have h : f ≫ X.display.proj = σ := ((P).pair σ X v).property
  have r : slot (push G X) (i+1) = some (pull X.display.proj u) := Renames.drop G X s
  exact ⟨congrArg some (top_pair σ X v), by
    rw [r, Option.map_some, ← pull_comp, h]⟩

theorem repeated_test {D : BisimplicialSet.{0}} (σ : D ⟶ (S).G.1)
    (v : Section (ordinalSplit μ) ((S).restricted.reindex σ)) :
    let H := push (S).G (S).restricted
    let f := ((P).pair σ (S).restricted v).val
    (slot H 0).map (pull f) = some ⟨(S).restricted.reindex σ, v⟩ ∧
    (slot H 1).map (pull f) = some (pull σ ⟨(S).restricted, (S).variableZ⟩) :=
  assign (G := (S).G) (X := (S).restricted) (i := 0)
    (u := ⟨(S).restricted, (S).variableZ⟩) (S).lookup σ v

end Assignment

end
end RzkBridge.Direct.Weakened
