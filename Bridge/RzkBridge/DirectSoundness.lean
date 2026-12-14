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
  { World.bounded K hμ C with base := fun cubes _ => if cubes = [.interval] then HorizontalEnds.H else C }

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

/-- Bounded instances add the chart-specific syntax whose evaluators
use the four-slot interval and the projected pointed family. -/
inductive Case where
  | shared (s : Step)
  | ambient | variableZ | forget | coerce | prescription | boundary
  | argument (C : BisimplicialSet.{0})
  | lam (C : BisimplicialSet.{0})
  | app (C : BisimplicialSet.{0})
  | beta (C : BisimplicialSet.{0})

def Case.raw : Case → Judgment
  | .shared s => s.raw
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
  | ambient : Input W → Tests.here W IntervalObstruction.Γ = HorizontalEnds.H →
      Proof (.shared intervalBase) → Proof .ambient
  | variableZ : Proof .ambient → Proof .variableZ
  | prescription : Proof .ambient → Face W → Proof .prescription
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
  | .ambient | .variableZ | .forget => FrameLaw W ∧ PrefixLaw W
  | .coerce => CastLaw W ∧ PrefixLaw W
  | .prescription | .boundary => BoundaryLaw W ∧ PrefixLaw W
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
  | ambient p e _ ih =>
    have d : Derivable PointedSyntax.L (.isType IntervalObstruction.Γ IntervalObstruction.A .zero) :=
      ih.1
    exact ⟨d.weakenTerm IntervalObstruction.formed rfl,
      atSource p rfl ((source W).ambient_formation (Interval.select_full _)),
      p.frame, prefixLaw W e ih.2.1 ih.2.2⟩
  | variableZ _ ia =>
    have p : Input W := ia.2.2.1.1
    exact ⟨zd, atSource p rfl ((source W).variable_valid (Interval.select_full _)), ia.2.2⟩
  | prescription _ q ia =>
    have p : Input W := ia.2.2.1.1
    exact ⟨bzd, atTarget q rfl (Interval.prescribed _), p.castLaw.onFace q, ia.2.2.2⟩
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

section Instances

variable (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) (B : BisimplicialSet.{0})

local notation "J" => replay K hμ B

theorem interval : Proof (J) .coerce ∧ Proof (J) .boundary := by
  have p : Input (J) := World.joined_full K hμ B
  have q : Face (J) := World.joined_face K hμ B
  have a := Proof.ambient p rfl (.shared (oldForm K hμ B))
  have b := Proof.prescription a q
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
