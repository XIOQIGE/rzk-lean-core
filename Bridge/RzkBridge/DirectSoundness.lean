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
