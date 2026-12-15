import Semantics.Examples.HorizontalInterval
import RzkBridge.DirectComparison
import RzkBridge.BoundaryCover

/-!
# Interpreting ordinary branches of horizontal disjunction

A cover gives the two subobjects and their intersection. At each
cell the two images must coincide with truth of the respective
guards on a shared sorted assignment. Only then are ordinary
branches computed separately and checked on the overlap.
-/

open CategoryTheory Limits RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Horizontal

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {C D : BisimplicialSet.{u}}

structure Cover (C : BisimplicialSet.{u}) where
  U : BisimplicialSet.{u}
  V : BisimplicialSet.{u}
  W : BisimplicialSet.{u}
  i : U ⟶ C
  j : V ⟶ C
  l : W ⟶ U
  r : W ⟶ V
  left : Mono i
  right : Mono j
  meet : IsPullback l r i j
  covers : Covers i j

attribute [local instance] Cover.left Cover.right

variable (c : Cover C) {T : RealizedTable μ μ C}
    (a b : Section (ordinalSplit μ) T)

def Agree : Prop := c.l ≫ c.i ≫ a.val = c.r ≫ c.j ≫ b.val

def glue (h : Agree c a b) : Section (ordinalSplit μ) T := by
  have e : c.l ≫ c.i ≫ a.val = c.r ≫ c.j ≫ b.val := h
  let z := (c.covers.isPushout c.meet).desc _ _ e
  refine ⟨z, ?_⟩
  change z ≫ T.display.proj = 𝟙 C
  have ha : a.val ≫ T.display.proj = 𝟙 C := a.property
  have hb : b.val ≫ T.display.proj = 𝟙 C := b.property
  apply (c.covers.isPushout c.meet).hom_ext
  · rw [← Category.assoc, show c.i ≫ z = c.i ≫ a.val from
      (c.covers.isPushout c.meet).inl_desc _ _ e, Category.assoc, ha]
  · rw [← Category.assoc, show c.j ≫ z = c.j ≫ b.val from
      (c.covers.isPushout c.meet).inr_desc _ _ e, Category.assoc, hb]

theorem glue_left (h : Agree c a b) : c.i ≫ (glue c a b h).val = c.i ≫ a.val :=
  (c.covers.isPushout c.meet).inl_desc _ _ h

theorem glue_right (h : Agree c a b) : c.j ≫ (glue c a b h).val = c.j ≫ b.val :=
  (c.covers.isPushout c.meet).inr_desc _ _ h

theorem glue_unique (h : Agree c a b) (z : Section (ordinalSplit μ) T)
    (x : c.i ≫ z.val = c.i ≫ a.val) (y : c.j ≫ z.val = c.j ≫ b.val) :
    z = glue c a b h :=
  Subtype.ext ((c.covers.isPushout c.meet).hom_ext
    (x.trans (glue_left c a b h).symm) (y.trans (glue_right c a b h).symm))

structure Change (d : Cover D) (σ : D ⟶ C) where
  f : d.U ⟶ c.U
  g : d.V ⟶ c.V
  leftExact : IsPullback f d.i c.i σ
  rightExact : IsPullback g d.j c.j σ

private abbrev P := ordinalComprehension μ

variable {c} {d : Cover D} {σ : D ⟶ C}

private theorem piece {U V : BisimplicialSet.{u}} (i : U ⟶ C) (j : V ⟶ D) (f : V ⟶ U)
    (comm : j ≫ σ = f ≫ i) (e : i ≫ a.val = i ≫ b.val) :
    j ≫ (P.reindex σ a).val = j ≫ (P.reindex σ b).val := by
  apply (T.display_reindex σ).hom_ext
  · have x : (P.reindex σ a).val ≫ T.property.regular.reindexMap σ = σ ≫ a.val :=
      P.pair_reindex σ a
    have y : (P.reindex σ b).val ≫ T.property.regular.reindexMap σ = σ ≫ b.val :=
      P.pair_reindex σ b
    erw [Category.assoc, Category.assoc, x, y, ← Category.assoc, ← Category.assoc, comm,
      Category.assoc, Category.assoc, e]
    rfl
  · have x : (P.reindex σ a).val ≫ (T.reindex σ).display.proj = 𝟙 D := (P.reindex σ a).property
    have y : (P.reindex σ b).val ≫ (T.reindex σ).display.proj = 𝟙 D := (P.reindex σ b).property
    erw [Category.assoc, Category.assoc, x, y]


theorem change (h : Agree c a b) (m : Change c d σ) :
    Agree d (P.reindex σ a) (P.reindex σ b) := by
  have x := piece (glue c a b h) a c.i d.i m.f m.leftExact.w.symm (glue_left c a b h)
  have y := piece (glue c a b h) b c.j d.j m.g m.rightExact.w.symm (glue_right c a b h)
  unfold Agree
  erw [← x, ← y, ← Category.assoc, ← Category.assoc, d.meet.w]

theorem glue_reindex (h : Agree c a b) (m : Change c d σ) :
    P.reindex σ (glue c a b h) =
      glue d (P.reindex σ a) (P.reindex σ b) (change a b h m) :=
  glue_unique _ _ _ _ _
    (piece _ _ _ _ m.f m.leftExact.w.symm (glue_left c a b h))
    (piece _ _ _ _ m.g m.rightExact.w.symm (glue_right c a b h))

def combine (c : Cover C) (a b : Section (ordinalSplit μ) T) :
    Option (Section (ordinalSplit μ) T) := by
  classical
  exact if h : Agree c a b then some (glue c a b h) else none

theorem combine_ok (h : Agree c a b) : combine c a b = some (glue c a b h) :=
  dite_eq_left h

theorem combine_none (h : ¬ Agree c a b) : combine c a b = none :=
  dite_eq_right h


variable {L : UniverseLimits} {H : OrdinalHierarchy μ L.height} {hμ : μ.IsInaccessible}
    {hints : Hints} {G F : Tel μ} {ctx : Context} {φ ψ : Tope} {A x y : Expr} {l : Level}
    {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

/-- A single sorted cube assignment at each cell, shared by all
guards at this context. No term or section data is supplied. -/
structure Points (ctx : Context) (C : BisimplicialSet.{u}) where
  row : ∀ {m n : Degree}, (C.obj m).obj n →
    ShapeContexts.Points (horizontalInterval.diagram.obj m.unop.len n.unop.len) ctx.cubes
  ok : ∀ {m n : Degree} (x : (C.obj m).obj n),
    ShapeContexts.satisfies horizontalInterval (row x) ctx.topes

def Names (points : Points ctx C) (φ : Tope) {U : BisimplicialSet.{u}} (i : U ⟶ C) : Prop :=
  ∀ ⦃m n : Degree⦄ (x : (C.obj m).obj n),
    Nonempty (Fiber i x) ↔ ShapeContexts.holds horizontalInterval (points.row x).val φ

structure Atlas (μ : Cardinal.{u}) where
  points : (ctx : Context) → (G : Tel μ) → Option (Points ctx G.1)
  covers : Context → (G : Tel μ) → Tope → Tope → Option (Cover G.1)

def Named (atlas : Atlas μ) (ctx : Context) (G : Tel μ) (φ ψ : Tope)
    (c : Cover G.1) : Prop :=
  ∃ p, atlas.points ctx G = some p ∧ Names p φ c.i ∧ Names p ψ c.j

/-- Reject an unlabelled or swapped cover before reading either branch. -/
def select (atlas : Atlas μ) (ctx : Context) (G : Tel μ) (φ ψ : Tope) :
    Option (Cover G.1) := by
  classical
  exact (atlas.covers ctx G φ ψ).bind fun c =>
    if Named atlas ctx G φ ψ c then some c else none

theorem selected {atlas : Atlas μ} {c : Cover G.1} (h : select atlas ctx G φ ψ = some c) :
    Named atlas ctx G φ ψ c := by
  unfold select at h
  obtain ⟨d, _, e⟩ := Option.bind_eq_some_iff.mp h
  split at e
  · cases e
    assumption
  · cases e

theorem Names.full {p : Points ctx C} {U : BisimplicialSet.{u}} {i : U ⟶ C}
    (a : Names p φ i) (ent : TopeEntails ctx.cubes ctx.topes φ) {m n : Degree}
    (x : (C.obj m).obj n) : Nonempty (Fiber i x) :=
  (a x).mpr (ShapeContexts.entails_sound horizontalInterval ent (p.row x) (p.ok x))

variable (H hμ hints) (atlas : Atlas μ)

def branch (Γ : TyCtx) (G : Tel μ) (T : RealizedTable μ μ G.1) (x : Expr) :
    Option (Section (ordinalSplit μ) T) := (run H hμ hints Γ G x).bind (check T)

def evaluateOr (ctx : Context) (G : Tel μ) (T : RealizedTable μ μ G.1)
    (φ : Tope) (x : Expr) (ψ : Tope) (y : Expr) : Option (Section (ordinalSplit μ) T) :=
  match select atlas ctx G φ ψ with
  | none => none
  | some c => do
    let a ← branch H hμ hints ctx.types G T x
    let b ← branch H hμ hints ctx.types G T y
    combine c a b

def model (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) :
    PartialInterpretation (ordinary μ) L :=
  { Terms.model H hμ hints base with
    interpOtherTerm ctx G T e :=
      match e with
      | .recOr φ x ψ y => evaluateOr H hμ hints atlas ctx G T φ x ψ y
      | _ => (Terms.model H hμ hints base).interpOtherTerm ctx G T e }

variable {H hμ hints atlas} {X : RealizedTable μ μ G.1}
    {v z : Section (ordinalSplit μ) X} {cover : Cover G.1}

theorem branch_ok (e : run H hμ hints ctx.types G x = some ⟨X, v⟩) :
    branch H hμ hints ctx.types G X x = some v := by
  rw [branch, e, Option.bind_some, check_ok]

theorem evaluate_or (geo : select atlas ctx G φ ψ = some cover)
    (e : run H hμ hints ctx.types G x = some ⟨X, v⟩)
    (f : run H hμ hints ctx.types G y = some ⟨X, z⟩) :
    evaluateOr H hμ hints atlas ctx G X φ x ψ y = combine cover v z := by
  simp only [evaluateOr, geo, Option.bind_eq_bind, Option.bind_some, branch_ok e, branch_ok f]


/-- Two ways to establish overlap agreement for ambient ordinary
branches: a typed comparison or an empty intersection on both sides
of the interpretation. -/
inductive Overlap (H : OrdinalHierarchy μ L.height) (hints : Hints) (ctx : Context)
    (φ ψ : Tope) (x y A : Expr) (cover : Cover C) : Prop where
  | equal : Comparison H hints ctx.cubes ctx.types x y A →
      Overlap H hints ctx φ ψ x y A cover
  | empty : TopeEntails ctx.cubes (((ctx.withFace φ).withFace ψ).topes) .bot →
      (∀ m n, IsEmpty ((cover.W.obj m).obj n)) →
      Overlap H hints ctx φ ψ x y A cover

theorem agreement (o : Overlap H hints ctx φ ψ x y A cover)
    (tel : Telescope H ctx.types)
    (ok : (Formation.model H hμ base).ContextReady ctx G)
    (t : evaluate H hμ ctx.types G A = some X)
    (e : run H hμ hints ctx.types G x = some ⟨X, v⟩)
    (f : run H hμ hints ctx.types G y = some ⟨X, z⟩) :
    Agree cover v z := by
  cases o with
  | empty _ emp =>
    unfold Agree
    ext i j a
    exact ((emp i j).false a).elim
  | equal d =>
    have h := (d.sound (ctx := ctx) (hμ := hμ) (base := base)
      tel rfl rfl ok.2.1.topeScope).2
    have x' : Computes H hμ hints ctx.types G x A ⟨X, v⟩ := ⟨t, e⟩
    have y' : Computes H hμ hints ctx.types G y A ⟨X, z⟩ := ⟨t, f⟩
    have eq : v = z := (Terms.model H hμ hints base).term_eq_of_valid
      (ctx := ctx) (t := x) (u := y) (A := A) h ok.1 t x'.denotes y'.denotes
    subst z
    unfold Agree
    erw [← Category.assoc, ← Category.assoc, cover.meet.w]

private theorem erase (o : Overlap H hints ctx φ ψ x y A cover)
    (tel : Telescope H ctx.types) (c : CheckedContext L ctx)
    (u : Form H ctx.types A l)
    (dx : Typing H hints ctx.cubes ctx.types x A)
    (dy : Typing H hints ctx.cubes ctx.types y A)
    (sx : φ.checkScope ctx.cubes = true) (sy : ψ.checkScope ctx.cubes = true)
    (ent : TopeEntails ctx.cubes ctx.topes (.disj φ ψ))
    (hμ : μ.IsInaccessible) :
    Derivable L (.hasType ctx (.recOr φ x ψ y) A) := by
  have a := u.erase c rfl
  have p := dx.erase c rfl rfl
  have q := dy.erase c rfl rfl
  have px := p.assumeFace (φ := φ) sx
  have qy := q.assumeFace (φ := ψ) sy
  cases o with
  | empty bot _ =>
    have pxy := px.assumeFace (φ := ψ) sy
    have qxy := (q.assumeFace (φ := φ) sx).assumeFace (φ := ψ) sy
    exact .recOr a px qy (.termEqOfBot pxy qxy bot) ent
  | equal d =>
    have xy := (d.sound (ctx := ctx) (hμ := hμ) (base := fun _ _ => G.1)
      tel rfl rfl c.topeScope).1
    exact .recOrEq a px qy ((xy.assumeFace (φ := φ) sx).assumeFace (φ := ψ) sy) ent


structure Rule (H : OrdinalHierarchy μ L.height) (hints : Hints)
    (ctx : Context) (φ ψ : Tope) (x y A : Expr) (l : Level) : Prop where
  tel : Telescope H ctx.types
  faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true
  form : Form H ctx.types A l
  left : Typing H hints ctx.cubes ctx.types x A
  right : Typing H hints ctx.cubes ctx.types y A
  scopeLeft : φ.checkScope ctx.cubes = true
  scopeRight : ψ.checkScope ctx.cubes = true
  entails : TopeEntails ctx.cubes ctx.topes (.disj φ ψ)

/-- Evaluate the two ordinary branches at the same type before
restricting to the two pieces of the chosen cover. -/
theorem Rule.branches (d : Rule H hints ctx φ ψ x y A l)
    (e : telescope H hμ C ctx.types = some G) :
    ∃ (X : RealizedTable μ μ G.1) (v z : Section (ordinalSplit μ) X),
      evaluate H hμ ctx.types G A = some X ∧
      run H hμ hints ctx.types G x = some ⟨X, v⟩ ∧
      run H hμ hints ctx.types G y = some ⟨X, z⟩ := by
  obtain ⟨F, f, _, s, vars⟩ := d.tel.compute (hμ := hμ) C
  have eq := Option.some.inj (f.symm.trans e)
  subst F
  obtain ⟨_, X, t, _⟩ := d.form.compute (hμ := hμ) s
  obtain ⟨_, p⟩ := d.left.compute s vars
  obtain ⟨_, q⟩ := d.right.compute s vars
  obtain ⟨v, ex⟩ := p.atType t
  obtain ⟨z, ey⟩ := q.atType t
  exact ⟨X, v, z, t, ex, ey⟩

/-- The selected geometry must cover the actual telescope. This
fragment assumes a face assignment. It does not interpret arbitrary
tope syntax or infer coverage from syntactic entailment. -/
def Placed (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) (atlas : Atlas μ) (C : BisimplicialSet.{u})
    (ctx : Context) (φ ψ : Tope) (x y A : Expr) : Prop :=
  ∀ ⦃G : Tel μ⦄, telescope H hμ C ctx.types = some G →
    ∃ cover, select atlas ctx G φ ψ = some cover ∧ Overlap H hints ctx φ ψ x y A cover

theorem Rule.sound (d : Rule H hints ctx φ ψ x y A l)
    (p : Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx φ ψ x y A) :
    let j := Judgment.hasType ctx (.recOr φ x ψ y) A
    Derivable L j ∧ (model H hμ hints atlas base).Valid j := by
  obtain ⟨G, ok, _, _⟩ := d.tel.ready (base := base) (hμ := hμ) d.faces
  have e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G := ok.1
  obtain ⟨cover, hit, o⟩ := p e
  obtain ⟨X, v, z, t, ex, ey⟩ := d.branches e
  have h := agreement o d.tel ok t ex ey
  exact ⟨erase o d.tel ok.2.1 d.form d.left d.right d.scopeLeft d.scopeRight d.entails hμ,
    G, ok, X, t, glue cover v z h, (evaluate_or hit ex ey).trans (combine_ok v z h)⟩


/-- Re-evaluate a paste in a target context with its own named guards.
Each target piece is identified with the pullback of its source piece. -/
theorem Rule.actionOn (d : Rule H hints ctx φ ψ x y A l)
    (p : Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx φ ψ x y A)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G)
    {δ : Context} {φ' ψ' : Tope} {keys : Hints} {atlas' : Atlas μ}
    {τ : F.1 ⟶ G.1} {t : TermSubst} {cover' : Cover F.1}
    (m : Moves H ctx.types δ.types G F t τ) (images : Images H hμ keys G F δ.types t τ)
    (ax : Aligned hints keys ctx.cubes ctx.types δ.types t x)
    (ay : Aligned hints keys ctx.cubes ctx.types δ.types t y)
    (hit : select atlas ctx G φ ψ = some cover) (next : select atlas' δ F φ' ψ' = some cover')
    (w : Change cover cover' τ) :
    ∃ (X : RealizedTable μ μ G.1) (s : Section (ordinalSplit μ) X),
      evaluate H hμ ctx.types G A = some X ∧
      evaluateOr H hμ hints atlas ctx G X φ x ψ y = some s ∧
      evaluate H hμ δ.types F (A.substTerm ctx.cubes t) = some (X.reindex τ) ∧
      evaluateOr H hμ keys atlas' δ F (X.reindex τ)
        φ' (x.substTerm ctx.cubes t) ψ' (y.substTerm ctx.cubes t) = some (P.reindex τ s) := by
  obtain ⟨G', ok, _, vars⟩ := d.tel.ready (base := base) (hμ := hμ) d.faces
  have eq := Option.some.inj (ok.1.symm.trans e)
  subst G'
  obtain ⟨c, found, o⟩ := p e
  have eq := Option.some.inj (found.symm.trans hit)
  subst c
  obtain ⟨X, v, z, r, ex, ey⟩ := d.branches e
  have h := agreement o d.tel ok r ex ey
  have f := d.left.action vars m images ax ex
  have g := d.right.action vars m images ay ey
  refine ⟨X, glue cover v z h, r, (evaluate_or hit ex ey).trans (combine_ok v z h),
    d.form.natural m r, ?_⟩
  exact (evaluate_or next f g).trans ((combine_ok _ _ (change v z h w)).trans
    (congrArg some (glue_reindex v z h w).symm))

/-- Re-evaluate the pasted term after a substitution. The only new
geometric input is a pullback square on each of the two pieces. -/
theorem Rule.action (d : Rule H hints ctx φ ψ x y A l)
    (p : Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx φ ψ x y A)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G)
    {Δ : TyCtx} {keys : Hints} {atlas' : Atlas μ}
    {τ : F.1 ⟶ G.1} {t : TermSubst} {cover' : Cover F.1}
    (m : Moves H ctx.types Δ G F t τ) (images : Images H hμ keys G F Δ t τ)
    (ax : Aligned hints keys ctx.cubes ctx.types Δ t x)
    (ay : Aligned hints keys ctx.cubes ctx.types Δ t y)
    (hit : select atlas ctx G φ ψ = some cover) (next : select atlas' (ctx.retype Δ) F φ ψ = some cover')
    (w : Change cover cover' τ) :
    ∃ (X : RealizedTable μ μ G.1) (s : Section (ordinalSplit μ) X),
      evaluate H hμ ctx.types G A = some X ∧
      evaluateOr H hμ hints atlas ctx G X φ x ψ y = some s ∧
      evaluate H hμ Δ F (A.substTerm ctx.cubes t) = some (X.reindex τ) ∧
      evaluateOr H hμ keys atlas' (ctx.retype Δ) F (X.reindex τ)
        φ (x.substTerm ctx.cubes t) ψ (y.substTerm ctx.cubes t) = some (P.reindex τ s) :=
  d.actionOn p e m images ax ay hit next w

/-- The new cover is selected over the entire reindexed telescope,
with the two pieces obtained by pullback. -/
def Respects (atlas other : Atlas μ) (ctx : Context) (φ ψ : Tope) : Prop :=
  ∀ ⦃G F : Tel μ⦄ ⦃τ : F.1 ⟶ G.1⦄ ⦃c : Cover G.1⦄,
    Renames G F id τ → select atlas ctx G φ ψ = some c →
    ∃ d, select other ctx F φ ψ = some d ∧ Nonempty (Change c d τ)

theorem Rule.tests (d : Rule H hints ctx φ ψ x y A l)
    (p : Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx φ ψ x y A)
    {other : Atlas μ} (w : Respects atlas other ctx φ ψ)
    (g : D ⟶ base ctx.cubes ctx.topes) :
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1) (q : G.1 ⟶ base ctx.cubes ctx.topes)
        (r : F.1 ⟶ D),
      telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G ∧
      telescope H hμ D ctx.types = some F ∧
      Projects _ G q ∧ Projects _ F r ∧ τ ≫ q = r ≫ g ∧
      ∃ (X : RealizedTable μ μ G.1) (s : Section (ordinalSplit μ) X),
        evaluate H hμ ctx.types G A = some X ∧
        evaluateOr H hμ hints atlas ctx G X φ x ψ y = some s ∧
        evaluate H hμ ctx.types F A = some (X.reindex τ) ∧
        evaluateOr H hμ hints other ctx F (X.reindex τ) φ x ψ y = some (P.reindex τ s) := by
  obtain ⟨G, F, τ, q, r, e, f, a, b, h, ren, m⟩ := d.tel.change (hμ := hμ) g
  obtain ⟨c, found, _⟩ := p e
  obtain ⟨_, next, ⟨k⟩⟩ := w ren found
  have out := d.action (base := base) (atlas' := other) p e m (Images.renaming ren)
    (Aligned.refl hints _ _ _) (Aligned.refl hints _ _ _) found next k
  simp only [Expr.substTerm_id] at out
  exact ⟨G, F, τ, q, r, e, f, a, b, h, out⟩


namespace Cover

/-- Pulling back a cover preserves coverage cell by cell. -/
theorem covers_pull (c : Cover C) (τ : D ⟶ C) :
    Covers (pullback.snd c.i τ) (pullback.snd c.j τ) := by
  intro m n x
  have lift {S : BisimplicialSet.{u}} (k : S ⟶ C)
      (z : Fiber k (((τ.app m).app n) x)) : Nonempty (Fiber (pullback.snd k τ) x) := by
    have s : IsPullback (pullback.fst k τ) (pullback.snd k τ) k τ :=
      IsPullback.of_hasPullback _ _
    obtain ⟨y, _, e⟩ := Types.exists_of_isPullback ((s.app m).app n) z.val x z.property
    exact ⟨⟨y, e⟩⟩
  exact (c.covers (((τ.app m).app n) x)).imp
    (fun h => h.elim (lift c.i)) (fun h => h.elim (lift c.j))

def pullbackCover (c : Cover C) (τ : D ⟶ C) : Cover D where
  U := pullback c.i τ
  V := pullback c.j τ
  W := pullback (pullback.snd c.i τ) (pullback.snd c.j τ)
  i := pullback.snd c.i τ
  j := pullback.snd c.j τ
  l := pullback.fst _ _
  r := pullback.snd _ _
  left := inferInstance
  right := inferInstance
  meet := IsPullback.of_hasPullback _ _
  covers := c.covers_pull τ

def comparison (c : Cover C) (τ : D ⟶ C) : Change c (c.pullbackCover τ) τ where
  f := pullback.fst c.i τ
  g := pullback.fst c.j τ
  leftExact := IsPullback.of_hasPullback _ _
  rightExact := IsPullback.of_hasPullback _ _

def toMeet (m : Change c d σ) : d.W ⟶ c.W :=
  c.meet.lift (d.l ≫ m.f) (d.r ≫ m.g) (by
    rw [Category.assoc, Category.assoc, ← m.leftExact.w.symm, ← m.rightExact.w.symm,
      ← Category.assoc, d.meet.w, Category.assoc])

theorem empty (m : Change c d σ) (h : ∀ i j, IsEmpty ((c.W.obj i).obj j)) :
    ∀ i j, IsEmpty ((d.W.obj i).obj j) :=
  fun i j => ⟨fun x => (h i j).false (((toMeet m).app i).app j x)⟩

end Cover

def Points.pull (p : Points ctx C) (τ : D ⟶ C) : Points ctx D where
  row {m n} x := p.row (((τ.app m).app n) x)
  ok {m n} x := p.ok (((τ.app m).app n) x)

theorem Names.pull {p : Points ctx C} {U V : BisimplicialSet.{u}}
    {i : U ⟶ C} {j : V ⟶ D} {f : V ⟶ U}
    (h : Names p φ i) (s : IsPullback f j i σ) : Names (p.pull σ) φ j := by
  intro m n x
  refine Iff.trans ?_ (h (((σ.app m).app n) x))
  constructor
  · rintro ⟨z⟩
    refine ⟨⟨((f.app m).app n) z.val, ?_⟩⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app s.w m) n)
      z.val).trans (congrArg ((σ.app m).app n) z.property)
  · rintro ⟨z⟩
    obtain ⟨y, _, e⟩ := Types.exists_of_isPullback ((s.app m).app n) z.val x z.property
    exact ⟨⟨y, e⟩⟩

theorem select_of (e : atlas.covers ctx G φ ψ = some cover)
    (n : Named atlas ctx G φ ψ cover) : select atlas ctx G φ ψ = some cover := by
  unfold select
  rw [e, Option.bind_some, ite_eq_left n]

/-- Select one geometric cover at one pair of raw faces. -/
def atCover (ctx : Context) (φ ψ : Tope) (G : Tel μ) (p : Points ctx G.1)
    (c : Cover G.1) : Atlas μ := by
  classical
  exact {
    points := fun δ F => if e : ctx = δ then
      if d : G = F then some (e ▸ d ▸ p) else none
      else none
    covers := fun δ F a b => if δ = ctx ∧ a = φ ∧ b = ψ then
      if e : G = F then some (e ▸ c) else none
      else none }

theorem atCover_eq {p : Points ctx G.1} (a : Names p φ cover.i) (b : Names p ψ cover.j) :
    select (atCover ctx φ ψ G p cover) ctx G φ ψ = some cover := by
  apply select_of (by simp [atCover])
  exact ⟨p, by simp [atCover], a, b⟩

theorem placed_at (e : telescope H hμ C ctx.types = some G)
    {p : Points ctx G.1} (a : Names p φ cover.i) (b : Names p ψ cover.j)
    (o : Overlap H hints ctx φ ψ x y A cover) :
    Placed H hμ hints (atCover ctx φ ψ G p cover) C ctx φ ψ x y A := by
  intro F f
  have eq := Option.some.inj (e.symm.trans f)
  subst F
  exact ⟨cover, atCover_eq a b, o⟩

private theorem full_ext {U : BisimplicialSet.{u}} {i : U ⟶ G.1} {p : Points ctx G.1}
    (n : Names p φ i) (e : TopeEntails ctx.cubes ctx.topes φ)
    (h : i ≫ v.val = i ≫ z.val) : v = z := by
  apply Subtype.ext
  ext m k x
  obtain ⟨⟨y, rfl⟩⟩ := n.full e x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h m) k) y

private theorem ordinary_denotes (c : Computes H hμ hints ctx.types G x A ⟨X, v⟩) :
    (model H hμ hints atlas base).TermDenotes ctx G X x v := by
  have t := c.denotes (base := base)
  cases x <;> try exact t
  case recOr =>
    have e := c.term
    cases e

theorem Rule.betaLeft (d : Rule H hints ctx φ ψ x y A l)
    (p : Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx φ ψ x y A)
    (ent : TopeEntails ctx.cubes ctx.topes φ) :
    let j := Judgment.convTerm ctx (.recOr φ x ψ y) x A
    Derivable L j ∧ (model H hμ hints atlas base).Valid j := by
  obtain ⟨G, ok, _, _⟩ := d.tel.ready (base := base) (hμ := hμ) d.faces
  have e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G := ok.1
  obtain ⟨cover, hit, o⟩ := p e
  obtain ⟨X, v, z, t, ex, ey⟩ := d.branches e
  have h := agreement o d.tel ok t ex ey
  obtain ⟨_, _, name, _⟩ := selected hit
  have eq := full_ext name ent (glue_left cover v z h)
  have raw := (d.sound (base := base) p).1
  exact ⟨.recOrBetaLeft raw ((d.left.erase ok.2.1 rfl rfl).assumeFace d.scopeLeft) ent,
    G, ok, X, t, v, (evaluate_or hit ex ey).trans ((combine_ok v z h).trans (congrArg some eq)),
    ordinary_denotes (A := A) ⟨t, ex⟩⟩

theorem Rule.betaRight (d : Rule H hints ctx φ ψ x y A l)
    (p : Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx φ ψ x y A)
    (ent : TopeEntails ctx.cubes ctx.topes ψ) :
    let j := Judgment.convTerm ctx (.recOr φ x ψ y) y A
    Derivable L j ∧ (model H hμ hints atlas base).Valid j := by
  obtain ⟨G, ok, _, _⟩ := d.tel.ready (base := base) (hμ := hμ) d.faces
  have e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G := ok.1
  obtain ⟨cover, hit, o⟩ := p e
  obtain ⟨X, v, z, t, ex, ey⟩ := d.branches e
  have h := agreement o d.tel ok t ex ey
  obtain ⟨_, _, _, name⟩ := selected hit
  have eq := full_ext name ent (glue_right cover v z h)
  have raw := (d.sound (base := base) p).1
  exact ⟨.recOrBetaRight raw ((d.right.erase ok.2.1 rfl rfl).assumeFace d.scopeRight) ent,
    G, ok, X, t, z, (evaluate_or hit ex ey).trans ((combine_ok v z h).trans (congrArg some eq)),
    ordinary_denotes (A := A) ⟨t, ey⟩⟩

end
end RzkBridge.Direct.Horizontal
