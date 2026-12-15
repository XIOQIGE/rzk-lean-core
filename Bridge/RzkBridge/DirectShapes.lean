import RzkBridge.DirectLocalBranches

/-!
# Shape bases for local branches

Realize the horizontal cube and tope diagrams, project through the
computed formation telescope and choose covers on every test. Cube
substitution transports a checked local equality to the resulting chart.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Shapes
universe u
noncomputable section

private def arrow {m n : Degree} (f : m ⟶ n) : SimplexHom n.unop.len m.unop.len :=
  ⟨f.unop.toOrderHom, fun h => f.unop.toOrderHom.monotone h⟩

variable {X Y Z : Semantics.BisimplicialSet.{u}} {p q : Nat}

/-- The raw syntax of a diagram does not require its laws. Restrict to
cells at which all restriction maps act functorially. -/
structure Regular (X : Semantics.BisimplicialSet.{u}) {p q : Nat} (x : X.obj p q) : Prop where
  unit : X.map (.id p) (.id q) x = x
  comp : ∀ {m n i j : Nat} (f : SimplexHom m p) (g : SimplexHom n q)
    (a : SimplexHom i m) (b : SimplexHom j n),
    X.map (f.comp a) (g.comp b) x = X.map a b (X.map f g x)

theorem regular (h : X.IsDiagram) (x : X.obj p q) : Regular X x :=
  ⟨h.map_id x, fun f g a b => h.map_comp f g a b x⟩

theorem Regular.map {x : X.obj p q} (h : Regular X x) {m n : Nat}
    (f : SimplexHom m p) (g : SimplexHom n q) : Regular X (X.map f g x) where
  unit := (h.comp f g (.id _) (.id _)).symm
  comp a b c d := by
    rw [← h.comp f g, ← h.comp f g, ← h.comp]
    rfl

theorem Regular.image {x : X.obj p q} (h : Regular X x)
    (a : BisimplicialHom X Y) : Regular Y (a.app p q x) where
  unit := by rw [← a.naturality, h.unit]
  comp f g i j := by rw [← a.naturality, ← a.naturality, ← a.naturality, h.comp]

abbrev Cell (X : Semantics.BisimplicialSet.{u}) (p q : Nat) :=
  {x : X.obj p q // Regular X x}

def restrict {m n : Nat} (f : SimplexHom m p) (g : SimplexHom n q)
    (x : Cell X p q) : Cell X m n := ⟨_, x.2.map f g⟩

private def column (X : Semantics.BisimplicialSet.{u}) (p : Nat) : SSet.{u} where
  obj n := Cell X p n.unop.len
  map g := ↾restrict (.id p) (arrow g)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext x.2.unit
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (x.2.comp (.id p) (arrow f) (.id p) (arrow g))

def realize (X : Semantics.BisimplicialSet.{u}) : BisimplicialSet.{u} where
  obj m := column X m.unop.len
  map f :=
    { app := fun n => ↾restrict (arrow f) (.id n.unop.len)
      naturality := by
        intro i j g
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext ((x.2.comp (.id _) (arrow g) (arrow f) (.id _)).symm.trans
          (x.2.comp (arrow f) (.id _) (.id _) (arrow g))) }
  map_id _ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext x.2.unit
  map_comp f g := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (x.2.comp (arrow f) (.id _) (arrow g) (.id _))

def realizeMap (a : BisimplicialHom X Y) : realize X ⟶ realize Y where
  app m :=
    { app := fun n => ↾fun x => ⟨_, x.2.image a⟩
      naturality := by
        intro i j g
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (a.naturality (.id _) (arrow g) x.val) }
  naturality := by
    intro i j f
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (a.naturality (arrow f) (.id _) x.val)

theorem realizeMap_id : realizeMap (.id X) = 𝟙 (realize X) := rfl

theorem realizeMap_comp (a : BisimplicialHom X Y) (b : BisimplicialHom Y Z) :
    realizeMap (b.comp a) = realizeMap a ≫ realizeMap b := rfl

end
end RzkBridge.Direct.Shapes

namespace RzkBridge.Direct.Shapes
open Horizontal Substitution Formation LocalBranches
noncomputable section

def domain (Ξ : CubeCtx) (Φ : TopeCtx) :=
  (ShapeContexts.topeContext horizontalInterval (Ξ := Ξ) Φ).domain

def base (Ξ : CubeCtx) (Φ : TopeCtx) : BisimplicialSet.{0} := realize (domain Ξ Φ)

/-- All original rows survive passage to a functor. -/
def rows (Ξ : CubeCtx) (Φ : TopeCtx) (m n : Degree) :
    (base Ξ Φ |>.obj m).obj n ≃ (domain Ξ Φ).obj m.unop.len n.unop.len where
  toFun x := x.val
  invFun x := ⟨x, regular ((ShapeContexts.topeContext horizontalInterval (Ξ := Ξ) Φ).domain_laws
    (ShapeContexts.cubeDiagram_laws horizontalInterval Ξ)) x⟩
  left_inv _ := rfl
  right_inv _ := rfl

def points (γ : Context) : Points γ (base γ.cubes γ.topes) where
  row x := x.val.val
  ok x := x.val.property

variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {G : Tel μ} {γ : Context} {B : BisimplicialSet.{0}}

theorem root {Γ : TyCtx} (r : telescope H large B Γ = some G) :
    origin G.2 = B ∧ G.2.baseObject = B := by
  induction Γ generalizing G with
  | nil =>
    cases r
    exact ⟨rfl, rfl⟩
  | cons a Γ ih =>
    obtain ⟨_ | _ | _, A⟩ := a
    · rw [telescope] at r
      obtain ⟨F, e, m⟩ := Option.bind_eq_some_iff.mp r
      obtain ⟨T, _, eq⟩ := Option.map_eq_some_iff.mp m
      subst G
      exact ih (G := F) e
    · cases r
    · cases r

def realization (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible) :
    ShapeRealization (Formation.model (L := L) H large base) horizontalInterval where
  realize := realize
  realizeMap := realizeMap
  realize_id _ := realizeMap_id
  realize_comp g f := realizeMap_comp f g
  base_eq h := (root (H := H) (large := large) h.1).2

def dropTo (G : Tel μ) (e : origin G.2 = B) : G.1 ⟶ B :=
  projection G.2 ≫ eqToHom e

def chart (δ : Context) (F : Tel μ) : Option (Points δ F.1) := by
  classical
  exact if h : origin F.2 = base δ.cubes δ.topes then
    some ((points δ).pull (dropTo F h)) else none

def atlas (μ : Cardinal.{0}) : Atlas μ where
  points := chart
  covers δ F φ ψ := (chart δ F).bind fun p => LocalBranches.find p (𝟙 F.1) φ ψ

theorem selected (e : origin G.2 = base γ.cubes γ.topes) :
    (atlas μ).points γ G = some ((points γ).pull (dropTo G e)) := by
  simp [atlas, chart, e]

theorem available (r : telescope H large (base γ.cubes γ.topes) γ.types = some G) :
    ((atlas μ).points γ G).isSome = true := by
  rw [selected (γ := γ) (G := G) (root r).1]
  rfl

variable {Δ : TyCtx} {F : Tel μ} {τ : F.1 ⟶ G.1} {ρ : TermSubst}

def over (F G : Tel μ) (e : origin F.2 = origin G.2) : F.1 ⟶ origin G.2 :=
  dropTo F e

theorem tracks (a : origin G.2 = base γ.cubes γ.topes)
    (b : origin F.2 = base γ.cubes γ.topes)
    (s : assign F ((points (γ.retype Δ)).pull (dropTo F b)) G.2
      (over F G (b.trans a.symm)) ρ = some τ) :
    Tracks (G := G) (F := F) ((points γ).pull (dropTo G a))
      ((points (γ.retype Δ)).pull (dropTo F b)) τ := by
  have h := ((assign_iff (G := G)).mp s).1
  have k : τ ≫ dropTo G a = dropTo F b := by
    rw [dropTo, ← Category.assoc, h]
    simp [over, dropTo]
  have e : ((points γ).pull (dropTo G a)).pull τ = (points γ).pull (dropTo F b) :=
    congrArg (points γ).pull k
  intro m n z φ
  rw [e]
  exact Iff.rfl

variable {Ξ : CubeCtx} {Φ : TopeCtx}

def cube {Ω : CubeCtx} (θ : CubeSubst Ω Ξ) (sc : Φ.all (Tope.checkScope Ξ) = true) :
    BisimplicialHom (domain Ω (Φ.subst θ)) (domain Ξ Φ) where
  app _ _ w := ⟨ShapeContexts.reindex horizontalInterval θ w.val,
    (ShapeContexts.context_pullback horizontalInterval θ sc w.val).mpr w.property⟩
  naturality f g w :=
    Subtype.ext (ShapeContexts.reindex_natural horizontalInterval f g θ w.val)

theorem cubeRows {θ : CubeSubst Ξ γ.cubes}
    (sc : γ.topes.all (Tope.checkScope γ.cubes) = true) :
    CubeRows θ ((points γ).pull (realizeMap (cube θ sc))) (points (γ.substCube θ)) :=
  fun _ _ _ => rfl

private theorem cancelCast {A B C D : BisimplicialSet.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (e : D = C) : (f ≫ g ≫ eqToHom e.symm) ≫ eqToHom e = f ≫ g := by
  subst D
  simp

theorem assignedRows {θ : CubeSubst Ξ γ.cubes}
    (sc : γ.topes.all (Tope.checkScope γ.cubes) = true)
    (a : origin G.2 = base γ.cubes γ.topes)
    (b : origin F.2 = base Ξ (γ.topes.subst θ))
    (s : assign F ((points ((γ.retype Δ).substCube θ)).pull (dropTo F b)) G.2
      (dropTo F b ≫ realizeMap (cube θ sc) ≫ eqToHom a.symm) ρ = some τ) :
    CubeRows θ (((points γ).pull (dropTo G a)).pull τ)
      ((points ((γ.retype Δ).substCube θ)).pull (dropTo F b)) := by
  have h := ((assign_iff (G := G)).mp s).1
  have k : τ ≫ dropTo G a = dropTo F b ≫ realizeMap (cube θ sc) := by
    rw [dropTo, ← Category.assoc, h]
    exact cancelCast (dropTo F b) (realizeMap (cube θ sc)) a
  have e : ((points γ).pull (dropTo G a)).pull τ =
      (points γ).pull (dropTo F b ≫ realizeMap (cube θ sc)) :=
    congrArg (points γ).pull k
  rw [e]
  exact fun _ _ _ => rfl

theorem constantType {Γ : TyCtx} {A : Expr} {l : Level}
    (d : Form H Γ A l) {Ω : CubeCtx} (θ : CubeSubst Ω Ξ) : A.substCube θ = A := by
  induction d with
  | basic ty =>
    obtain ⟨_, t, _⟩ := ty
    cases t <;> rfl
  | pi _ _ _ _ a b | sigma _ _ _ _ a b => simp only [Expr.substCube, a, b]
  | up _ _ _ ih => exact ih

theorem constantTypes (d : Telescope H γ.types) (θ : CubeSubst Ξ γ.cubes) :
    (γ.substCube θ).types = γ.types := by
  suffices ∀ {Γ : TyCtx}, Telescope H Γ →
      Γ.map (fun (m, A) => (m, A.substCube θ)) = Γ from this d
  intro Γ ctx
  induction ctx with
  | nil => rfl
  | extend _ ty ih => simp only [List.map_cons, constantType ty θ, ih]

theorem projects {f : G.1 ⟶ B} (d : Projects B G f) :
    ∃ e : origin G.2 = B, dropTo G e = f := by
  induction d with
  | base =>
    refine ⟨rfl, ?_⟩
    exact Category.id_comp _
  | @extend F p T _ ih =>
    obtain ⟨e, rfl⟩ := ih
    exact ⟨e, Category.assoc T.display.proj (projection F.2) (eqToHom e)⟩

theorem change (large : μ.IsInaccessible) (d : Telescope H γ.types)
    (sc : γ.topes.all (Tope.checkScope γ.cubes) = true) (θ : CubeSubst Ξ γ.cubes) :
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1) (p : Points γ G.1) (q : Points (γ.substCube θ) F.1),
      (Formation.model H large base).ContextReady γ G ∧
      (Formation.model H large base).ContextReady (γ.substCube θ) F ∧
      (atlas μ).points γ G = some p ∧ (atlas μ).points (γ.substCube θ) F = some q ∧
      CubeRows θ (p.pull τ) q ∧ Renames G F id τ ∧
      Moves H γ.types (γ.substCube θ).types G F Expr.var τ := by
  obtain ⟨G, F, τ, u, v, e, h, a, b, k, r, mv⟩ :=
    d.change (hμ := large) (realizeMap (cube θ sc))
  obtain ⟨x, rfl⟩ := projects a
  obtain ⟨y, rfl⟩ := projects b
  have same := constantTypes d θ
  have s : (Formation.model H large base).ContextReady γ G := by
    obtain ⟨W, ready, _⟩ := d.ready (base := base) (hμ := large) sc
    have t := Option.some.inj (ready.1.symm.trans e)
    exact t ▸ ready
  have t : (Formation.model H large base).ContextReady (γ.substCube θ) F := by
    have ok := s.2.1.substCube θ
    obtain ⟨W, z, dep, _⟩ := d.compute (hμ := large) (base Ξ (γ.topes.subst θ))
    have eq := Option.some.inj (z.symm.trans h)
    subst W
    exact ⟨by change telescope H large _ _ = _; rw [same]; exact h, ok, by rw [same]; exact dep⟩
  refine ⟨G, F, τ, _, _, s, t, selected x, selected y, ?_, r, by rw [same]; exact mv⟩
  have j : ((points γ).pull (dropTo G x)).pull τ =
      (points γ).pull (dropTo F y ≫ realizeMap (cube θ sc)) :=
    congrArg (points γ).pull k
  rw [j]
  exact fun _ _ _ => rfl

def interpretation (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible) :=
  LocalBranches.model (Formation.model (L := L) H large base) (atlas μ)

def realized (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible) :
    ShapeRealization (interpretation (L := L) H large) horizontalInterval :=
  { realization (L := L) H large with
    base_eq := fun h => (root (H := H) (large := large) h.1).2 }

/-- Compute the whole target of a cube change from the formation telescope.
The branch derivations and the semantic comparison are needed only at the source. -/
theorem equality {p : Points γ G.1} {T : RealizedTable μ μ G.1}
    {A x y : Expr} {l : Level}
    (d : Telescope H γ.types)
    (ctx : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (a : Form H γ.types A l) (ty : evaluate H large γ.types G A = some T)
    (pts : (atlas μ).points γ G = some p)
    (left : Rule G T p L A (𝟙 G.1) γ x) (right : Rule G T p L A (𝟙 G.1) γ y)
    (eq : Equality G T p L A (𝟙 G.1) γ x y)
    (sx : x.checkScope γ.cubes γ.types.length = true)
    (sy : y.checkScope γ.cubes γ.types.length = true) (θ : CubeSubst Ξ γ.cubes) :
    let I := interpretation (L := L) H large
    let δ := γ.substCube θ
    let j := Judgment.termEq δ (x.substCube θ) (y.substCube θ) (A.substCube θ)
    Derivable L (.termEq γ x y A) ∧ I.Valid (.termEq γ x y A) ∧ Derivable L j ∧ I.Valid j ∧
    ∃ (F : Tel μ) (τ : F.1 ⟶ G.1) (v : Section (ordinalSplit μ) T),
      I.ContextReady δ F ∧ I.interpType δ F (A.substCube θ) = some (T.reindex τ) ∧
      I.TermDenotes γ G T x v ∧ I.TermDenotes γ G T y v ∧
      I.TermDenotes δ F (T.reindex τ) (x.substCube θ) ((ordinalComprehension μ).reindex τ v) ∧
      I.TermDenotes δ F (T.reindex τ) (y.substCube θ) ((ordinalComprehension μ).reindex τ v) := by
  obtain ⟨W, F, τ, r, q, src, dst, h, k, rows, ren, mv⟩ :=
    change (γ := γ) large d eq.raw.checkedContext.topeScope θ
  have same := Option.some.inj (src.1.symm.trans ctx)
  subst W
  have pointsEq := Option.some.inj (h.symm.trans pts)
  subst r
  have e := a.natural (Ξ := γ.cubes) mv ty
  rw [Expr.substTerm_id] at e
  have b : (Formation.model H large base).interpType (γ.substCube θ) F (A.substCube θ) =
      some (T.reindex τ) := by rw [constantType a θ]; exact e
  obtain ⟨v, s, t⟩ := eq.common left right
  have v₁ := denotes (I := Formation.model (L := L) H large base) rfl pts compatibleFormation s
  have v₂ := denotes (I := Formation.model (L := L) H large base) rfl pts compatibleFormation t
  have w₁ := denotes (I := Formation.model (L := L) H large base) rfl k compatibleFormation
    (cube_section rows ren sx s)
  have w₂ := denotes (I := Formation.model (L := L) H large base) rfl k compatibleFormation
    (cube_section rows ren sy t)
  exact ⟨eq.raw, ⟨G, src, T, ty, v, v₁, v₂⟩, eq.raw.substCube θ,
    ⟨F, dst, T.reindex τ, b, _, w₁, w₂⟩, F, τ, v, dst, b, v₁, v₂, w₁, w₂⟩

open CategoryTheory.Limits
variable {φ ψ : Tope}

def face (γ : Context) (φ : Tope) : base γ.cubes (φ :: γ.topes) ⟶ base γ.cubes γ.topes :=
  realizeMap (ShapeContexts.refine horizontalInterval (Ξ := γ.cubes)
    (Φ := γ.topes) (Ψ := φ :: γ.topes) (fun _ h => .assume (.tail _ h)))

theorem mono_face (γ : Context) (φ : Tope) : Mono (face γ φ) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m =>
    (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 ?_
  intro a b h
  exact Subtype.ext (Subtype.ext (congrArg (fun z => ((points γ).row z)) h))

theorem named (γ : Context) (φ : Tope) : Names (points γ) φ (face γ φ) := by
  intro m n x
  constructor
  · rintro ⟨⟨z, rfl⟩⟩
    exact z.val.property φ (.head _)
  · intro h
    have ok : ShapeContexts.satisfies horizontalInterval ((points γ).row x) (φ :: γ.topes) := by
      intro χ hx
      rcases List.mem_cons.mp hx with e | hm
      · subst χ; exact h
      · exact (points γ).ok x χ hm
    exact ⟨⟨(rows γ.cubes (φ :: γ.topes) m n).symm ⟨_, ok⟩, rfl⟩⟩

def cover (ent : TopeEntails γ.cubes γ.topes (.disj φ ψ)) :
    Cover (base γ.cubes γ.topes) where
  U := _
  V := _
  W := pullback (face γ φ) (face γ ψ)
  i := face γ φ
  j := face γ ψ
  l := pullback.fst _ _
  r := pullback.snd _ _
  left := mono_face γ φ
  right := mono_face γ ψ
  meet := IsPullback.of_hasPullback _ _
  covers := by
    intro m n x
    rw [named γ φ x, named γ ψ x]
    exact ShapeContexts.entails_sound horizontalInterval ent ((points γ).row x) ((points γ).ok x)

/-- Every entailed split is available on all tests of the actual telescope. -/
theorem split {p : Points γ G.1} (hit : (atlas μ).points γ G = some p)
    (ent : TopeEntails γ.cubes γ.topes (.disj φ ψ))
    {C : BisimplicialSet.{0}} (σ : C ⟶ G.1) :
    ∃ c, LocalBranches.find p σ φ ψ = some c := by
  by_cases e : origin G.2 = base γ.cubes γ.topes
  · have h := Option.some.inj (hit.symm.trans (selected (γ := γ) (G := G) e))
    subst p
    let f := σ ≫ dropTo G e
    let c := cover (γ := γ) ent
    exact LocalBranches.choose (c := c.pullbackCover f)
      ⟨(named γ φ).pull (c.comparison f).leftExact, (named γ ψ).pull (c.comparison f).rightExact⟩
  · simp [atlas, chart, e] at hit

theorem selects {p : Points γ G.1} (hit : (atlas μ).points γ G = some p)
    (ent : TopeEntails γ.cubes γ.topes (.disj φ ψ)) :
    ∃ c, Horizontal.select (atlas μ) γ G φ ψ = some c ∧
      LocalBranches.find p (𝟙 G.1) φ ψ = some c := by
  obtain ⟨c, e⟩ := split (G := G) hit ent (𝟙 G.1)
  have h : chart γ G = some p := hit
  have n := LocalBranches.found e
  refine ⟨c, Horizontal.select_of ?_ ⟨p, hit, n.1, n.2⟩, e⟩
  change (chart γ G).bind _ = _
  rw [h, Option.bind_some]
  exact e

end
end RzkBridge.Direct.Shapes
