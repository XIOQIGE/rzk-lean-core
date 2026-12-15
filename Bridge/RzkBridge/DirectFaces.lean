import RzkBridge.DirectShapes
import RzkBridge.DirectRestriction

/-!
# Cartesian face selection from the actual formation telescope

Pull a named face through each ordinary binder, and supply the cut
and the overlap evidence used by the existing restriction evaluator.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Shapes
open CategoryTheory Limits Horizontal Substitution Formation Restricted
open LocalBranches (origin)
noncomputable section
variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {G : Tel μ} {γ : Context} {φ : Tope}

theorem vertical (γ : Context) (φ : Tope) : ReflectsVertical (face γ φ) := by
  intro m n k β y h
  obtain ⟨z, e⟩ := h
  let α : k ⟶ n := (SimplexCategory.const n.unop k.unop 0).op
  refine ⟨⟨((base γ.cubes (φ :: γ.topes)).obj m).map α z, ?_⟩⟩
  have r := ConcreteCategory.congr_hom ((face γ φ).app m |>.naturality α) z
  change ((face γ φ).app m).app n (((base γ.cubes (φ :: γ.topes)).obj m).map α z) =
    ((base γ.cubes γ.topes).obj m).map α (((face γ φ).app m).app k z) at r
  rw [r, e, ← Functor.map_comp_apply]
  exact Subtype.ext (Subtype.ext (congrArg Subtype.val y.2.unit))

def Placed (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible)
    (c : Cut (atlas μ) γ G φ) : Prop :=
  telescope H large (base γ.cubes (φ :: γ.topes)) γ.types = some c.F ∧
  ∃ (a : origin G.2 = base γ.cubes γ.topes)
    (b : origin c.F.2 = base γ.cubes (φ :: γ.topes)),
    IsPullback c.i (dropTo c.F b) (dropTo G a) (face γ φ)

theorem placement (d : Telescope H γ.types)
    (hit : telescope H large (base γ.cubes γ.topes) γ.types = some G) :
    ∃ c : Cut (atlas μ) γ G φ, Placed H large c := by
  obtain ⟨W, F, σ, u, v, w, f, src, dst, pb, ren, _⟩ :=
    d.cartesian (hμ := large) (face γ φ)
  have same := Option.some.inj (w.symm.trans hit)
  subst W
  obtain ⟨a, rfl⟩ := projects src
  obtain ⟨b, rfl⟩ := projects dst
  let p := (points γ).pull (dropTo G a)
  let q := (points (γ.withFace φ)).pull (dropTo F b)
  have row : ∀ ⦃m n : Degree⦄ (z : (F.1.obj m).obj n),
      (q.row z).val = (p.row (((σ.app m).app n) z)).val := by
    intro m n z
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app pb.w m) n) z
    exact congrArg (fun t => ((points γ).row t).val) e.symm
  let c : Cut (atlas μ) γ G φ :=
    ⟨F, σ, pb.mono_fst_of_mono (mono_face γ φ),
      (vertical γ φ).of_isPullback pb.flip, ren, p, selected a,
      (named γ φ).pull pb.flip, q, selected b, row⟩
  exact ⟨c, f, a, b, pb⟩

def faces (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible) :
    Faces (atlas μ) := by
  classical
  exact fun γ G φ => if h : ∃ c : Cut (atlas μ) γ G φ, Placed H large c then
    some h.choose else none

theorem placed (d : Telescope H γ.types)
    (hit : telescope H large (base γ.cubes γ.topes) γ.types = some G) :
    ∃ c, faces H large γ G φ = some c ∧ Placed H large c := by
  have ex := placement (φ := φ) (γ := γ) d hit
  exact ⟨ex.choose, dite_eq_left ex, ex.choose_spec⟩

theorem restriction {hints : Terms.Hints} {A x : Expr} {l : Level}
    (d : Telescope H γ.types) (sc : γ.topes.all (Tope.checkScope γ.cubes) = true)
    (guard : φ.checkScope γ.cubes = true) (form : Form H γ.types A l)
    (boundary : Prescription H large hints (atlas μ) base (γ.withFace φ) A x) :
    Restricted.Rule H large hints (faces H large) base γ A φ x l where
  tel := d
  scope := sc
  guard := guard
  form := form
  prescribed := boundary
  placed := by
    intro G e
    obtain ⟨c, hit, h⟩ := placed (φ := φ) (γ := γ) d e
    exact ⟨c, hit, h.1⟩

/-- Semantic placement follows from the checked split and the original
overlap evidence. An inconsistent overlap has no cells in any degree. -/
theorem paste {hints : Terms.Hints} {A x y : Expr} {l : Level} {ψ : Tope}
    (rule : Horizontal.Rule H hints γ φ ψ x y A l)
    (overlap : Terms.Comparison H hints γ.cubes γ.types x y A ∨
      TopeEntails γ.cubes ((γ.withFace φ).withFace ψ).topes .bot) :
    Restricted.Prescription H large hints (atlas μ) base γ A (.recOr φ x ψ y) := by
  refine .paste rule ?_
  intro G h
  obtain ⟨p, s⟩ := Option.isSome_iff_exists.mp (available (γ := γ) h)
  obtain ⟨c, hit, k⟩ := selects (G := G) s rule.entails
  refine ⟨c, hit, ?_⟩
  rcases overlap with cmp | empty
  · exact .equal cmp
  · refine .empty empty ?_
    intro m n
    have sup : LocalBranches.Supports (p.pull (𝟙 G.1)) γ.topes := fun _ _ z => p.ok z
    exact ⟨fun z => ShapeContexts.entails_sound horizontalInterval empty _
      (sup.meet (LocalBranches.found k) z)⟩

def restricted (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible)
    (hints : Terms.Hints) :=
  Restricted.model (L := L) H large hints (faces H large) base

def restrictedShapes (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible)
    (hints : Terms.Hints) :
    ShapeRealization (restricted (L := L) H large hints) horizontalInterval :=
  { realization (L := L) H large with
    base_eq := fun h => (root (H := H) (large := large) h.1).2 }

end
end RzkBridge.Direct.Shapes

namespace RzkBridge.Direct.LocalBranches
open Horizontal Substitution Formation
universe u
noncomputable section
variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    {atlas : Atlas μ} {γ : Context} {G : Tel μ} {p : Points γ G.1}
    {T : RealizedTable μ μ G.1} {hints : Terms.Hints} {faces : Restricted.Faces atlas}
    {v : Section (ordinalSplit μ) T} {x : Expr}

private theorem bothRead {C : BisimplicialSet.{u}} {σ : C ⟶ G.1} {z : Value T σ}
    (h : read G T p σ x = some z)
    (b : branch H large hints γ.types G T x = some v) :
    z.val = σ ≫ v.val := by
  cases x with
  | var i =>
    simp only [branch, Terms.run] at b
    rw [read, b] at h
    exact congrArg Subtype.val (Option.some.inj h).symm
  | recOr => cases b
  | _ => cases h

theorem agrees {φ ψ : Tope} {x y : Expr} {w : Section (ordinalSplit μ) T}
    (pts : atlas.points γ G = some p)
    (h : read G T p (𝟙 G.1) (.recOr φ x ψ y) = some v)
    (b : evaluateOr H large hints atlas γ G T φ x ψ y = some w) :
    v = w := by
  unfold evaluateOr at b
  cases e : Horizontal.select atlas γ G φ ψ with
  | none => rw [e] at b; cases b
  | some c =>
    rw [e] at b
    obtain ⟨a, l, r⟩ := Horizontal.selected e
    have eq := Option.some.inj (l.symm.trans pts)
    subst a
    have g : Geometry p (𝟙 G.1) φ ψ c := r
    have j := split_named h g
    simp only [Option.bind_eq_bind] at b
    obtain ⟨s, i, t⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨u, k, m⟩ := Option.bind_eq_some_iff.mp t
    have f := bothRead j.1 i
    have d := bothRead j.2 k
    change c.i ≫ v.val = (c.i ≫ 𝟙 G.1) ≫ s.val at f
    change c.j ≫ v.val = (c.j ≫ 𝟙 G.1) ≫ u.val at d
    rw [Category.comp_id] at f d
    by_cases ok : Agree c s u
    · rw [combine_ok s u ok] at m
      cases m
      exact glue_unique c s u ok v f d
    · rw [combine_none s u ok] at m
      cases m

theorem compatibleRestricted (pts : atlas.points γ G = some p)
    (hit : read G T p (𝟙 G.1) x = some v) :
    Compatible (Restricted.model (L := L) H large hints faces base) G p T x := by
  cases x with
  | recOr φ a ψ b =>
    change evaluateOr H large hints atlas γ G T φ a ψ b = none ∨
      evaluateOr H large hints atlas γ G T φ a ψ b = _
    cases e : evaluateOr H large hints atlas γ G T φ a ψ b with
    | none => exact .inl rfl
    | some w => exact .inr ((congrArg some (agrees pts hit e).symm).trans hit.symm)
  | _ => trivial

private theorem oldOther
    (h : (Formation.model (L := L) H large base).interpOtherTerm γ G T x = some v)
    (nv : ∀ i, x ≠ .var i) :
    (Restricted.model (L := L) H large hints faces base).interpOtherTerm γ G T x = some v := by
  cases x with
  | var i => exact (nv i rfl).elim
  | univ | pi | sigma => exact h
  | _ => cases h

private theorem widen
    (h : (model (Formation.model (L := L) H large base) atlas).interpOtherTerm γ G T x =
      some v)
    (nv : ∀ i, x ≠ .var i) :
    (model (Restricted.model (L := L) H large hints faces base) atlas).TermDenotes γ G T x v := by
  let I := Formation.model (L := L) H large base
  let J := Restricted.model (L := L) H large hints faces base
  change later I atlas γ G T x = _ at h
  unfold later at h
  cases e : I.interpOtherTerm γ G T x with
  | none =>
    rw [e] at h
    obtain ⟨q, k, r⟩ := Option.bind_eq_some_iff.mp h
    exact denotes (I := J) rfl k (compatibleRestricted k r) r
  | some w =>
    rw [e] at h
    have hv : w = v := Option.some.inj h
    subst w
    have s := keep (atlas := atlas) (I := J) (oldOther e nv)
    cases x with
    | var i => exact (nv i rfl).elim
    | _ => exact s

theorem widenTerm
    (h : (model (Formation.model (L := L) H large base) atlas).TermDenotes γ G T x v) :
    (model (Restricted.model (L := L) H large hints faces base) atlas).TermDenotes γ G T x v := by
  cases x with
  | var => exact h
  | _ => exact widen h (by intro i; nofun)

theorem widenValid {j : Judgment}
    (h : (model (Formation.model (L := L) H large base) atlas).Valid j) :
    (model (Restricted.model (L := L) H large hints faces base) atlas).Valid j := by
  cases j with
  | isContext => exact h
  | isType =>
    obtain ⟨G, ok, X, e, s⟩ := h
    exact ⟨G, ok, X, Restricted.keep e, s⟩
  | hasType =>
    obtain ⟨G, ok, X, e, z, hx⟩ := h
    exact ⟨G, ok, X, Restricted.keep e, z, widenTerm hx⟩
  | convTerm | termEq =>
    obtain ⟨G, ok, X, e, z, hx, hy⟩ := h
    exact ⟨G, ok, X, Restricted.keep e, z, widenTerm hx, widenTerm hy⟩
  | convType =>
    obtain ⟨G, ok, X, e, f⟩ := h
    exact ⟨G, ok, X, Restricted.keep e, Restricted.keep f⟩
  | typeEq =>
    obtain ⟨G, ok, X, e, f, s⟩ := h
    exact ⟨G, ok, X, Restricted.keep e, Restricted.keep f, s⟩
  | subType =>
    obtain ⟨_, _, _, _, _, _, _, no⟩ := h
    cases no

end
end RzkBridge.Direct.LocalBranches

namespace RzkBridge.Direct.Shapes
noncomputable section
variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {hints : Terms.Hints} {j : Judgment}

/-- Preserve the restricted interpretation and allow local descent on
the same selected telescope when an ordinary term cannot be read. -/
def combined (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible)
    (hints : Terms.Hints) :=
  LocalBranches.model (restricted (L := L) H large hints) (atlas μ)

def combinedShapes (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible)
    (hints : Terms.Hints) :
    ShapeRealization (combined (L := L) H large hints) horizontalInterval :=
  { realization (L := L) H large with
    base_eq := fun h => (root (H := H) (large := large) h.1).2 }

theorem fromLocal (h : (interpretation (L := L) H large).Valid j) :
    (combined (L := L) H large hints).Valid j := LocalBranches.widenValid h

theorem fromRestricted (h : (restricted (L := L) H large hints).Valid j) :
    (combined (L := L) H large hints).Valid j := LocalBranches.preserve h

end
end RzkBridge.Direct.Shapes

/-! ## Ordinary substitution through the selected face and its boundary -/

namespace RzkBridge.Direct.Restricted
open Formation Substitution Terms Horizontal
universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {G F : Tel μ} {γ : Context} {φ : Tope} {Δ : TyCtx}
    {atlas other : Atlas μ} {c : Cut atlas γ G φ} {d : Cut other (γ.retype Δ) F φ}
    {τ : F.1 ⟶ G.1} {k : d.F.1 ⟶ c.F.1} {t : TermSubst} {keys : Terms.Hints}

theorem Cut.moves (large : μ.IsInaccessible)
    {δ : Context} {ψ : Tope} {d : Cut other δ F ψ} {k : d.F.1 ⟶ c.F.1}
    (face : IsPullback k d.i c.i τ) (m : Moves H γ.types Δ G F t τ)
    (s : Slots L H γ.types c.F) (r : Slots L H Δ d.F) :
    Moves H γ.types Δ c.F d.F t k where
  src := s
  dst := r
  codes := m.codes
  decoded := by
    intro i l h v
    obtain ⟨w⟩ := m.src h
    have src := Moves.renaming c.slots m.src s (by intro _ _ e; exact e)
    have dst := Moves.renaming d.slots m.dst r (by intro _ _ e; exact e)
    have eq := Option.some.inj ((v.eval h).symm.trans (src.decoded h w))
    have a := m.codes h
    have e := dst.basic (Ξ := γ.cubes) (hμ := large) a
      ((basic_eval a).trans (m.decoded h w))
    change evaluate H large Δ d.F ((t i).substTerm γ.cubes Expr.var) = _ at e
    rw [Expr.substTerm_id, basic_eval a] at e
    rw [eq, ← RealizedTable.reindex_comp, face.w, RealizedTable.reindex_comp]
    exact e

theorem Cut.images {δ : Context} {ψ : Tope} {d : Cut other δ F ψ}
    {k : d.F.1 ⟶ c.F.1} (face : IsPullback k d.i c.i τ)
    (depth : c.F.2.depth = G.2.depth)
    (u : Terms.Images H large keys G F Δ t τ) :
    Terms.Images H large keys c.F d.F Δ t k := by
  intro i z e W Θ η σ slots r codes
  have present : (slot G i).isSome = true := by
    rw [LocalBranches.slot_isSome, ← depth, ← LocalBranches.slot_isSome, e]
    rfl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp present
  have same := Option.some.inj (e.symm.trans (c.slots hb))
  subst z
  have h := u hb slots (d.slots.comp r) codes
  rw [← pull_comp c.i k, face.w, pull_comp τ d.i]
  rw [pull_comp d.i σ] at h
  exact h

attribute [local instance] Cut.mono

theorem Cut.square (track : LocalBranches.Tracks (G := G) (F := F) c.points d.points τ) :
    ∃ f, IsPullback f d.i c.i τ := by
  apply LocalBranches.namedSquare c.names
  intro m n z
  exact (d.names z).trans (track z φ).symm

theorem Cut.tracks (track : LocalBranches.Tracks (G := G) (F := F) c.points d.points τ)
    (face : IsPullback k d.i c.i τ)
    {p : Points (γ.withFace φ) c.F.1} {q : Points ((γ.withFace φ).retype Δ) d.F.1}
    (a : atlas.points (γ.withFace φ) c.F = some p)
    (b : other.points ((γ.withFace φ).retype Δ) d.F = some q) :
    LocalBranches.Tracks (G := c.F) (F := d.F) p q k := by
  obtain ⟨u, hu, h⟩ := c.target
  obtain ⟨v, hv, l⟩ := d.target
  have ueq := Option.some.inj (hu.symm.trans a)
  have veq := Option.some.inj (hv.symm.trans b)
  subst u v
  intro m n z χ
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app face.w m) n) z
  change ((c.i.app m).app n) (((k.app m).app n) z) =
    ((τ.app m).app n) (((d.i.app m).app n) z) at eq
  change ShapeContexts.holds horizontalInterval (p.row (((k.app m).app n) z)).val χ ↔ _
  rw [h, eq, l]
  exact track _ χ

end
end RzkBridge.Direct.Restricted

namespace RzkBridge.Direct.Shapes
open CategoryTheory Limits Horizontal Substitution Formation Restricted
open LocalBranches (Tracks)
noncomputable section
variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {G F : Tel μ} {γ : Context} {Δ : TyCtx}
    {τ : F.1 ⟶ G.1} {t : TermSubst} {hints keys : Terms.Hints}
    {p : Points γ G.1} {q : Points (γ.retype Δ) F.1}

theorem covered {φ ψ : Tope} {c : Cover G.1}
    (a : (atlas μ).points γ G = some p)
    (b : (atlas μ).points (γ.retype Δ) F = some q)
    (g : Tracks (G := G) (F := F) p q τ)
    (e : Horizontal.select (atlas μ) γ G φ ψ = some c) :
    ∃ d, Horizontal.select (atlas μ) (γ.retype Δ) F φ ψ = some d ∧
      Nonempty (Horizontal.Change c d τ) := by
  obtain ⟨u, hu, n⟩ := Horizontal.selected e
  have eq := Option.some.inj (hu.symm.trans a)
  subst u
  have geom : LocalBranches.Geometry p (𝟙 G.1) φ ψ c := n
  obtain ⟨d, hd, m⟩ := LocalBranches.alongside geom τ
  rw [g.find_eq ((Category.id_comp τ).trans (Category.comp_id τ).symm)] at hd
  have nm := LocalBranches.found hd
  refine ⟨d, Horizontal.select_of ?_ ⟨q, b, nm.1, nm.2⟩, m⟩
  have h : chart (γ.retype Δ) F = some q := b
  change (chart (γ.retype Δ) F).bind _ = _
  rw [h, Option.bind_some]
  exact hd

def Labels (hints keys : Terms.Hints) (γ : Context) (Δ : TyCtx) (t : TermSubst) :
    Expr → Prop
  | .recOr _ x _ y =>
    Terms.Aligned hints keys γ.cubes γ.types Δ t x ∧ Terms.Aligned hints keys γ.cubes γ.types Δ t y
  | x => Terms.Aligned hints keys γ.cubes γ.types Δ t x

theorem compatible {x : Expr}
    (a : (atlas μ).points γ G = some p)
    (b : (atlas μ).points (γ.retype Δ) F = some q)
    (g : Tracks (G := G) (F := F) p q τ) (keysOk : Labels hints keys γ Δ t x) :
    Restricted.Compatible hints keys γ Δ t (atlas μ) (atlas μ) G F τ x := by
  cases x with
  | recOr => exact ⟨keysOk.1, keysOk.2, fun _ e => covered a b g e⟩
  | _ => exact keysOk

private theorem slots {A : BisimplicialSet.{0}} {Γ : TyCtx}
    (d : Telescope H Γ) (e : telescope H large A Γ = some G) :
    G.2.depth = Γ.length ∧ Slots L H Γ G := by
  obtain ⟨F, h, dep, s, _⟩ := d.compute (hμ := large) A
  obtain rfl := Option.some.inj (h.symm.trans e)
  exact ⟨dep, s⟩

variable {φ : Tope} {A x : Expr} {l : Level}

theorem action
    (r : Restricted.Rule H large hints (faces H large) base γ A φ x l)
    (dst : Telescope H Δ)
    (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (f : telescope H large (base γ.cubes γ.topes) Δ = some F)
    (overBase : τ ≫ dropTo G (root e).1 = dropTo F (root f).1)
    (m : Moves H γ.types Δ G F t τ) (u : Terms.Images H large keys G F Δ t τ)
    (labels : Labels hints keys (γ.withFace φ) Δ t x) :
    ∃ o : Output G,
      build H large hints (faces H large) base γ G A φ x = some o ∧
      build H large keys (faces H large) base (γ.retype Δ) F (A.substTerm γ.cubes t)
        φ (x.substTerm γ.cubes t) = some (o.reindex (F := F) τ) := by
  obtain ⟨c, hit, src, _⟩ := placed (φ := φ) (γ := γ) r.tel e
  obtain ⟨d, next, target, _⟩ := placed (φ := φ) (γ := γ.retype Δ) dst f
  have left := Option.some.inj (c.source.symm.trans (selected (G := G) (γ := γ) (root e).1))
  have right := Option.some.inj (d.source.symm.trans
    (selected (G := F) (γ := γ.retype Δ) (root f).1))
  have tr : Tracks (G := G) (F := F) c.points d.points τ := by
    have k : ((points γ).pull (dropTo G (root e).1)).pull τ =
        (points γ).pull (dropTo F (root f).1) := congrArg (points γ).pull overBase
    rw [left, right]
    intro _ _ _ _
    rw [k]
    exact Iff.rfl
  obtain ⟨k, pb⟩ := Cut.square tr
  obtain ⟨p, a, _⟩ := c.target
  obtain ⟨q, b, _⟩ := d.target
  have geom := Cut.tracks tr pb a b
  have sm := slots r.tel src
  have tm := slots dst target
  exact r.action e hit next target pb m (Cut.moves large pb m sm.2 tm.2)
    (Cut.images pb (sm.1.trans (slots r.tel e).1.symm) u)
    (compatible (γ := γ.withFace φ) a b geom labels)

private theorem outSound {o : Output G}
    (ctx : (restricted (L := L) H large hints).ContextReady γ G)
    (amb : evaluate H large γ.types G A = some o.ambient)
    (hit : build H large hints (faces H large) base γ G A φ x = some o)
    (hl : L.Allows l) (small : o.restricted.Small (H.size (index L _ hl))) :
    let R := Expr.restrict A φ x
    let J := restricted (L := L) H large hints
    J.Valid (.isType γ R l) ∧ J.Valid (.subType γ R A (.lam R (.var 0))) := by
  let R := Expr.restrict A φ x
  have ty : (restricted (L := L) H large hints).interpType γ G R = some o.restricted := by
    change (build H large hints (faces H large) base γ G A φ x).map Output.restricted = _
    rw [hit]; rfl
  refine ⟨⟨G, ctx, _, ty, hl.1, index L _ hl, rfl, small⟩, G, ctx, _, _, ty,
    Restricted.keep (faces := faces H large) (base := base) (hints := hints) amb,
    o.forget, ?_⟩
  change (build H large hints (faces H large) base γ G A φ x).bind
    (fun z => checkHom o.restricted o.ambient z.forget) = _
  rw [hit, Option.bind_some]
  exact checkHom_ok _

theorem actionSound
    (r : Restricted.Rule H large hints (faces H large) base γ A φ x l)
    (dst : Telescope H Δ)
    (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (f : telescope H large (base γ.cubes γ.topes) Δ = some F)
    (overBase : τ ≫ dropTo G (root e).1 = dropTo F (root f).1)
    (m : Moves H γ.types Δ G F t τ) (u : Terms.Images H large hints G F Δ t τ)
    (labels : Labels hints hints (γ.withFace φ) Δ t x)
    (typed : CheckedTermSubst L γ Δ t) :
    let R := Expr.restrict A φ x
    let j := Judgment.isType γ R l
    let k := Judgment.subType γ R A (.lam R (.var 0))
    let I := combined (L := L) H large hints
    (Derivable L j ∧ I.Valid j ∧ Derivable L (j.substTerm Δ t) ∧ I.Valid (j.substTerm Δ t)) ∧
    (Derivable L k ∧ I.Valid k ∧ Derivable L (k.substTerm Δ t) ∧ I.Valid (k.substTerm Δ t)) := by
  obtain ⟨o, b, h⟩ := action r dst e f overBase m u labels
  obtain ⟨_, c, X, v, hl, _, ty, small, computed, _⟩ := r.compute e
  have same := Option.some.inj (b.symm.trans computed)
  subst o
  have src := r.sound
  have ready : (restricted (L := L) H large hints).ContextReady (γ.retype Δ) F :=
    ⟨f, typed.target, (slots dst f).1⟩
  have z : (c.table X v).Small (H.size (index L l hl)) := X.restriction_small (c.trace X v) (c.reedy X v) small
  have amb := r.form.natural (Ξ := γ.cubes) m ty
  have target := outSound (o := (c.output X v).reindex (F := F) τ)
    (A := A.substTerm γ.cubes t) (φ := φ) (x := x.substTerm γ.cubes t)
    ready amb h hl (z.reindex τ)
  exact ⟨⟨src.1.1, fromRestricted src.1.2, src.1.1.substTerm typed, fromRestricted target.1⟩,
    src.2.1, fromRestricted src.2.2, src.2.1.substTerm typed, fromRestricted target.2⟩

end
end RzkBridge.Direct.Shapes
