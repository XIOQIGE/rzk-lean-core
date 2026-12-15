import RzkBridge.DirectProjected
import RzkBridge.HomReindex
import RzkBridge.HorizontalRestriction
import RzkBridge.OrdinalRestrictionTerms
import RzkBridge.LocalInterpretation

/-!
# Horizontal restriction by a computed face section

The geometry supplies an inclusion of telescopes over the named face.
Read the boundary on that telescope, with its own variable lookup and
cover selection, then form the constrained table and forgetful map.
-/

open CategoryTheory RzkCore
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Restricted

open Formation Substitution Terms

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} {ctx : Context} {G : Tel μ}
    {A a x y : Expr} {φ ψ θ : Tope} {l : Level}

private abbrev P := ordinalComprehension μ

structure Cut (atlas : Horizontal.Atlas μ) (ctx : Context) (G : Tel μ) (φ : Tope) where
  F : Tel μ
  i : F.1 ⟶ G.1
  mono : Mono i
  horizontal : ReflectsVertical i
  slots : Renames G F id i
  points : Horizontal.Points ctx G.1
  source : atlas.points ctx G = some points
  names : Horizontal.Names points φ i
  target : ∃ q, atlas.points (ctx.withFace φ) F = some q ∧
    ∀ ⦃m n : Degree⦄ (z : (F.1.obj m).obj n),
      (q.row z).val = (points.row (((i.app m).app n) z)).val

attribute [local instance] Cut.mono

abbrev Faces (atlas : Horizontal.Atlas μ) :=
  (ctx : Context) → (G : Tel μ) → (φ : Tope) → Option (Cut atlas ctx G φ)

variable {atlas : Horizontal.Atlas μ} (c : Cut atlas ctx G φ)
    (X : RealizedTable μ μ G.1) (v : Section (ordinalSplit μ) (X.reindex c.i))

def Cut.trace : TypedBoundary c.i X.display.proj :=
  ⟨(P.pair c.i X v).val, (P.pair c.i X v).property⟩

theorem Cut.reedy : IsReedyFibration (c.trace X v).proj :=
  (c.trace X v).reedy c.horizontal X.display.reedy

abbrev Cut.table := X.restriction (c.trace X v) (c.reedy X v)

abbrev Cut.forget := X.restrictionForget (c.trace X v) (c.reedy X v)

theorem Cut.boundary (z : Section (ordinalSplit μ) (c.table X v)) :
    P.reindex c.i (P.mapSection (c.forget X v) z) = v :=
  (X.restriction_compute (c.trace X v) (c.reedy X v) z).trans (P.unpair_pair c.i X v)

structure Output (G : Tel μ) where
  restricted : RealizedTable μ μ G.1
  ambient : RealizedTable μ μ G.1
  forget : RealizedTable.Hom restricted ambient

def Cut.output : Output G := ⟨c.table X v, X, c.forget X v⟩

variable (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible) (hints : Hints)
    (faces : Faces atlas)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{u})

def boundary (atlas : Horizontal.Atlas μ) (ctx : Context) (G : Tel μ)
    (X : RealizedTable μ μ G.1) (a : Expr) : Option (Section (ordinalSplit μ) X) :=
  match a with
  | .recOr φ x ψ y => Horizontal.evaluateOr H hμ hints atlas ctx G X φ x ψ y
  | _ => Horizontal.branch H hμ hints ctx.types G X a

def build (ctx : Context) (G : Tel μ) (A : Expr) (φ : Tope) (a : Expr) :
    Option (Output G) := by
  classical
  exact match faces ctx G φ with
  | none => none
  | some c => do
    let X ← Projected.read H hμ hints ctx.types G A
    if telescope H hμ (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F then
      let v ← boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a
      pure (c.output X v)
    else none

def model : PartialInterpretation (ordinary μ) L :=
  { Projected.model H hμ hints atlas base with
    interpType ctx G e :=
      match e with
      | .restrict A φ a => (build H hμ hints faces base ctx G A φ a).map Output.restricted
      | _ => Projected.read H hμ hints ctx.types G e
    interpCoercion ctx G S T e :=
      match e with
      | .lam (.restrict A φ a) (.var 0) =>
        (build H hμ hints faces base ctx G A φ a).bind (fun z => checkHom S T z.forget)
      | _ => none }

variable {H hμ hints faces base X v c}

theorem built (hit : faces ctx G φ = some c)
    (x : evaluate H hμ ctx.types G A = some X)
    (e : telescope H hμ (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F)
    (f : boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a = some v) :
    build H hμ hints faces base ctx G A φ a = some (c.output X v) := by
  simp only [build, hit, Option.bind_eq_bind, Option.bind_some, Projected.keep x, e,
    ite_true, f, Option.pure_def]

/-- The prescription is checked over the face, never over the
unrestricted base. Covered branches can therefore disagree elsewhere. -/
inductive Prescription (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) (atlas : Horizontal.Atlas μ)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) (ctx : Context) (A : Expr) : Expr → Prop
  | term {a : Expr} : Typing H hints ctx.cubes ctx.types a A →
      Prescription H hμ hints atlas base ctx A a
  | paste {ψ θ : Tope} {x y : Expr} {l : Level} : Horizontal.Rule H hints ctx ψ θ x y A l →
      Horizontal.Placed H hμ hints atlas (base ctx.cubes ctx.topes) ctx ψ θ x y A →
      Prescription H hμ hints atlas base ctx A (.recOr ψ x θ y)

theorem Prescription.compute (d : Prescription H hμ hints atlas base ctx A a)
    (tel : Telescope H ctx.types) (scope : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G)
    (t : evaluate H hμ ctx.types G A = some X) :
    Derivable L (.hasType ctx a A) ∧
    ∃ z, boundary H hμ hints atlas ctx G X a = some z ∧
      (model H hμ hints faces base).TermDenotes ctx G X a z := by
  cases d with
  | term da =>
    obtain ⟨F, ok, s, vars⟩ := tel.ready (ctx := ctx) (base := base) (hμ := hμ) scope
    have eq := Option.some.inj (ok.1.symm.trans e)
    subst F
    obtain ⟨_, q⟩ := da.compute s vars
    obtain ⟨z, r⟩ := q.atType t
    have w : Computes H hμ hints ctx.types G a A ⟨X, z⟩ := ⟨t, r⟩
    refine ⟨da.erase ok.2.1 rfl rfl, z, ?_, Projected.denotes w⟩
    have b := Horizontal.branch_ok (ctx := ctx) r
    cases a <;> try exact b
    case recOr => cases r
  | paste rule place =>
    obtain ⟨G', ok, Y, ty, z, den⟩ := (rule.sound (base := base) place).2
    have eq := Option.some.inj (ok.1.symm.trans e)
    subst G'
    have eq := Option.some.inj (ty.symm.trans t)
    subst Y
    exact ⟨(rule.sound (base := base) place).1, z, den, den⟩

theorem keep (e : evaluate H hμ ctx.types G A = some X) :
    (model H hμ hints faces base).interpType ctx G A = some X := by
  have t := Projected.keep (hints := hints) e
  cases A <;> try exact t
  case restrict => cases e

structure Rule (H : OrdinalHierarchy μ L.height) (hμ : μ.IsInaccessible)
    (hints : Hints) {atlas : Horizontal.Atlas μ} (faces : Faces atlas)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{u})
    (ctx : Context) (A : Expr) (φ : Tope) (a : Expr) (l : Level) : Prop where
  tel : Telescope H ctx.types
  scope : ctx.topes.all (Tope.checkScope ctx.cubes) = true
  guard : φ.checkScope ctx.cubes = true
  form : Form H ctx.types A l
  prescribed : Prescription H hμ hints atlas base (ctx.withFace φ) A a
  placed : ∀ ⦃G : Tel μ⦄, telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G →
    ∃ c, faces ctx G φ = some c ∧
      telescope H hμ (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F

theorem Rule.compute (d : Rule H hμ hints faces base ctx A φ a l)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G) :
    Derivable L (.isType ctx (.restrict A φ a) l) ∧
    ∃ (c : Cut atlas ctx G φ) (X : RealizedTable μ μ G.1)
      (v : Section (ordinalSplit μ) (X.reindex c.i)) (hl : L.Allows l),
      faces ctx G φ = some c ∧ evaluate H hμ ctx.types G A = some X ∧
      X.Small (H.size (index L l hl)) ∧
      build H hμ hints faces base ctx G A φ a = some (c.output X v) ∧
      telescope H hμ (base ctx.cubes (φ :: ctx.topes)) ctx.types = some c.F ∧
      evaluate H hμ ctx.types c.F A = some (X.reindex c.i) ∧
      boundary H hμ hints atlas (ctx.withFace φ) c.F (X.reindex c.i) a = some v ∧
      (model H hμ hints faces base).TermDenotes (ctx.withFace φ) c.F (X.reindex c.i) a v := by
  obtain ⟨c, hit, f⟩ := d.placed e
  obtain ⟨G', ok, s, _⟩ := d.tel.ready (base := base) (hμ := hμ) d.scope
  have eg := Option.some.inj (ok.1.symm.trans e)
  subst G'
  obtain ⟨F, t, _, s', _⟩ := d.tel.compute (hμ := hμ) (base ctx.cubes (φ :: ctx.topes))
  have ef := Option.some.inj (t.symm.trans f)
  subst F
  obtain ⟨hl, X, x, small⟩ := d.form.compute (hμ := hμ) s
  have m := Moves.renaming c.slots s s' (by intro _ _ h; exact h)
  have y := d.form.natural (Ξ := ctx.cubes) m x
  change evaluate H hμ ctx.types c.F (A.substTerm ctx.cubes Expr.var) = _ at y
  rw [Expr.substTerm_id] at y
  have scope : (ctx.withFace φ).topes.all (Tope.checkScope ctx.cubes) = true := by
    change (φ :: ctx.topes).all _ = true
    simp [d.guard, d.scope]
  obtain ⟨raw, v, b, den⟩ := d.prescribed.compute (faces := faces) d.tel scope f y
  exact ⟨.restrictForm (d.form.erase ok.2.1 rfl) raw, c, X, v, hl, hit, x, small,
    built hit x f b, f, y, b, den⟩

theorem Rule.sound (d : Rule H hμ hints faces base ctx A φ a l) :
    let R := Expr.restrict A φ a
    let t := Judgment.isType ctx R l
    let u := Judgment.subType ctx R A (.lam R (.var 0))
    let J := model H hμ hints faces base
    (Derivable L t ∧ J.Valid t) ∧ (Derivable L u ∧ J.Valid u) := by
  obtain ⟨G, ok, _, _⟩ := d.tel.ready (base := base) (hμ := hμ) d.scope
  obtain ⟨raw, c, X, v, hl, _, x, small, e, _⟩ := d.compute ok.1
  have t : (model H hμ hints faces base).interpType ctx G (.restrict A φ a) =
      some (c.table X v) := by
    change (build H hμ hints faces base ctx G A φ a).map Output.restricted = _
    rw [e, Option.map_some]
    rfl
  have sm : (c.table X v).Small (H.size (index L l hl)) := X.restriction_small (c.trace X v) (c.reedy X v) small
  refine ⟨⟨raw, G, ok, _, t, hl.1, index L _ hl, rfl, sm⟩,
    .restrictForget raw, G, ok, _, _, t, keep (faces := faces) (base := base) (hints := hints) x,
      c.forget X v, ?_⟩
  change (build H hμ hints faces base ctx G A φ a).bind
    (fun z => checkHom (c.table X v) X z.forget) = _
  rw [e, Option.bind_some]
  exact checkHom_ok _

variable {D S : BisimplicialSet.{u}} {σ : D ⟶ G.1} {j : S ⟶ D} {k : S ⟶ c.F.1}

theorem Cut.pull_reedy (face : IsPullback k j c.i σ) :
    IsReedyFibration ((c.trace X v).pull face (X.display_reindex σ)).proj := by
  let := face.mono_snd_of_mono
  exact TypedBoundary.reedy _ (c.horizontal.of_isPullback face) (X.reindex σ).display.reedy

/-- Pull the actual typed boundary along any cartesian test. The
result has the same restricted table, forgetful morphism and value
as pulling back the computed output. -/
theorem Cut.natural (face : IsPullback k j c.i σ) :
    letI := face.mono_snd_of_mono
    let b := (c.trace X v).pull face (X.display_reindex σ)
    let h := c.pull_reedy (X := X) (v := v) face
    ∃ e : (c.table X v).reindex σ = (X.reindex σ).restriction b h,
      ((c.forget X v).reindex σ).transport e rfl = (X.reindex σ).restrictionForget b h ∧
      ∀ z : Section (ordinalSplit μ) (c.table X v),
        ((X.reindex σ).restrictionSections b h ((P.reindex σ z).transport e)).val =
          P.reindex σ (P.mapSection (c.forget X v) z) := by
  let h := c.pull_reedy (X := X) (v := v) face
  let := face.mono_snd_of_mono
  exact ⟨X.restriction_reindex _ (c.reedy X v) face h,
    X.restrictionForget_reindex_hom _ (c.reedy X v) face h,
    X.restrictionSections_reindex _ (c.reedy X v) face h⟩

private theorem pair_over {B C : BisimplicialSet.{u}} {Y : RealizedTable μ μ C}
    {g h : B ⟶ C} (e : g = h) (z : Section (ordinalSplit μ) (Y.reindex g)) :
    (P.pair g Y z).val =
      (P.pair h Y (z.transport (congrArg (Y.reindex ·) e))).val := by
  cases e
  rfl

def Cut.value (face : IsPullback k j c.i σ) :
    Section (ordinalSplit μ) ((X.reindex σ).reindex j) :=
  (P.reindex k v).transport (((X.reindex_comp c.i k).symm.trans
    (congrArg (X.reindex ·) face.w)).trans (X.reindex_comp σ j))

theorem Cut.pull_trace (face : IsPullback k j c.i σ) :
    (P.pair j (X.reindex σ) (c.value (X := X) (v := v) face)).val =
      ((c.trace X v).pull face (X.display_reindex σ)).val := by
  apply (X.display_reindex σ).hom_ext
  · refine Eq.trans ?_ ((c.trace X v).pull_val face (X.display_reindex σ)).symm
    have h := P.pair_precomp c.i k X v
    have w := pair_over (Y := X) face.w
      ((P.reindex k v).transport (X.reindex_comp c.i k).symm)
    have e := P.pair_comp σ j X
      (((P.reindex k v).transport (X.reindex_comp c.i k).symm).transport
        (congrArg (X.reindex ·) face.w))
    rw [Section.transport_trans, Section.transport_trans] at e
    exact (h.trans (w.trans e)).symm
  · exact (P.pair j (X.reindex σ) _).property.trans
      ((c.trace X v).pull face (X.display_reindex σ)).over.symm

theorem Cut.value_pack (face : IsPullback k j c.i σ) :
    pull k (μ := μ) ⟨X.reindex c.i, v⟩ =
      ⟨_, c.value (X := X) (v := v) face⟩ :=
  pack _ rfl

variable {F : Tel μ} {δ : Context} {atlas' : Horizontal.Atlas μ}
    {d : Cut atlas' δ F ψ} {τ : F.1 ⟶ G.1} {f : d.F.1 ⟶ c.F.1}

def Output.reindex (o : Output G) (τ : F.1 ⟶ G.1) : Output F :=
  ⟨o.restricted.reindex τ, o.ambient.reindex τ, o.forget.reindex τ⟩

private theorem packed {X Y Z : RealizedTable μ μ F.1} {a : RealizedTable.Hom X Z}
    {b : RealizedTable.Hom Y Z} (e : X = Y) (h : a.transport e rfl = b) :
    (⟨X, Z, a⟩ : Output F) = ⟨Y, Z, b⟩ := by
  cases e
  cases h
  rfl

private theorem same_boundary {Y : RealizedTable μ μ F.1} {B : BisimplicialSet.{u}}
    {i : B ⟶ F.1} {a b : TypedBoundary i Y.display.proj} (w : a = b)
    (ha : IsReedyFibration a.proj) (hb : IsReedyFibration b.proj) :
    (⟨Y.restriction a ha, Y, Y.restrictionForget a ha⟩ : Output F) =
      ⟨Y.restriction b hb, Y, Y.restrictionForget b hb⟩ := by
  cases w
  rfl

theorem Cut.output_reindex (face : IsPullback f d.i c.i τ) :
    (c.output X v).reindex (F := F) τ =
      d.output (X.reindex τ) (c.value (X := X) (v := v) face) := by
  obtain ⟨e, h, _⟩ := c.natural (X := X) (v := v) face
  have w : d.trace (X.reindex τ) (c.value (X := X) (v := v) face) =
      (c.trace X v).pull face (X.display_reindex τ) := by
    cases a : d.trace (X.reindex τ) (c.value (X := X) (v := v) face)
    cases b : (c.trace X v).pull face (X.display_reindex τ)
    have eq := c.pull_trace (X := X) (v := v) face
    change (d.trace _ _).val = _ at eq
    rw [a, b] at eq
    cases eq
    rfl
  exact (packed (F := F) e h).trans (same_boundary w.symm _ _)

variable {Δ : TyCtx} {keys : Hints} {t : TermSubst}

def Compatible (hints keys : Hints) (ctx : Context) (Δ : TyCtx) (t : TermSubst)
    (atlas other : Horizontal.Atlas μ) (G F : Tel μ) (τ : F.1 ⟶ G.1) : Expr → Prop
  | .recOr ψ x θ y =>
    Aligned hints keys ctx.cubes ctx.types Δ t x ∧
    Aligned hints keys ctx.cubes ctx.types Δ t y ∧
    ∀ ⦃b⦄, Horizontal.select atlas ctx G ψ θ = some b →
      ∃ e, Horizontal.select other (ctx.retype Δ) F ψ θ = some e ∧
        Nonempty (Horizontal.Change b e τ)
  | a => Aligned hints keys ctx.cubes ctx.types Δ t a

private theorem from_run {z : Section (ordinalSplit μ) X}
    (h : run H hμ hints ctx.types G a = some ⟨X, z⟩) :
    boundary H hμ hints atlas ctx G X a = some z := by
  have b := Horizontal.branch_ok (ctx := ctx) h
  cases a <;> try exact b
  case recOr => cases h

theorem Prescription.action (p : Prescription H hμ hints atlas base ctx A a)
    (tel : Telescope H ctx.types)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G)
    (x : evaluate H hμ ctx.types G A = some X)
    {z : Section (ordinalSplit μ) X}
    (b : boundary H hμ hints atlas ctx G X a = some z)
    (m : Moves H ctx.types Δ G F t τ) (images : Images H hμ keys G F Δ t τ)
    (w : Compatible hints keys ctx Δ t atlas atlas' G F τ a) :
    boundary H hμ keys atlas' (ctx.retype Δ) F (X.reindex τ)
      (a.substTerm ctx.cubes t) = some (P.reindex τ z) := by
  cases p with
  | term u =>
    obtain ⟨G', e', _, s, vars⟩ := tel.compute (hμ := hμ) (base ctx.cubes ctx.topes)
    have eq := Option.some.inj (e'.symm.trans e)
    subst G'
    obtain ⟨_, q⟩ := u.compute s vars
    obtain ⟨r, h⟩ := q.atType x
    have k := from_run (ctx := ctx) (atlas := atlas) h
    have eq := Option.some.inj (k.symm.trans b)
    subst r
    have ax : Aligned hints keys ctx.cubes ctx.types Δ t a := by
      cases a <;> try exact w
      case recOr => cases h
    exact from_run (ctx := ctx.retype Δ) (u.action vars m images ax h)
  | paste rule place =>
    obtain ⟨_, hit, _⟩ := place e
    rw [Compatible] at w
    obtain ⟨_, next, ⟨change⟩⟩ := w.2.2 hit
    obtain ⟨Y, v, y, g, _, h⟩ := rule.action (base := base) place e m images w.1 w.2.1 hit next change
    have eq := Option.some.inj (y.symm.trans x)
    subst Y
    have eq := Option.some.inj (g.symm.trans b)
    subst v
    exact h

private theorem subst_boundary {Y Z : RealizedTable μ μ G.1}
    {u : Section (ordinalSplit μ) Y} {v : Section (ordinalSplit μ) Z}
    (h : boundary H hμ hints atlas ctx G Y a = some u)
    (e : (⟨Y, u⟩ : Entry μ G.1) = ⟨Z, v⟩) :
    boundary H hμ hints atlas ctx G Z a = some v := by
  cases e
  exact h

/-- Compute the very same restriction and coercion after ordinary
substitution over a cartesian change of the named face. The face
substitution must also preserve the hints of the prescription. -/
theorem Rule.action (r : Rule H hμ hints faces base ctx A φ a l)
    (e : telescope H hμ (base ctx.cubes ctx.topes) ctx.types = some G)
    {faces' : Faces atlas'} {base' : CubeCtx → TopeCtx → BisimplicialSet.{u}}
    {d : Cut atlas' (ctx.retype Δ) F φ} {k : d.F.1 ⟶ c.F.1}
    (hit : faces ctx G φ = some c)
    (next : faces' (ctx.retype Δ) F φ = some d)
    (target : telescope H hμ (base' ctx.cubes (φ :: ctx.topes)) Δ = some d.F)
    (face : IsPullback k d.i c.i τ)
    (m : Moves H ctx.types Δ G F t τ)
    (n : Moves H ctx.types Δ c.F d.F t k)
    (images : Images H hμ keys c.F d.F Δ t k)
    (w : Compatible hints keys (ctx.withFace φ) Δ t atlas atlas' c.F d.F k a) :
    ∃ o : Output G, build H hμ hints faces base ctx G A φ a = some o ∧
      build H hμ keys faces' base' (ctx.retype Δ) F (A.substTerm ctx.cubes t)
        φ (a.substTerm ctx.cubes t) = some (o.reindex (F := F) τ) := by
  obtain ⟨_, c', X, v, _, h, x, _, b, u, y, z, _⟩ := r.compute e
  have eq := Option.some.inj (h.symm.trans hit)
  subst c'
  have value := r.prescribed.action r.tel u y z n images w
  have moved := subst_boundary value (c.value_pack (X := X) (v := v) face)
  refine ⟨_, b, ?_⟩
  rw [c.output_reindex (d := d) face]
  exact built next (r.form.natural (Ξ := ctx.cubes) m x) target moved

private theorem retain (e : Projected.read H hμ hints ctx.types G A = some X) :
    (model H hμ hints faces base).interpType ctx G A = some X := by
  cases A <;> try exact e
  case restrict => cases e

/-- This extension keeps the projected, ordinary and covered fragment
in the same interpretation. The previous coercion table was empty. -/
theorem lifted {j : Judgment} (h : (Projected.model H hμ hints atlas base).Valid j) :
    (model H hμ hints faces base).Valid j := by
  cases j with
  | isContext => exact h
  | isType =>
    obtain ⟨G, ok, X, e, s⟩ := h
    exact ⟨G, ok, X, retain e, s⟩
  | hasType | termEq | convTerm =>
    obtain ⟨G, ok, X, e, r⟩ := h
    exact ⟨G, ok, X, retain e, r⟩
  | convType =>
    obtain ⟨G, ok, X, e, f⟩ := h
    exact ⟨G, ok, X, retain e, retain f⟩
  | typeEq =>
    obtain ⟨G, ok, X, e, f, s⟩ := h
    exact ⟨G, ok, X, retain e, retain f, s⟩
  | subType =>
    obtain ⟨_, _, _, _, _, _, _, bad⟩ := h
    cases bad

end
end RzkBridge.Direct.Restricted
