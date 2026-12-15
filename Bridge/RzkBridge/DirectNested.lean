import RzkBridge.DirectFaces

/-!
# Nested compatible sections on a selected horizontal face

Retain the ordinary interpretation and its coercions. If an ordinary
boundary has no reading, interpret its local branches recursively
on the same face telescope.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Nested
open Formation Substitution Shapes Restricted

noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} (H : OrdinalHierarchy μ L.height)
    (large : μ.IsInaccessible) (hints : Terms.Hints)

/-- Use the ordinary boundary when available. Otherwise read a nested
join locally in the chart of the very same selected face. -/
def resolve (γ : Context) (G : Tel μ) (A : Expr) (φ : Tope) (x : Expr) :
    Option (Output G) := by
  classical
  exact build (L := L) H large hints (faces H large) base γ G A φ x <|>
    (faces (L := L) H large γ G φ).bind fun c =>
    (evaluate H large γ.types G A).bind fun X =>
    if telescope H large (base γ.cubes (φ :: γ.topes)) γ.types = some c.F then
      ((atlas μ).points (γ.withFace φ) c.F).bind fun p =>
      (LocalBranches.read c.F (X.reindex c.i) p (𝟙 c.F.1) x).map fun v => c.output X v
    else none

def model : PartialInterpretation (ordinary μ) L :=
  { combined (L := L) H large hints with
    interpType γ G e :=
      match e with
      | .restrict A φ x => (resolve H large hints γ G A φ x).map Output.restricted
      | _ => Projected.read H large hints γ.types G e
    interpCoercion γ G S T e :=
      match e with
      | .lam (.restrict A φ x) (.var 0) =>
        (resolve H large hints γ G A φ x).bind (fun z => checkHom S T z.forget)
      | _ => none }

def realized : ShapeRealization (model (L := L) H large hints) horizontalInterval :=
  { Shapes.realization (L := L) H large with
    base_eq := fun h => (root (H := H) (large := large) h.1).2 }

variable {H large hints} {γ : Context} {G : Tel μ} {A x : Expr} {φ : Tope}
  {X : RealizedTable μ μ G.1} {c : Cut (atlas μ) γ G φ}

theorem retains {o : Output G}
    (hit : build H large hints (faces H large) base γ G A φ x = some o) :
    resolve H large hints γ G A φ x = some o := by
  unfold resolve
  rw [hit]
  rfl

theorem localRead
    {p : Horizontal.Points (γ.withFace φ) c.F.1}
    {v : Section (ordinalSplit μ) (X.reindex c.i)}
    (hit : faces H large γ G φ = some c)
    (f : telescope H large (base γ.cubes (φ :: γ.topes)) γ.types = some c.F)
    (e : evaluate H large γ.types G A = some X)
    (pts : (atlas μ).points (γ.withFace φ) c.F = some p)
    (read : LocalBranches.read c.F (X.reindex c.i) p (𝟙 c.F.1) x = some v) :
    resolve H large hints γ G A φ x = some (c.output X v) := by
  cases h : boundary H large hints (atlas μ) (γ.withFace φ) c.F (X.reindex c.i) x with
  | some w =>
    have eq : v = w := by
      cases x with
      | recOr => exact LocalBranches.agrees pts read h
      | var i =>
        change (slot c.F i).bind (check (X.reindex c.i)) = some w at h
        rw [LocalBranches.read, h] at read
        erw [Option.map_some] at read
        exact Subtype.ext ((congrArg Subtype.val (Option.some.inj read)).symm.trans
          (Category.id_comp w.val))
      | _ => cases read
    subst w
    exact retains (built hit e f h)
  | none =>
    have miss : build H large hints (faces H large) base γ G A φ x = none := by
      simp only [build, hit, Option.bind_eq_bind, Option.bind_some, Projected.keep e, f,
        ite_true, h, Option.bind_none]
    simp only [resolve, miss, hit, Option.bind_some, e, f, ite_true,
      pts, read, Option.map_some]
    rfl

theorem keepType (h : (combined (L := L) H large hints).interpType γ G A = some X) :
    (model (L := L) H large hints).interpType γ G A = some X := by
  cases A <;> try exact h
  case restrict B ψ y =>
    change (build H large hints (faces H large) base γ G B ψ y).map Output.restricted = _ at h
    obtain ⟨o, e, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨o, retains e, rfl⟩

theorem keepHom {Y : RealizedTable μ μ G.1} {m : RealizedTable.Hom X Y}
    (h : (combined (L := L) H large hints).interpCoercion γ G X Y x = some m) :
    (model (L := L) H large hints).interpCoercion γ G X Y x = some m := by
  cases x <;> try cases h
  case lam D b =>
    cases D <;> try cases h
    case restrict B ψ y =>
      cases b <;> try cases h
      case var i =>
        cases i with
        | succ => cases h
        | zero =>
          change (build H large hints (faces H large) base γ G B ψ y).bind
            (fun z => checkHom X Y z.forget) = _ at h
          obtain ⟨o, e, ok⟩ := Option.bind_eq_some_iff.mp h
          exact Option.bind_eq_some_iff.mpr ⟨o, retains e, ok⟩

theorem preserve {j : Judgment} (h : (combined (L := L) H large hints).Valid j) :
    (model (L := L) H large hints).Valid j := by
  cases j with
  | isContext => exact h
  | isType | hasType | termEq | convTerm =>
    obtain ⟨G, ready, X, e, s⟩ := h
    exact ⟨G, ready, X, keepType e, s⟩
  | convType =>
    obtain ⟨G, ready, X, e, f⟩ := h
    exact ⟨G, ready, X, keepType e, keepType f⟩
  | typeEq =>
    obtain ⟨G, ready, X, e, f, k⟩ := h
    exact ⟨G, ready, X, keepType e, keepType f, k⟩
  | subType =>
    obtain ⟨G, ready, X, Y, e, f, m, b⟩ := h
    exact ⟨G, ready, X, Y, keepType e, keepType f, m, keepHom b⟩

theorem sound {l : Level} {p : Horizontal.Points (γ.withFace φ) c.F.1}
    {v : Section (ordinalSplit μ) (X.reindex c.i)}
    (hints : Terms.Hints)
    (raw : Derivable L (.isType γ (.restrict A φ x) l))
    (ready : (Formation.model H large base).ContextReady γ G)
    (hit : faces H large γ G φ = some c)
    (f : telescope H large (base γ.cubes (φ :: γ.topes)) γ.types = some c.F)
    (e : evaluate H large γ.types G A = some X)
    (pts : (atlas μ).points (γ.withFace φ) c.F = some p)
    (read : LocalBranches.read c.F (X.reindex c.i) p (𝟙 c.F.1) x = some v)
    (hl : L.Allows l) (small : X.Small (H.size (index L l hl))) :
    let R := Expr.restrict A φ x
    let j := Judgment.isType γ R l
    let k := Judgment.subType γ R A (.lam R (.var 0))
    let J := model (L := L) H large hints
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) ∧
      J.TermDenotes (γ.withFace φ) c.F (X.reindex c.i) x v := by
  have b := localRead (hints := hints) hit f e pts read
  have ty : (model (L := L) H large hints).interpType γ G (.restrict A φ x) =
      some (c.table X v) := by
    change (resolve H large hints γ G A φ x).map Output.restricted = _
    rw [b]; rfl
  have amb : (combined (L := L) H large hints).interpType γ G A = some X :=
    Restricted.keep (faces := faces H large) (base := base) (hints := hints) e
  have sm : (c.table X v).Small (H.size (index L l hl)) := X.restriction_small (c.trace X v) (c.reedy X v) small
  have den := LocalBranches.denotes (I := restricted (L := L) H large hints) rfl pts
    (LocalBranches.compatibleRestricted pts read) read
  refine ⟨⟨raw, G, ready, _, ty, hl.1, index L _ hl, rfl, sm⟩,
    ⟨.restrictForget raw, G, ready, _, _, ty, keepType amb, c.forget X v, ?_⟩, den⟩
  change (resolve H large hints γ G A φ x).bind
    (fun z => checkHom (c.table X v) X z.forget) = _
  rw [b, Option.bind_some]
  exact checkHom_ok _

/-- A rule on the actual face telescope supplies its own section. -/
theorem ofRule {l : Level} (hints : Terms.Hints)
    (src : Telescope H γ.types) (sc : γ.topes.all (Tope.checkScope γ.cubes) = true)
    (a : Form H γ.types A l)
    (branch : ∀ (F : Tel μ) (Y : RealizedTable μ μ F.1) (p : Horizontal.Points (γ.withFace φ) F.1),
      telescope H large (base γ.cubes (φ :: γ.topes)) γ.types = some F →
      evaluate H large γ.types F A = some Y →
      (atlas μ).points (γ.withFace φ) F = some p →
      LocalBranches.Rule F Y p L A (𝟙 F.1) (γ.withFace φ) x) :
    let R := Expr.restrict A φ x
    let j := Judgment.isType γ R l
    let k := Judgment.subType γ R A (.lam R (.var 0))
    let J := model (L := L) H large hints
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) := by
  obtain ⟨G, ready, s, _⟩ := src.ready (ctx := γ) (base := base) (hμ := large) sc
  obtain ⟨c, hit, f, _⟩ := placed (γ := γ) (φ := φ) src ready.1
  obtain ⟨p, pts, _⟩ := c.target
  obtain ⟨hl, X, e, small⟩ := a.compute (hμ := large) s
  obtain ⟨F, u, _, t, _⟩ := src.compute (hμ := large) (base γ.cubes (φ :: γ.topes))
  have same := Option.some.inj (u.symm.trans f)
  subst F
  have m := Moves.renaming c.slots s t (by intro _ _ h; exact h)
  have y := a.natural (Ξ := γ.cubes) m e
  change evaluate H large γ.types c.F (A.substTerm γ.cubes Expr.var) = _ at y
  rw [Expr.substTerm_id] at y
  obtain ⟨w, v, read⟩ := (branch _ _ _ f y pts).sound
  have raw := Derivable.restrictForm (a.erase ready.2.1 rfl) w
  have z := sound hints raw ready hit f e pts read hl small
  exact ⟨z.1, z.2.1⟩

end
end RzkBridge.Direct.Nested

namespace RzkBridge.Direct.Nested
open Formation Substitution Shapes Restricted LocalBranches CategoryTheory.Limits
noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {γ : Context} {G F : Tel μ} {A x : Expr} {φ : Tope} {Δ : TyCtx}
    {X : RealizedTable μ μ G.1} {c : Cut (atlas μ) γ G φ}
    {δ : Context} {ψ : Tope} {d : Cut (atlas μ) δ F ψ} {τ : F.1 ⟶ G.1} {k : d.F.1 ⟶ c.F.1}
    {p : Horizontal.Points (γ.withFace φ) c.F.1}
    {q : Horizontal.Points (δ.withFace ψ) d.F.1} {t : TermSubst}

theorem faceImages (face : IsPullback k d.i c.i τ)
    (sel : (atlas μ).points (δ.withFace ψ) d.F = some q)
    (dep : c.F.2.depth = G.2.depth)
    (u : Images G F d.points t τ) :
    Images c.F d.F q t k := by
  obtain ⟨w, h, rows⟩ := d.target
  have same := Option.some.inj (h.symm.trans sel)
  subst w
  have g : Tracks (G := F) (F := d.F) d.points q d.i := by
    intro m n z ψ
    change ShapeContexts.holds horizontalInterval (d.points.row (((d.i.app m).app n) z)).val ψ ↔ _
    rw [rows]
  intro i b e
  have present : (slot G i).isSome = true := by
    rw [slot_isSome, ← dep, ← slot_isSome, e]
    rfl
  obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp present
  have eq := Option.some.inj (e.symm.trans (c.slots h))
  subst b
  have m := subst_section g (sends_rename d.slots) γ.cubes (u h)
  change read d.F (pull d.i (pull τ a)).1 q (𝟙 d.F.1) ((t i).substTerm γ.cubes Expr.var) =
    some (pull d.i (pull τ a)).2 at m
  rw [Expr.substTerm_id] at m
  rw [← pull_comp c.i k, face.w, pull_comp τ d.i]
  exact m

private theorem transfer {a b : Entry μ d.F.1}
    (e : a = b) (h : read d.F a.1 q (𝟙 d.F.1) x = some a.2) :
    read d.F b.1 q (𝟙 d.F.1) x = some b.2 := e ▸ h

theorem pullRead {v : Section (ordinalSplit μ) (X.reindex c.i)}
    (face : IsPullback k d.i c.i τ)
    (g : Tracks (G := c.F) (F := d.F) p q k)
    (u : Images c.F d.F q t k)
    (h : read c.F (X.reindex c.i) p (𝟙 c.F.1) x = some v) :
    read d.F ((X.reindex τ).reindex d.i) q (𝟙 d.F.1) (x.substTerm γ.cubes t) =
      some (c.value (X := X) (v := v) face) :=
  transfer (d := d) (c.value_pack (X := X) (v := v) face)
    (subst_section g (u.sends _) γ.cubes h)

theorem action {l : Level} (hints : Terms.Hints)
    (src : Telescope H γ.types) (dst : Telescope H Δ)
    (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (f : telescope H large (base γ.cubes γ.topes) Δ = some F)
    (a : Form H γ.types A l) (ev : evaluate H large γ.types G A = some X)
    (hit : faces H large γ G φ = some c)
    (pts : (atlas μ).points (γ.withFace φ) c.F = some p)
    (rule : LocalBranches.Rule c.F (X.reindex c.i) p L A (𝟙 c.F.1) (γ.withFace φ) x)
    (typed : CheckedTermSubst L γ Δ t) (codes : CodeImages L γ.types Δ t)
    (assigned : assign F ((points (γ.retype Δ)).pull (dropTo F (root f).1)) G.2
      (over F G ((root f).1.trans (root e).1.symm)) t = some τ) :
    let R := Expr.restrict A φ x
    let j := Judgment.isType γ R l
    let k := Judgment.subType γ R A (.lam R (.var 0))
    let J := model (L := L) H large hints
    (Derivable L j ∧ J.Valid j ∧ Derivable L (j.substTerm Δ t) ∧ J.Valid (j.substTerm Δ t)) ∧
    (Derivable L k ∧ J.Valid k ∧ Derivable L (k.substTerm Δ t) ∧ J.Valid (k.substTerm Δ t)) ∧
    ∃ o : Output G, resolve H large hints γ G A φ x = some o ∧
      resolve H large hints (γ.retype Δ) F (A.substTerm γ.cubes t) φ (x.substTerm γ.cubes t) =
        some (o.reindex (F := F) τ) := by
  obtain ⟨b, v, read⟩ := rule.sound
  have sc : (φ :: γ.topes).all (Tope.checkScope γ.cubes) = true := b.checkedContext.topeScope
  rw [List.all_cons, Bool.and_eq_true] at sc
  have ok := src.checked (ctx := γ) rfl sc.2
  have raw := Derivable.restrictForm (a.erase ok rfl) b
  obtain ⟨ready, s⟩ := slotsOfTelescope (base := base) (γ := γ) src e ok
  obtain ⟨target, w⟩ := slotsOfTelescope (base := base) (γ := γ.retype Δ) dst f typed.target
  obtain ⟨hl, Y, ty, sm⟩ := a.compute (hμ := large) s
  have eq := Option.some.inj (ty.symm.trans ev)
  subst Y
  obtain ⟨c', h, source, _⟩ := placed (γ := γ) (φ := φ) src e
  have same := Option.some.inj (h.symm.trans hit)
  subst c'
  obtain ⟨d, next, last, _⟩ := placed (γ := γ.retype Δ) (φ := φ) dst f
  obtain ⟨q, sel, _⟩ := d.target
  have first := ((assign_iff (G := G)).mp assigned).2
  have m := first.moves s w codes
  have moved := a.natural (Ξ := γ.cubes) m ev
  have tr := tracks (G := G) (F := F) (γ := γ) (Δ := Δ) (root e).1 (root f).1 assigned
  have r := Option.some.inj ((selected (G := G) (γ := γ) (root e).1).symm.trans c.source)
  have r' := Option.some.inj
    ((selected (G := F) (γ := γ.retype Δ) (root f).1).symm.trans d.source)
  rw [r, r'] at tr
  rw [r'] at first
  obtain ⟨k, pb⟩ := Cut.square tr
  have guards := Cut.tracks tr pb pts sel
  obtain ⟨W, tw, dep, _⟩ := src.compute (hμ := large) (base γ.cubes (φ :: γ.topes))
  have wf := Option.some.inj (tw.symm.trans source)
  subst W
  have images := faceImages pb sel (dep.trans ready.2.2.symm) first
  have atFace := pullRead pb guards images read
  have l := sound hints raw ready hit source ev pts read hl sm
  have u := sound hints (raw.substTerm typed) target next last moved sel atFace hl (sm.reindex τ)
  refine ⟨⟨l.1.1, l.1.2, u.1⟩, ⟨l.2.1.1, l.2.1.2, u.2.1⟩,
    _, localRead hit source ev pts read, ?_⟩
  rw [c.output_reindex (d := d) pb]
  exact localRead next last moved sel atFace

end
end RzkBridge.Direct.Nested
