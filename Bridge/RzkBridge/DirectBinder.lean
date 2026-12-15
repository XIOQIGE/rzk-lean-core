import RzkBridge.DirectNested
import RzkBridge.DirectSoundness

/-!
# One computed restriction binder after the ordinary telescope

Reuse the interpretation of ordinary contexts. A final restriction binder
extends the telescope by the computed constrained table. On a named face,
the current guard admits a section back to the selected face telescope.
Only there can the chart return the pulled-back prescription. Variable
terms continue to use actual telescope lookup.
-/

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Binder
open Formation Substitution Shapes Restricted Restricted.Extension LocalBranches
noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} (H : OrdinalHierarchy μ L.height)
    (large : μ.IsInaccessible) (hints : Terms.Hints)
    {γ : Context} {G : Tel μ} {A x : Expr} {φ : Tope}
    {X : RealizedTable μ μ G.1} {c : Cut (atlas μ) γ G φ}
    {p : Horizontal.Points (γ.withFace φ) c.F.1}
    {v : Section (ordinalSplit μ) (X.reindex c.i)}

attribute [local instance] Cut.mono

theorem factors (c : Cut (atlas μ) γ G φ) (mem : φ ∈ γ.topes) :
    ∃ s, s ≫ c.i = 𝟙 G.1 := by
  have all : Horizontal.Names (c.points.pull (𝟙 G.1)) φ (𝟙 G.1) :=
    fun _ _ z => ⟨fun _ => c.points.ok z _ mem, fun _ => ⟨⟨z, rfl⟩⟩⟩
  obtain ⟨s, h⟩ := namedSquare c.names all
  exact ⟨s, h.w.trans (Category.comp_id _)⟩

def ops (c : Cut (atlas μ) γ G φ) (X : RealizedTable μ μ G.1)
    (v : Section (ordinalSplit μ) (X.reindex c.i)) (A x : Expr) :
    LocalOps (full c X v) :=
  let s := original c X v
  { s.ops H large hints A x with
    term T e :=
      if e = castVar A φ x then s.apply A x T (.lam (weak (.restrict A φ x)) (.var 0))
      else if e = weak x then
        if h : φ ∈ γ.topes then
          check T (pull (drop c X v ≫ (factors c h).choose) ⟨_, v⟩)
        else none
      else none }

def add (γ : Context) (A : Expr) (φ : Tope) (x : Expr) :
    Option (Σ G : Tel μ, LocalOps G) :=
  (telescope H large (base γ.cubes γ.topes) γ.types).bind fun G =>
  (faces H large γ G φ).bind fun c =>
  (evaluate H large γ.types G A).bind fun X =>
  ((atlas μ).points (γ.withFace φ) c.F).bind fun p =>
  (read c.F (X.reindex c.i) p (𝟙 c.F.1) x).map fun v =>
  ⟨_, ops H large hints c X v A x⟩

def program : Program μ := fun γ =>
  match γ.types with
  | (.id, .restrict A φ x) :: Δ => add H large hints (γ.retype Δ) A φ x
  | _ => none

def atContext (γ : Context) : PartialInterpretation (ordinary μ) L :=
  if ((Nested.model (L := L) H large hints).interpCtx γ).isSome then
    Nested.model H large hints
  else interpret L H (program H large hints)

def model : PartialInterpretation (ordinary μ) L :=
  { Nested.model (L := L) H large hints with
    interpCtx γ := (atContext (L := L) H large hints γ).interpCtx γ
    interpType γ := (atContext (L := L) H large hints γ).interpType γ
    interpOtherTerm γ := (atContext (L := L) H large hints γ).interpOtherTerm γ
    interpCoercion γ := (atContext (L := L) H large hints γ).interpCoercion γ }

variable {H large hints}

private theorem terms (γ : Context) (G : InterpretedContext (ordinary μ).toSplitComprehensionCat)
    (X : (ordinary μ).Ty G.1) (a : Expr) (v : Section (ordinary μ).toSplitComprehensionCat X) :
    (model (L := L) H large hints).TermDenotes γ G X a v ↔
      (atContext (L := L) H large hints γ).TermDenotes γ G X a v := by
  cases a <;> try rfl
  unfold atContext
  split <;> rfl

private theorem small (γ : Context) (i : Fin L.height)
    {B : (ordinary μ).Ctx} (X : (ordinary μ).Ty B) :
    (atContext (L := L) H large hints γ).universes.Small i X ↔
      (Nested.model (L := L) H large hints).universes.Small i X := by
  unfold atContext
  by_cases h : ((Nested.model (L := L) H large hints).interpCtx γ).isSome = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    rfl

theorem at_context (j : Judgment) :
    (model (L := L) H large hints).Valid j ↔
      (atContext (L := L) H large hints j.context).Valid j := by
  cases j <;> simp only [Judgment.context, PartialInterpretation.Valid, terms, small]
  all_goals simp only [PartialInterpretation.ContextReady, model]

theorem preserve {j : Judgment} (h : (Nested.model (L := L) H large hints).Valid j) :
    (model (L := L) H large hints).Valid j := by
  have ok : ((Nested.model (L := L) H large hints).interpCtx j.context).isSome := by
    cases j <;> obtain ⟨G, a, _⟩ := h
    · exact Option.isSome_of_eq_some a
    all_goals exact Option.isSome_of_eq_some a.1
  rwa [at_context, atContext, ite_eq_left ok]

private theorem missing :
    (Nested.model (L := L) H large hints).interpCtx (extended γ A φ x) = none := by
  change (telescope H large (base γ.cubes γ.topes) γ.types).bind
    (fun G => (evaluate H large γ.types G (.restrict A φ x)).map (push G)) = none
  cases telescope H large (base γ.cubes γ.topes) γ.types <;> rfl

theorem onBinder {j : Judgment} (eq : j.context = extended γ A φ x)
    (h : (interpret L H (program H large hints)).Valid j) :
    (model (L := L) H large hints).Valid j := by
  have miss : (Nested.model (L := L) H large hints).interpCtx j.context = none :=
    eq.symm ▸ missing
  rw [at_context, atContext, miss]
  exact h

theorem selected
    (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (dep : G.2.depth = γ.types.length)
    (hit : faces H large γ G φ = some c)
    (ev : evaluate H large γ.types G A = some X)
    (pts : (atlas μ).points (γ.withFace φ) c.F = some p)
    (r : read c.F (X.reindex c.i) p (𝟙 c.F.1) x = some v)
    (ok : CheckedContext L (extended γ A φ x)) :
    Selected L (program H large hints) (extended γ A φ x) (ops H large hints c X v A x) := by
  refine ⟨?_, ok, congrArg Nat.succ dep⟩
  change add H large hints γ A φ x = _
  rw [add, e, Option.bind_some, hit, Option.bind_some, ev, Option.bind_some,
    pts, Option.bind_some, r, Option.map_some]

private theorem cast :
    (ops H large hints c X v A x).term (original c X v).ambient (castVar A φ x) =
      some ((ordinalComprehension μ).reindex (𝟙 _) (value c X v)) := by
  have h := (original c X v).read_cast (H := H) (hμ := large) (hints := hints) A x
  rw [Chart.term, ite_eq_left rfl] at h
  simp only [ops]
  exact h

theorem premises
    (sel : Selected L (program H large hints) (extended γ A φ x) (ops H large hints c X v A x)) :
    let J := model (L := L) H large hints
    let δ := extended γ A φ x
    let R := weak (.restrict A φ x)
    J.Valid (.hasType δ (.var 0) R) ∧
      J.Valid (.subType δ R (weak A) (.lam R (.var 0))) ∧
      J.Valid (.hasType δ (castVar A φ x) (weak A)) := by
  let s := original c X v
  have t : (ops H large hints c X v A x).ty (weak (.restrict A φ x)) = some s.restricted := by
    change s.type A x _ = _
    rw [Chart.type, ite_eq_left rfl]
  refine ⟨onBinder (γ := γ) (A := A) (φ := φ) (x := x) rfl
      (sel.var _ t s.topSlot), onBinder (γ := γ) (A := A) (φ := φ) (x := x) rfl
      (sel.subtype s.forget t (s.read_type A x) ?_),
    onBinder (γ := γ) (A := A) (φ := φ) (x := x) rfl
      (sel.typed _ (s.read_type A x) (by trivial) cast)⟩
  change s.hom A x _ _ _ = _
  rw [Chart.hom, ite_eq_left rfl, checkHom_ok]
  rfl

private theorem not_cast : weak x ≠ castVar A φ x := by
  cases x <;> simp [weak, castVar, Expr.renameTerm]
  rename_i _ _ z
  cases z <;> simp [Expr.renameTerm]

theorem boundaryValue (mem : φ ∈ γ.topes) :
    (ops H large hints c X v A x).term (original c X v).ambient (weak x) =
      some ((ordinalComprehension μ).reindex (𝟙 _) (value c X v)) := by
  simp only [ops, ite_true, dite_eq_left mem]
  erw [ite_eq_right (not_cast (A := A) (φ := φ) (x := x))]
  have b := Tests.boundary c X v (𝟙 _) (drop c X v ≫ (factors c mem).choose)
    (by rw [Category.id_comp, Category.assoc, (factors c mem).choose_spec, Category.comp_id])
  erw [← b]
  exact check_ok _

private theorem atSlot {i : Nat}
    (h : read c.F (X.reindex c.i) p (𝟙 c.F.1) (.var i) = some v) :
    slot c.F i = some ⟨_, v⟩ := by
  rw [LocalBranches.read] at h
  obtain ⟨w, e, eq⟩ := Option.map_eq_some_iff.mp h
  have same : v = w := Subtype.ext ((congrArg Subtype.val eq).symm.trans (Category.id_comp w.val))
  subst w
  obtain ⟨⟨T, z⟩, hit, a⟩ := Option.bind_eq_some_iff.mp e
  unfold check at a
  split at a
  · rename_i eq
    change T = _ at eq
    subst T
    have same : z = v := Option.some.inj a
    subst z
    exact hit
  · cases a

theorem boundaryValid (mem : φ ∈ γ.topes) (sc : x.checkScope γ.cubes G.2.depth = true)
    (r : read c.F (X.reindex c.i) p (𝟙 c.F.1) x = some v)
    (sel : Selected L (program H large hints) (extended γ A φ x) (ops H large hints c X v A x)) :
    (model (L := L) H large hints).Valid
      (.convTerm (extended γ A φ x) (castVar A φ x) (weak x) (weak A)) := by
  apply onBinder (γ := γ) (A := A) (φ := φ) (x := x) rfl
  let s := original c X v
  let y := (ordinalComprehension μ).reindex s.f (value c X v)
  refine ⟨_, sel.ready, s.ambient, (sel.type (H := H) _).trans (s.read_type A x),
    y, sel.denotes y (by trivial) cast, ?_⟩
  by_cases n : NonVar (weak x)
  · exact sel.denotes y n (boundaryValue mem)
  cases x <;> try exact (n trivial).elim
  case var i =>
    have z : slot G i |>.isSome := by
      rw [slot_isSome]
      exact sc
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp z
    have u : pull c.i b = ⟨_, v⟩ := Option.some.inj ((c.slots e).symm.trans (atSlot r))
    let d := (factors c mem).choose
    have w : d ≫ c.i = 𝟙 G.1 := (factors c mem).choose_spec
    have h : slot (full c X v) (i + 1) = some (pull s.f ⟨_, value c X v⟩) := by
      rw [Tests.boundary c X v s.f (drop c X v ≫ d)
        (by change (𝟙 (full c X v).1) ≫ drop c X v = _; erw [Category.id_comp, Category.assoc, w, Category.comp_id])]
      unfold full
      erw [slot_succ, e, Option.map_some, ← u, ← pull_comp, Category.assoc, w, Category.comp_id]
      rfl
    change H.cumulativeValues.read (full c X v).2 (i + 1) =
      some (H.cumulativeValues.encode y)
    exact congrArg (Option.map (fun t : Entry μ (full c X v).1 =>
      H.cumulativeValues.encode t.2)) h

theorem soundFromRead {l : Level} (hints : Terms.Hints) (src : Telescope H γ.types)
    (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (a : Form H γ.types A l) (ev : evaluate H large γ.types G A = some X)
    (hit : faces H large γ G φ = some c)
    (pts : (atlas μ).points (γ.withFace φ) c.F = some p)
    (b : Derivable L (.hasType (γ.withFace φ) x A))
    (read : LocalBranches.read c.F (X.reindex c.i) p (𝟙 c.F.1) x = some v)
    (sc : (Expr.restrict A φ x).checkScope γ.cubes γ.types.length = true) :
    let J := model (L := L) H large hints
    let δ := extended γ A φ x
    let R := weak (.restrict A φ x)
    let j := Judgment.hasType δ (castVar A φ x) (weak A)
    let k := Judgment.convTerm (δ.withFace φ) (castVar A φ x) (weak x) (weak A)
    J.Valid (.hasType δ (.var 0) R) ∧ J.Valid (.subType δ R (weak A) (.lam R (.var 0))) ∧
      (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) ∧
      (Derivable L (.isType γ (.restrict A φ x) l) ∧ J.Valid (.isType γ (.restrict A φ x) l)) ∧
      ∃ v : Section (ordinalSplit μ) (X.reindex c.i),
        Nested.resolve H large hints γ G A φ x = some (c.output X v) ∧
        Nested.resolve H large hints (γ.withFace φ) c.F A φ x =
          some ((c.output X v).reindex (F := c.F) c.i) ∧
        J.ContextReady δ (full c X v) ∧ Tests.BoundaryLaw c X v := by
  have scopes : (φ :: γ.topes).all (Tope.checkScope γ.cubes) = true := b.checkedContext.topeScope
  rw [List.all_cons, Bool.and_eq_true] at scopes
  have ok := src.checked (ctx := γ) rfl scopes.2
  obtain ⟨left, right⟩ := Extension.erase (a.erase ok rfl) b scopes.1 sc
  obtain ⟨ready, s⟩ := slotsOfTelescope (base := base) (γ := γ) src e ok
  have sel := selected (hints := hints) e ready.2.2 hit ev pts read left.checkedContext
  have results := premises sel
  obtain ⟨c', h, f, _⟩ := placed (γ := γ) (φ := φ) src e
  have same := Option.some.inj (h.symm.trans hit)
  subst c'
  let δ := γ.withFace φ
  obtain ⟨target, w⟩ := slotsOfTelescope (base := base) (γ := δ) src f b.checkedContext
  have m := Moves.renaming c.slots s w (by intro _ _ u; exact u)
  have moved := a.natural (Ξ := γ.cubes) m ev
  simp only [id_eq, Expr.substTerm_id] at moved
  obtain ⟨d, h', _⟩ := placed (γ := δ) (φ := φ) src f
  obtain ⟨q, dst, rows⟩ := d.target
  have eq := Option.some.inj (d.source.symm.trans pts)
  have tracks : Tracks (G := c.F) (F := d.F) p q d.i := by
    rw [← eq]
    intro m n z ψ
    rw [rows z]
    rfl
  have mem : φ ∈ δ.topes := List.mem_cons_self
  obtain ⟨z, hz⟩ := factors d mem
  let _ : IsIso d.i := ⟨z, (cancel_mono d.i).mp (by simp [hz]), hz⟩
  have pb : IsPullback d.i d.i c.i c.i :=
    IsPullback.of_horiz_isIso_mono ⟨rfl⟩
  have next := Nested.pullRead (d := d) pb tracks (Images.rename d.slots) read
  simp only [id_eq, Expr.substTerm_id] at next
  have prescribed := selected (hints := hints) f target.2.2 h' moved dst next right.checkedContext
  have xsc : x.checkScope γ.cubes γ.types.length = true := by
    simp only [Expr.checkScope, Bool.and_eq_true] at sc
    exact sc.2
  have dep : c.F.2.depth = γ.types.length := target.2.2
  rw [← dep] at xsc
  have bd := boundaryValid (γ := δ) (φ := φ) mem xsc next prescribed
  obtain ⟨hl, Y, ty, sm⟩ := a.compute (hμ := large) s
  have eqY := Option.some.inj (ty.symm.trans ev)
  subst Y
  have raw := Derivable.restrictForm (a.erase ok rfl) b
  have baseRule := Nested.sound hints raw ready hit f ev pts read hl sm
  refine ⟨results.1, results.2.1, ⟨left, results.2.2⟩, ⟨right, bd⟩,
    ⟨raw, preserve baseRule.1.2⟩, v, Nested.localRead hit f ev pts read, ?_, ?_,
    Tests.boundary c X v⟩
  · obtain ⟨d', u, u', _⟩ := placed (γ := δ) (φ := φ) src f
    have eq' := Option.some.inj (u.symm.trans h')
    subst d'
    rw [c.output_reindex (d := d) pb]
    exact Nested.localRead h' u' moved dst next
  · refine ⟨?_, left.checkedContext, sel.depth⟩
    change (atContext (L := L) H large hints (extended γ A φ x)).interpCtx _ = _
    rw [atContext, missing]
    exact (sel.ready (H := H)).1

/-- Derive and interpret the actual cast of the newest variable and its
boundary equation. Identify the two computed restriction outputs across
the tope change. Every generalized test over the guard satisfies the
prescription without assuming an ambient global section. -/
theorem sound {l : Level} (hints : Terms.Hints) (src : Telescope H γ.types)
    (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
    (a : Form H γ.types A l) (ev : evaluate H large γ.types G A = some X)
    (hit : faces H large γ G φ = some c)
    (pts : (atlas μ).points (γ.withFace φ) c.F = some p)
    (rule : LocalBranches.Rule c.F (X.reindex c.i) p L A (𝟙 c.F.1) (γ.withFace φ) x)
    (sc : (Expr.restrict A φ x).checkScope γ.cubes γ.types.length = true) :
    let J := model (L := L) H large hints
    let δ := extended γ A φ x
    let R := weak (.restrict A φ x)
    let j := Judgment.hasType δ (castVar A φ x) (weak A)
    let k := Judgment.convTerm (δ.withFace φ) (castVar A φ x) (weak x) (weak A)
    J.Valid (.hasType δ (.var 0) R) ∧ J.Valid (.subType δ R (weak A) (.lam R (.var 0))) ∧
      (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) ∧
      (Derivable L (.isType γ (.restrict A φ x) l) ∧ J.Valid (.isType γ (.restrict A φ x) l)) ∧
      ∃ v : Section (ordinalSplit μ) (X.reindex c.i),
        Nested.resolve H large hints γ G A φ x = some (c.output X v) ∧
        Nested.resolve H large hints (γ.withFace φ) c.F A φ x =
          some ((c.output X v).reindex (F := c.F) c.i) ∧
        J.ContextReady δ (full c X v) ∧ Tests.BoundaryLaw c X v := by
  obtain ⟨b, v, read⟩ := rule.sound
  exact soundFromRead hints src e a ev hit pts b read sc

private theorem add_base {a : LocalOps G} (e : add H large hints γ A φ x = some ⟨G, a⟩) :
    G.2.baseObject = base γ.cubes γ.topes := by
  unfold add at e
  obtain ⟨F, f, k⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨c, _, k⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨X, _, k⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨p, _, k⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨v, _, eq⟩ := Option.map_eq_some_iff.mp k
  have root := (Shapes.root f).2
  exact (congrArg (fun z : Σ G : Tel μ, LocalOps G => z.1.2.baseObject) eq).symm.trans root

theorem based (e : (model (L := L) H large hints).interpCtx γ = some G) :
    G.2.baseObject = base γ.cubes γ.topes := by
  change (atContext (L := L) H large hints γ).interpCtx γ = _ at e
  unfold atContext at e
  split at e
  · exact (Shapes.root (H := H) (large := large) e).2
  · change (program H large hints γ).map Sigma.fst = some G at e
    obtain ⟨⟨F, a⟩, h, eq⟩ := Option.map_eq_some_iff.mp e
    change F = G at eq
    subst F
    unfold program at h
    split at h
    · have u := add_base h
      exact u
    · cases h

def realized (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible) (hints : Terms.Hints) :
    ShapeRealization (model (L := L) H large hints) horizontalInterval :=
  { Shapes.realization (L := L) H large with
    base_eq := fun h => based h.1 }

end
end RzkBridge.Direct.Binder
