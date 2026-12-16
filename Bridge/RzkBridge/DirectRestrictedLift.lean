import RzkBridge.DirectOrdinaryImages
import RzkBridge.DirectRestrictionIntro

/-!
# Lifting an ordinary substitution through a computed restriction

The final binder uses the restriction output of the ordinary substitution
action, including its forgetful morphism. The image grammar is the supported
ordinary fragment. The computed action retains the named shape context.
-/

open CategoryTheory Limits RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct.Restricted

open Formation Substitution

universe u
noncomputable section

variable {μ : Cardinal.{u}} {G F W : Tel μ}

private abbrev P := ordinalComprehension μ

/-- Apply explicit forgetting to the newest variable at a generalized
point of the extended telescope, and pair the result over the base. -/
def Output.testForget (o : Output G) {D : BisimplicialSet.{u}}
    (g : D ⟶ (push G o.restricted).1) : D ⟶ o.ambient.display.total :=
  let σ := g ≫ o.restricted.display.proj
  (P.pair σ o.ambient
    (P.mapSection (o.forget.reindex σ) (P.unpair σ o.restricted ⟨g, rfl⟩))).val

private theorem Output.testForget_eq (o : Output G) {D : BisimplicialSet.{u}}
    (g : D ⟶ (push G o.restricted).1) :
    o.testForget g = g ≫ o.forget.val := by
  unfold Output.testForget
  rw [RealizedTable.Hom.pair_mapSection_reindex]
  let σ := g ≫ o.restricted.display.proj
  let a : ArrowOver (ordinalSplit μ) σ o.restricted := ⟨g, rfl⟩
  exact congrArg (fun k : ArrowOver (ordinalSplit μ) σ o.restricted => k.val ≫ o.forget.val)
    (P.pair_unpair σ o.restricted a)

/-- The reindexed forgetful morphism preserves the actual value of
the newest variable along the lifted map, under any further test. -/
theorem Output.testForget_reindex (o : Output G) (τ : F.1 ⟶ G.1)
    {D : BisimplicialSet.{u}} (g : D ⟶ (push F (o.reindex τ).restricted).1) :
    (o.reindex τ).testForget g ≫ (P.square τ o.ambient).map =
      o.testForget (g ≫ (P.square τ o.restricted).map) := by
  rw [Output.testForget_eq, Output.testForget_eq]
  change (g ≫ (o.forget.reindex τ).val) ≫ (P.square τ o.ambient).map =
    (g ≫ (P.square τ o.restricted).map) ≫ o.forget.val
  exact (Category.assoc _ _ _).trans
    ((congrArg (g ≫ ·) (o.forget.reindex_comm τ)).trans (Category.assoc _ _ _).symm)

/-- Successive semantic base changes transport the whole output,
including its forgetful morphism. -/
theorem Output.reindex_comp (o : Output G) (τ : F.1 ⟶ G.1) (σ : W.1 ⟶ F.1) :
    o.reindex (τ := σ ≫ τ) = (o.reindex τ).reindex σ := by
  cases o with
  | mk R A f =>
    change (⟨_, _, f.reindex (σ ≫ τ)⟩ : Output W) = ⟨_, _, (f.reindex τ).reindex σ⟩
    rw [RealizedTable.Hom.reindex_comp]
    rfl

end
end RzkBridge.Direct.Restricted

namespace RzkBridge.Direct.RestrictedLift

open Formation Substitution Restricted Shapes

noncomputable section

variable {μ : Cardinal.{0}} {L : UniverseLimits} {H : OrdinalHierarchy μ L.height}
    {large : μ.IsInaccessible} {hints : Terms.Hints} {γ : Context} {Δ : TyCtx}
    {t : TermSubst} {φ : Tope} {A x : Expr} {l : Level}

private theorem prescriptionScope
    (p : Prescription H large hints (atlas μ) base (γ.withFace φ) A x) :
    x.checkScope γ.cubes γ.types.length = true := by
  cases p with
  | term d => exact d.scope
  | @paste ψ θ b c k d _ =>
    have hx : b.checkScope γ.cubes γ.types.length = true := d.left.scope
    have hy : c.checkScope γ.cubes γ.types.length = true := d.right.scope
    have hφ : ψ.checkScope γ.cubes = true := d.scopeLeft
    have hψ : θ.checkScope γ.cubes = true := d.scopeRight
    simp only [Expr.checkScope, hx, hy, hφ, hψ, Bool.and_self]

/-- Compute the ordinary map and both restriction outputs. Lift the
checked substitution by preserving the newest variable and weakening
the earlier images. The earlier code slots weaken along the display
projection. The images compute in any further slot- and code-preserving
renaming, and forgetting commutes under arbitrary semantic tests. -/
theorem ofImages
    (r : Rule H large hints (faces H large) base γ A φ x l)
    (dst : Telescope H Δ) (h : OrdinaryImages.Fits H hints γ.cubes γ.types Δ t)
    (labels : Labels hints hints (γ.withFace φ) Δ t x) :
    let R := Expr.restrict A φ x
    let R' := R.substTerm γ.cubes t
    let target := (Modality.id, R') :: Δ
    CheckedTermSubst L (γ.withTerm R) target t.lift ∧
    ∃ (G F : Tel μ) (τ : F.1 ⟶ G.1) (o : Output G)
      (e : telescope H large (base γ.cubes γ.topes) γ.types = some G)
      (f : telescope H large (base γ.cubes γ.topes) Δ = some F),
      τ ≫ dropTo G (root e).1 = dropTo F (root f).1 ∧
      build H large hints (faces H large) base γ G A φ x = some o ∧
      build H large hints (faces H large) base (γ.retype Δ) F (A.substTerm γ.cubes t)
        φ (x.substTerm γ.cubes t) = some (o.reindex τ) ∧
      let o' := o.reindex (F := F) τ
      let k := ((ordinalComprehension μ).square τ o.restricted).map
      IsPullback k o'.restricted.display.proj o.restricted.display.proj τ ∧
      Slots L H target (push F o'.restricted) ∧
      Terms.Images H large hints (push G o.restricted) (push F o'.restricted) target t.lift k ∧
      ∀ {D : BisimplicialSet.{0}} (g : D ⟶ (push F o'.restricted).1),
        o'.testForget g ≫ ((ordinalComprehension μ).square τ o.ambient).map =
          o.testForget (g ≫ k) := by
  obtain ⟨G, F, σ, p, q, e, f, proj, pr, over, moves, images⟩ :=
    h.over (large := large) r.tel dst (𝟙 (base γ.cubes γ.topes))
  obtain ⟨_, rfl⟩ := projects proj
  obtain ⟨_, rfl⟩ := projects pr
  rw [Category.comp_id] at over
  obtain ⟨o, source, target⟩ := Shapes.action r dst e f over moves images labels
  have typed := h.checked r.tel (dst.checked rfl r.scope)
  have formed := (r.compute e).1.substTerm typed
  have sc : (Expr.restrict A φ x).checkScope γ.cubes γ.types.length = true := by
    simp only [Expr.checkScope, r.form.scope, r.guard, prescriptionScope r.prescribed, Bool.and_self]
  refine ⟨typed.liftTerm formed sc, G, F, σ, o, e, f, over, source, target, ?_, ?_, ?_, ?_⟩
  · exact o.restricted.display_reindex σ
  · intro i k eq
    cases i with
    | zero => cases eq
    | succ i =>
      obtain ⟨a⟩ := moves.dst (k := i) eq
      exact ⟨a.weaken _⟩
  · exact images.lift o.restricted _
  · exact o.testForget_reindex σ

variable {b : Expr}

private abbrev P := ordinalComprehension μ

/-- An ordinary prefix assignment and a checked image of its newest restricted binder.
The output keeps both the selected table and its explicit forgetting morphism. -/
structure PrefixAssignment (H : OrdinalHierarchy μ L.height) (large : μ.IsInaccessible)
    (hints : Terms.Hints) (γ : Context) (Δ : TyCtx) (t : TermSubst) (A : Expr) (φ : Tope)
    (x b : Expr) where
  source : Tel μ
  target : Tel μ
  sourceRead : telescope H large (base γ.cubes γ.topes) γ.types = some source
  targetRead : telescope H large (base γ.cubes γ.topes) Δ = some target
  prefixMap : target.1 ⟶ source.1
  over : prefixMap ≫ dropTo source (root sourceRead).1 = dropTo target (root targetRead).1
  output : Output source
  sourceBuild : build H large hints (faces H large) base γ source A φ x = some output
  targetBuild : build H large hints (faces H large) base (γ.retype Δ) target
    (A.substTerm γ.cubes t) φ (x.substTerm γ.cubes t) = some (output.reindex prefixMap)
  images : Terms.Images H large hints source target Δ t prefixMap
  slots : Slots L H Δ target
  ambient : Section (ordinalSplit μ) (output.reindex prefixMap).ambient
  ambientRead : Terms.run H large hints Δ target b = some ⟨_, ambient⟩
  leaf : (output.reindex prefixMap).Leaf ambient
  checked : CheckedTermSubst L (γ.withTerm (.restrict A φ x)) Δ (Substitution.cons b t)

namespace PrefixAssignment

variable (a : PrefixAssignment H large hints γ Δ t A φ x b)

/-- Pair the prefix map with the section of its pulled-back restriction display. -/
def map : a.target.1 ⟶ (push a.source a.output.restricted).1 :=
  (P.pair a.prefixMap a.output.restricted a.leaf.val).val

theorem map_over : a.map ≫ a.output.restricted.display.proj = a.prefixMap :=
  (P.pair a.prefixMap a.output.restricted a.leaf.val).property

/-- Pulling the head back along a further test and pairing it over the
composite prefix gives the same assignment as precomposition. -/
theorem map_reindex {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) :
    g ≫ a.map = (P.pair (g ≫ a.prefixMap) a.output.restricted
      ((P.reindex g a.leaf.val).transport (a.output.restricted.reindex_comp a.prefixMap g).symm)).val :=
  P.pair_precomp a.prefixMap g a.output.restricted a.leaf.val

theorem read_head {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) :
    pull (g ≫ a.map) (top a.output.restricted) = pull g ⟨_, a.leaf.val⟩ := by
  rw [pull_comp]
  exact congrArg (pull g) (top_pair a.prefixMap a.output.restricted a.leaf.val)

theorem read_tail {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) (i : Nat)
    {z : Entry μ a.source.1} (hit : slot a.source i = some z) :
    (slot (push a.source a.output.restricted) (i+1)).map (pull (g ≫ a.map)) =
      (Terms.run H large hints Δ a.target (t i)).map (pull g) := by
  rw [slot_succ, hit, a.images.here a.slots hit]
  simp only [Option.map_some]
  rw [← pull_comp, Category.assoc, a.map_over, pull_comp]

/-- On any generalized test the assigned head forgets to the evaluated ambient term. -/
theorem forget {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) :
    P.mapSection ((a.output.reindex a.prefixMap).forget.reindex g)
      (P.reindex g a.leaf.val) = P.reindex g a.ambient :=
  ((a.output.reindex a.prefixMap).forget.mapSection_reindex g a.leaf.val).symm.trans
    (congrArg (P.reindex g) a.leaf.property)

/-- The existing explicit cast on a generalized test of the extended telescope
computes the ambient head of the checked assignment. -/
theorem testForget_map {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) :
    a.output.testForget (g ≫ a.map) = g ≫ (P.pair a.prefixMap a.output.ambient a.ambient).val := by
  rw [Output.testForget_eq, Category.assoc]
  have eq : a.map ≫ a.output.forget.val = (P.pair a.prefixMap a.output.ambient a.ambient).val := by
    exact (a.output.forget.pair_mapSection_reindex a.prefixMap a.leaf.val).symm.trans
      (congrArg (fun s => (P.pair a.prefixMap a.output.ambient s).val) a.leaf.property)
  rw [eq]

/-- On any test factoring through the source guard, the ambient head reads
the selected prescription. The source cut comes from the restriction rule. -/
theorem testBoundary (r : Rule H large hints (faces H large) base γ A φ x l) :
    ∃ (c : Cut (atlas μ) γ a.source φ) (X : RealizedTable μ μ a.source.1)
      (v : Section (ordinalSplit μ) (X.reindex c.i)),
      faces H large γ a.source φ = some c ∧
      ∀ {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) (j : D ⟶ c.F.1),
        g ≫ a.prefixMap = j ≫ c.i → pull g ⟨_, a.ambient⟩ = pull j ⟨_, v⟩ := by
  obtain ⟨_, c, X, v, _, hit, _, _, build, _, _, _, _⟩ := r.compute a.sourceRead
  have selected : a.output = c.output X v := Option.some.inj (a.sourceBuild.symm.trans build)
  have onTest (o : Output a.source) (s : Section (ordinalSplit μ) (o.reindex a.prefixMap).ambient)
      (z : (o.reindex a.prefixMap).Leaf s) (eq : o = c.output X v)
      {D : BisimplicialSet.{0}} (g : D ⟶ a.target.1) (j : D ⟶ c.F.1)
      (over : g ≫ a.prefixMap = j ≫ c.i) : pull g ⟨_, s⟩ = pull j ⟨_, v⟩ := by
    subst o
    have head := (Tests.arguments c X v a.prefixMap z.val).trans
      (congrArg (fun w => (⟨X.reindex a.prefixMap, w⟩ : Entry μ a.target.1)) z.property)
    exact (congrArg (pull g) head).symm.trans (Tests.tested c X v a.prefixMap z.val g j over)
  exact ⟨c, X, v, hit, fun g j over => onTest a.output a.ambient a.leaf selected g j over⟩

end PrefixAssignment

private theorem comparisonReads {δ : Context} {F : Tel μ} {y z B : Expr}
    (tel : Telescope H δ.types) (scope : δ.topes.all (Tope.checkScope δ.cubes) = true)
    (e : telescope H large (base δ.cubes δ.topes) δ.types = some F)
    (comp : Terms.Comparison H hints δ.cubes δ.types y z B) :
    Derivable L (.termEq δ y z B) ∧ ∃ v : Entry μ F.1,
      Terms.Computes H large hints δ.types F y B v ∧
      Terms.Computes H large hints δ.types F z B v := by
  let world : World μ L := ⟨H, large, hints, atlas μ, faces H large, base, fun _ => none⟩
  have eqs := Tests.comparisons (W := world) tel scope comp
  obtain ⟨G, _, _, _, _, g, _, _, _, _, v, hv, hz, _, _⟩ :=
    eqs.tests (Tests.contexts tel) (𝟙 (base δ.cubes δ.topes))
  have same : G = F := Option.some.inj (g.symm.trans e)
  subst G
  exact ⟨(comp.sound (base := base) (hμ := large) tel rfl rfl scope).1, v, hv, hz⟩

private theorem checkedCons (prior : CheckedTermSubst L γ Δ t)
    (head : Derivable L (.hasType (γ.retype Δ) b ((Expr.restrict A φ x).substTerm γ.cubes t)))
    (scope : b.checkScope γ.cubes Δ.length = true) :
    CheckedTermSubst L (γ.withTerm (.restrict A φ x)) Δ (Substitution.cons b t) where
  target := prior.target
  scopeProof := by
    intro i bound
    cases i with
    | zero => exact scope
    | succ i => exact prior.scopeProof (Nat.lt_of_succ_lt_succ bound)
  imageTyping := by
    intro i B hit
    cases i with
    | zero =>
      have same : Expr.restrict A φ x = B := by simpa [Context.withTerm] using hit
      subst B
      rw [Expr.substTerm_renameTerm]
      exact head
    | succ i =>
      have indices : (fun j => Substitution.cons b t (j + ((i + 1) + 1))) =
          (fun j => t (j + (i + 1))) := by funext j; rfl
      rw [Expr.substTerm_renameTerm, indices]
      change Derivable L (.hasType (γ.retype Δ) (t i)
        (B.substTerm γ.cubes (fun j => t (j + (i + 1)))))
      simpa only [Expr.substTerm_renameTerm] using prior.imageTyping i B hit

private theorem boundaryRead {δ : Context} {F : Tel μ} {Y : RealizedTable μ μ F.1}
    {s : Section (ordinalSplit μ) Y} {y : Expr}
    (read : Terms.run H large hints δ.types F y = some ⟨Y, s⟩) :
    boundary H large hints (atlas μ) δ F Y y = some s := by
  have w := Horizontal.branch_ok (ctx := δ) read
  cases y <;> try exact w
  case recOr => cases read

private def leafOfEq {F : Tel μ} {o o' : Output F} (e : o = o')
    {s : Section (ordinalSplit μ) o.ambient}
    (z : o'.Leaf (s.transport (congrArg Output.ambient e))) : o.Leaf s := by
  cases e
  exact z

/-- A checked component at a restricted type extends any supported ordinary prefix.
The head is evaluated in the ambient display, and typed comparison on the selected
face constructs its unique leaf of the actual restriction output. -/
theorem assignCons
    (r : Rule H large hints (faces H large) base γ A φ x l)
    (dst : Telescope H Δ) (fit : OrdinaryImages.Fits H hints γ.cubes γ.types Δ t)
    (labels : Labels hints hints (γ.withFace φ) Δ t x)
    (head : Terms.Typing H hints γ.cubes Δ b (A.substTerm γ.cubes t))
    (comparison : Terms.Comparison H hints γ.cubes Δ b (x.substTerm γ.cubes t)
      (A.substTerm γ.cubes t)) :
    Nonempty (PrefixAssignment H large hints γ Δ t A φ x b) := by
  obtain ⟨G, F, σ, p, q, e, f, proj, pr, over, moves, images⟩ :=
    fit.over (large := large) r.tel dst (𝟙 (base γ.cubes γ.topes))
  obtain ⟨_, rfl⟩ := projects proj
  obtain ⟨_, rfl⟩ := projects pr
  rw [Category.comp_id] at over
  obtain ⟨o, source, target⟩ := Shapes.action r dst e f over moves images labels
  obtain ⟨_, c, X, v, _, _, ty, _, source', _, _, _, _⟩ := r.compute e
  have same := Option.some.inj (source.symm.trans source')
  subst o
  let δ := γ.retype Δ
  let B := A.substTerm γ.cubes t
  let y := x.substTerm γ.cubes t
  let Y := X.reindex σ
  have moved : evaluate H large Δ F B = some Y := r.form.natural moves ty
  obtain ⟨d, hit, env, _⟩ := placed (γ := δ) (φ := φ) dst f
  obtain ⟨F', f', _, _, vars⟩ := dst.compute (hμ := large) (base γ.cubes γ.topes)
  have same := Option.some.inj (f'.symm.trans f)
  subst F'
  obtain ⟨_, eval⟩ := head.compute moves.dst vars
  obtain ⟨s, hs⟩ := eval.atType moved
  have faceScope : (δ.withFace φ).topes.all (Tope.checkScope δ.cubes) = true := by
    change (φ :: γ.topes).all (Tope.checkScope γ.cubes) = true
    simp [r.guard, r.scope]
  obtain ⟨Q, q, _, slots, _⟩ := dst.compute (hμ := large) (base γ.cubes (φ :: γ.topes))
  have same := Option.some.inj (q.symm.trans env)
  subst Q
  have rename := Moves.renaming d.slots moves.dst slots (fun _ _ h => h)
  have atFace : Terms.run H large hints Δ d.F b = some ⟨Y.reindex d.i, P.reindex d.i s⟩ := by
    change Terms.run H large hints Δ d.F b = some (pull d.i ⟨Y, s⟩)
    have pullHead := head.action vars rename (Terms.Images.renaming d.slots)
      (Terms.Aligned.refl _ _ _ _) hs
    simpa only [id_eq, Expr.substTerm_id] using pullHead
  obtain ⟨eq, z, left, right⟩ := comparisonReads (δ := δ.withFace φ) dst faceScope env comparison
  have same := Option.some.inj (left.term.symm.trans atFace)
  subst z
  have border := boundaryRead right.term
  have computed := built (base := base) hit moved env border
  have outputEq := Option.some.inj (target.symm.trans computed)
  have leaf : ((c.output X v).reindex σ).Leaf s := by
    apply leafOfEq outputEq
    exact d.introduce (X := Y) (v := P.reindex d.i s) rfl
  have checked := fit.checked r.tel (dst.checked rfl r.scope)
  have formed := (r.compute e).1.substTerm checked
  have typed := Derivable.restrictIntroEq formed (head.erase checked.target rfl rfl) eq
  exact ⟨{
    source := G, target := F, sourceRead := e, targetRead := f
    prefixMap := σ, over := over
    output := c.output X v, sourceBuild := source, targetBuild := target
    images := images, slots := moves.dst
    ambient := s, ambientRead := hs, leaf := leaf
    checked := checkedCons checked typed head.scope }⟩

end
end RzkBridge.Direct.RestrictedLift
