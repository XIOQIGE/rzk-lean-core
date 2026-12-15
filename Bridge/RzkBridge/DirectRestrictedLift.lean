import RzkBridge.DirectOrdinaryImages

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

end
end RzkBridge.Direct.RestrictedLift
