import RzkCore.ShapePoints
import Semantics.ShapeProducts

/-!
# Evaluating a guarded product at locally equal arguments

The checked equation between cube arguments makes the maps to the
guarded context identical over the given faces. Consequently one
section of a guarded product gives identical evaluations there,
including when the display depends on the argument. The display and
section are inputs to the equality theorem.
-/

namespace Semantics.RestrictionModel

open RzkCore RzkCore.FullVerify.ShapePoints ShapeContexts

universe u

variable {L : UniverseLimits} {c : Comparison} (ok : c.Valid L)
    (D : DirectedInterval.{u}) {X : BisimplicialSet.{u}}
    (ρ : BisimplicialHom X (topeContext D (Ξ := c.ctx.cubes) c.ctx.topes).domain)

theorem guardedTerm_eq :
    guardedTerm D ok.scope ok.left ok.onLeft ρ = guardedTerm D ok.scope ok.right ok.onRight ρ := by
  apply BisimplicialHom.ext
  intro p q x
  apply Subtype.ext
  change reindex D (CubeSubst.single ok.left) (ρ.app p q x).1 =
    reindex D (CubeSubst.single ok.right) (ρ.app p q x).1
  apply Subtype.ext
  funext i
  cases i with
  | zero => exact entails_sound D ok.equal (ρ.app p q x).1 (ρ.app p q x).2
  | succ i => rfl

private theorem applyAt_congr {Γ : BisimplicialSet.{u}} {J : Display Γ} {B : Display J.total}
    {σ : BisimplicialHom X Γ} (laws : Γ.IsDiagram) (xlaws : X.IsDiagram)
    (b : DisplaySection (shapeProduct laws J B) σ) {l r : BisimplicialHom X J.total}
    (hl : ∀ p q x, J.proj.app p q (l.app p q x) = σ.app p q x)
    (hr : ∀ p q x, J.proj.app p q (r.app p q x) = σ.app p q x) (eq : l = r) :
    (ShapeProduct.applyAt laws xlaws b l hl).lift = (ShapeProduct.applyAt laws xlaws b r hr).lift := by
  cases eq
  rfl

/-- Compare the lifts to the total space of the supplied dependent display.
Their base maps agree by `guardedTerm_eq`. -/
theorem shapePoints_applyAt (xlaws : X.IsDiagram)
    {A : Display (guardedCube D c.ctx.cubes c.cube c.guard).total}
    (b : DisplaySection (shapeProduct (cubeDiagram_laws D c.ctx.cubes)
      (guardedCube D c.ctx.cubes c.cube c.guard) A)
      ((topeContext D c.ctx.topes).inclusion.comp ρ)) :
    (ShapeProduct.applyAt (cubeDiagram_laws D c.ctx.cubes) xlaws b
      (guardedTerm D ok.scope ok.left ok.onLeft ρ)
      (guardedTerm_over D ok.scope ok.left ok.onLeft ρ)).lift =
    (ShapeProduct.applyAt (cubeDiagram_laws D c.ctx.cubes) xlaws b
      (guardedTerm D ok.scope ok.right ok.onRight ρ)
      (guardedTerm_over D ok.scope ok.right ok.onRight ρ)).lift :=
  applyAt_congr _ _ b _ _ (guardedTerm_eq ok D ρ)

end Semantics.RestrictionModel
