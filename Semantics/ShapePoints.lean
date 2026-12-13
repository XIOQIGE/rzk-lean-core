import RzkCore.ShapePoints
import Semantics.ShapeProducts
import Semantics.CoreSoundness
import Semantics.SectionValues

/-!
# Evaluating a guarded product at locally equal arguments

The checked equation between cube arguments makes the maps to the
guarded context identical over the given faces. Consequently one
section of a guarded product gives identical evaluations there,
including when the display depends on the argument. The display and
section are inputs to the display theorem.

The separate presentation theorem below interprets the actual syntax
using one evaluation. It requires the comparison laws for that model.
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

namespace Semantics.Initial.Presentation

open RzkCore RzkCore.FullVerify.ShapePoints

variable {L : UniverseLimits} {D : Operations} {M : CCTTWithShapes}
  {I : PartialInterpretation M L} {E : Evaluation D L} {c : Comparison}

/-- Interpret the two actual applications in their native fibers. The
right section transports to the left one along every identification of
the interpreted fibers, including the checked conversion when present.
This uses a presentation of the same evaluation throughout. -/
theorem shapePoints (P : Presentation I E) (R : D.Laws L.height) (C : ProductComparison E)
    (ok : c.Valid L) :
    I.ContextReady c.ctx (P.ctx c.ctx) ∧
    ∃ A B, I.interpType c.ctx (P.ctx c.ctx) c.result = some A ∧
      I.interpType c.ctx (P.ctx c.ctx) (c.fiber.substCube (.single ok.right)) = some B ∧
      B = A ∧ ∃ a b,
        I.TermDenotes c.ctx (P.ctx c.ctx) A (.shapeApp c.fn c.left) a ∧
        I.TermDenotes c.ctx (P.ctx c.ctx) B (.shapeApp c.fn c.right) b ∧
        ∀ e : B = A, b.transport e = a := by
  have left : E.Typed c.ctx (.shapeApp c.fn c.left) c.result := E.fundamental R C ok.typed.1
  have right : E.Typed c.ctx (.shapeApp c.fn c.right) (c.fiber.substCube (.single ok.right)) :=
    E.fundamental R C (.shapeApp ok.right ok.fn ok.onRight)
  have fibers : E.Same c.ctx (c.fiber.substCube (.single ok.right)) c.result := by
    rcases ok.atRight with same | ⟨_, _, conv⟩
    · rw [same]
      exact fun {_} _ => rfl
    · exact (E.fundamental R C conv).2
  have apps : E.Same c.ctx (.shapeApp c.fn c.left) (.shapeApp c.fn c.right) :=
    fun {_} s => (C.shapeAppAt (A := c.fiber) (f := c.fn) ok.left ok.right
      ok.onLeft ok.onRight ok.equal s).1
  obtain ⟨a, ha⟩ := P.realize (E.trace c.ctx (.shapeApp c.fn c.left))
    (E.trace c.ctx c.result) (fun ρ => left ρ.property)
  obtain ⟨b, hb⟩ := P.realize (E.trace c.ctx (.shapeApp c.fn c.right))
    (E.trace c.ctx (c.fiber.substCube (.single ok.right))) (fun ρ => right ρ.property)
  refine ⟨⟨P.context _ ok.checkedContext.checkScope, ok.checkedContext, P.depth _⟩,
    _, _, P.types _ _, P.types _ _, congrArg (P.ty c.ctx) fibers.trace_eq,
    a, b, P.other _ a (by intro i h; cases h) ha, P.other _ b (by intro i h; cases h) hb, ?_⟩
  intro e
  apply I.values.faithful
  rw [I.values.encode_transport, hb, ha, apps.trace_eq]

end Semantics.Initial.Presentation
