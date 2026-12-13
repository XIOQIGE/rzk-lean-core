import RzkCore.FullVerify

/-!
# Fixed universe guards of ordinary replay plans

The local shape and path declarations each check that their classifier at
level one fits the current bounds. Successful planning already enforces
this requirement before replay checks any premises.
-/

namespace RzkCore.FullVerify.LevelTrace

private theorem shapeDeclaration_guard {L : UniverseLimits} {env : PointData.Environment L}
    {Γ : Context} {J : Cube} {φ : Tope}
    (ok : RealizedShape.checkDeclaration env Γ J φ = true) : L.Allows (.succ .zero) := by
  simp only [RealizedShape.checkDeclaration, RealizedShape.check, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  exact ⟨trivial, ok.1.1⟩

theorem shapePoint_guard {L : UniverseLimits} {prior : List CheckedDeclaration} {Γ : Context}
    {plan : ConversionPlan L} {q : ShapeStep}
    (ok : Rule.planAt L prior Γ (.shapePoint q) = some plan) : L.Allows (.succ .zero) := by
  simp only [Rule.planAt, ShapeStep.plan] at ok
  split at ok
  next decl => exact shapeDeclaration_guard decl
  next => contradiction

theorem shapeMatch_guard {L : UniverseLimits} {prior : List CheckedDeclaration} {Γ : Context}
    {plan : ConversionPlan L} {q : ShapeMatch} {compute : Bool}
    (ok : Rule.planAt L prior Γ (.shapeMatch q compute) = some plan) : L.Allows (.succ .zero) := by
  simp only [Rule.planAt, ShapeMatch.plan, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, _, _, ok⟩ := ok
  split at ok
  · split at ok
    next decl => exact shapeDeclaration_guard decl
    next => contradiction
  · contradiction

theorem pathLaw_guard {L : UniverseLimits} {prior : List CheckedDeclaration} {Γ : Context}
    {plan : ConversionPlan L} {q : PathStep}
    (ok : Rule.planAt L prior Γ (.pathLaw q) = some plan) : L.Allows (.succ .zero) := by
  simp only [Rule.planAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨ready, _, _⟩ := ok
  exact ready.down.declaration.levels.2

end RzkCore.FullVerify.LevelTrace
