import RzkCore.FullVerify

/-!
# Application at equal cube points

For one function at a fixed guarded product, check both arguments and
their equality under the local faces. Each application has an ordinary
typing derivation. If its fiber differs from the first, the second
application requires invariant transport to the first fiber.

Historical reference examples use the `UniverseCubeT` unification branch
and `App` at Rzk fbd8b267 and 575d5954. The supported judgments here are
ordinary application typing, local tope entailment and guarded
application congruence in the left fiber.
`Semantics.ShapePoints` gives equality of evaluations in the guarded
display model.
-/

namespace RzkCore.FullVerify.ShapePoints

/-- One resolved function and two applications in the same context.
The function and optional fiber conversion proofs use local judgments
with an empty declaration history. -/
structure Comparison where
  ctx : Context
  cube : Cube
  guard : Tope
  fiber : Expr
  fn : Expr
  proof : Proof
  left : CubeTerm
  right : CubeTerm
  onLeft : TopeCert
  onRight : TopeCert
  equal : TopeCert
  result : Expr
  conversion : Option (Level × Proof) := none

namespace Comparison

variable {L : UniverseLimits} {c : Comparison}

def functionType (c : Comparison) := Expr.shapePi c.cube c.guard c.fiber

/-- The kernel term equality sought for a guarded comparison, in the left fiber. -/
def termEqJudgment (c : Comparison) : Judgment :=
  .termEq c.ctx (.shapeApp c.fn c.left) (.shapeApp c.fn c.right) c.result

private def checkFiber (L : UniverseLimits) (c : Comparison) (right : Expr) : Bool :=
  match c.conversion with
  | none => decide (right = c.result)
  | some (level, proof) =>
    c.result.transportTarget &&
      (checker L).verify (.typeEq c.ctx right c.result level) proof

/-- Check the application premises and their common fiber before the local
point equation. -/
def verify (L : UniverseLimits) (c : Comparison) : Bool :=
  if hl : checkCubeTyping c.ctx.cubes c.left c.cube then
    if hr : checkCubeTyping c.ctx.cubes c.right c.cube then
      let σ := CubeSubst.single (checkCubeTyping_sound hl)
      let τ := CubeSubst.single (checkCubeTyping_sound hr)
      c.guard.checkScope (c.cube :: c.ctx.cubes) &&
      (checker L).verify (.hasType c.ctx c.fn c.functionType) c.proof &&
      verifyTopeCert c.ctx.cubes c.ctx.topes c.onLeft (c.guard.subst σ) &&
      verifyTopeCert c.ctx.cubes c.ctx.topes c.onRight (c.guard.subst τ) &&
      decide (c.result = c.fiber.substCube σ) &&
      checkFiber L c (c.fiber.substCube τ) &&
      verifyTopeCert c.ctx.cubes c.ctx.topes c.equal (.eq c.left c.right)
    else false
  else false

/-- A comparison in the left fiber. Both guards and the point
equation hold in the same context as the function typing. -/
structure Valid (L : UniverseLimits) (c : Comparison) : Prop where
  scope : c.guard.checkScope (c.cube :: c.ctx.cubes)
  fn : Derivable L (.hasType c.ctx c.fn c.functionType)
  left : CubeTyping c.ctx.cubes c.left c.cube
  right : CubeTyping c.ctx.cubes c.right c.cube
  onLeft : TopeEntails c.ctx.cubes c.ctx.topes (c.guard.subst (CubeSubst.single left))
  onRight : TopeEntails c.ctx.cubes c.ctx.topes (c.guard.subst (CubeSubst.single right))
  equal : TopeEntails c.ctx.cubes c.ctx.topes (.eq c.left c.right)
  atLeft : c.result = c.fiber.substCube (CubeSubst.single left)
  atRight : c.fiber.substCube (CubeSubst.single right) = c.result ∨
    c.result.transportTarget = true ∧ ∃ l,
      Derivable L (.typeEq c.ctx (c.fiber.substCube (CubeSubst.single right)) c.result l)

theorem verify_sound (ok : verify L c) : Valid L c := by
  unfold verify at ok
  split at ok
  · rename_i hl
    split at ok
    · rename_i hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨scope, fn⟩, left⟩, right⟩, result⟩, fibers⟩, eq⟩ := ok
      refine ⟨scope, (checker L).sound fn, checkCubeTyping_sound hl, checkCubeTyping_sound hr,
        verifyTopeCert_sound left, verifyTopeCert_sound right, verifyTopeCert_sound eq, result, ?_⟩
      unfold checkFiber at fibers
      split at fibers
      · exact .inl (of_decide_eq_true fibers)
      · simp only [Bool.and_eq_true] at fibers
        exact .inr ⟨fibers.1, _, (checker L).sound fibers.2⟩
    · contradiction
  · contradiction

theorem Valid.typed (ok : Valid L c) :
    Derivable L (.hasType c.ctx (.shapeApp c.fn c.left) c.result) ∧
    Derivable L (.hasType c.ctx (.shapeApp c.fn c.right) c.result) := by
  constructor
  · rw [ok.atLeft]
    exact .shapeApp ok.left ok.fn ok.onLeft
  · have right := Derivable.shapeApp ok.right ok.fn ok.onRight
    rcases ok.atRight with h | ⟨target, _, eq⟩
    · rwa [h] at right
    · exact .transport right eq target

theorem Valid.checkedContext (ok : Valid L c) : CheckedContext L c.ctx :=
  ok.fn.checkedContext

/-- Instantiate the guarded context at the left argument. -/
def Valid.leftMap (ok : Valid L c) : ShapeContextMap c.ctx (c.ctx.withCubeGuard c.cube c.guard) :=
  ShapeContextMap.instantiate ok.left ok.checkedContext.topeScope ok.onLeft

/-- Instantiate the guarded context at the right argument. -/
def Valid.rightMap (ok : Valid L c) : ShapeContextMap c.ctx (c.ctx.withCubeGuard c.cube c.guard) :=
  ShapeContextMap.instantiate ok.right ok.checkedContext.topeScope ok.onRight

/-- The existing function congruence rule applies when both arguments are the same raw cube term. -/
theorem Valid.termEq_of_samePoint (ok : Valid L c) (same : c.left = c.right) :
    Derivable L c.termEqJudgment := by
  unfold termEqJudgment
  rw [← same, ok.atLeft]
  exact .shapeAppCongr ok.left ok.fn.termEqRefl ok.onLeft

/-- The certified local point equation compares the two applications
without changing their syntax. Only a moving fiber needs transport. -/
theorem Valid.termEq (ok : Valid L c) : Derivable L c.termEqJudgment := by
  unfold termEqJudgment
  have fibers := ok.atRight
  rw [ok.atLeft] at fibers ⊢
  rcases fibers with same | ⟨target, l, conversion⟩
  · exact .shapeAppCongrAt ok.left ok.right none ok.scope ok.fn ok.onLeft ok.onRight
      ok.equal same (by intro _ impossible; contradiction)
  · refine .shapeAppCongrAt ok.left ok.right (some l) ok.scope ok.fn ok.onLeft ok.onRight
      ok.equal target ?_
    intro k h
    cases h
    exact conversion

end Comparison
end RzkCore.FullVerify.ShapePoints
