import RzkCore.OrderedReplay
import Semantics.ShapePoints
import Semantics.Examples.HorizontalInterval

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.ShapePoints

namespace ShapePointTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def cmp (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def base := core .base
private def i := CubeTerm.var 0
private def j := CubeTerm.var 1
private def eq := Tope.eq i j
private def Ξ : CubeCtx := [.interval, .interval]
private def square := Cube.prod .interval .interval
private def U := Expr.univ .zero

-- The explicit local face matches the historical point-swap fixture.
def diagonal : Comparison :=
  let F := Expr.shapePi square .top U
  let ext := core (.extend F (.succ .zero))
    [base, core (.shapePi square .top U (.succ .zero)) [base, core (.universe .zero) [base]]]
  { ctx := ⟨Ξ, [eq], [(.id, F)]⟩, cube := square, guard := .top, fiber := U
    fn := .var 0, proof := core (.var 0 F) [ext], left := .pair i j, right := .pair j i
    onLeft := .topIntro, onRight := .topIntro
    equal := .eqPair (.assume 0) (.eqSymm (.assume 0)), result := U }

def wrong := {diagonal with right := .pair j .zero}
private def ordered := {diagonal with ctx := {diagonal.ctx with topes := [.le i j]}}

private def endpoint (c : Comparison) (t : CubeTerm) (onGuard : TopeCert) (A : Expr) :=
  (checker L).verify (.hasType c.ctx (.shapeApp c.fn t) A)
    (core (.shapeApp c.cube c.guard c.fiber c.fn t onGuard) [c.proof])

private def pointEquation (c : Comparison) :=
  verifyTopeCert c.ctx.cubes c.ctx.topes c.equal (.eq c.left c.right)

#guard endpoint diagonal diagonal.left diagonal.onLeft U
#guard endpoint diagonal diagonal.right diagonal.onRight U
#guard pointEquation diagonal
#guard diagonal.verify L
#guard endpoint ordered ordered.left ordered.onLeft U
#guard endpoint ordered ordered.right ordered.onRight U
#guard !pointEquation ordered
#guard !ordered.verify L
#guard endpoint wrong wrong.left wrong.onLeft U
#guard endpoint wrong wrong.right wrong.onRight U
#guard !pointEquation wrong
#guard !wrong.verify L
#guard !({diagonal with equal := .eqPair (.assume 0) (.assume 0)}).verify L
#guard !({diagonal with right := .pair i .star}).verify L
#guard !({diagonal with left := .pair (.var 2) i}).verify L
#guard !({diagonal with result := .unitType}).verify L
#guard !({diagonal with proof := base}).verify L
#guard !diagonal.verify {L with height := 1}

private theorem diagonalValid : diagonal.Valid L := Comparison.verify_sound rfl
private theorem diagonalPointsDiffer : diagonal.left ≠ diagonal.right := by decide

example : CheckedContext L diagonal.ctx := diagonalValid.checkedContext

example : Derivable L (.termEq
    ⟨[.interval, .interval], [.eq (.var 0) (.var 1)],
      [(.id, .shapePi (.prod .interval .interval) .top (.univ .zero))]⟩
    (.shapeApp (.var 0) (.pair (.var 0) (.var 1)))
    (.shapeApp (.var 0) (.pair (.var 1) (.var 0))) (.univ .zero)) :=
  diagonalValid.termEq

-- The two checked instantiations have the same target telescope and different raw substitutions.
example : diagonalValid.leftMap.cubes ≠ diagonalValid.rightMap.cubes := by
  intro same
  exact diagonalPointsDiffer (congrArg (fun σ => σ.apply 0) same)

-- The conclusion of shapeAppCongr always repeats its single argument.
example : ¬ ∃ (f g : Expr) (p : CubeTerm), diagonal.termEqJudgment =
    .termEq diagonal.ctx (.shapeApp f p) (.shapeApp g p) diagonal.result := by
  rintro ⟨_, _, _, same⟩
  obtain ⟨_, left, right, _⟩ := Judgment.termEq.inj same
  exact diagonalPointsDiffer ((Expr.shapeApp.inj left).2.trans (Expr.shapeApp.inj right).2.symm)

private def samePoint : Comparison := {diagonal with right := diagonal.left, equal := .eqRefl}
private def congrAtLeft (c : Comparison) : Proof :=
  cmp (.shapeAppCongr c.cube c.guard c.fiber c.fn c.fn c.left c.onLeft)
    [cmp (.termRefl c.fn c.functionType) [c.proof]]

#guard samePoint.verify L
#guard (checker L).verify samePoint.termEqJudgment (congrAtLeft samePoint)
#guard !(checker L).verify diagonal.termEqJudgment (congrAtLeft diagonal)

example : Derivable L samePoint.termEqJudgment :=
  (Comparison.verify_sound rfl).termEq_of_samePoint rfl

-- Beta reduces a literal shape abstraction. The neutral head of diagonal
-- cannot match its redex at either point.
example (p : CubeTerm) : ¬ ∃ (J : Cube) (φ : Tope) (body : Expr) (arg : CubeTerm),
    Expr.shapeApp diagonal.fn p = .shapeApp (.shapeLam J φ body) arg := by
  rintro ⟨_, _, _, _, same⟩
  have head := (Expr.shapeApp.inj same).1
  change Expr.var 0 = Expr.shapeLam _ _ _ at head
  cases head

private def constantLambda : Comparison :=
  { diagonal with
    ctx := ⟨Ξ, [eq], []⟩, fn := .shapeLam square .top .unitType
    proof := core (.shapeLam square .top U .unitType (.succ .zero))
      [base, core (.universe .zero) [base], core (.encode .unitType .zero) [.node .unitType [base]]] }

#guard constantLambda.verify L

private def betaAt (t : CubeTerm) (onGuard : TopeCert) :=
  cmp (.shapeBeta square .top U .unitType t (.succ .zero) onGuard)
    [base, core (.universe .zero) [base], core (.encode .unitType .zero) [.node .unitType [base]]]

private def constantEquality : Proof :=
  cmp (.termTrans (.shapeApp constantLambda.fn constantLambda.left) .unitType
      (.shapeApp constantLambda.fn constantLambda.right) U)
    [betaAt constantLambda.left constantLambda.onLeft,
     cmp (.termSymm (.shapeApp constantLambda.fn constantLambda.right) .unitType U)
       [betaAt constantLambda.right constantLambda.onRight]]

example : Derivable L constantLambda.termEqJudgment := (checker L).sound (c := constantEquality) rfl

-- The guard t ≡ i is available at i by reflexivity and at j by
-- symmetry of the local equation. The two restriction fibers are
-- distinct expressions. Each boundary comparison needs its own face.
private def face (x : CubeTerm) := Tope.eq x .zero
private def fiber (x : CubeTerm) := Expr.restrict .unitType (face x) .unit
private def hT (ctx : Proof) := Proof.node .unitType [ctx]
private def hu (ctx : Proof) := Proof.node .unit [ctx]
private def hB (x : CubeTerm) (ctx : Proof) := core (.restrict .unitType (face x) .unit .zero)
  [hT ctx, hu ctx]
private def moving := Tope.eq (.var 0) (.var 1)
private def F (guard : Tope) := Expr.shapePi .interval guard (fiber (.var 0))
private def under (guard : Tope) := core (.extend (F guard) .zero)
  [base, core (.shapePi .interval guard (fiber (.var 0)) .zero) [base, hB (.var 0) base]]
private def ctx := under moving
private def forward := TopeCert.eqTrans j (.assume 1) (.assume 0)
private def backward := TopeCert.eqTrans i (.eqSymm (.assume 1)) (.assume 0)
private def change (x y : CubeTerm) (f b : TopeCert) :=
  cmp (.restrictCongr .unitType .unitType .unit .unit (face x) (face y) .zero f b)
    [hB x ctx, hB y ctx, cmp (.typeRefl .unitType .zero) [hT ctx],
     cmp (.termRefl .unit .unitType) [hu ctx]]

def dependent : Comparison :=
  { ctx := ⟨Ξ, [eq], [(.id, F moving)]⟩, cube := .interval, guard := moving, fiber := fiber (.var 0)
    fn := .var 0, proof := core (.var 0 (F moving)) [ctx], left := i, right := j
    onLeft := .eqRefl, onRight := .eqSymm (.assume 0), equal := .assume 0, result := fiber i
    conversion := some (.zero, change j i forward backward) }

#guard endpoint dependent i dependent.onLeft (fiber i)
#guard endpoint dependent j dependent.onRight (fiber j)
#guard !endpoint dependent j dependent.onRight (fiber i)
#guard dependent.verify L
#guard !({dependent with conversion := none}).verify L
#guard !({dependent with conversion := some (.zero, change i j backward forward)}).verify L
#guard !({dependent with conversion := some (.zero, change j i forward forward)}).verify L
#guard !({dependent with result := fiber j}).verify L
#guard !({dependent with onLeft := .assume 0}).verify L
#guard !({dependent with onRight := .eqRefl}).verify L

private theorem valid : dependent.Valid L := Comparison.verify_sound rfl

example : fiber j ≠ fiber i := by decide

example : Derivable L (.typeEq dependent.ctx (fiber j) (fiber i) .zero) :=
  (checker L).sound (c := change j i forward backward) rfl

example : Derivable L (.hasType dependent.ctx (.shapeApp (.var 0) j) (fiber i)) :=
  valid.typed.2

example : Derivable L (.termEq dependent.ctx (.shapeApp (.var 0) i) (.shapeApp (.var 0) j)
    (.restrict .unitType (.eq (.var 0) .zero) .unit)) :=
  valid.termEq

-- Forgetting this moving restriction leaves a universe element. The boundary
-- fixes that element only on the zero face.
private def universeLevel := Level.succ .zero
private def universeFiber (x : CubeTerm) := Expr.restrict U (face x) .unitType
private def universeAt (context : Proof) := core (.universe .zero) [context]
private def unitCode (context : Proof) := core (.encode .unitType .zero) [hT context]
private def universeRestriction (x : CubeTerm) (context : Proof) :=
  core (.restrict U (face x) .unitType universeLevel) [universeAt context, unitCode context]
private def universeFunction := Expr.shapePi .interval moving (universeFiber (.var 0))
private def universeContext := core (.extend universeFunction universeLevel)
  [base, core (.shapePi .interval moving (universeFiber (.var 0)) universeLevel)
    [base, universeRestriction (.var 0) base]]
private def changeUniverseFiber (x y : CubeTerm) (f b : TopeCert) :=
  cmp (.restrictCongr U U .unitType .unitType (face x) (face y) universeLevel f b)
    [universeRestriction x universeContext, universeRestriction y universeContext,
     cmp (.typeRefl U universeLevel) [universeAt universeContext],
     cmp (.termRefl .unitType U) [unitCode universeContext]]

private def movingUniverse : Comparison :=
  { dependent with
    ctx := ⟨Ξ, [eq], [(.id, universeFunction)]⟩, fiber := universeFiber (.var 0)
    proof := core (.var 0 universeFunction) [universeContext], result := universeFiber i
    conversion := some (universeLevel, changeUniverseFiber j i forward backward) }

#guard endpoint movingUniverse i movingUniverse.onLeft (universeFiber i)
#guard endpoint movingUniverse j movingUniverse.onRight (universeFiber j)
#guard !endpoint movingUniverse j movingUniverse.onRight (universeFiber i)
#guard movingUniverse.verify L
#guard !({movingUniverse with conversion := none}).verify L
#guard (checker L).verify
  (.typeEq movingUniverse.ctx (universeFiber i) (universeFiber j) universeLevel)
  (changeUniverseFiber i j backward forward)
#guard !({movingUniverse with
  conversion := some (universeLevel, changeUniverseFiber i j backward forward)}).verify L

private theorem movingUniverseValid : movingUniverse.Valid L := Comparison.verify_sound rfl

example : Derivable L (.hasType movingUniverse.ctx (.shapeApp (.var 0) i) (universeFiber i)) :=
  .shapeApp movingUniverseValid.left movingUniverseValid.fn movingUniverseValid.onLeft

example : Derivable L (.hasType movingUniverse.ctx (.shapeApp (.var 0) j) (universeFiber j)) :=
  .shapeApp movingUniverseValid.right movingUniverseValid.fn movingUniverseValid.onRight

example : Derivable L (.termEq movingUniverse.ctx (.shapeApp (.var 0) i) (.shapeApp (.var 0) j)
    (.restrict (.univ .zero) (.eq (.var 0) .zero) .unitType)) :=
  movingUniverseValid.termEq

-- The constant fibers need no conversion. Adding i ≡ 0 to the same context
-- validates both guard submissions for the same head and point equation.
private def unavailable : Comparison :=
  let φ := face (.var 0)
  let A := Expr.shapePi .interval φ U
  let ext := core (.extend A universeLevel)
    [base, core (.shapePi .interval φ U universeLevel) [base, universeAt base]]
  { ctx := ⟨Ξ, [eq], [(.id, A)]⟩, cube := .interval, guard := φ, fiber := U
    fn := .var 0, proof := core (.var 0 A) [ext], left := i, right := j
    onLeft := .assume 1, onRight := .eqTrans i (.eqSymm (.assume 0)) (.assume 1)
    equal := .assume 0, result := U }

private def available : Comparison :=
  {unavailable with ctx := {unavailable.ctx with topes := [eq, face i]}}

#guard (checker L).verify (.hasType unavailable.ctx unavailable.fn unavailable.functionType)
  unavailable.proof
#guard pointEquation unavailable
#guard !endpoint unavailable i unavailable.onLeft U
#guard !unavailable.verify L
#guard endpoint available i available.onLeft U
#guard endpoint available j available.onRight U
#guard available.verify L

open Semantics Semantics.ShapeContexts Semantics.RestrictionModel

-- Order alone cannot justify swapping the two arguments, for any trace.
example (proof : TopeCert) : ({ordered with equal := proof}).verify L = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have swap : TopeEntails Ξ [.le i j] (.eq (.pair i j) (.pair j i)) :=
    (Comparison.verify_sound ok).equal
  let σ : CubeSubst [] Ξ := CubeSubst.cons .zero (CubeSubst.cons .one (.empty []))
  have bad : TopeEntails [] [.le .zero .one] (.eq (.pair .zero .one) (.pair .one .zero)) :=
    swap.subst σ
  let point : Points (horizontalInterval.diagram.obj 0 0) [] :=
    ⟨fun _ => .star, fun _ => .star⟩
  have law := entails_sound horizontalInterval bad point (by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact (holds_le_iff horizontalInterval rfl rfl).mpr (horizontalInterval.zero_le _))
  have impossible := Value.pair.inj law
  exact horizontalInterval.zero_ne_one 0 0 (Value.point.inj impossible.1)

-- The assignment (1,1) satisfies the point equation and refutes the guard.
private theorem unavailableOnLeft : ¬ TopeEntails Ξ [eq] (face i) := by
  intro guard
  let σ : CubeSubst [] Ξ := CubeSubst.cons .one (CubeSubst.cons .one (.empty []))
  have bad : TopeEntails [] [.eq .one .one] (.eq .one .zero) := guard.subst σ
  let point : Points (horizontalInterval.diagram.obj 0 0) [] :=
    ⟨fun _ => .star, fun _ => .star⟩
  have law := entails_sound horizontalInterval bad point (by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    rfl)
  exact horizontalInterval.zero_ne_one 0 0 (Value.point.inj law).symm

example (left right : TopeCert) :
    ({unavailable with onLeft := left, onRight := right}).verify L = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact unavailableOnLeft (Comparison.verify_sound ok).onLeft

-- Exercise the evaluation theorem at the horizontal interval. Over the
-- diagonal the two argument maps agree on every simplex, so even a
-- section that records its argument in a second coordinate agrees.
private abbrev D := horizontalInterval
private abbrev test := topeContext D (Ξ := Ξ) [eq]
private abbrev J := guardedCube D Ξ .interval moving
private abbrev ρ := BisimplicialHom.id test.domain
private theorem xlaws : test.domain.IsDiagram := test.domain_laws (cubeDiagram_laws D Ξ)
private def record : Display J.total where
  total.obj p q := J.total.obj p q × J.total.obj p q
  total.map f g x := (J.total.map f g x.1, J.total.map f g x.2)
  laws.map_id x := Prod.ext (J.laws.map_id x.1) (J.laws.map_id x.2)
  laws.map_comp f g f' g' x :=
    Prod.ext (J.laws.map_comp f g f' g' x.1) (J.laws.map_comp f g f' g' x.2)
  proj.app _ _ x := x.1
  proj.naturality _ _ _ := rfl

private def body : DisplaySection record
    (ShapeProduct.argumentBase (J := J) (σ := test.inclusion.comp ρ) xlaws) where
  lift.app _ _ x := (x.1.2, x.1.2)
  lift.naturality _ _ _ := rfl
  over _ _ _ := rfl

private def sectionAt := ShapeProduct.intro (cubeDiagram_laws D Ξ) xlaws body

example :
    (ShapeProduct.applyAt (cubeDiagram_laws D Ξ) xlaws sectionAt
      (guardedTerm D valid.scope valid.left valid.onLeft ρ)
      (guardedTerm_over D valid.scope valid.left valid.onLeft ρ)).lift =
    (ShapeProduct.applyAt (cubeDiagram_laws D Ξ) xlaws sectionAt
      (guardedTerm D valid.scope valid.right valid.onRight ρ)
      (guardedTerm_over D valid.scope valid.right valid.onRight ρ)).lift :=
  shapePoints_applyAt valid D ρ xlaws sectionAt

#print axioms Comparison.verify_sound
#print axioms Comparison.Valid.typed
#print axioms Comparison.Valid.checkedContext
#print axioms Comparison.Valid.leftMap
#print axioms Comparison.Valid.rightMap
#print axioms Comparison.Valid.termEq_of_samePoint
#print axioms Comparison.Valid.termEq
#print axioms guardedTerm_eq
#print axioms shapePoints_applyAt

private def program (a : Comparison) : List (Ordered.Command L) :=
  [.shapePoints diagonal, .shapePoints a, .shapePoints dependent]

#guard (Ordered.run [] (program dependent)).toOption.map
  (fun (_, rs) => Ordered.lookups (program dependent) rs) = some []
#guard (match Ordered.run [] (program wrong) with
  | .error .shapePoints => true
  | _ => false)
#guard (match Ordered.run [] (program ordered) with
  | .error .shapePoints => true
  | _ => false)

#print axioms Ordered.CheckedAt.shapePointChecks
#print axioms Ordered.Sound.shapePointTerms
#print axioms Ordered.Sound.shapePointEquality
#print axioms Ordered.run_sound

end ShapePointTests
