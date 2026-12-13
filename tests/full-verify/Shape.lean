import RzkCore.RuleGuards

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.LevelTrace

namespace ShapeReplayTests

private def Γ : Context := ⟨[], [], []⟩
private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def check := (checker L).verify
private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def point (q : ShapeStep) (cs : List Proof) := Proof.node (.shapePoint q) cs
private def base := core .base
private def U := Proof.node .unitType [base]
private def u := Proof.node .unit [base]
private def T := Expr.unitType
private def t := Expr.unit
private def face (x : CubeTerm) := Tope.eq x .zero

-- Both the restriction and its boundary term depend on the point.
-- Keep the inner shape application unreduced to observe substitution.
private def body (x : CubeTerm) := Expr.shapeApp (.shapeLam .interval .top t) x
private def R (x : CubeTerm) := Expr.restrict T (face x) (body x)
private def applied (x : CubeTerm) :=
  core (.shapeApp .interval .top T (.shapeLam .interval .top t) x .topIntro)
    [core (.shapeLam .interval .top T t .zero) [base, U, u]]
private def formed (x : CubeTerm) :=
  core (.restrict T (face x) (body x) .zero) [U, applied x]
private def typed (x : CubeTerm) :=
  core (.restrictIntro T (face x) (body x) (body x) .zero)
    [formed x, applied x, core (.conversion (.termRefl (body x) T)) [applied x]]
private def i := CubeTerm.var 0
private def varying (x : CubeTerm) : ShapeStep :=
  ⟨.interval, .top, R i, body i, x, .topIntro, none⟩
private def steps := [base, formed i, typed i]
private def redex (x : CubeTerm) := Expr.shapeApp (.shapeLam .interval .top (body i)) x
private def atPoint (x : CubeTerm) := Judgment.convTerm Γ (redex x) (body x) (R x)

#guard check (atPoint .zero) (point (varying .zero) steps)
#guard check (atPoint .one) (point (varying .one) steps)
#guard !check (.convTerm Γ (redex .one) (body .zero) (R .one)) (point (varying .one) steps)
#guard !check (.convTerm Γ (redex .one) (body .one) (R .zero)) (point (varying .one) steps)
#guard !check (atPoint .one) (point (varying .one) [base, typed i, formed i])
#guard !check (atPoint .one) (point (varying .one) [base, formed i])
#guard !check (atPoint .one) (point (varying .one) (steps ++ [formed .one]))

-- At the diagonal, R(s) and R(i) specialize to the same expression.
-- Only the family using the weakened ambient s is constant in i.
private def outer : Context := ⟨[.interval], [], []⟩
private def s := CubeTerm.var 1
private def below := Tope.le i s
private def diagonal (x : CubeTerm) (C : Option Expr) : ShapeStep :=
  ⟨.interval, below, R x, body x, i, .leRefl, C⟩
private def result (x : CubeTerm) :=
  Judgment.convTerm outer (.shapeApp (.shapeLam .interval below (body x)) i) (body i) (R i)
private def constant := diagonal s (some (R i))
private def recSteps := [base, formed s, typed s, formed i]
#guard check (result s) (point constant recSteps)
#guard check (result i) (point (diagonal i none) steps)
#guard !check (result i) (point (diagonal i (some (R i))) (steps ++ [formed i]))
#guard !check (result s) (point constant (recSteps.take 3))
#guard !check (result s) (point constant [base, formed s, typed s, U])

-- A well-sorted field must satisfy the instantiated guard in Γ.
private def simple (J : Cube) (φ : Tope) (x : CubeTerm) (e : TopeCert) : ShapeStep :=
  ⟨J, φ, T, t, x, e, none⟩
private def compute (q : ShapeStep) :=
  Judgment.convTerm Γ (.shapeApp (.shapeLam q.cube q.guard t) q.argument) t T
private def valid (q : ShapeStep) := check (compute q) (point q [base, U, u])
private def cut := simple .interval (face i) .zero .eqRefl
#guard valid cut
#guard !valid {cut with argument := .one}
#guard !valid {cut with evidence := .assume 0}
#guard !valid {cut with guard := face s}
#guard valid (simple .interval .top .one .topIntro)
#guard valid (simple .unit .top .star .topIntro)
#guard !valid (simple .interval .top .star .topIntro)

-- The nested application needs the generic guard, even though both
-- outer fields admit the selected endpoint.
private def inner (x : CubeTerm) := Expr.shapeApp (.shapeLam .interval (face i) t) x
private def underGuard :=
  core (.shapeApp .interval (face i) T (.shapeLam .interval (face i) t) i (.assume 0))
    [core (.shapeLam .interval (face i) T t .zero) [base, U, u]]
private def nested (φ : Tope) (e : TopeCert) :=
  let q := {cut with guard := φ, evidence := e, body := inner i}
  check (.convTerm Γ (.shapeApp (.shapeLam .interval φ (inner i)) .zero) (inner .zero) T)
    (point q [base, U, underGuard])
#guard nested (face i) .eqRefl
#guard !nested .top .topIntro

-- The method itself still types at height one. Shape formation needs
-- the next classifier even for this small constant expression.
private def low := (checker {L with height := 1}).verify
#guard low (.hasType (Γ.withCubeGuard .interval (face i)) t T) u
#guard !low (compute cut) (point cut [base, U, u])

private def cutProof := point cut [base, U, u]
#guard guards cutProof = [.succ .zero, .zero, .zero]
#guard (inspect L [] false (compute cut) cutProof).map
    (fun (r, ls) => (r.levels, ls, requiredUniverseHeight L.valuation ls)) =
  some ([.zero], [.zero, .succ .zero, .zero, .zero], 2)
#guard (inspect {L with height := 1} [] false (compute cut) cutProof).isNone

#print axioms ShapeStep.derive
#print axioms ShapeStep.plan
#print axioms Rule.planAt
#print axioms checker

end ShapeReplayTests
