import RzkCore.RuleGuards

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.LevelTrace

namespace PathReplayTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def origin (n : String) : DeclarationId :=
  ⟨"local", "test", "tests/paths/positive.rzk", [], n⟩
private def base : PathData.Term := .app (.point 0) .nil
private def circle : PathData.Signature :=
  ⟨⟨origin "circle", 0, false, [⟨"base", [], ⟨[], none⟩⟩]⟩, [], "loop", [],
    origin "circle", [], 1, base, base⟩
private def loop : PathData.Equation :=
  ⟨"compute-rec-circle-loop",
    ⟨.recursion, .zero, base, base, .method 0 .nil, none, .method 0 .nil⟩, .ap,
    ⟨"loop", .nil⟩, "loop", .nil⟩

-- The two free paths in tests/paths/Entries.lean are distinct variables.
-- Spell out the expected J independently of PathStep.goal.
private def T := Expr.unitType
private def t := Expr.unit
private def f := Expr.lam T (.var 0)
private def ft := Expr.app f t
private def P := Expr.id T t t
private def Q := Expr.id T ft ft
private def Γ : Context := ⟨[], [], [(.id, P), (.id, P)]⟩
private def request : PathStep :=
  ⟨circle, .recursion, loop, T, T, f, [], [], [t], [t], .var 1, .var 0⟩
private def family := Expr.id T ft (.app f (.var 1))
private def acted := Expr.idElim T t family (.refl ft) t (.var 1)
private def goal := Judgment.isType Γ (.id Q acted (.var 0)) .zero

private def core (r : Verify.Rule) (cs : List Proof := []) := Proof.node (.core r) cs
private def conversion (r : ConversionRule) (cs : List Proof) := core (.conversion r) cs
private def U (c : Proof) := Proof.node .unitType [c]
private def u (c : Proof) := Proof.node .unit [c]
private def extend (c : Proof) := core (.extend T .zero) [c, U c]
private def var0 (c : Proof) := core (.var 0 T) [c]
private def formP (c : Proof) := core (.id T t t .zero) [U c, u c, u c]
private def addPath (c : Proof) := core (.extend P .zero) [c, formP c]
private def ctx := addPath (addPath (core .base))
private def path := core (.var 1 P) [ctx]
private def branch := core (.var 0 P) [ctx]
private def applyId (c : Proof) (x : Expr) (arg : Proof) :=
  let d := extend c
  let lam := core (.lam T T (.var 0) .zero .zero) [U c, U d, var0 d]
  core (.app T T f x) [lam, arg]

-- Extend Γ by y : T and then by a path from t to y. The endpoint
-- moves to index one in the motive.
private def motive :=
  let d := extend ctx
  let binder := core (.id T t (.var 0) .zero) [U d, u d, var0 d]
  let e := core (.extend (.id T t (.var 0)) .zero) [d, binder]
  core (.id T ft (.app f (.var 1)) .zero)
    [U e, applyId e t (u e), applyId e (.var 1) (core (.var 1 T) [e])]
private def applied := applyId ctx t (u ctx)
private def anchor := core (.refl T ft .zero) [U ctx, applied]
private def formQ := core (.id T ft ft .zero) [U ctx, applied, applied]
private def endpoint (arg : Proof) :=
  let d := extend ctx
  let beta := conversion (.piBeta T T (.var 0) t .zero .zero) [U ctx, U d, var0 d, arg]
  conversion (.termSymm ft t T) [beta]
private def points (arg : Proof) :=
  conversion (.idCongr T T t ft t ft .zero)
    [formP ctx, formQ, conversion (.typeRefl T .zero) [U ctx], endpoint arg, endpoint arg]
private def premises (p eq : Proof) := [U ctx, u ctx, u ctx, p, motive, anchor, branch, eq]
private def tree (q : PathStep) (cs : List Proof) :=
  Proof.node (.pathLaw q) cs
private def children := premises path (points (u ctx))
private def closed := tree request children
private def check := (checker L).verify

#guard check goal closed
#guard !check (.isType Γ (.id Q (.var 0) acted) .zero) closed
#guard !check (.termEq Γ acted (.var 0) Q) closed
#guard !(checker {L with height := 1}).verify goal closed
#guard !check goal (tree {request with proposed := {loop with name := "wrong"}} children)
#guard !check goal (tree {request with points := [t, t]} children)
#guard !check goal (tree {request with methods := []} children)
#guard !check goal (tree request (premises branch (points (u ctx))))
#guard !check goal (tree request [U ctx, u ctx, u ctx, path, anchor, motive, branch, points (u ctx)])
#guard !check goal (tree request (children.take 7))
#guard !check goal (tree request (children ++ [branch]))

#guard (guards closed).head? = some (.succ .zero)
#guard (inspect L [] false goal closed).map
    (fun (r, ls) => (r.height L.valuation, requiredUniverseHeight L.valuation ls)) = some (1, 2)
#guard (inspect {L with height := 1} [] false goal closed).isNone

private def decl (n : String) (j : Judgment) : DeclarationInstance :=
  ⟨origin n, [], ⟨0, [], [], []⟩, ⟨[], 2, [], j⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩

-- The same earlier typing is consulted under both endpoint β steps.
-- Both uses belong to conversion, separate from the constructor path.
private def ctor := decl "constructor" (.hasType Γ (.var 1) P)
private def arg := decl "argument" (.hasType Γ t T)
private def law := decl "law" goal
private def imported := submit law (tree request (premises (ref ctor) (points (ref arg))))
private def history := [submit ctor path, submit arg (u ctx), imported]
#guard (run [] history).map (fun ds => ds.map (fun d =>
    (d.footprint.proofDeps.declarations, d.footprint.conversionDeps.declarations))) =
    some [([useOf ctor], [useOf arg, useOf arg]), ([], []), ([], [])]
#guard (run [] [submit ctor path, imported]).isNone
#guard (run [] [submit arg (u ctx), imported]).isNone
#guard (run [] [submit ctor path, imported, submit arg (u ctx)]).isNone

-- A direct lookup in the final slot is also a conversion dependency.
-- Keep its key fixed while replacing P = Q with a valid P = P.
private def comparison (target : Expr) := decl "points" (.typeEq Γ P target .zero)
private def byComparison (target : Expr) (eq : Proof) :=
  let d := comparison target
  run [] [submit d eq, submit law (tree request (premises path (ref d)))]
#guard (byComparison Q (points (u ctx))).map (List.map (·.footprint.conversionDeps.declarations)) =
    some [[useOf (comparison Q)], []]
private def reflP := conversion (.typeRefl P .zero) [formP ctx]
#guard check (.typeEq Γ P P .zero) reflP
#guard (byComparison P reflP).isNone

-- Vary only the earlier name. The earlier term is never referenced.
private def withPrior (n : String) :=
  run [] [submit (decl n (.hasType Γ t T)) (u ctx), submit law closed]
#guard (withPrior "unrelated").isSome
#guard (withPrior "loop").isNone
#guard (withPrior "compute-rec-circle-loop").isNone

#print axioms Rule.planAt
#print axioms PathStep.prepare
#print axioms PathStep.derive
#print axioms replay
#print axioms checker
#print axioms run_sound
#print axioms closed_sound

end PathReplayTests
