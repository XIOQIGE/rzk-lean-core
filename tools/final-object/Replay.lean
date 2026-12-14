import Semantics.FinalitySection
import Lean.Data.Json

/-!
Decode compact proof data outside the kernel. Success carries the conditional
section theorem, without executing a model. The same source capture and trusted plan used for #699 are required.
-/

open RzkCore RzkCore.SourceFiles RzkCore.SourceReplay RzkCore.Verify
deriving instance Lean.FromJson for Cube, CubeTerm, Tope, Modality, Level, Expr
deriving instance Lean.FromJson for FileKey, Manifest, Event
deriving instance Lean.FromJson for RzkCore.SourceFiles.File, Input
deriving instance Lean.FromJson for Origin, Template, Plan
deriving instance Lean.FromJson for DeclarationId, Site, SchemaKind, SchemaBinding, SchemaArg,
  DeclarationArgument, DeclarationKey, Context, Judgment, DeclarationUse, Entry, SourceReplay.Request

private structure RawContext where
  cubes : Nat
  faces : List Nat
  types : List Nat

private structure RawStep where
  op : String
  ctx : Nat
  args : List Nat
  children : List Nat

private instance : Lean.FromJson RawContext where
  fromJson? j := do
    let .arr #[n, fs, ts] := j | throw "expected an interval context"
    return ⟨← Lean.fromJson? n, ← Lean.fromJson? fs, ← Lean.fromJson? ts⟩

private instance : Lean.FromJson RawStep where
  fromJson? j := do
    let .arr #[op, ctx, args, children] := j | throw "expected a proof row"
    return ⟨← Lean.fromJson? op, ← Lean.fromJson? ctx, ← Lean.fromJson? args, ← Lean.fromJson? children⟩

private structure InputProgram where
  «syntax» : Array (String × List Nat)
  contexts : Array RawContext
  steps : Array RawStep
  roots : List Nat
  deriving Lean.FromJson

private inductive Node where
  | expr (e : Expr)
  | cube (p : CubeTerm)
  | face (φ : Tope)

private abbrev Nodes := Array Node

private def expr (ns : Nodes) (i : Nat) : Option Expr := do
  let .expr e ← ns[i]? | none
  return e

private def cube (ns : Nodes) (i : Nat) : Option CubeTerm := do
  let .cube p ← ns[i]? | none
  return p

private def face (ns : Nodes) (i : Nat) : Option Tope := do
  let .face φ ← ns[i]? | none
  return φ

private def level : Nat → Option Level
  | 0 => some (.var 0)
  | 1 => some (.succ (.var 0))
  | 2 => some (.succ (.succ (.var 0)))
  | _ => none

private def node (ns : Nodes) (row : String × List Nat) : Option Node := do
  match row with
  | ("app", [f, x]) => return .expr (.app (← expr ns f) (← expr ns x))
  | ("pi", [a, b]) => return .expr (.pi (← expr ns a) (← expr ns b))
  | ("lam", [a, b]) => return .expr (.lam (← expr ns a) (← expr ns b))
  | ("id", [a, x, y]) => return .expr (.id (← expr ns a) (← expr ns x) (← expr ns y))
  | ("restrict", [a, p, x]) => return .expr (.restrict (← expr ns a) (← face ns p) (← expr ns x))
  | ("shapePi", [p, a]) => return .expr (.shapePi .interval (← face ns p) (← expr ns a))
  | ("sigma", [a, b]) => return .expr (.sigma (← expr ns a) (← expr ns b))
  | ("recOr", [p, x, q, y]) => return .expr (.recOr (← face ns p) (← expr ns x) (← face ns q) (← expr ns y))
  | ("coerce", [c, a, x]) => return .expr (.coerce (← expr ns c) (← expr ns a) (← expr ns x))
  | ("fst", [p]) => return .expr (.fst (← expr ns p))
  | ("snd", [p]) => return .expr (.snd (← expr ns p))
  | ("shapeApp", [f, t]) => return .expr (.shapeApp (← expr ns f) (← cube ns t))
  | ("shapeLam", [p, x]) => return .expr (.shapeLam .interval (← face ns p) (← expr ns x))
  | ("var", [i]) => return .expr (.var i)
  | ("refl", [x]) => return .expr (.refl (← expr ns x))
  | ("pair", [x, y]) => return .expr (.pair (← expr ns x) (← expr ns y))
  | ("eq", [s, t]) => return .face (.eq (← cube ns s) (← cube ns t))
  | ("disj", [p, q]) => return .face (.disj (← face ns p) (← face ns q))
  | ("cv", [i]) => return .cube (.var i)
  | ("univ", [l]) => return .expr (.univ (← level l))
  | ("idElim", [a, x, b, d, y, p]) => return .expr (.idElim (← expr ns a) (← expr ns x) (← expr ns b)
        (← expr ns d) (← expr ns y) (← expr ns p))
  | ("top", []) => return .face (.top)
  | ("zero", []) => return .cube (.zero)
  | ("one", []) => return .cube (.one)
  | _ => none

private def context (ns : Nodes) (g : RawContext) : Option Context := do
  let topes ← g.faces.mapM (face ns)
  let types ← g.types.mapM (expr ns)
  return ⟨List.replicate g.cubes .interval, topes, types.map (.id, ·)⟩

private def rule (ns : Nodes) (row : RawStep) : Option Rule := do
  match row.op, row.args with
  | "base", [] =>
      return .base
  | "extend", [a, l] =>
      return .extend (← expr ns a) (← level l)
  | "faces", [] =>
      return .faces
  | "faceType", [a, l] =>
      return .faceType (← expr ns a) (← level l)
  | "faceTerm", [e, a] =>
      return .faceTerm (← expr ns e) (← expr ns a)
  | "closed", [e, a] =>
      return .closed (← expr ns e) (← expr ns a)
  | "var", [i, a] =>
      return .var i (← expr ns a)
  | "universe", [l] =>
      return .universe (← level l)
  | "decode", [a, l] =>
      return .decode (← expr ns a) (← level l)
  | "encode", [a, l] =>
      return .encode (← expr ns a) (← level l)
  | "raise", [a, l, k] =>
      return .raiseType (← expr ns a) (← level l) (← level k)
  | "memberLift", [x, l, k] =>
      return .raiseMember (← expr ns x) (← level l) (← level k)
  | "pi", [a, b, l, k] =>
      return .pi (← expr ns a) (← expr ns b) (← level l) (← level k) (← level (max l k))
  | "sigma", [a, b, l, k] =>
      return .sigma (← expr ns a) (← expr ns b) (← level l) (← level k) (← level (max l k))
  | "lam", [a, b, e, l, k] =>
      return .lam (← expr ns a) (← expr ns b) (← expr ns e) (← level l) (← level k)
  | "app", [a, b, f, x] =>
      return .app (← expr ns a) (← expr ns b) (← expr ns f) (← expr ns x)
  | "pair", [a, b, x, y, l, k] =>
      return .pair (← expr ns a) (← expr ns b) (← expr ns x) (← expr ns y) (← level l) (← level k)
  | "fst", [a, b, p] =>
      return .fst (← expr ns a) (← expr ns b) (← expr ns p)
  | "snd", [a, b, p] =>
      return .snd (← expr ns a) (← expr ns b) (← expr ns p)
  | "id", [a, x, y, l] =>
      return .id (← expr ns a) (← expr ns x) (← expr ns y) (← level l)
  | "refl", [a, x, l] =>
      return .refl (← expr ns a) (← expr ns x) (← level l)
  | "idElim", [a, x, b, d, y, p, l, k] =>
      return .idElim (← expr ns a) (← expr ns x) (← expr ns b) (← expr ns d) (← expr ns y) (← expr ns p)
        (← level l) (← level k)
  | "shapePi", [p, a, l] =>
      return .shapePi .interval (← face ns p) (← expr ns a) (← level l)
  | "shapeLam", [a, x, l] =>
      return .shapeLam .interval .top (← expr ns a) (← expr ns x) (← level l)
  | "shapeApp", [a, f, t] =>
      return .shapeApp .interval .top (← expr ns a) (← expr ns f) (← cube ns t) .topIntro
  | "restrict", [a, p, x, l] =>
      return .restrict (← expr ns a) (← face ns p) (← expr ns x) (← level l)
  | "restrictIntro", [a, p, x, t, l] =>
      return .restrictIntro (← expr ns a) (← face ns p) (← expr ns x) (← expr ns t) (← level l)
  | "coerce", [a, p, x, t, l] =>
      return .forget (← expr ns a) (← face ns p) (← expr ns x) (← expr ns t) (← level l)
  | "recOr", [a, x, y, p, q, l, i] =>
      return .recOr (← expr ns a) (← expr ns x) (← expr ns y) (← face ns p) (← face ns q)
        (← level l) (.assume i)
  | "rhs", [x, y, a] =>
      return .rhs (← expr ns x) (← expr ns y) (← expr ns a)
  | "appCongr", [a, b, f, g, x] =>
      return .conversion (.appCongr (← expr ns a) (← expr ns b) (← expr ns f) (← expr ns g) (← expr ns x))
  | "boundary", [a, x, t, p, l, i] =>
      return .conversion (.boundary (← expr ns a) (← expr ns x) (← expr ns t) (← face ns p)
        (← level l) (.assume i))
  | "codeCongr", [a, b, l] =>
      return .conversion (.codeCongr (← expr ns a) (← expr ns b) (← level l))
  | "cover", [a, x, y, p, q, i] =>
      return .conversion (.cover (← expr ns a) (← expr ns x) (← expr ns y) (← face ns p)
        (← face ns q) (.assume i))
  | "empty", [a, x, y, t, i, j] =>
      return .conversion (.equalityOnEmpty (← expr ns a) (← expr ns x) (← expr ns y)
        (.zeroNeOne (.eqTrans (← cube ns t) (.eqSymm (.assume i)) (.assume j))))
  | "familyCongr", [a, b, x, y, l, k] =>
      return .conversion (.familyCongr (← expr ns a) (← expr ns b) (← expr ns x) (← expr ns y)
        (← level l) (← level k))
  | "forgetCongr", [a, p, x, t, u, l] =>
      return .conversion (.forgetCongr (← expr ns a) (← face ns p) (← expr ns x) (← expr ns t)
        (← expr ns u) (← level l))
  | "forgetIntro", [a, p, x, t, l] =>
      return .conversion (.forgetIntro (← expr ns a) (← face ns p) (← expr ns x) (← expr ns t) (← level l))
  | "idCongr", [a, b, x, y, s, t, l] =>
      return .conversion (.idCongr (← expr ns a) (← expr ns b) (← expr ns x) (← expr ns y) (← expr ns s)
        (← expr ns t) (← level l))
  | "left", [a, x, y, p, q, i] =>
      return .conversion (.recOrBetaLeft (← expr ns a) (← expr ns x) (← expr ns y) (← face ns p)
        (← face ns q) (.assume i))
  | "piBeta", [a, b, e, x, l, k] =>
      return .conversion (.piBeta (← expr ns a) (← expr ns b) (← expr ns e) (← expr ns x) (← level l)
        (← level k))
  | "piCongr", [a, b, c, d, l, k, m] =>
      return .conversion (.piCongr (← expr ns a) (← expr ns b) (← expr ns c) (← expr ns d) (← level l)
        (← level k) (← level m))
  | "piEta", [a, b, f, g, l, k] =>
      return .conversion (.piEta (← expr ns a) (← expr ns b) (← expr ns f) (← expr ns g) (← level l)
        (← level k))
  | "restrictCongr", [a, b, x, y, p, l] =>
      return .conversion (.restrictCongr (← expr ns a) (← expr ns b) (← expr ns x) (← expr ns y)
        (← face ns p) (← face ns p) (← level l) (.assume 0) (.assume 0))
  | "restrictExt", [a, p, x, t, u, l] =>
      return .conversion (.restrictExt (← expr ns a) (← face ns p) (← expr ns x) (← expr ns t)
        (← expr ns u) (← level l))
  | "right", [a, x, y, p, q, i] =>
      return .conversion (.recOrBetaRight (← expr ns a) (← expr ns x) (← expr ns y) (← face ns p)
        (← face ns q) (.assume i))
  | "shapeAppCongr", [a, f, g, t] =>
      return .conversion (.shapeAppCongr .interval .top (← expr ns a) (← expr ns f) (← expr ns g)
        (← cube ns t) .topIntro)
  | "shapeBeta", [a, e, t, l] =>
      return .conversion (.shapeBeta .interval .top (← expr ns a) (← expr ns e) (← cube ns t)
        (← level l) .topIntro)
  | "shapeCongr", [a, b, l] =>
      return .conversion (.shapeCongr .interval .top (← expr ns a) (← expr ns b) (← level l))
  | "shapeEta", [a, f, g, l] =>
      return .conversion (.shapeEta .interval .top (← expr ns a) (← expr ns f) (← expr ns g) (← level l))
  | "sigmaCongr", [a, b, c, d, l, k, m] =>
      return .conversion (.sigmaCongr (← expr ns a) (← expr ns b) (← expr ns c) (← expr ns d) (← level l)
        (← level k) (← level m))
  | "termRefl", [x, a] =>
      return .conversion (.termRefl (← expr ns x) (← expr ns a))
  | "termSymm", [x, y, a] =>
      return .conversion (.termSymm (← expr ns x) (← expr ns y) (← expr ns a))
  | "termTrans", [x, y, z, a] =>
      return .conversion (.termTrans (← expr ns x) (← expr ns y) (← expr ns z) (← expr ns a))
  | "transport", [x, a, b, l] =>
      return .conversion (.transport (← expr ns x) (← expr ns a) (← expr ns b) (← level l))
  | "typeRefl", [a, l] =>
      return .conversion (.typeRefl (← expr ns a) (← level l))
  | "typeSymm", [a, b, l] =>
      return .conversion (.typeSymm (← expr ns a) (← expr ns b) (← level l))
  | "typeTrans", [a, b, c, l] =>
      return .conversion (.typeTrans (← expr ns a) (← expr ns b) (← expr ns c) (← level l))
  | "codes", [a, b, l] =>
      return .conversion (.codes (← expr ns a) (← expr ns b) (← level l))
  | _, _ => none

private def decode (raw : InputProgram) : Except String Program := do
  let mut ns : Nodes := #[]
  for row in raw.syntax do
    let some n := node ns row | throw s!"bad syntax row {ns.size}"
    ns := ns.push n
  let some gs := raw.contexts.mapM (context ns) | throw "bad context"
  let mut steps := #[]
  for row in raw.steps do
    let some g := gs[row.ctx]? | throw s!"bad context index at {steps.size}"
    let some r := rule ns row | throw s!"bad instruction {row.op} at {steps.size}"
    steps := steps.push (Step.mk g r row.children)
  return ⟨steps, raw.roots⟩

private def describe : Failure → String
  | .invalidRule i => s!"invalid rule at {i}"
  | .wrongArity i => s!"wrong arity at {i}"
  | .badIndex i j => s!"index {j} unavailable at {i}"
  | .wrongPremise i j _ _ => s!"wrong premise {j} at {i}"
  | .wrongGoal i => s!"wrong goal at {i}"
  | .sourceMismatch => "request differs from the prepared source"
  | .declarationMismatch => "declaration or root mismatch"
  | .reportMismatch => "different support"

private def loadJson (α : Type) [Lean.FromJson α] (path : String) : IO α := do
  IO.ofExcept <| Lean.fromJson? (← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile path))

private def reject (label : String) (i : Input) (p : Plan) (r : SourceReplay.Request)
    (c : Program) (want : Failure → Bool) : IO Unit := do
  match Verify.run i p r c with
  | .ok _ => throw (IO.userError s!"unexpected acceptance of {label}")
  | .error e =>
    unless want e do throw (IO.userError s!"{label} rejected for a different reason: {describe e}")
    IO.println s!"rejected {label} ({describe e})"

private def controls (i : Input) (p : Plan) (r : SourceReplay.Request) (c : Program) :
    IO Unit := do
  let tweak := fun (label : String) (mutate : Step → Option Step) (want : Nat → Failure → Bool) => do
    let some idx := c.steps.findIdx? (fun s => (mutate s).isSome)
      | throw (IO.userError s!"missing test site for {label}")
    let some s := c.steps[idx]? | throw (IO.userError "invalid test index")
    let some s' := mutate s | throw (IO.userError "missing replacement")
    reject label i p r {c with steps := c.steps.set! idx s'} (want idx)
  let premise := fun j e => match e with
    | Failure.wrongPremise k .. => k == j
    | _ => false
  tweak "incorrect child" (fun s => match s.rule, s.children with
    | .lam .., [a, b, _] => some {s with children := [a, b, a]}
    | _, _ => none) premise
  tweak "level outside the stack" (fun s => match s.rule with
    | .universe l => some {s with rule := .universe (.succ (.succ l))}
    | _ => none) fun j e => match e with
      | .invalidRule k => k == j
      | _ => false
  tweak "altered restriction datum" (fun s => match s.rule with
    | .forget a φ _ t l => some {s with rule := .forget a φ .unit t l}
    | _ => none) premise
  tweak "wrong cover evidence" (fun s => match s.rule with
    | .recOr a x y φ ψ l _ => some {s with rule := .recOr a x y φ ψ l .topIntro}
    | _ => none) fun j e => match e with
      | .invalidRule k => k == j
      | _ => false
  let root := r.root
  let u :: rest := root.proofUses | throw (IO.userError "missing imported assertion")
  let fake := {u with expected := .isContext ⟨[], [], []⟩}
  let changed := {root with proofUses := fake :: rest}
  let mismatch := fun e => match e with
    | Failure.sourceMismatch => true
    | _ => false
  reject "changed imported assertion" i p {r with root := changed} c mismatch
  reject "missing conversion consultation" i p
    {r with root := {root with conversionUses := root.conversionUses.drop 1}} c mismatch
  let .lam _ body := root.value | throw (IO.userError "missing FunExt binder")
  reject "removed FunExt argument" i p {r with root := {root with value := body}} c mismatch
  let a :: b :: more := c.roots | throw (IO.userError "missing proof roots")
  reject "another declaration's proof" i p r {c with roots := b :: a :: more} fun e =>
    match e with
    | .declarationMismatch => true
    | _ => false

def main (args : List String) : IO Unit := do
  let capture :: trusted :: request :: proof :: opts := args
    | throw (IO.userError "expected CAPTURE PLAN REQUEST PROOF [--controls]")
  unless opts.isEmpty || opts == ["--controls"] do throw (IO.userError "invalid options")
  let i ← loadJson Input capture
  let p ← loadJson Plan trusted
  let r ← loadJson SourceReplay.Request request
  let raw ← loadJson InputProgram proof
  let c ← IO.ofExcept (decode raw)
  IO.println s!"{c.steps.size} proof rows, {c.roots.length} roots"
  match Semantics.FinalitySection.certify.{1,1,1} i p r c with
  | .error e => throw (IO.userError (describe e))
  | .ok checked =>
    let d :: prior := checked.val | throw (IO.userError "empty result")
    IO.println s!"{d.key.source.name}, {prior.length+1} declarations derived"
    unless prior.length == 36 && d.footprint.proofDeps.declarations.length == 7 &&
        d.footprint.conversionDeps.declarations.length == 19 && d.reportedAssumptions.isEmpty do
      throw (IO.userError "unexpected source report")
    IO.println "7 direct references, 19 consultations, no external assumption, explicit FunExt"
    IO.println "Section conditional on IsSoundModel at [0]/3, no model executed"
    if opts == ["--controls"] then controls i p r c
