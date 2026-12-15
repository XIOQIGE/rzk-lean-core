import RzkCore.C1.Substitution
import RzkCore.CheckedSubstitutionInterchange

namespace RzkCore.C1.SubstitutionTests

private inductive Face (k : Nat) where
  | top : Face k
  | eq : IntervalExpr k → IntervalExpr k → Face k

private def Face.pull (σ : ShapeTuple m k) : Face k → Face m
  | .top => .top
  | .eq s t => .eq (s.subst σ) (t.subst σ)

private instance : GuardAction Face where
  subst := Face.pull
  subst_id face := by cases face <;> simp [Face.pull]
  subst_comp face τ σ := by cases face <;> simp [Face.pull, IntervalExpr.subst_comp]

private abbrev Term (a : Scope mode) := Tm IntervalExpr Face a
private abbrev TypeAt (a : Scope mode) (level : Nat) := Ty IntervalExpr Face a level

private abbrev Two : Scope .flat := .root .flat 2

private def skip : Substitution Face Two Two :=
  .root () fun i => if i.val = 0 then .var ⟨1, by decide⟩ else .star

-- A variable replacement returns its component immediately, even when that component
-- itself mentions another position in the input block.
example : (Tm.var ⟨0, by decide⟩ : Term Two).subst skip = .var ⟨1, by decide⟩ := rfl

example : (Tm.var ⟨0, by decide⟩ : Term Two).subst skip ≠ .star := by
  change (Tm.var ⟨1, by decide⟩ : Term Two) ≠ .star
  intro h
  cases h

example : (Tm.var ⟨0, by decide⟩ : Term Two).subst (skip.comp skip) = .star := rfl

private abbrev Base : Scope .directed := .root (.directed 1) 1
private abbrev AtZero : Scope .directed := .root (.directed 0) 1

private def atZero : Rename Base AtZero :=
  .root (fun _ => .zero) id

private def w : Term Base := .line (.coord ⟨0, by decide⟩)

private def wSection : Term Base.bind :=
  .lam (.mk (.family (.var ⟨1, by decide⟩)) (.family (.var ⟨2, by decide⟩))) (.var ⟨2, by decide⟩)

private def wBinder : Substitution Face Base.bind Base :=
  Substitution.single w

private def wSectionAtZero : Term AtZero :=
  .lam (.mk (.family (.line .zero)) (.family (.var ⟨1, by decide⟩))) (.var ⟨1, by decide⟩)

-- The family slot sees the reindexed image, and the body sees its own bound variable.
example : (wSection.subst wBinder).reindex atZero = wSectionAtZero := rfl

example :
    (wSection.reindex (Substitution.shapePart (Substitution.post atZero wBinder))).subst
      (Substitution.termPart (Substitution.post atZero wBinder)) = wSectionAtZero :=
  (wSection.subst_mixed atZero wBinder).symm.trans rfl

example :
    (wSection.subst wBinder).reindex atZero ≠
      (.lam (.mk (.family (.line .one)) (.family (.var ⟨1, by decide⟩))) (.var ⟨1, by decide⟩) : Term AtZero) := by
  change wSectionAtZero ≠ _
  intro h
  cases h

private def moving : Extension IntervalExpr Face Base.bind 1 0 :=
  .mk 1 (.eq (.coord ⟨1, by decide⟩) .zero) .marked
    (.cons (.eq (.coord ⟨0, by decide⟩) .zero) (.var ⟨1, by decide⟩)
      (.cons (.eq .zero .zero) (.line (.coord ⟨1, by decide⟩)) .nil))
    (.moving (.var ⟨2, by decide⟩))

private def movingAtZero : Extension IntervalExpr Face AtZero 1 0 :=
  .mk 1 (.eq (.coord ⟨0, by decide⟩) .zero) .marked
    (.cons (.eq .zero .zero) (.line .zero)
      (.cons (.eq .zero .zero) (.line (.coord ⟨0, by decide⟩)) .nil))
    (.moving (.var ⟨1, by decide⟩))

-- Two now-coincident guards retain both ordered assignments. The fresh shape coordinate
-- and the observer's value variable are retained by their respective lifts.
example : (moving.subst wBinder).reindex atZero = movingAtZero := rfl

example :
    (moving.reindex (Substitution.shapePart (Substitution.post atZero wBinder))).subst
      (Substitution.termPart (Substitution.post atZero wBinder)) = movingAtZero :=
  (moving.subst_mixed atZero wBinder).symm.trans rfl

example : movingAtZero ≠
    (.mk 1 (.eq (.coord ⟨0, by decide⟩) .zero) .marked
      (.cons (.eq .zero .zero) (.line (.coord ⟨0, by decide⟩))
        (.cons (.eq .zero .zero) (.line .zero) .nil))
      (.moving (.var ⟨1, by decide⟩))) := by
  intro h
  cases h

private abbrev Child := Scope.locked Base .R (.directed 2) 1
private abbrev ChildAtZero := Scope.locked AtZero .R (.directed 1) 1
private abbrev FlatChild (letter : Lock .directed .flat) := Scope.locked Base letter .flat 0

private def parentImage : Substitution Face Base AtZero := .root (fun _ => .zero) (fun _ => .star)

private def childOne : Substitution Face Child ChildAtZero :=
  .locked parentImage (fun _ => .one) (fun _ => .line .one)

private def childZero : Substitution Face Child ChildAtZero :=
  .locked parentImage (fun _ => .zero) (fun _ => .line .zero)

private def opening : Term Child :=
  .openBox .R (.family (.openBox .R .unit (.line (.coord ⟨0, by decide⟩)))) (.var ⟨0, by decide⟩)

private def childOrdinary : Substitution Face Child Child :=
  .locked (.root (ShapeTuple.id 1) (fun _ => .star)) (ShapeTuple.id 2) (fun _ => .star)

private def childShape : Rename Child ChildAtZero :=
  .locked atZero (fun _ => .one) id

private def opened : Term ChildAtZero :=
  .openBox .R (.family (.openBox .R .unit (.line .zero))) .star

example : opening.subst childOne = opened := rfl
example : opening.subst childZero = opened := rfl

example :
    (opening.reindex (Substitution.shapePart (Substitution.post childShape childOrdinary))).subst
      (Substitution.termPart (Substitution.post childShape childOrdinary)) = opened :=
  (opening.subst_mixed childShape childOrdinary).symm.trans rfl

-- The lock cases differ despite equal endpoint modes.
example : Substitution Face (FlatChild .H) (FlatChild .Q) → False := by
  intro map
  nomatch map

example : Substitution Face (FlatChild .H) (FlatChild .H) :=
  Substitution.identity _

-- Unlike opening, direct local variable lookup uses the active entries.
example : (Tm.var ⟨0, by decide⟩ : Term Child).subst childOne ≠ (Tm.var ⟨0, by decide⟩ : Term Child).subst childZero := by
  change (Tm.line .one : Term ChildAtZero) ≠ .line .zero
  intro h
  cases h

private def genericExtension (scope : Scope .directed) : Extension IntervalExpr Face scope 1 0 :=
  .mk 1 .top .unit .nil .plain

private def c1Argument : Term Base :=
  .eval (genericExtension Base) (.var ⟨0, by decide⟩) (fun _ => .coord ⟨0, by decide⟩)

private def c1Arrow : TypeAt Base.bind 0 :=
  .extension (.mk 1 .top .unit
    (.cons (.eq (.coord ⟨1, by decide⟩) .zero) (.var ⟨1, by decide⟩)
      (.cons (.eq (.coord ⟨1, by decide⟩) .one) .star .nil)) .plain)

private def c1Pi : TypeAt Base.bind 0 := .pi (.mk c1Arrow .unit)

private def c1PiAtZero : TypeAt AtZero 0 :=
  .pi (.mk (.extension (.mk 1 .top .unit
    (.cons (.eq (.coord ⟨0, by decide⟩) .zero)
      (.eval (genericExtension (AtZero.extendShapes 1)) (.var ⟨0, by decide⟩) (fun _ => .zero))
      (.cons (.eq (.coord ⟨0, by decide⟩) .one) .star .nil)) .plain)) .unit)

private def c1TermMap : Substitution Face Base.bind Base := Substitution.single c1Argument

-- Raw common-fragment comparison for #1612. An unmarked interval arrow displays
-- its two endpoint clauses, encoded by nested restrictions in the legacy syntax.
-- The legacy source uses de Bruijn indices, so the new coordinate is 0.
-- Erasure drops the explicit extension label on shape application.
private def eraseInterval (r : IntervalExpr k) : Option CubeTerm :=
  (r.subst fun i => .coord i.rev).toCube

private def eraseFace : Face k → Option Tope
  | .top => some .top
  | .eq r s => return .eq (← eraseInterval r) (← eraseInterval s)

mutual

private def eraseType : {mode : Mode} → {scope : Scope mode} → {level : Nat} →
    TypeAt scope level → Option Expr
  | _, _, _, .unit => some .unitType
  | _, _, _, .pi (.mk domain body) => return .pi (← eraseType domain) (← eraseType body)
  | _, _, _, .extension (.mk 1 .top body patches .plain) =>
    return .shapePi .interval .top (← erasePatches patches (← eraseType body))
  | _, _, _, _ => none

private def eraseTerm : {mode : Mode} → {scope : Scope mode} → Term scope → Option Expr
  | _, _, .var index => some (.var index.rev.val)
  | _, _, .star => some .unit
  | _, _, .eval (.mk 1 .top .unit .nil .plain) term tuple =>
    return .shapeApp (← eraseTerm term) (← eraseInterval (tuple 0))
  | _, _, _ => none

private def erasePatches {scope : Scope .directed} : Patches IntervalExpr Face scope → Expr → Option Expr
  | .nil, carrier => some carrier
  | .cons face body tail, carrier => do
    let restriction := Expr.restrict carrier (← eraseFace face) (← eraseTerm body)
    erasePatches tail restriction

end

private def legacyArgument : Expr := .shapeApp (.var 0) (.var 0)

private def legacyPi : Expr :=
  .pi (.shapePi .interval .top
    (.restrict (.restrict .unitType (.eq (.var 0) .zero) (.var 0))
      (.eq (.var 0) .one) .unit)) .unitType

private def legacyPiAtZero : Expr :=
  .pi (.shapePi .interval .top
    (.restrict (.restrict .unitType (.eq (.var 0) .zero) (.shapeApp (.var 0) .zero))
      (.eq (.var 0) .one) .unit)) .unitType

private def legacyAtZero : CubeSubst [] [.interval] := .single .zero

example : eraseType c1Pi = some legacyPi := rfl
example : eraseType c1PiAtZero = some legacyPiAtZero := rfl
example : eraseTerm c1Argument = some legacyArgument := rfl
example : eraseTerm w = none := rfl
example : eraseType (.extension movingAtZero) = none := rfl

example : (c1Pi.subst c1TermMap).reindex atZero = c1PiAtZero := rfl

example :
    (c1Pi.reindex (Substitution.post atZero c1TermMap).shapePart).subst
      (Substitution.post atZero c1TermMap).termPart = c1PiAtZero :=
  (c1Pi.subst_mixed atZero c1TermMap).symm.trans rfl

example : ((legacyPi.substTerm [.interval] (TermSubst.single legacyArgument)).substCube legacyAtZero) =
    legacyPiAtZero := rfl

example :
    (legacyPi.substCube legacyAtZero).substTerm [] ((TermSubst.single legacyArgument).reindexCube legacyAtZero) =
      legacyPiAtZero :=
  (legacyPi.substTerm_substCube (TermSubst.single legacyArgument) legacyAtZero).symm.trans rfl

example : eraseType ((c1Pi.subst c1TermMap).reindex atZero) =
    some ((legacyPi.substTerm [.interval] (TermSubst.single legacyArgument)).substCube legacyAtZero) := rfl

example :
    eraseType ((c1Pi.reindex (Substitution.shapePart (Substitution.post atZero c1TermMap))).subst
      (Substitution.termPart (Substitution.post atZero c1TermMap))) =
      some ((legacyPi.substCube legacyAtZero).substTerm []
        ((TermSubst.single legacyArgument).reindexCube legacyAtZero)) := by
  rw [← c1Pi.subst_mixed, ← legacyPi.substTerm_substCube]
  rfl

private def legacyTarget : RzkCore.Context := ⟨[.interval], [], [(.id, .unitType)]⟩
private def legacySource : RzkCore.Context := legacyTarget.withTerm .unitType
private def legacyJudgment : RzkCore.Judgment := .isType legacySource legacyPi .zero

-- Use the actual judgment-level theorem from #1612 at the shared raw slot.
example :
    (legacyJudgment.substTerm legacyTarget.types (TermSubst.single legacyArgument)).reindexCube
        (legacyJudgment.cubeMapAfterTerm legacyTarget.types (TermSubst.single legacyArgument) legacyAtZero rfl) =
      (legacyJudgment.reindexCube (ShapeContextMap.substitution legacyAtZero (by rfl))).substTerm
        ((legacySource.retype legacyTarget.types).substCube legacyAtZero).types
        ((TermSubst.single legacyArgument).reindexCube legacyAtZero) :=
  legacyJudgment.substTerm_substCube legacyTarget.types (TermSubst.single legacyArgument) legacyAtZero rfl

private def lookupContext : Context IntervalExpr Face (.root (.directed 1) 2) :=
  .root (.directed .top) (.snoc (.snoc .nil .marked) (.family (.var ⟨0, by decide⟩)))

example : lookupContext.lookup ⟨1, by decide⟩ =
    ⟨0, .family (.var ⟨0, by decide⟩)⟩ :=
  (lookupContext.lookup_subst_prefix ⟨1, by decide⟩).trans rfl

end RzkCore.C1.SubstitutionTests
