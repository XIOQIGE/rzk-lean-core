import RzkSource.Functions.ConditionalGuard
import Semantics.Examples.HorizontalInterval

open RzkCore RzkCore.FullVerify RzkSource.Functions.ConditionalGuard

namespace ConditionalGuardTests

private def L : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def square : Cube := .prod .interval .interval
private def Ξ : CubeCtx := [.interval, square, .interval]
private def q : CubeTerm := .var 1
private def m : CubeTerm := .var 0
private def n : CubeTerm := .var 2
private def t : CubeTerm := .fst q
private def s : CubeTerm := .snd q
private def left := Tope.le s m
private def right := Tope.le s n
private def reversed := Tope.le n s
private def Φ (branch : Tope) : TopeCtx := [.le m t, .disj left branch, .le n t]
private def goal := Tope.le s t

private def leftPath := TopeCert.leTrans m (.assume 0) (.assume 1)
private def rightPath := TopeCert.leTrans n (.assume 0) (.assume 3)
private def splitCert (branch : Tope) : TopeCert :=
  .disjElim left branch (.assume 1) leftPath rightPath

#guard IntervalOrderSearch.search Ξ (Φ right) goal = none
#guard IntervalOrderSearch.search Ξ (left :: Φ right) goal = some leftPath
#guard IntervalOrderSearch.search Ξ (right :: Φ right) goal = some rightPath
private theorem searchComputed : search Ξ (Φ right) 1 goal = .ok (splitCert right) := by
  have h : (search Ξ (Φ right) 1 goal).toOption = some (splitCert right) := by decide +kernel
  cases e : search Ξ (Φ right) 1 goal <;> simp_all [Except.toOption]
#guard verifyTopeCert Ξ (Φ right) (splitCert right) goal

#guard IntervalOrderSearch.search Ξ (left :: Φ reversed) goal = some leftPath
#guard IntervalOrderSearch.search Ξ (reversed :: Φ reversed) goal = none
#guard !verifyTopeCert Ξ (reversed :: Φ reversed) rightPath goal
#guard match search Ξ (Φ reversed) 1 goal with
  | .error .rightSearchFailed => true
  | _ => false
example : search Ξ (Φ right) 0 goal = .error .unsupportedSplit := rfl
example : search Ξ (Φ right) 3 goal = .error .unsupportedSplit := rfl
example : search Ξ (Φ right) 1 (.eq s t) = .error .unsupportedGoal := rfl

private def shift := CubeSubst.weaken .unit Ξ

example : verifyTopeCert (.unit :: Ξ) (TopeCtx.subst shift (Φ right))
    ((splitCert right).subst shift) (goal.subst shift) = true :=
  search_subst shift searchComputed

-- rzk-shott 76c5b0c, 02-simplicial-type-theory.rzk.md:21–25.
-- The outer binder p = (t,s) uses the directed Δ² guard s ≤ t.
private def triangle : Tope := .le (.snd (.var 0)) (.fst (.var 0))
private def inner (bound : CubeTerm) : Tope := .le (.var 0) bound
private def fiber (bound : CubeTerm) : Expr := .shapePi .interval (inner bound) .unitType
private def body (bound : CubeTerm) : Expr := .shapeLam .interval (inner bound) .unit
private def genericBound : CubeTerm := .snd (.var 1)
private def instantiatedBound : CubeTerm := .snd (.var 2)
private def fn : Expr := .shapeLam square triangle (body genericBound)

private def core (rule : Verify.Rule) (children : List Proof := []) : Proof :=
  .node (.core rule) children

private def base := core .base
private def unitType := Proof.node .unitType [base]
private def unitTerm := Proof.node .unit [base]
private def fiberProof (bound : CubeTerm) : Proof :=
  core (.shapePi .interval (inner bound) .unitType .zero) [base, unitType]
private def functionProof : Proof :=
  core (.shapeLam square triangle (fiber genericBound) (body genericBound) .zero)
    [base, fiberProof genericBound,
      core (.shapeLam .interval (inner genericBound) .unitType .unit .zero)
        [base, unitType, unitTerm]]

private def app (branch : Tope) : Application :=
  ⟨⟨Ξ, Φ branch, []⟩, square, triangle, fiber genericBound, fn, q, 1, functionProof⟩

private def fnJudgment (branch : Tope) : Judgment :=
  .hasType (app branch).ctx fn (.shapePi square triangle (fiber genericBound))

private def appJudgment (branch : Tope) : Judgment :=
  .hasType (app branch).ctx (.shapeApp fn q) (fiber instantiatedBound)

private def appProof (branch : Tope) : Proof :=
  core (.shapeApp square triangle (fiber genericBound) fn q (splitCert branch)) [functionProof]

private def check := (checker L).verify

#guard checkCubeTyping Ξ q square
#guard check (fnJudgment right) functionProof
#guard check (fnJudgment reversed) functionProof
#guard (app right).judgment rfl = appJudgment right
#guard check (appJudgment right) (appProof right)

private def checked : Application.Checked L (app right) := ⟨rfl, appProof right, rfl⟩

private theorem appComputed : (app right).check L = .ok checked := by
  have sorted : checkCubeTyping (app right).ctx.cubes (app right).point (app right).cube = true :=
    rfl
  unfold Application.check
  rw [dite_eq_left sorted]
  change ((search Ξ (Φ right) 1 goal).mapError Application.Error.guard >>= _) = .ok checked
  rw [searchComputed]
  rfl

example : Derivable L (appJudgment right) := (Application.check_sound appComputed).2

private def failsWith (a : Application) (reason : Application.Error) : Bool :=
  match a.check L with
  | .error e => decide (e = reason)
  | .ok _ => false

#guard failsWith (app reversed) (.guard .rightSearchFailed)
#guard !check (appJudgment reversed) (appProof reversed)
#guard failsWith {app right with splitIndex := 0} (.guard .unsupportedSplit)
#guard failsWith {app right with point := .star} .pointSort
#guard failsWith {app right with fnProof := base} .replay

-- The alternative fiber forms, but the application rule produces A(q).
private def otherBound : CubeTerm := .fst (.var 2)
#guard check (.isType (app right).ctx (fiber otherBound) .zero) (fiberProof otherBound)
#guard !check (.hasType (app right).ctx (.shapeApp fn q) (fiber otherBound)) (appProof right)

open Semantics Semantics.ShapeContexts

private def I := horizontalInterval

-- The countervaluation has q = (0,1) and m = n = 0 at degree (0,0).
private def valuation : Points (I.diagram.obj 0 0) Ξ := by
  refine ⟨fun
    | 0 => .point (I.zero 0 0)
    | 1 => .pair (.point (I.zero 0 0)) (.point (I.one 0 0))
    | 2 => .point (I.zero 0 0)
    | _ => .star, ?_⟩
  intro i
  match i with
  | 0 => exact .point _
  | 1 => exact .pair (.point _) (.point _)
  | 2 => exact .point _
  | _ + 3 => exact .star

private theorem reversedSatisfiable : satisfies I valuation (Φ reversed) := by
  intro ψ h
  simp only [Φ, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (holds_le_iff I rfl rfl).2 (I.refl (I.zero 0 0))
  · exact .inr ((holds_le_iff I rfl rfl).2 (I.zero_le (I.one 0 0)))
  · exact (holds_le_iff I rfl rfl).2 (I.refl (I.zero 0 0))

example : ¬ TopeEntails Ξ (Φ reversed) goal := by
  intro entailed
  have atPoint := entails_sound I entailed valuation reversedSatisfiable
  have order : I.le (I.one 0 0) (I.zero 0 0) := (holds_le_iff I rfl rfl).1 atPoint
  exact I.zero_ne_one 0 0 (I.antisymm (I.zero_le (I.one 0 0)) order)

#print axioms search_verify
#print axioms search_ok_iff
#print axioms search_subst
#print axioms Application.check_sound

end ConditionalGuardTests
