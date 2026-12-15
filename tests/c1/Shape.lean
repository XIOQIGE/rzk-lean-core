import RzkCore.C1.Shape

/-! Focused checks for the C1 interval fragment and its legacy cube overlap. -/

open RzkCore RzkCore.C1

private def rising (n : Nat) : Chain 1 n where
  vertex i _ := decide (i.val = n)
  monotone := by
    intro a b hab i
    change a.val ≤ b.val at hab
    have hb := b.isLt
    by_cases ha : a.val = n
    · have h : b.val = n := by omega
      simp [ha, h]
    · simp [ha]

private def edge := rising 1

private def diagonal := edge.map (ShapeTuple.diagonal 2)

example :
    diagonal.vertex 0 0 = false ∧ diagonal.vertex 0 1 = false ∧
    diagonal.vertex 1 0 = true ∧ diagonal.vertex 1 1 = true := by decide

example : diagonal.vertex 0 ≠ diagonal.vertex 1 := by
  intro same
  have h := congrFun same 0
  change false = true at h
  contradiction

private def repeated := rising 2

example : (repeated.map (ShapeTuple.diagonal 2)).vertex 0 =
    (repeated.map (ShapeTuple.diagonal 2)).vertex 1 := rfl

example : (repeated.map (ShapeTuple.diagonal 2)).vertex 2 1 = true := rfl

private def fixed : Point 2 := fun i => decide (i.val = 1)

example : edge.map (ShapeTuple.constant fixed) = Chain.constant fixed 1 :=
  edge.map_constant fixed

example : (edge.map (ShapeTuple.constant fixed)).vertex 1 0 = false ∧
    (edge.map (ShapeTuple.constant fixed)).vertex 1 1 = true := by decide

private def emptyVertex : Point 0 := Fin.elim0

example : edge.map (Fin.elim0 : ShapeTuple 1 0) = Chain.constant emptyVertex 1 := by
  apply Chain.ext
  funext a i
  exact Fin.elim0 i

example :
    ((Chain.constant emptyVertex 0).map
      (ShapeTuple.constant fixed)).vertex 0 1 = true := rfl

private def latticeTuple : ShapeTuple 2 1 :=
  fun _ => .join (.coord 0) (.coord 1)

private def latticeExpr : IntervalExpr 1 := .meet (.coord 0) .one

example : (latticeExpr.subst latticeTuple).eval fixed = true := rfl

example :
    latticeExpr.eval (latticeTuple.eval fun _ => false) = false := rfl

example : (latticeExpr.subst latticeTuple).eval fixed =
    latticeExpr.eval (latticeTuple.eval fixed) :=
  latticeExpr.eval_subst latticeTuple fixed

example : (edge.map ((ShapeTuple.diagonal 2).comp latticeTuple)).vertex 1 0 = true := rfl

example : edge.map ((ShapeTuple.diagonal 2).comp latticeTuple) =
    ((edge.map (ShapeTuple.diagonal 2)).map latticeTuple) :=
  edge.map_comp _ _

private def cubeDuplicate : CubeSubst (intervalCubeCtx 1) (intervalCubeCtx 2) :=
  CubeSubst.cons (.var (i := 0) (by decide)) (CubeSubst.id (intervalCubeCtx 1))

private theorem duplicate_agrees (i : Fin 2) :
    ((ShapeTuple.diagonal 2) i).toCube = some (cubeDuplicate.apply i.val) := by
  have hi := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 := by omega
  rcases cases with h | h <;> rw [h] <;> rfl

example :
    ((IntervalExpr.coord (1 : Fin 2)).subst (ShapeTuple.diagonal 2)).toCube =
      some ((CubeTerm.var 1).subst cubeDuplicate) :=
  IntervalExpr.toCube_subst _ cubeDuplicate duplicate_agrees rfl

example : checkCubeTyping (intervalCubeCtx 2) (.var 1) .interval = true :=
  IntervalExpr.toCube_checked (e := IntervalExpr.coord (1 : Fin 2)) rfl

example : checkCubeTyping (intervalCubeCtx 2) (.var 2) .interval = false := by decide

example : checkCubeTyping (intervalCubeCtx 0) .zero .interval = true :=
  IntervalExpr.toCube_checked (e := (.zero : IntervalExpr 0)) rfl

example : checkCubeTyping (intervalCubeCtx 0) .one .interval = true :=
  IntervalExpr.toCube_checked (e := (.one : IntervalExpr 0)) rfl

example : checkCubeTyping (intervalCubeCtx 1) (.snd (.pair .zero (.var 0))) .interval =
    true := by decide

example : checkCubeTyping (intervalCubeCtx 1) (.snd (.var 0)) .interval = false := by decide

example : (IntervalExpr.meet (IntervalExpr.coord (0 : Fin 1)) .one).toCube = none := rfl

example : (IntervalExpr.join (.zero : IntervalExpr 0) .one).toCube = none := rfl
