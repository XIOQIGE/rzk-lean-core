import RzkCore.C1.Entails

/-! Focused checks for whole-chain tope entailment and shape substitution. -/

open RzkCore.C1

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

private def lower : Tope 1 := .le (.coord 0) .zero
private def upper : Tope 1 := .le .one (.coord 0)
private def endpoints : Tope 1 := .or lower upper

private def edge := rising 1
private def repeatedEdge := rising 2

-- Both vertices lie in the union, while the edge fails its whole-chain test.
example : endpoints.eval (Chain.constant (edge.vertex 0) 0) = true := by decide
example : endpoints.eval (Chain.constant (edge.vertex 1) 0) = true := by decide
example : (Tope.top : Tope 1).eval edge = true := rfl
example : endpoints.eval edge = false := by decide

example : ¬ (Tope.top : Tope 1).Entails endpoints := by
  intro h
  have he := h 1 edge rfl
  rw [show endpoints.eval edge = false by decide] at he
  contradiction

example : (Tope.top : Tope 1).checkEntails endpoints = false := by decide
example :
    ((Tope.top : Tope 1).findCounterexample endpoints).map (List.map fun x => x 0) =
      some [false, true] := by decide
example : lower.checkEntails endpoints = true := by decide
example : upper.checkEntails endpoints = true := by decide
example : (Tope.and lower upper).checkEntails .bot = true := by decide

example : repeatedEdge.strictVertices.length = 2 := by decide
example : (Chain.constant (edge.vertex 0) 4).strictVertices.length = 1 := by decide
example : endpoints.eval repeatedEdge = false := by decide
example : endpoints.evalOn repeatedEdge.strictVertices = endpoints.eval repeatedEdge :=
  endpoints.eval_strictVertices repeatedEdge

-- The enumeration includes the diagonal jumps as well as saturated chains.
example : (strictChains 0).length = 1 := by decide
example : (strictChains 1).length = 3 := by decide
example : (strictChains 2).length = 11 := by decide

private def atZero : ShapeTuple 0 1 := ShapeTuple.constant fun _ => false
private def atOne : ShapeTuple 0 1 := ShapeTuple.constant fun _ => true
private def collapse : ShapeTuple 1 1 := ShapeTuple.constant fun _ => false

example : (edge.map collapse).strictVertices.length = 1 := by decide
example : (endpoints.subst collapse).eval edge = true := by decide

example : (Tope.top : Tope 0).checkEntails .bot = false := by decide
example : (Tope.top : Tope 0).checkEntails (.le .zero .one) = true := by decide
example : (Tope.top : Tope 0).checkEntails (endpoints.subst atZero) = true := by decide
example : (Tope.top : Tope 0).checkEntails (lower.subst atOne) = false := by decide

private def coordEqualsZero : Tope 1 := .and lower (.le .zero (.coord 0))

example : lower.checkEntails coordEqualsZero = true := by decide
example : (Tope.top : Tope 1).checkEntails coordEqualsZero = false := by decide

private def joinCoords : ShapeTuple 2 1 := fun _ => .join (.coord 0) (.coord 1)

example : (lower.subst joinCoords).Entails (endpoints.subst joinCoords) :=
  (Tope.checkEntails_eq_true_iff lower endpoints).mp (by decide) |>.subst joinCoords

example : (lower.subst joinCoords).checkEntails (endpoints.subst joinCoords) = true := by decide
example : (endpoints.subst joinCoords).checkEntails (lower.subst joinCoords) = false := by decide

example : endpoints.subst ((ShapeTuple.diagonal 2).comp joinCoords) =
      (endpoints.subst joinCoords).subst (ShapeTuple.diagonal 2) :=
  endpoints.subst_comp (ShapeTuple.diagonal 2) joinCoords

-- The two-face guard from the #705 regression list, in C1 shape coordinates.
-- C1 uses directed chains. Its comparison by cases cannot be reused as
-- a totality rule for the separate auxiliary lattice sort.
private def t : IntervalExpr 2 := .coord 0
private def s : IntervalExpr 2 := .coord 1
private def rightFace : Tope 2 := .le .one t
private def bottomFace : Tope 2 := .le s .zero
private def horn : Tope 2 := .or rightFace bottomFace
private def bound : Tope 2 := .le s t
private def opposite : Tope 2 := .or (.le t .zero) (.le .one s)

example : rightFace.checkEntails bound = true := by decide
example : bottomFace.checkEntails bound = true := by decide
example : horn.checkEntails bound = true := by decide
example : (Tope.top : Tope 2).checkEntails bound = false := by decide
example : opposite.checkEntails bound = false := by decide

-- At (t,s) = (0,1) reversing the guard admits a countervaluation.
private def badCorner : Chain 2 0 := .constant (fun i => decide (i.val = 1)) 0
example : opposite.eval badCorner = true ∧ bound.eval badCorner = false ∧
    horn.eval badCorner = false := by decide

example (σ : ShapeTuple k 2) : (horn.subst σ).Entails (bound.subst σ) :=
  (Tope.checkEntails_eq_true_iff horn bound).mp (by decide) |>.subst σ

-- Identification makes the bound tautological but leaves a genuine guard.
example : (Tope.top : Tope 1).checkEntails (bound.subst (ShapeTuple.diagonal 2)) = true := by
  decide
example : (Tope.top : Tope 1).checkEntails (horn.subst (ShapeTuple.diagonal 2)) = false := by
  decide
