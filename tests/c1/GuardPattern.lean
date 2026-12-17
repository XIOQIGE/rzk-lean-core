import RzkCore.C1.GuardPattern

/-! C2a §5 formula test controls. In the main examples the context is a ; i,
with a in the base and i the extension coordinate. -/
namespace RzkCore.C1.GuardPattern.Tests

private abbrev γ : Tope 1 := .top
private abbrev a : IntervalExpr 2 := .coord 0
private abbrev i : IntervalExpr 2 := .coord 1
private abbrev lhs : Tope 2 := .le a i
private abbrev oldChange : Tope 2 := .le (.join a .zero) i
private abbrev freshChange : Tope 2 := .le a (.join i .zero)
private abbrev constant : Tope 2 := .le .zero i

/-- The same fresh slot is kept, even though the literal guards differ. -/
theorem old_slot :
    lhs ≠ oldChange ∧ CommonList γ 1 [lhs] [oldChange] := by
  rw [← list_iff]
  decide

/-- Agreement on *all* chains does not imply a common syntactic template. -/
theorem fresh_slot :
    lhs.Entails freshChange ∧ freshChange.Entails lhs ∧
      ¬ CommonList γ 1 [lhs] [freshChange] := by
  rw [← Tope.checkEntails_eq_true_iff, ← Tope.checkEntails_eq_true_iff, ← list_iff]
  decide

example {n : Nat} (c : Chain 2 n) :
    [lhs, constant].map (fun x => x.eval c) =
      [oldChange, constant].map (fun x => x.eval c) :=
  checks_eval (γ := γ) (r := 1) (by decide) rfl

/-- An absorbed occurrence of a fresh variable is still part of the tree. -/
example :
    check γ 1 (.le (.meet a .zero) i) constant = true ∧
    check γ 1 (.le (.meet i .zero) i) constant = false ∧
    check γ 1 (.and lhs .top) lhs = false ∧
    check γ 1 (.le a i) (.le i a) = false := by decide

/-- With two fresh coordinates, a change of name across positions is detectable. -/
example : check (.top : Tope 0) 2 (.le a i) (.le i a) = false := by decide

example :
    checks γ 1 [lhs, lhs, freshChange] [oldChange, oldChange, freshChange] = true ∧
    checks γ 1 [lhs, lhs, freshChange] [oldChange, freshChange, oldChange] = false ∧
    checks γ 1 [lhs, lhs, freshChange] [oldChange, freshChange] = false := by decide

private abbrev fixedBase : Tope 1 := .le (.coord 0) .zero
private abbrev fixedDomain : Tope 2 := .le a .zero

/-- On this domain a = 0. A patch's old leaves still compare in the *base*. -/
theorem base_before_domain :
    (fixedDomain.and lhs).Entails (fixedDomain.and constant) ∧
    (fixedDomain.and constant).Entails (fixedDomain.and lhs) ∧
    checks γ 1 [fixedDomain, lhs] [fixedDomain, constant] = false ∧
    checks fixedBase 1 [fixedDomain, lhs] [fixedDomain, constant] = true := by
  rw [← Tope.checkEntails_eq_true_iff, ← Tope.checkEntails_eq_true_iff]
  decide

private abbrev z : ShapeTuple 0 1 := fun _ => .zero
private abbrev zz : ShapeTuple 0 1 := fun _ => .join .zero .zero

/-- Two previously distinct faces become literally equal after z. Substitution
of equal but distinct tuples retains both slots, never just the first. -/
theorem collision :
    lhs ≠ constant ∧
    [lhs, constant].map (Tope.subst (z.extend 1)) =
      [constant.subst (z.extend 1), constant.subst (z.extend 1)] ∧
    checks (.top : Tope 0) 1 ([lhs, constant].map (Tope.subst (z.extend 1)))
      ([oldChange, constant].map (Tope.subst (zz.extend 1))) = true ∧
    checks (.top : Tope 0) 1 ([lhs, constant].map (Tope.subst (z.extend 1)))
      ([oldChange].map (Tope.subst (zz.extend 1))) = false := by
  refine ⟨by decide, rfl, ?_, rfl⟩
  have d : Agree .top z zz := by
    intro _
    exact ⟨(Tope.checkEntails_eq_true_iff ..).mp rfl,
      (Tope.checkEntails_eq_true_iff ..).mp rfl⟩
  exact checks_both (γ := γ) d (fun _ _ _ => rfl) (by decide)

example : checks (.top : Tope 0) 0 [] [] = true ∧
    checks (.top : Tope 0) 0 [.top] [.bot] = false := by decide

#print axioms list_iff
#print axioms checks_eval
#print axioms checks_both
#print axioms ExprMatch.old_iff
#print axioms ExprMatch.boundary
#print axioms old_slot
#print axioms fresh_slot
#print axioms base_before_domain
#print axioms collision

end RzkCore.C1.GuardPattern.Tests
