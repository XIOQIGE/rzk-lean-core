import RzkCore.HistoryHeight

open RzkCore

private def x := Level.var 0
private def levels := [x, Level.succ x]

-- Each assignment admits a height, with no uniform height over all assignments.
example (ρ : Nat → Nat) : requiredUniverseHeight ρ levels = ρ 0 + 2 := by
  simp [requiredUniverseHeight, levels, x, Level.eval]

example : ¬ ∃ n, ∀ ρ, LevelsFit ρ n levels := by
  rintro ⟨n, uniform⟩
  exact Nat.lt_irrefl n (uniform (fun _ => n) x (by simp [levels]))

-- Reduce the height by exactly one at a fixed assignment.
example (ρ : Nat → Nat) :
    checkUniverseBounds 1 ρ [.le x (.succ x)] (ρ 0 + 2) levels = true ∧
    checkUniverseBounds 1 ρ [.le x (.succ x)] (ρ 0 + 1) levels = false := by
  simp [checkUniverseBounds, LevelConstraint.checkScope, Level.checkScope,
    LevelConstraint.check, levels, x, Level.eval]

-- Reversing the constraint admits no assignment, regardless of available height.
example (ρ : Nat → Nat) (n : Nat) :
    checkUniverseBounds 1 ρ [.le (.succ x) x] n levels = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.lt_irrefl (ρ 0) (((checkUniverseBounds_iff.mp ok).1 _ (List.mem_cons_self ..)).2)

namespace ExternalHeight

open FullVerify FullVerify.HistoryHeight

private def ctx : Context := ⟨[], [], []⟩
private def goal := Judgment.isType ctx .unitType .zero
private def decl (name : String) : DeclarationInstance :=
  ⟨⟨"tests", "local", "HeightBounds", [], name⟩, [], ⟨0, [], [], []⟩, ⟨[], 2, [], goal⟩⟩
private def a : ExternalAssumption := ⟨.sectionParameter, (decl "A").key, goal⟩
private def inputs : List (DeclarationSubmission Certificate) :=
  [⟨decl "result", some ⟨.ref (.external a), []⟩⟩]
private def output : CheckedDeclaration :=
  ⟨decl "result", ⟨⟨[], [a]⟩, ⟨[], []⟩⟩, [], [a]⟩

example : run [] inputs = none := rfl
private theorem checked : run [a] inputs = some [output] := rfl

-- The inventory is small but the checked key and external premise stay at two.
example : required [output] output = 1 ∧ recorded [output] output = 2 := ⟨rfl, rfl⟩
example (ha : Derivable (atKey a.use.key) a.use.expected) :
    Derivable {output.declaration.instanceData.limits with height := 3} goal := by
  apply derive (d := output) (e := output) checked (by simp) _ (by decide)
    (mem_selected.mpr (.inl rfl))
  simpa using ha

end ExternalHeight
