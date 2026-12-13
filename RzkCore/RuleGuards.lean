import RzkCore.LevelTrace
import RzkCore.FixedGuards

/-!
# Local universe guards of ordinary proof plans

Judgment levels do not include every test made while forming a plan.
Keep those tests in a separate list, including levels already visible
in the judgment. The accepted replay and its original keys are unchanged.
-/

namespace RzkCore.FullVerify.LevelTrace

/-- The plan's own level checks. Shape and path declarations test
`1 < height` directly. Universe inclusion also compares evaluated levels
at the fixed valuation, independently of height. -/
def localLevels : Rule → List Level
  | .unitType | .unit | .core (.conversion (.unitEta _)) => [.zero]
  | .shapePoint _ | .shapeMatch .. | .pathLaw _ => [.succ .zero]
  | .core (.universe l) => [.succ l]
  | .core (.decode _ l) => [l]
  | .core (.raiseType _ _ k) | .core (.raiseMember _ _ k)
  | .core (.conversion (.typeLift _ _ _ k)) => [k]
  | .core (.pi _ _ l k m) | .core (.sigma _ _ l k m) => [.max l k, m]
  | _ => []

mutual
def guards : Proof → List Level
  | .ref _ => []
  | .step r cs => localLevels r ++ childGuards cs
def childGuards : Children → List Level
  | .nil => []
  | .cons p ps => guards p ++ childGuards ps
end

/-- Combine levels from the visited judgments and from rule-local
checks, always keeping the successful report together with the result. -/
def inspect (L : UniverseLimits) (prior : List CheckedDeclaration) (c : Bool)
    (j : Judgment) (p : Proof) : Option (Report × List Level) :=
  (audit L prior c j p).map fun out => (out, out.levels ++ guards p)

variable {L : UniverseLimits} {prior : List CheckedDeclaration} {Γ : Context}
  {plan : ConversionPlan L}

private theorem conversion_checks {r : ConversionRule}
    (ok : ConversionRule.plan L Γ r = some plan) :
    (localLevels (.core (.conversion r))).all L.checkLevel = true := by
  cases r <;> try rfl
  all_goals
    simp only [ConversionRule.plan] at ok
    split at ok
    · simp only [localLevels, List.all_cons, List.all_nil, Bool.and_true]
      first | assumption | exact ‹_ ∧ _›.1
    · contradiction

private theorem core_checks {r : Verify.Rule}
    (ok : Verify.compile L Γ r = some plan) :
    (localLevels (.core r)).all L.checkLevel = true := by
  cases r <;> try rfl
  case conversion => exact conversion_checks ok
  case pi =>
    simpa only [localLevels, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] using
      Verify.binary_levels (.inl ok)
  case sigma =>
    simpa only [localLevels, List.all_cons, List.all_nil, Bool.and_eq_true, and_true] using
      Verify.binary_levels (.inr ok)
  all_goals
    simp only [Verify.compile] at ok
    split at ok
    · simp only [localLevels, List.all_cons, List.all_nil, Bool.and_true]
      first | assumption | exact ‹_ ∧ _›.1
    · contradiction

private theorem checkLevel_iff {l : Level} : L.checkLevel l = true ↔ L.Allows l := by
  simp only [UniverseLimits.checkLevel, Bool.and_eq_true, Level.checkScope_iff,
    decide_eq_true_eq, UniverseLimits.Allows]

/-- All listed plan checks pass at the limits of the actual plan. -/
theorem plan_checks {r : Rule} (ok : r.planAt L prior Γ = some plan) :
    (localLevels r).all L.checkLevel = true := by
  cases r <;> try rfl
  case core => exact core_checks ok
  case shapePoint =>
    exact Bool.and_eq_true_iff.mpr ⟨checkLevel_iff.mpr (shapePoint_guard ok), rfl⟩
  case shapeMatch =>
    exact Bool.and_eq_true_iff.mpr ⟨checkLevel_iff.mpr (shapeMatch_guard ok), rfl⟩
  case pathLaw =>
    exact Bool.and_eq_true_iff.mpr ⟨checkLevel_iff.mpr (pathLaw_guard ok), rfl⟩
  all_goals
    simp only [Rule.planAt] at ok
    split at ok
    · exact Bool.and_eq_true_iff.mpr ⟨by assumption, rfl⟩
    · contradiction

variable {j : Judgment} {p : Proof} {c : Bool} {out : Report} {ls : List Level}

theorem Traversal.guard_checks {vs : List Visit} (t : Traversal L prior c j p vs) :
    (guards p).all L.checkLevel = true := by
  induction t using Traversal.rec
      (motive_2 := fun _ _ cs _ _ => (childGuards cs).all L.checkLevel = true) with
  | ref => rfl
  | step _ _ planOk _ _ ih =>
    simp only [guards, List.all_append, plan_checks planOk, ih, Bool.and_self]
  | nil => rfl
  | cons _ _ h hs => simp only [childGuards, List.all_append, h, hs, Bool.and_self]

theorem inspect_isSome (L : UniverseLimits) (prior : List CheckedDeclaration)
    (c : Bool) (j : Judgment) (p : Proof) :
    (inspect L prior c j p).isSome = (replay L prior c j p).isSome := by
  simp only [inspect, Option.isSome_map, audit_isSome]

theorem inspect_exact (ok : inspect L prior c j p = some (out, ls)) :
    audit L prior c j p = some out ∧ ls = out.levels ++ guards p := by
  obtain ⟨a, h, e⟩ := Option.map_eq_some_iff.mp ok
  cases e
  exact ⟨h, rfl⟩

theorem inspect_allows (ok : inspect L prior c j p = some (out, ls)) :
    ∀ l ∈ ls, L.Allows l := by
  obtain ⟨a, rfl⟩ := inspect_exact ok
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact allows a l h
  · exact checkLevel_iff.mp (List.all_eq_true.mp (exact_replay a).2.guard_checks l h)

theorem inspect_height_le (ok : inspect L prior c j p = some (out, ls)) :
    requiredUniverseHeight L.valuation ls ≤ L.height :=
  requiredUniverseHeight_le_iff.mpr fun l hl => (inspect_allows ok l hl).2

/-- Keeping arity and valuation fixed, this is exactly the least height
passing all the collected executable level checks. It does not change the
height stored in a declaration key or purport to retarget an import. -/
theorem inspect_height_iff (ok : inspect L prior c j p = some (out, ls)) (n : Nat) :
    requiredUniverseHeight L.valuation ls ≤ n ↔
      ls.all ({L with height := n} : UniverseLimits).checkLevel = true := by
  rw [requiredUniverseHeight_le_iff, List.all_eq_true]
  constructor
  · exact fun fit l hl => checkLevel_iff.mpr ⟨(inspect_allows ok l hl).1, fit l hl⟩
  · exact fun h l hl => (checkLevel_iff.mp (h l hl)).2

end RzkCore.FullVerify.LevelTrace
