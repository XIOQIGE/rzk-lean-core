import RzkCore.HistoryHeight

/-!
# The judgment-level checks of ordinary certificate replay

Audit one replay at the original limits and prior declarations. The
observer follows the same plans in pre-order. Only the existing replay
can authorize a report, and its proof and conversion ledgers are retained.
The observed checks concern judgment levels, not every rule-local guard.
-/

namespace RzkCore.FullVerify.LevelTrace

structure Visit where
  goal : Judgment
  conversion : Bool
  deriving DecidableEq

structure Report where
  footprint : DeclarationFootprint
  visits : List Visit
  deriving DecidableEq

def Report.levels (out : Report) : List Level :=
  out.visits.flatMap fun v => v.goal.levels

def Report.height (out : Report) (ρ : Nat → Nat) : Nat :=
  requiredUniverseHeight ρ out.levels

variable (L : UniverseLimits) (prior : List CheckedDeclaration)

-- Private and total. The unreachable mismatch branches cannot produce
-- a public report, by the exact traversal theorem below.
mutual
private def observe (c : Bool) (j : Judgment) (p : Proof) : List Visit :=
  let conv := c || FullVerify.comparison j
  ⟨j, conv⟩ :: match p with
    | .ref _ => []
    | .step r cs =>
      match r.planAt L prior j.context with
      | none => []
      | some plan => children (conv || FullVerify.convert r) plan.premises cs
termination_by structural p

private def children (c : Bool) (js : List Judgment) (cs : Children) : List Visit :=
  match js, cs with
  | j :: rest, .cons p tail => observe c j p ++ children c rest tail
  | _, _ => []
termination_by structural cs
end

/-- Preserve the actual replay's decision and its entire dependency report. -/
def audit (inConversion : Bool) (j : Judgment) (p : Proof) : Option Report :=
  (replay L prior inConversion j p).map fun r =>
    ⟨r.footprint, observe L prior inConversion j p⟩

-- Specification of a visit and its ordered descendants.
mutual
inductive Traversal : Bool → Judgment → Proof → List Visit → Prop where
  | ref {c j u} :
      j.levels.all L.checkLevel = true →
      (CertificateReference.checkAt L prior j u).isSome = true →
      Traversal c j (.ref u) [⟨j, c || FullVerify.comparison j⟩]
  | step {c j r cs vs} {plan : ConversionPlan L} :
      j.levels.all L.checkLevel = true → r.references cs = true →
      r.planAt L prior j.context = some plan → plan.goal = j →
      Forest (c || FullVerify.comparison j || FullVerify.convert r) plan.premises cs vs →
      Traversal c j (.step r cs) (⟨j, c || FullVerify.comparison j⟩ :: vs)
inductive Forest : Bool → List Judgment → Children → List Visit → Prop where
  | nil {c} : Forest c [] .nil []
  | cons {c j js p ps xs ys} :
      Traversal c j p xs → Forest c js ps ys →
      Forest c (j :: js) (.cons p ps) (xs ++ ys)
end

variable {L : UniverseLimits} {prior : List CheckedDeclaration} {c : Bool}
  {j : Judgment} {p : Proof} {out : Report}

mutual
private theorem replay_traversal {c : Bool} {j : Judgment} (p : Proof) {res : Result L (Derivable L j)}
    (ok : replay L prior c j p = some res) :
    Traversal L prior c j p (observe L prior c j p) := by
  rw [replay] at ok
  cases guardOk : j.checkObjectScope && j.levels.all L.checkLevel with
  | false => simp [guardOk] at ok; contradiction
  | true =>
    have hl := (Bool.and_eq_true _ _).mp guardOk
    cases p with
    | ref u =>
      cases hit : u.checkAt L prior j with
      | none => simp [guardOk, hit] at ok
      | some a => exact .ref hl.2 (by rw [hit]; rfl)
    | step r cs =>
      cases refs : r.references cs with
      | false => simp [guardOk, refs] at ok; contradiction
      | true =>
        cases planOk : r.planAt L prior j.context with
        | none => simp [guardOk, refs, planOk] at ok
        | some plan =>
          by_cases eq : plan.goal = j
          · cases kids : premises L prior (c || FullVerify.comparison j || FullVerify.convert r) plan.premises cs with
            | none => simp [guardOk, refs, planOk, eq, kids] at ok
            | some a =>
              simp only [observe, planOk]
              exact .step hl.2 refs planOk eq (premises_forest cs kids)
          · simp [guardOk, refs, planOk, eq] at ok
termination_by structural p

private theorem premises_forest {c : Bool} {js : List Judgment} (cs : Children)
    {res : Result L (ConversionPlan.Premises L js)} (ok : premises L prior c js cs = some res) :
    Forest L prior c js cs (children L prior c js cs) := by
  cases cs with
  | nil => cases js with
    | nil => exact .nil
    | cons => simp [premises] at ok
  | cons p tail => cases js with
    | nil => simp [premises] at ok
    | cons j rest =>
      cases first : replay L prior c j p with
      | none => simp [premises, first] at ok
      | some a =>
        cases more : premises L prior c rest tail with
        | none => simp [premises, first, more] at ok
        | some b => exact .cons (replay_traversal p first) (premises_forest tail more)
termination_by structural cs
end

private def checked (L : UniverseLimits) (v : Visit) : Bool :=
  v.goal.levels.all L.checkLevel

private theorem traversal_checked {vs : List Visit}
    (t : Traversal L prior c j p vs) : vs.all (checked L) = true := by
  induction t using Traversal.rec (motive_2 := fun _ _ _ xs _ => xs.all (checked L) = true) with
  | ref h _ => simpa [checked] using h
  | step h _ _ _ _ ih => exact Bool.and_eq_true_iff.mpr ⟨h, ih⟩
  | nil => rfl
  | cons _ _ h hs => rw [List.all_append, h, hs]; rfl

theorem audit_isSome (L : UniverseLimits) (prior : List CheckedDeclaration)
    (c : Bool) (j : Judgment) (p : Proof) :
    (audit L prior c j p).isSome = (replay L prior c j p).isSome := by
  simp [audit]

/-- Retain the original success and both ledgers in addition to the trace. -/
theorem exact_replay (ok : audit L prior c j p = some out) :
    (∃ res, replay L prior c j p = some res ∧ out.footprint = res.footprint) ∧
      Traversal L prior c j p out.visits := by
  obtain ⟨res, success, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨⟨res, success, rfl⟩, replay_traversal p success⟩

theorem derive (ok : audit L prior c j p = some out) (support : Supports L out.footprint) :
    Derivable L j := by
  obtain ⟨res, _, eq⟩ := (exact_replay ok).1
  rw [eq] at support
  exact res.sound support

theorem allows (ok : audit L prior c j p = some out) :
    ∀ l ∈ out.levels, L.Allows l := by
  intro l hl
  obtain ⟨v, hv, mem⟩ := List.mem_flatMap.mp hl
  have valid := List.all_eq_true.mp (traversal_checked (exact_replay ok).2) v hv
  exact UniverseLimits.checkLevel_sound (List.all_eq_true.mp valid l mem)

theorem Report.height_le_iff {n : Nat} {ρ : Nat → Nat} :
    out.height ρ ≤ n ↔ ∀ v ∈ out.visits, LevelsFit ρ n v.goal.levels := by
  rw [height, requiredUniverseHeight_le_iff]
  constructor
  · exact fun h v hv l hl => h l (List.mem_flatMap.mpr ⟨v, hv, hl⟩)
  · intro h l hl
    obtain ⟨v, hv, mem⟩ := List.mem_flatMap.mp hl
    exact h v hv l mem

theorem height_le (ok : audit L prior c j p = some out) :
    out.height L.valuation ≤ L.height :=
  requiredUniverseHeight_le_iff.mpr fun l hl => (allows ok l hl).2

end RzkCore.FullVerify.LevelTrace
