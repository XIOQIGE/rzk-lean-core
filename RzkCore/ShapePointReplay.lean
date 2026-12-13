import RzkCore.ShapePoints

/-!
# History-aware replay of a guarded point comparison

Replay checks the same resolved function, fibers and local point equation as
`ShapePoints.Comparison.verify`. The function and fiber certificates supply
the exact proof and conversion ledgers, including references in their
premises. Each declared use must also match its requested position in the
newest-first prefix.
-/

namespace RzkCore.FullVerify.ShapePointReplay

open ShapePoints

/-- The requested footprint lists uses in replay order. Each slot list
aligns with the declared uses in its corresponding part of the footprint. -/
structure Request where
  comparison : Comparison
  footprint : DeclarationFootprint
  proofSlots : List Nat := []
  conversionSlots : List Nat := []

/-- The comparison and its named dependencies use a single concrete valuation
and universe height. -/
def limits (values : List Nat) (height : Nat) : UniverseLimits :=
  ⟨values.length, fun i => values[i]?.getD 0, height⟩

private def emptyFootprint : DeclarationFootprint := ⟨⟨[], []⟩, ⟨[], []⟩⟩

private def append (a b : DeclarationFootprint) : DeclarationFootprint :=
  ⟨a.proofDeps.append b.proofDeps, a.conversionDeps.append b.conversionDeps⟩

private def combine {L : UniverseLimits} {P Q S : Prop}
    (a : Result L P) (b : Result L Q) (finish : P → Q → S) : Result L S :=
  ⟨append a.footprint b.footprint, fun h =>
    finish (a.sound ⟨h.1.left, h.2.left⟩) (b.sound ⟨h.1.right, h.2.right⟩)⟩

private def FiberValid (L : UniverseLimits) (c : Comparison) (right : Expr) : Prop :=
  right = c.result ∨ c.result.transportTarget = true ∧ ∃ l,
    Derivable L (.typeEq c.ctx right c.result l)

private def replayFiber (L : UniverseLimits) (prior : List CheckedDeclaration)
    (c : Comparison) (right : Expr) : Option (Result L (FiberValid L c right)) := do
  match c.conversion with
  | none =>
    if h : right = c.result then some ⟨emptyFootprint, fun _ => .inl h⟩ else none
  | some (level, proof) =>
    if target : c.result.transportTarget then
      let eq ← FullVerify.replay L prior false (.typeEq c.ctx right c.result level) proof
      return ⟨eq.footprint, fun h => .inr ⟨target, level, eq.sound h⟩⟩
    else none

private def replayComparison (L : UniverseLimits) (prior : List CheckedDeclaration)
    (c : Comparison) : Option (Result L (Comparison.Valid L c)) :=
  if hl : checkCubeTyping c.ctx.cubes c.left c.cube then
    if hr : checkCubeTyping c.ctx.cubes c.right c.cube then
      let left := checkCubeTyping_sound hl
      let right := checkCubeTyping_sound hr
      let σ := CubeSubst.single left
      let τ := CubeSubst.single right
      if checks : c.guard.checkScope (c.cube :: c.ctx.cubes) &&
          verifyTopeCert c.ctx.cubes c.ctx.topes c.onLeft (c.guard.subst σ) &&
          verifyTopeCert c.ctx.cubes c.ctx.topes c.onRight (c.guard.subst τ) &&
          decide (c.result = c.fiber.substCube σ) &&
          verifyTopeCert c.ctx.cubes c.ctx.topes c.equal (.eq c.left c.right) then do
        let fn ← FullVerify.replay L prior false (.hasType c.ctx c.fn c.functionType) c.proof
        let fiber ← replayFiber L prior c (c.fiber.substCube τ)
        have ⟨points, equal⟩ := Bool.and_eq_true_iff.mp checks
        have ⟨guards, atLeft⟩ := Bool.and_eq_true_iff.mp points
        have ⟨leftGuard, onRight⟩ := Bool.and_eq_true_iff.mp guards
        have ⟨scope, onLeft⟩ := Bool.and_eq_true_iff.mp leftGuard
        return combine fn fiber fun fnValid fiberValid =>
          ⟨scope, fnValid, left, right, verifyTopeCert_sound onLeft,
            verifyTopeCert_sound onRight, verifyTopeCert_sound equal, of_decide_eq_true atLeft,
            fiberValid⟩
      else none
    else none
  else none

/-- Match each declared use, including its expected judgment, with its slot in
the newest-first prefix. Assumption uses have no slot. -/
def checkSlots (prior : List CheckedDeclaration) : List DeclarationUse → List Nat → Bool
  | [], [] => true
  | use :: uses, slot :: slots =>
      (prior[slot]?.any fun d =>
        decide (d.key = use.key ∧ d.declaration.instanceData.judgment = use.expected)) &&
      checkSlots prior uses slots
  | _, _ => false

private def ledger (fp : DeclarationFootprint) :=
  ((fp.proofDeps.declarations, fp.proofDeps.assumptions),
    (fp.conversionDeps.declarations, fp.conversionDeps.assumptions))

private theorem ledger_inj {a b : DeclarationFootprint} (h : ledger a = ledger b) : a = b := by
  rcases a with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rcases b with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  simpa only [ledger, Prod.mk.injEq, DeclarationFootprint.mk.injEq,
    DeclarationDependencies.mk.injEq] using h

private def atBounds (values : List Nat) (height : Nat) (key : DeclarationKey) : Prop :=
  key.levelValues = values ∧ key.height = height

private instance (values : List Nat) (height : Nat) (key : DeclarationKey) :
    Decidable (atBounds values height key) := by
  unfold atBounds
  infer_instance

private def checkLedger (values : List Nat) (height : Nat) (prior : List CheckedDeclaration)
    (allowed : List ExternalAssumption) (q : Request) (fp : DeclarationFootprint) : Bool :=
  decide (ledger fp = ledger q.footprint) &&
  checkSlots prior fp.proofDeps.declarations q.proofSlots &&
  checkSlots prior fp.conversionDeps.declarations q.conversionSlots &&
  fp.declarations.all (fun u => decide (atBounds values height u.key)) &&
  fp.assumptions.all (fun a => decide (a ∈ allowed ∧ atBounds values height a.use.key))

/-- Replay with a prior prefix and check the exact requested ledger. The
result's soundness needs only the proof and conversion dependencies that
replay found. -/
def run (values : List Nat) (height : Nat) (prior : List CheckedDeclaration)
    (allowed : List ExternalAssumption) (q : Request) :
    Option (Result (limits values height) (Comparison.Valid (limits values height) q.comparison)) := do
  let out ← replayComparison (limits values height) prior q.comparison
  if checkLedger values height prior allowed q out.footprint then some out else none

private theorem ledger_checked {values height prior allowed q out}
    (ok : run values height prior allowed q = some out) :
    checkLedger values height prior allowed q out.footprint = true := by
  cases replayed : replayComparison (limits values height) prior q.comparison with
  | none => simp [run, replayed] at ok
  | some res =>
    cases valid : checkLedger values height prior allowed q res.footprint with
    | false => simp [run, replayed, valid] at ok
    | true =>
      have same : res = out := by simpa [run, replayed, valid] using ok
      simpa [← same] using valid

/-- Both lists of uses and both lists of assumptions are preserved in order. -/
theorem run_exact {values height prior allowed q out}
    (ok : run values height prior allowed q = some out) : out.footprint = q.footprint := by
  have h := ledger_checked ok
  simp only [checkLedger, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ledger_inj h.1.1.1.1

/-- The requested ledger suffices because successful replay matched it exactly. -/
theorem run_supported {values height prior allowed q out}
    (ok : run values height prior allowed q = some out) :
    Supports (limits values height) q.footprint →
      Comparison.Valid (limits values height) q.comparison := by
  rw [← run_exact ok]
  exact out.sound

private theorem checkSlots_sound {prior : List CheckedDeclaration}
    {uses : List DeclarationUse} {slots : List Nat} (ok : checkSlots prior uses slots) :
    ∀ u ∈ uses, ∃ d ∈ prior, d.key = u.key ∧
      d.declaration.instanceData.judgment = u.expected := by
  induction uses generalizing slots with
  | nil => simp
  | cons use uses ih =>
    cases slots with
    | nil => simp [checkSlots] at ok
    | cons slot slots =>
      simp only [checkSlots, Bool.and_eq_true] at ok
      intro u mem
      rcases List.mem_cons.mp mem with rfl | later
      · cases found : prior[slot]? with
        | none => simp [found] at ok
        | some d =>
          have eq : d.key = u.key ∧ d.declaration.instanceData.judgment = u.expected := by
            simpa [found] using ok.1
          exact ⟨d, List.mem_of_getElem? found, eq⟩
      · exact ih ok.2 u later

private theorem limits_atKey {values height key} (h : atBounds values height key) :
    atKey key = limits values height := by
  simp only [atKey, limits, h.1, h.2]

/-- Discharge the recorded earlier uses from the checked prefix. External
assumptions remain explicit at their own checked valuation and height. -/
theorem run_sound {values height prior allowed q out}
    (ok : run values height prior allowed q = some out)
    (history : CheckedHistory FullVerify.Valid allowed prior)
    (external : ∀ a ∈ allowed, Derivable (atKey a.use.key) a.use.expected) :
    Comparison.Valid (limits values height) q.comparison := by
  have checked := ledger_checked ok
  simp only [checkLedger, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, proofSlots⟩, convSlots⟩, atDeclaration⟩, atAssumption⟩ := checked
  have declarations : ∀ u ∈ out.footprint.declarations,
      Derivable (limits values height) u.expected := by
    intro u mem
    have resolved : ∃ d ∈ prior, d.key = u.key ∧
        d.declaration.instanceData.judgment = u.expected := by
      rcases List.mem_append.mp mem with hp | hc
      · exact checkSlots_sound proofSlots u hp
      · exact checkSlots_sound convSlots u hc
    obtain ⟨d, earlier, key, expected⟩ := resolved
    rw [← limits_atKey (atDeclaration u mem), ← key, ← expected]
    exact project history external d earlier
  have assumptions : ∀ a ∈ out.footprint.assumptions,
      Derivable (limits values height) a.use.expected := by
    intro a mem
    obtain ⟨authorized, bounds⟩ := atAssumption a mem
    rw [← limits_atKey bounds]
    exact external a authorized
  apply out.sound
  have support : ReplaySupport (limits values height)
      (out.footprint.proofDeps.append out.footprint.conversionDeps) :=
    ⟨declarations, assumptions⟩
  exact ⟨support.left, support.right⟩

private def closed {L : UniverseLimits} {P : Prop} (r : Option (Result L P)) : Bool :=
  r.any fun out => decide (ledger out.footprint = ledger emptyFootprint)

private theorem closed_combine {L : UniverseLimits} {P Q S : Prop}
    (a : Option (Result L P)) (b : Option (Result L Q)) (finish : P → Q → S) :
    closed (do
      let x ← a
      let y ← b
      return combine x y finish) = (closed a && closed b) := by
  cases a <;> cases b <;> simp [closed]
  rw [Bool.eq_iff_iff]
  simp [combine, ledger, append, DeclarationDependencies.append,
    emptyFootprint, and_assoc, and_left_comm]

private theorem closed_replay (L : UniverseLimits) (j : Judgment) (p : Proof) :
    closed (FullVerify.replay L [] false j p) = (checker L).verify j p := by
  unfold checker
  dsimp only
  cases FullVerify.replay L [] false j p with
  | none => rfl
  | some res =>
    obtain ⟨⟨⟨proofs, proofAssumptions⟩, ⟨conversions, conversionAssumptions⟩⟩, _⟩ := res
    cases proofs <;> cases proofAssumptions <;> cases conversions <;>
      cases conversionAssumptions <;> rfl

private theorem closed_fiber (L : UniverseLimits) (c : Comparison) (right : Expr) :
    closed (replayFiber L [] c right) =
      match c.conversion with
      | none => decide (right = c.result)
      | some (level, proof) =>
        c.result.transportTarget && (checker L).verify (.typeEq c.ctx right c.result level) proof := by
  cases h : c.conversion with
  | none =>
    simp only [replayFiber, h]
    split <;> simp_all [closed]
  | some data =>
    obtain ⟨level, proof⟩ := data
    simp only [replayFiber, h]
    rw [← closed_replay]
    split
    · rename_i target
      cases FullVerify.replay L [] false (.typeEq c.ctx right c.result level) proof <;>
        simp [target, closed]
    · rename_i target
      simp [target, closed]

private theorem closed_comparison (L : UniverseLimits) (c : Comparison) :
    closed (replayComparison L [] c) = c.verify L := by
  unfold replayComparison Comparison.verify
  split
  · rename_i hl
    split
    · rename_i hr
      dsimp only
      have regroup (scope fn left right result fiber eq : Bool) :
          ((scope && left && right && result && eq) && (fn && fiber)) =
            (scope && fn && left && right && result && fiber && eq) := by
        ac_rfl
      split
      · rename_i checks
        rw [← regroup]
        rw [closed_combine, closed_replay, closed_fiber]
        rw [checks, Bool.true_and]
        rfl
      · rename_i checks
        rw [← regroup]
        simp [checks, closed]
    · rfl
  · rfl

/-- At an empty prefix with an empty requested ledger, replay accepts exactly
the existing local comparison checker. -/
theorem run_closed_iff (values : List Nat) (height : Nat) (c : Comparison) :
    (run values height [] [] ⟨c, ⟨⟨[], []⟩, ⟨[], []⟩⟩, [], []⟩).isSome = true ↔
      c.verify (limits values height) = true := by
  change (run values height [] [] ⟨c, emptyFootprint, [], []⟩).isSome = true ↔ _
  rw [← closed_comparison]
  cases replayed : replayComparison (limits values height) [] c with
  | none => simp [run, replayed, closed]
  | some out =>
    by_cases h : ledger out.footprint = ledger emptyFootprint
    · have empty := ledger_inj h
      simp [run, replayed, closed, checkLedger, empty, emptyFootprint,
        checkSlots, DeclarationFootprint.declarations, DeclarationFootprint.assumptions]
    · simp [run, replayed, closed, checkLedger, h]

/-- Project the kernel equality with the same checked prefix and external
assumptions as the two endpoint typings. -/
theorem run_termEq {values height prior allowed q out}
    (ok : run values height prior allowed q = some out)
    (history : CheckedHistory FullVerify.Valid allowed prior)
    (external : ∀ a ∈ allowed, Derivable (atKey a.use.key) a.use.expected) :
    Derivable (limits values height) q.comparison.termEqJudgment :=
  (run_sound ok history external).termEq

end RzkCore.FullVerify.ShapePointReplay
