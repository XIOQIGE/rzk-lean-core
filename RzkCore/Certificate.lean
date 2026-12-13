import RzkCore.Declarations

/-!
# Certificates for the bounded core

The exporter supplies a finite tree. Its constructors determine the goal and
store the ordinary context and rule arguments. A certificate for reflexive
subtyping has one explicit type-formation premise. Formation and variable
lookup reconstruct their telescope and universe side conditions.

One valuation and height are fixed for the full replay. Named references
must match at those bounds. The declaration adapter separately accounts for
the references of named schema arguments, then uses the ordered declaration
checker for assumption authorization and transitive dependency closure.
-/

namespace RzkCore

/-- A leaf names an exact earlier instance or a typed external assumption. -/
inductive CertificateReference where
  | earlier (ref : DeclarationUse)
  | external (assumption : ExternalAssumption)

def CertificateReference.use : CertificateReference → DeclarationUse
  | .earlier ref => ref
  | .external assumption => assumption.use

/-- The first executable fragment. Premises are strictly smaller trees. -/
inductive BoundedCertificate where
  | formation (ctx : Context) (type : Expr) (classifier : Level)
  | universeMember (ctx : Context) (term : Expr) (classifier : Level)
  | variable (ctx : Context) (index : Nat) (prefixAnnotation : Expr)
  | subRefl (premise : BoundedCertificate)
  | reference (ref : CertificateReference)

/-- Check a level against the valuation and the finite stack. -/
def UniverseLimits.checkLevel (limits : UniverseLimits) (l : Level) : Bool :=
  l.checkScope limits.arity && decide (l.eval limits.valuation < limits.height)

theorem UniverseLimits.checkLevel_sound {limits : UniverseLimits} {l : Level}
    (h : limits.checkLevel l = true) : limits.Allows l := by
  simp only [UniverseLimits.checkLevel, Bool.and_eq_true, Level.checkScope_iff, decide_eq_true_eq] at h
  exact h

open UniverseLimits

private def universeType? (Γ : TyCtx) : Expr → Option Level
  | .univ l => some (.succ l)
  | .var i =>
      match Γ[i]? with
      | some (.id, .univ l) => some l
      | _ => none
  | _ => none

private theorem universeType?_sound {Γ : TyCtx} {A : Expr} {l : Level}
    (h : universeType? Γ A = some l) : PrincipalLevel Γ A l := by
  cases A <;> simp [universeType?] at h
  case univ k =>
    subst l
    exact .univ k
  case var i =>
    split at h
    next k hget =>
      cases h
      exact .var hget
    next => contradiction

private def checkUniverseType (limits : UniverseLimits) (Γ : TyCtx) (A : Expr) (l : Level) : Bool :=
  match universeType? Γ A with
  | some k => checkLevel limits k && checkLevel limits l &&
      decide (k.eval limits.valuation ≤ l.eval limits.valuation)
  | none => false

private theorem checkUniverseType_sound {limits : UniverseLimits} {Γ : TyCtx} {A : Expr} {l : Level}
    (h : checkUniverseType limits Γ A l = true) : UniverseType limits Γ A l := by
  cases hk : universeType? Γ A with
  | none => simp [checkUniverseType, hk] at h
  | some k =>
      simp only [checkUniverseType, hk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, universeType?_sound hk, checkLevel_sound h.1.1, checkLevel_sound h.1.2, h.2⟩

private def checkTelescope (limits : UniverseLimits) : TyCtx → Bool
  | [] => true
  | (.id, A) :: Γ =>
      match universeType? Γ A with
      | some l => checkTelescope limits Γ && checkLevel limits l
      | none => false
  | _ :: _ => false

private theorem checkTelescope_sound {limits : UniverseLimits} {Γ : TyCtx}
    (h : checkTelescope limits Γ = true) : CheckedTelescope limits Γ := by
  induction Γ with
  | nil => exact .nil
  | cons elem Γ ih =>
      obtain ⟨mode, A⟩ := elem
      cases mode <;> simp only [checkTelescope] at h
      case id =>
        cases hk : universeType? Γ A with
        | none => simp [hk] at h
        | some k =>
            simp only [hk, Bool.and_eq_true] at h
            exact .cons (ih h.1) ((universeType?_sound hk).universeType (checkLevel_sound h.2))
      all_goals contradiction

private def checkContext (limits : UniverseLimits) (ctx : Context) : Bool :=
  ctx.topes.all (Tope.checkScope ctx.cubes) && checkTelescope limits ctx.types

private theorem checkContext_sound {limits : UniverseLimits} {ctx : Context}
    (h : checkContext limits ctx = true) : CheckedContext limits ctx := by
  simp only [checkContext, Bool.and_eq_true] at h
  exact .boundedContext h.1 (checkTelescope_sound h.2)

private def noDependencies : DeclarationDependencies := ⟨[], []⟩

def DeclarationDependencies.append (a b : DeclarationDependencies) :
    DeclarationDependencies :=
  ⟨a.declarations ++ b.declarations, a.assumptions ++ b.assumptions⟩

/-- The evidence needed by a replay with references. All cited judgments are
interpreted at the same bounds as the result. -/
def ReplaySupport (limits : UniverseLimits) (deps : DeclarationDependencies) : Prop :=
  (∀ ref ∈ deps.declarations, Derivable limits ref.expected) ∧
    (∀ assumption ∈ deps.assumptions, Derivable limits assumption.use.expected)

theorem ReplaySupport.left {limits : UniverseLimits} {a b : DeclarationDependencies}
    (h : ReplaySupport limits (a.append b)) : ReplaySupport limits a :=
  ⟨fun _ hm => h.1 _ (List.mem_append_left _ hm),
   fun _ hm => h.2 _ (List.mem_append_left _ hm)⟩

theorem ReplaySupport.right {limits : UniverseLimits} {a b : DeclarationDependencies}
    (h : ReplaySupport limits (a.append b)) : ReplaySupport limits b :=
  ⟨fun _ hm => h.1 _ (List.mem_append_right _ hm),
   fun _ hm => h.2 _ (List.mem_append_right _ hm)⟩

/-- The actual dependencies and conditional proof of a specified judgment. -/
structure SupportedJudgment (limits : UniverseLimits) (goal : Judgment) where
  dependencies : DeclarationDependencies
  sound : ReplaySupport limits dependencies → Derivable limits goal

def SupportedJudgment.closed {limits : UniverseLimits} {goal : Judgment}
    (h : Derivable limits goal) : SupportedJudgment limits goal :=
  ⟨noDependencies, fun _ => h⟩

/-- A replay result carries a proof of its exact supported goal. -/
private structure CheckedReplay (limits : UniverseLimits) where
  goal : Judgment
  dependencies : DeclarationDependencies
  sound : ReplaySupport limits dependencies → Derivable limits goal

private def CheckedReplay.closed {limits : UniverseLimits} {goal : Judgment}
    (h : Derivable limits goal) : CheckedReplay limits :=
  ⟨goal, noDependencies, fun _ => h⟩

private def matchesLimits (limits : UniverseLimits) (key : DeclarationKey) : Bool :=
  decide (key.height = limits.height ∧ key.levelValues.length = limits.arity) &&
    key.levelValues.zipIdx.all (fun (value, i) => decide (value = limits.valuation i))

private def replayScopedReference (limits : UniverseLimits) (earlier : List CheckedDeclaration)
    (ref : CertificateReference) : Option (CheckedReplay limits) := do
  guard (matchesLimits limits ref.use.key)
  let expected := ref.use.expected
  guard (expected.checkObjectScope && expected.levels.all (checkLevel limits))
  match ref with
  | .earlier use =>
      guard (earlier.any fun d => decide (d.key = use.key ∧ d.declaration.instanceData.judgment = use.expected))
      return ⟨use.expected, ⟨[use], []⟩, fun h => h.1 use (by simp)⟩
  | .external assumption =>
      return ⟨assumption.use.expected, ⟨[], [assumption]⟩, fun h => h.2 assumption (by simp)⟩

private def replayReference (limits : UniverseLimits) (earlier : List CheckedDeclaration)
    (ref : CertificateReference) : Option (CheckedReplay limits) := do
  guard (checkContext limits ref.use.expected.context)
  replayScopedReference limits earlier ref

/-- Verify a reference to an exact earlier judgment or supported assumption.
The raw syntax, instance bounds and identity are checked here. Well-typedness
of a dependent telescope is part of the cited derivation in `ReplaySupport`. -/
def CertificateReference.checkAt (limits : UniverseLimits) (earlier : List CheckedDeclaration)
    (goal : Judgment) (reference : CertificateReference) : Option (SupportedJudgment limits goal) := do
  let checked ← replayScopedReference limits earlier reference
  if h : checked.goal = goal then
    return ⟨checked.dependencies, fun support => h ▸ checked.sound support⟩
  else none

private def replay (limits : UniverseLimits) (earlier : List CheckedDeclaration) :
    BoundedCertificate → Option (CheckedReplay limits)
  | .formation ctx A l =>
      if h : checkContext limits ctx && checkUniverseType limits ctx.types A l then
        have h' : checkContext limits ctx = true ∧ checkUniverseType limits ctx.types A l = true := by
          simpa only [Bool.and_eq_true] using h
        some (.closed (.typeForm (checkContext_sound h'.1) (checkUniverseType_sound h'.2)))
      else none
  | .universeMember ctx A l =>
      if h : checkContext limits ctx && checkUniverseType limits ctx.types A l then
        have h' : checkContext limits ctx = true ∧ checkUniverseType limits ctx.types A l = true := by
          simpa only [Bool.and_eq_true] using h
        some (.closed (.universeMember (checkContext_sound h'.1) (checkUniverseType_sound h'.2)))
      else none
  | .variable ctx i A =>
      if h : checkContext limits ctx = true ∧ ctx.types[i]? = some (.id, A) then
        some (.closed (.var (checkContext_sound h.1) h.2))
      else none
  | .subRefl premise => do
      match ← replay limits earlier premise with
      | ⟨.isType ctx A _, deps, sound⟩ =>
          return ⟨.subType ctx A A (.lam A (.var 0)), deps, fun h => .subRefl (sound h)⟩
      | _ => none
  | .reference ref => replayReference limits earlier ref

/-- Use the bounded checker as a premise checker for an exact judgment. -/
def BoundedCertificate.checkAt (limits : UniverseLimits) (earlier : List CheckedDeclaration)
    (goal : Judgment) (certificate : BoundedCertificate) : Option (SupportedJudgment limits goal) := do
  let checked ← replay limits earlier certificate
  if h : checked.goal = goal then
    return ⟨checked.dependencies, fun support => h ▸ checked.sound support⟩
  else none

private structure ClosedReplay (limits : UniverseLimits) where
  goal : Judgment
  sound : Derivable limits goal

private def replayClosed (limits : UniverseLimits) (cert : BoundedCertificate) :
    Option (ClosedReplay limits) := do
  match ← replay limits [] cert with
  | ⟨goal, ⟨[], []⟩, sound⟩ =>
      return ⟨goal, sound ⟨by simp, by simp⟩⟩
  | _ => none

/-- The kernel-facing checker accepts only closed replays of the requested judgment. -/
def boundedCertifyingChecker (limits : UniverseLimits) : CertifyingChecker limits BoundedCertificate where
  verify j cert := (replayClosed limits cert).any (fun checked => decide (checked.goal = j))
  sound {j cert} h := by
    cases hr : replayClosed limits cert with
    | none => simp [hr] at h
    | some checked =>
        simp only [hr, Option.any, decide_eq_true_eq] at h
        exact h ▸ checked.sound

/-- The auxiliary reference list is consumed once, in the order of the named schema arguments. -/
structure BoundedDeclarationCertificate where
  proof : BoundedCertificate
  schemaReferences : List CertificateReference

/-- Resolve the exact ordered references for named schema arguments. -/
def checkSchemaReferences (earlier : List CheckedDeclaration) (d : DeclarationInstance) :
    List SchemaArg → List CertificateReference → Option DeclarationDependencies
  | [], [] => some noDependencies
  | [], _ :: _ | .decl _ :: _, [] => none
  | .decl i :: args, ref :: refs => do
      let binding ← d.schemaBindings[i]?
      -- A binding identifies a named value. A concrete application gets its own
      -- binding before it can be used as a named argument.
      guard (decide (ref.use.key.source = binding.identity) && ref.use.key.args.isEmpty)
      let checked ← replayReference d.instanceData.limits earlier ref
      let rest ← checkSchemaReferences earlier d args refs
      return checked.dependencies.append rest
  | _ :: args, refs => checkSchemaReferences earlier d args refs

/-- Principal classifiers read by the bounded telescope scan, newest first.
A variable reads the annotation in its own prefix. Ill-formed telescopes
still fail the original check, regardless of the levels returned here. -/
def schemaTelescopeLevels : TyCtx → List Level
  | [] => []
  | (.id, A) :: Γ => (universeType? Γ A).toList ++ schemaTelescopeLevels Γ
  | _ :: Γ => schemaTelescopeLevels Γ

/-- Additional levels tested by a named schema argument. -/
def CertificateReference.schemaLevels (r : CertificateReference) : List Level :=
  r.use.expected.levels ++ schemaTelescopeLevels r.use.expected.context.types

/-- The original context and level tests, separated from the exact-key,
object scope, binding and reference resolution checks. -/
def CertificateReference.schemaChecks (L : UniverseLimits) (r : CertificateReference) : Bool :=
  checkContext L r.use.expected.context && r.use.expected.levels.all L.checkLevel

private theorem telescope_checks {L : UniverseLimits} {Γ : TyCtx}
    (ok : checkTelescope L Γ = true) (K : UniverseLimits) :
    checkTelescope K Γ = (schemaTelescopeLevels Γ).all K.checkLevel := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih =>
    obtain ⟨mode, A⟩ := t
    cases mode <;> simp only [checkTelescope] at ok
    case id =>
      cases eq : universeType? Γ A with
      | none => simp [eq] at ok
      | some k =>
        simp only [eq, Bool.and_eq_true] at ok
        simp [checkTelescope, schemaTelescopeLevels, eq, ih ok.1, Bool.and_comm]
    all_goals contradiction

/-- After a successful scan, its entire level-sensitive part at any other
limits is characterized by the extracted list. This does not retarget keys. -/
theorem CertificateReference.schemaChecks_eq {r : CertificateReference} {L : UniverseLimits}
    (ok : r.schemaChecks L = true) (K : UniverseLimits) :
    r.schemaChecks K = r.schemaLevels.all K.checkLevel := by
  simp only [schemaChecks, checkContext, Bool.and_eq_true] at ok
  simp only [schemaChecks, checkContext, ok.1.1, Bool.true_and, telescope_checks ok.1.2,
    schemaLevels, List.all_append, Bool.and_comm]

private theorem replayReference_checks {L : UniverseLimits} {prior : List CheckedDeclaration}
    {r : CertificateReference} {out : CheckedReplay L}
    (ok : replayReference L prior r = some out) :
    r.schemaChecks L = true ∧ r.use.key.height = L.height := by
  unfold replayReference at ok
  obtain ⟨_, ctx, ok⟩ := Option.bind_eq_some_iff.mp ok
  unfold replayScopedReference at ok
  obtain ⟨_, key, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, levels, _⟩ := Option.bind_eq_some_iff.mp ok
  have passed {b : Bool} {u : Unit} (h : guard (b = true) = some u) : b = true := by
    cases b with
    | false => contradiction
    | true => rfl
  have c := passed ctx
  have k := passed key
  have l := passed levels
  simp only [matchesLimits, Bool.and_eq_true, decide_eq_true_eq] at k
  exact ⟨Bool.and_eq_true_iff.mpr ⟨c, (Bool.and_eq_true_iff.mp l).2⟩, k.1.1⟩

/-- Every supplied reference was consumed with its original limits. -/
theorem checkSchemaReferences_checks {prior : List CheckedDeclaration} {d : DeclarationInstance}
    {args : List SchemaArg} {refs : List CertificateReference} {deps : DeclarationDependencies}
    (ok : checkSchemaReferences prior d args refs = some deps) :
    ∀ r ∈ refs, r.schemaChecks d.instanceData.limits = true ∧
      r.use.key.height = d.instanceData.height := by
  induction args generalizing refs deps with
  | nil => cases refs <;> simp_all [checkSchemaReferences]
  | cons a args ih =>
    cases a <;> try exact ih ok
    case decl i =>
      cases refs with
      | nil => simp
      | cons ref refs =>
        rw [checkSchemaReferences] at ok
        obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_, replayed, ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_, rest, _⟩ := Option.bind_eq_some_iff.mp ok
        exact List.forall_mem_cons.mpr ⟨replayReference_checks replayed, ih rest⟩

/-- At other limits this characterizes just the repeated context and level
tests. Replaying a named reference also checks its exact recorded height. -/
theorem checkSchemaReferences_levels_iff {prior : List CheckedDeclaration} {d : DeclarationInstance}
    {args : List SchemaArg} {refs : List CertificateReference} {deps : DeclarationDependencies}
    (ok : checkSchemaReferences prior d args refs = some deps) (K : UniverseLimits) :
    (refs.flatMap CertificateReference.schemaLevels).all K.checkLevel = true ↔
      ∀ r ∈ refs, r.schemaChecks K = true := by
  rw [List.all_eq_true]
  constructor
  · intro fit r hr
    rw [r.schemaChecks_eq (checkSchemaReferences_checks ok r hr).1, List.all_eq_true]
    exact fun l hl => fit l (List.mem_flatMap.mpr ⟨r, hr, hl⟩)
  · intro checks l hl
    obtain ⟨r, hr, hl⟩ := List.mem_flatMap.mp hl
    have h := checks r hr
    rw [r.schemaChecks_eq (checkSchemaReferences_checks ok r hr).1] at h
    exact List.all_eq_true.mp h l hl

theorem checkSchemaReferences_allows {prior : List CheckedDeclaration} {d : DeclarationInstance}
    {args : List SchemaArg} {refs : List CertificateReference} {deps : DeclarationDependencies}
    (ok : checkSchemaReferences prior d args refs = some deps) :
    ∀ l ∈ refs.flatMap CertificateReference.schemaLevels, d.instanceData.limits.Allows l := by
  have h := (checkSchemaReferences_levels_iff ok d.instanceData.limits).mpr
    fun r hr => (checkSchemaReferences_checks ok r hr).1
  exact fun l hl => checkLevel_sound (List.all_eq_true.mp h l hl)

/-- An audited declaration is derivable given the actual proof and argument dependencies.
The initial fragment uses no conversion premises. -/
def BoundedDeclarationValid (_earlier : List CheckedDeclaration) (d : DeclarationInstance)
    (footprint : DeclarationFootprint) : Prop :=
  ReplaySupport d.instanceData.limits footprint.proofDeps →
    Derivable d.instanceData.limits d.instanceData.judgment

private structure CheckedBoundedDeclaration (earlier : List CheckedDeclaration)
    (d : DeclarationInstance) where
  footprint : DeclarationFootprint
  sound : BoundedDeclarationValid earlier d footprint

private def replayDeclaration (earlier : List CheckedDeclaration) (d : DeclarationInstance)
    (cert : BoundedDeclarationCertificate) : Option (CheckedBoundedDeclaration earlier d) := do
  guard (d.instanceData.check d.schemaKinds d.signature)
  let checked ← replay d.instanceData.limits earlier cert.proof
  let extra ← checkSchemaReferences earlier d d.instanceData.args cert.schemaReferences
  if h : checked.goal = d.instanceData.judgment then
    return ⟨⟨checked.dependencies.append extra, noDependencies⟩,
      fun support => h ▸ checked.sound support.left⟩
  else none

/-- Adapter for ordered checking and transitive reporting. The exporter supplies
raw certificates and references. Only replay can construct checked evidence. -/
def boundedDeclarationVerifier :
    DeclarationVerifier BoundedDeclarationCertificate BoundedDeclarationValid where
  verify earlier d cert := (replayDeclaration earlier d cert).map (·.footprint)
  sound {earlier d cert footprint} h := by
    cases hr : replayDeclaration earlier d cert with
    | none => simp [hr] at h
    | some checked =>
        simp only [hr, Option.map, Option.some.injEq] at h
        exact h ▸ checked.sound

end RzkCore
