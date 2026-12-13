import RzkCore.ConversionCertificate
import RzkCore.SourceReplay

/-!
# Indexed proof replay for the closed final-object fragment

The submitted program contains syntax and backward indices only. Each row
reconstructs its conclusion, checks its ordered premises, and contributes
one new derivation to the table. No table entry can assert an import.
The declaration pass checks the named source uses, including the separate
conversion ledger, against the exact instantiated prefix.
-/

namespace RzkCore.Verify

/-- The non-conversion operations used by the BR-1 elaboration. The generic
conversion rule compiler is shared with the tree certificate checker. -/
inductive Rule where
  | conversion (rule : ConversionRule)
  | base
  | extend (A : Expr) (l : Level)
  | faces
  | faceType (A : Expr) (l : Level)
  | faceTerm (e A : Expr)
  | closed (e A : Expr)
  | var (i : Nat) (A : Expr)
  | universe (l : Level)
  | decode (A : Expr) (l : Level)
  | encode (A : Expr) (l : Level)
  | raiseType (A : Expr) (l k : Level)
  | raiseMember (x : Expr) (l k : Level)
  | pi (A B : Expr) (l k result : Level)
  | sigma (A B : Expr) (l k result : Level)
  | lam (A B body : Expr) (l k : Level)
  | app (A B f x : Expr)
  | pair (A B x y : Expr) (l k : Level)
  | fst (A B p : Expr)
  | snd (A B p : Expr)
  | id (A x y : Expr) (l : Level)
  | refl (A x : Expr) (l : Level)
  | idElim (A x B d y p : Expr) (l k : Level)
  | shapePi (J : Cube) (φ : Tope) (A : Expr) (l : Level)
  | shapeLam (J : Cube) (φ : Tope) (A body : Expr) (l : Level)
  | shapeApp (J : Cube) (φ : Tope) (A f : Expr) (t : CubeTerm) (guard : TopeCert)
  | restrict (A : Expr) (φ : Tope) (a : Expr) (l : Level)
  | restrictIntro (A : Expr) (φ : Tope) (a t : Expr) (l : Level)
  | forget (A : Expr) (φ : Tope) (a t : Expr) (l : Level)
  | recOr (A a b : Expr) (φ ψ : Tope) (l : Level) (cover : TopeCert)
  | rhs (a b A : Expr)

private def blank : Context := ⟨[], [], []⟩

/-- Import a closed derivation by actual reindexing and ordinary weakening.
Its output expressions are computed, never supplied by a leaf oracle. -/
private theorem weakenClosed {L : UniverseLimits} {Γ : Context} {e A : Expr}
    (h : CheckedContext L Γ) (d : Derivable L (.hasType blank e A)) :
    Derivable L (.hasType Γ (e.substCube (.empty Γ.cubes)) (A.substCube (.empty Γ.cubes))) := by
  let Δ := {Γ with types := []}
  let m : ShapeContextMap Δ blank := ⟨.empty Γ.cubes, rfl, h.topeScope, by simp [blank]⟩
  let w : CheckedTermRenaming L Δ Γ.types id := by
    refine ⟨h, ?_, ?_⟩
    · simp [Δ]
    · simp [Δ]
  have d' : Derivable L (.hasType Δ (e.substCube (.empty Γ.cubes))
      (A.substCube (.empty Γ.cubes))) := d.reindexCube m
  have u := d'.renameTerms w
  change Derivable L (.hasType Γ
    ((e.substCube (.empty Γ.cubes)).substTerm Γ.cubes Expr.var)
    ((A.substCube (.empty Γ.cubes)).substTerm Γ.cubes Expr.var)) at u
  rwa [Expr.substTerm_id, Expr.substTerm_id] at u

private def binary (L : UniverseLimits) (Γ : Context) (isPi : Bool) (A B : Expr)
    (l k m : Level) : Option (ConversionPlan L) :=
  if h : L.checkLevel (.max l k) = true ∧ L.checkLevel m = true ∧
      (Level.max l k).eval L.valuation ≤ m.eval L.valuation then
    let dom := Judgment.isType Γ A l
    let family := Judgment.isType (Γ.withTerm A) B k
    if isPi then
      some ⟨.isType Γ (.pi A B) m, [dom, family], fun ⟨a, b, _⟩ =>
        .typeLift (.piForm a b (UniverseLimits.checkLevel_sound h.1))
          (UniverseLimits.checkLevel_sound h.2.1) h.2.2⟩
    else
      some ⟨.isType Γ (.sigma A B) m, [dom, family], fun ⟨a, b, _⟩ =>
        .typeLift (.sigmaForm a b (UniverseLimits.checkLevel_sound h.1))
          (UniverseLimits.checkLevel_sound h.2.1) h.2.2⟩
  else none

def compile (L : UniverseLimits) (Γ : Context) : Rule → Option (ConversionPlan L)
  | .conversion rule => ConversionRule.plan L Γ rule
  | .base =>
      if h : Γ.topes.all (Tope.checkScope Γ.cubes) = true ∧ Γ.types = [] then
        some ⟨.isContext Γ, [], fun _ => .boundedContext h.1 (h.2.symm ▸ CheckedTelescope.nil)⟩
      else none
  | .extend A l => do
      let Δ := {Γ with types := Γ.types.drop 1}
      if h : A.checkScope Δ.cubes Δ.types.length = true ∧ Γ = Δ.withTerm A then
        return ⟨.isContext Γ, [.isContext Δ, .isType Δ A l],
          fun ⟨hc, ha, _⟩ => h.2.symm ▸ Derivable.extendContext hc ha h.1⟩
      else none
  | .faces =>
      if h : Γ.topes.all (Tope.checkScope Γ.cubes) = true then
        some ⟨.isContext Γ, [.isContext {Γ with topes := []}],
          fun ⟨p, _⟩ => p.refineTopes h (by simp [Judgment.context])⟩
      else none
  | .faceType A l =>
      if h : Γ.topes.all (Tope.checkScope Γ.cubes) = true then
        some ⟨.isType Γ A l, [.isType {Γ with topes := []} A l],
          fun ⟨p, _⟩ => p.refineTopes h (by simp [Judgment.context])⟩
      else none
  | .faceTerm e A =>
      if h : Γ.topes.all (Tope.checkScope Γ.cubes) = true then
        some ⟨.hasType Γ e A, [.hasType {Γ with topes := []} e A],
          fun ⟨p, _⟩ => p.refineTopes h (by simp [Judgment.context])⟩
      else none
  | .closed e A =>
      some ⟨.hasType Γ (e.substCube (.empty Γ.cubes)) (A.substCube (.empty Γ.cubes)),
        [.isContext Γ, .hasType blank e A], fun ⟨h, d, _⟩ => weakenClosed h d⟩
  | .var i A =>
      if h : Γ.types[i]? = some (.id, A) then
        some ⟨.hasType Γ (.var i) (A.renameTerm (· + (i+1))), [.isContext Γ],
          fun ⟨hc, _⟩ => .var hc h⟩
      else none
  | .universe l =>
      if h : L.checkLevel (.succ l) = true then
        some ⟨.isType Γ (.univ l) (.succ l), [.isContext Γ],
          fun ⟨c, _⟩ => .univForm c (UniverseLimits.checkLevel_sound h)⟩
      else none
  | .decode A l =>
      if h : L.checkLevel l = true then
        some ⟨.isType Γ A l, [.hasType Γ A (.univ l)],
          fun ⟨a, _⟩ => .typeOfMember a (UniverseLimits.checkLevel_sound h)⟩
      else none
  | .encode A l =>
      some ⟨.hasType Γ A (.univ l), [.isType Γ A l], fun ⟨a, _⟩ => .memberOfType a⟩
  | .raiseType A l k =>
      if h : L.checkLevel k = true ∧ l.eval L.valuation ≤ k.eval L.valuation then
        some ⟨.isType Γ A k, [.isType Γ A l],
          fun ⟨a, _⟩ => .typeLift a (UniverseLimits.checkLevel_sound h.1) h.2⟩
      else none
  | .raiseMember x l k =>
      if h : L.checkLevel k = true ∧ l.eval L.valuation ≤ k.eval L.valuation then
        some ⟨.hasType Γ x (.univ k), [.hasType Γ x (.univ l)],
          fun ⟨a, _⟩ => .memberLift a (UniverseLimits.checkLevel_sound h.1) h.2⟩
      else none
  | .pi A B l k m => binary L Γ true A B l k m
  | .sigma A B l k m => binary L Γ false A B l k m
  | .lam A B body l k =>
      let Δ := Γ.withTerm A
      some ⟨.hasType Γ (.lam A body) (.pi A B),
        [.isType Γ A l, .isType Δ B k, .hasType Δ body B],
        fun ⟨ha, hb, h, _⟩ => .piLam ha hb h⟩
  | .app A B f x =>
      some ⟨.hasType Γ (.app f x) (B.substTerm Γ.cubes (.single x)),
        [.hasType Γ f (.pi A B), .hasType Γ x A], fun ⟨hf, hx, _⟩ => .piApp hf hx⟩
  | .pair A B x y l k =>
      some ⟨.hasType Γ (.pair x y) (.sigma A B),
        [.isType Γ A l, .isType (Γ.withTerm A) B k, .hasType Γ x A,
          .hasType Γ y (B.substTerm Γ.cubes (.single x))],
        fun ⟨ha, hb, hx, hy, _⟩ => .sigmaPair ha hb hx hy⟩
  | .fst A B p =>
      some ⟨.hasType Γ (.fst p) A, [.hasType Γ p (.sigma A B)],
        fun ⟨hp, _⟩ => .sigmaFst hp⟩
  | .snd A B p =>
      some ⟨.hasType Γ (.snd p) (B.substTerm Γ.cubes (.single (.fst p))),
        [.hasType Γ p (.sigma A B)], fun ⟨hp, _⟩ => .sigmaSnd hp⟩
  | .id A x y l =>
      some ⟨.isType Γ (.id A x y) l, [.isType Γ A l, .hasType Γ x A, .hasType Γ y A],
        fun ⟨ha, hx, hy, _⟩ => .idForm ha hx hy⟩
  | .refl A x l =>
      some ⟨.hasType Γ (.refl x) (.id A x x), [.isType Γ A l, .hasType Γ x A],
        fun ⟨ha, hx, _⟩ => .idRefl ha hx⟩
  | .idElim A x B d y p l k =>
      some ⟨.hasType Γ (.idElim A x B d y p) (B.substTerm Γ.cubes (TermSubst.forPath y p)),
        [.isType Γ A l, .hasType Γ x A, .isType (Γ.withTerm A) (A.pathBinder x) l,
          .isType (Γ.withPath A x) B k,
          .hasType Γ d (B.substTerm Γ.cubes (TermSubst.forPath x (.refl x))),
          .hasType Γ y A, .hasType Γ p (.id A x y)],
        fun ⟨ha, hx, hb, hm, hd, hy, hp, _⟩ => .idElim ha hx hb hm hd hy hp⟩
  | .shapePi J φ A l =>
      some ⟨.isType Γ (.shapePi J φ A) l, [.isContext Γ, .isType (Γ.withCubeGuard J φ) A l],
        fun ⟨c, h, _⟩ => .shapeForm c h⟩
  | .shapeLam J φ A body l =>
      let Δ := Γ.withCubeGuard J φ
      some ⟨.hasType Γ (.shapeLam J φ body) (.shapePi J φ A),
        [.isContext Γ, .isType Δ A l, .hasType Δ body A],
        fun ⟨hc, ha, hb, _⟩ => .shapeLam hc ha hb⟩
  | .shapeApp J φ A f t cert =>
      if sorted : checkCubeTyping Γ.cubes t J = true then
        let σ := CubeSubst.single (checkCubeTyping_sound sorted)
        if h : verifyTopeCert Γ.cubes Γ.topes cert (φ.subst σ) = true then
          some ⟨.hasType Γ (.shapeApp f t) (A.substCube σ), [.hasType Γ f (.shapePi J φ A)],
            fun ⟨hf, _⟩ => .shapeApp (checkCubeTyping_sound sorted) hf (verifyTopeCert_sound h)⟩
        else none
      else none
  | .restrict A φ a l =>
      some ⟨.isType Γ (.restrict A φ a) l, [.isType Γ A l, .hasType (Γ.withFace φ) a A],
        fun ⟨ha, hx, _⟩ => .restrictForm ha hx⟩
  | .restrictIntro A φ a t l =>
      let R := Expr.restrict A φ a
      some ⟨.hasType Γ t R, [.isType Γ R l, .hasType Γ t A, .termEq (Γ.withFace φ) t a A],
        fun ⟨hr, ht, e, _⟩ => .restrictIntroEq hr ht e⟩
  | .forget A φ a t l =>
      let R := Expr.restrict A φ a
      some ⟨.hasType Γ (.coerce (.lam R (.var 0)) A t) A,
        [.isType Γ A l, .isType Γ R l, .hasType Γ t R],
        fun ⟨ha, hr, ht, _⟩ => .coerceApp (.restrictForget hr) ha ht⟩
  | .recOr A a b φ ψ l cert =>
      if h : verifyTopeCert Γ.cubes Γ.topes cert (.disj φ ψ) = true then
        some ⟨.hasType Γ (.recOr φ a ψ b) A, [.isType Γ A l,
          .hasType (Γ.withFace φ) a A, .hasType (Γ.withFace ψ) b A,
          .termEq ((Γ.withFace φ).withFace ψ) a b A],
          fun ⟨ha, hx, hy, e, _⟩ => .recOrEq ha hx hy e (verifyTopeCert_sound h)⟩
      else none
  | .rhs a b A =>
      some ⟨.hasType Γ b A, [.termEq Γ a b A], fun ⟨e, _⟩ => e.termEqTyped.2⟩

/-- Both binary formation plans check the principal maximum and the
requested classifier before constructing the lifting derivation. -/
theorem binary_levels {L : UniverseLimits} {Γ : Context} {A B : Expr} {l k m : Level}
    {plan : ConversionPlan L}
    (ok : compile L Γ (.pi A B l k m) = some plan ∨
      compile L Γ (.sigma A B l k m) = some plan) :
    L.checkLevel (.max l k) = true ∧ L.checkLevel m = true := by
  rcases ok with ok | ok <;> simp only [compile, binary] at ok <;> split at ok
  all_goals first | contradiction | exact ⟨‹_ ∧ _ ∧ _›.1, ‹_ ∧ _ ∧ _›.2.1⟩

/-- The context and rule determine all expressions in the conclusion.
Children are zero-based indices into the already verified prefix. -/
structure Step where
  context : Context
  rule : Rule
  children : List Nat

structure Fact (L : UniverseLimits) where
  goal : Judgment
  sound : Derivable L goal

inductive Failure where
  | invalidRule (row : Nat)
  | wrongArity (row : Nat)
  | badIndex (row index : Nat)
  | wrongPremise (row index : Nat) (expected actual : Judgment)
  | wrongGoal (index : Nat)
  | sourceMismatch
  | declarationMismatch
  | reportMismatch

private def collect {L : UniverseLimits} (t : Array (Fact L)) :
    (js : List Judgment) → List Nat → Except Failure (PLift (ConversionPlan.Premises L js))
  | [], [] => .ok ⟨True.intro⟩
  | [], _ :: _ | _ :: _, [] => .error (.wrongArity t.size)
  | j :: rest, i :: tail => do
      let some f := t[i]? | throw (.badIndex t.size i)
      if h : f.goal = j then
        let hs ← collect t rest tail
        return ⟨⟨h ▸ f.sound, hs.down⟩⟩
      else throw (.wrongPremise t.size i j f.goal)

private def add {L : UniverseLimits} (t : Array (Fact L)) (s : Step) :
    Except Failure (Array (Fact L)) := do
  let some plan := compile L s.context s.rule | throw (.invalidRule t.size)
  let hs ← collect t plan.premises s.children
  return t.push ⟨plan.goal, plan.derive hs.down⟩

/-- No external leaves. A cycle or a forward reference has no lookup. -/
def replay (L : UniverseLimits) (steps : Array Step) : Except Failure (Array (Fact L)) :=
  steps.foldlM add #[]

private def requireGoal {L : UniverseLimits} (t : Array (Fact L)) (i : Nat) (j : Judgment) :
    Except Failure (PLift (Derivable L j)) := do
  let some f := t[i]? | throw (.badIndex t.size i)
  if h : f.goal = j then return ⟨h ▸ f.sound⟩
  else throw (.wrongGoal i)

structure Certificate where
  steps : Array Step
  root : Nat

private def checkOne (L : UniverseLimits) (goal : Judgment) (c : Certificate) :
    Except Failure (PLift (Derivable L goal)) := do
  requireGoal (← replay L c.steps) c.root goal

/-- Independently check a single closed certificate at the supplied limits. -/
def checker (L : UniverseLimits) : CertifyingChecker L Certificate where
  verify j c := (checkOne L j c).isOk
  sound {j c} h := by
    cases e : checkOne L j c with
    | error => rw [e] at h; cases h
    | ok p => exact p.down

open SourceReplay

/-- The elaboration of #699 uses one parameter fixed to zero, at height three.
This is the very same valuation used by the schema checker. -/
def limits : UniverseLimits :=
  ⟨1, fun i => ([0] : List Nat)[i]?.getD 0, 3⟩

private theorem fixed {d : DeclarationInstance}
    (h : d.instanceData.values = [0] ∧ d.instanceData.height = 3) :
    d.instanceData.limits = limits := by
  simp [SchemaInstance.limits, limits, h.1, h.2]

/-- Source provenance and unconditional object derivability are both required.
FunExt here is a bound parameter of the root term. -/
def Valid (r : Request) (prior : List CheckedDeclaration)
    (d : DeclarationInstance) (fp : DeclarationFootprint) : Prop :=
  Recorded r.entries prior d fp ∧ d.instanceData.limits = limits ∧
    Derivable d.instanceData.limits d.instanceData.judgment

private def checkEntry (r : Request) (t : Array (Fact limits)) (prior : List CheckedDeclaration)
    (d : DeclarationInstance) (cert : Entry × Nat) : Option {fp // Valid r prior d fp} := do
  let e := cert.1
  if h : d.instanceData.values = [0] ∧ d.instanceData.height = 3 then
    guard (d.schemaBindings.isEmpty && d.instanceData.args.isEmpty)
    if src : e ∈ r.entries ∧ d.key = e.key ∧ d.instanceData.judgment = e.goal then
      let .ok p := requireGoal t cert.2 d.instanceData.judgment | none
      have eq := fixed h
      return ⟨e.footprint, ⟨e, src.1, src.2.1, src.2.2, rfl⟩, eq, eq.symm ▸ p.down⟩
    else none
  else none

/-- Every submitted declaration needs its own exact proof root. No
unverified statement from the prefix is available to the proof program. -/
def declarationVerifier (r : Request) (t : Array (Fact limits)) :
    DeclarationVerifier (Entry × Nat) (Valid r) where
  verify prior d c := (checkEntry r t prior d c).map Subtype.val
  sound {prior d c fp} h := by
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact p.property

/-- One index for each source declaration, oldest first. -/
structure Program where
  steps : Array Step
  roots : List Nat

private def submissions (r : Request) (p : Program) : List (DeclarationSubmission (Entry × Nat)) :=
  (r.entries.reverse.zip p.roots).map fun c => ⟨c.1.declaration, some c⟩

private theorem every {r : Request} {ds : List CheckedDeclaration}
    (h : CheckedHistory (Valid r) [] ds) (d : CheckedDeclaration) (hd : d ∈ ds) :
    d.declaration.instanceData.limits = limits ∧
      Derivable d.declaration.instanceData.limits d.declaration.instanceData.judgment := by
  induction h with
  | empty => cases hd
  | extend _ v ih =>
    rcases List.mem_cons.mp hd with rfl | m
    · exact v.certificateValid.2
    · exact ih m

/-- Agreement with the source pass, the full typed history, the submitted
root and the transitive report. The support lists are the source expansion
and consultation lists. Every instantiated object proof is closed. -/
structure Verified (i : SourceFiles.Input) (p : Plan) (r : Request)
    (ds : List CheckedDeclaration) : Prop where
  correspondence : SourceReplay.accepts i p r = true
  source : prepare i p = some r
  history : CheckedHistory (Valid r) [] ds
  entries : ∀ d ∈ ds, ReportsValid [] ds d ∧ d.declaration.instanceData.limits = limits ∧
    Derivable d.declaration.instanceData.limits d.declaration.instanceData.judgment
  rootLimits : r.root.instanceData.limits = limits
  root : Derivable r.root.instanceData.limits r.root.goal
  reports : ∃ d prior, ds = d :: prior ∧ report d = r.root.report ∧
    prior.map report = r.earlier.map Entry.report ∧ d.reportedAssumptions = [] ∧
    ∀ x ∈ prior, x.key ∈ d.dependencyClosure

private theorem combine {i : SourceFiles.Input} {p : Plan} {r : Request}
    {d : CheckedDeclaration} {prior : List CheckedDeclaration}
    (src : SourceReplay.accepts i p r = true) (h : CheckedHistory (Valid r) [] (d :: prior))
    (m : matchesReports r d prior = true) : Verified i p r (d :: prior) := by
  simp only [matchesReports, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at m
  have he : DeclarationUse.mk d.key d.declaration.instanceData.judgment = r.root.use :=
    congrArg Prod.fst m.1.1
  obtain ⟨key, goal⟩ := DeclarationUse.mk.inj he
  have le : d.declaration.instanceData.limits = r.root.instanceData.limits := by
    have v : d.declaration.instanceData.values = r.root.key.levelValues :=
      congrArg DeclarationKey.levelValues key
    have k : d.declaration.instanceData.height = r.root.key.height :=
      congrArg DeclarationKey.height key
    simp only [SchemaInstance.limits, Entry.instanceData, v, k]
  have proof := (every h d (.head _)).2
  rw [le, goal] at proof
  exact ⟨src, (accepts_sound src).1, h, fun x hx => ⟨h.reports x hx, every h x hx⟩,
    le.symm.trans (every h d (.head _)).1, proof,
    d, prior, rfl, m.1.1, m.1.2.1, m.1.2.2, m.2⟩

/-- Run the pinned source preparation, indexed proof replay and schema
checker. The trusted plan is separate from both the request and proof. -/
def verify (i : SourceFiles.Input) (p : Plan) (r : Request) (c : Program) :
    Except Failure {ds // Verified i p r ds} := do
  if src : SourceReplay.accepts i p r = true then
    if c.roots.length != r.entries.length then throw .declarationMismatch
    let t ← replay limits c.steps
    match h : checkDeclarations (declarationVerifier r t) [] (submissions r c) with
    | some (d :: prior) =>
      if m : matchesReports r d prior = true then
        return ⟨d :: prior, combine src (checkDeclarations_sound _ h) m⟩
      else throw .reportMismatch
    | _ => throw .declarationMismatch
  else throw .sourceMismatch

def run (i : SourceFiles.Input) (p : Plan) (r : Request) (c : Program) :
    Except Failure (List CheckedDeclaration) :=
  (verify i p r c).map Subtype.val

/-- Successful execution certifies the actual closed judgment and every
declaration in the checked source history at its exact instantiated limits. -/
theorem run_sound {i : SourceFiles.Input} {p : Plan} {r : Request} {c : Program}
    {ds : List CheckedDeclaration} (ok : run i p r c = .ok ds) :
    Verified i p r ds := by
  unfold run at ok
  cases he : verify i p r c with
  | error => rw [he] at ok; cases ok
  | ok v =>
    rw [he] at ok
    have eq : v.val = ds := Except.ok.inj ok
    exact eq ▸ v.property

private theorem resolved {r : Request} {ds : List CheckedDeclaration} {us ps}
    (h : CheckedHistory (Valid r) [] ds) (m : UsesResolved ds us ps) :
    ∀ u ∈ us, Derivable limits u.expected := by
  induction us generalizing ps with
  | nil => simp
  | cons u us ih =>
    cases ps with
    | nil => cases m
    | cons d ps =>
      obtain ⟨mem, _, goal, tail⟩ := m
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · obtain ⟨l, f⟩ := every h d mem
        rw [l, goal] at f
        exact f
      · exact ih tail v hm

/-- Each named source dependency, including each conversion consultation,
has its own derivation from the strictly earlier part of this history. -/
theorem Verified.support {i : SourceFiles.Input} {p : Plan} {r : Request}
    {ds : List CheckedDeclaration} (h : Verified i p r ds) (d : CheckedDeclaration)
    (hd : d ∈ ds) :
    ReplaySupport limits d.footprint.proofDeps ∧
    ReplaySupport limits d.footprint.conversionDeps ∧ d.reportedAssumptions = [] := by
  have noneReported : d.reportedAssumptions = [] := by
    have hm := (h.entries d hd).1.2
    cases e : d.reportedAssumptions with
    | nil => rfl
    | cons a rest => cases hm a (e.symm ▸ List.mem_cons_self)
  have combined :
      ReplaySupport limits (d.footprint.proofDeps.append d.footprint.conversionDeps) := by
    have hist := h.history
    clear h
    induction hist with
    | empty => cases hd
    | extend older ok ih =>
      rcases List.mem_cons.mp hd with rfl | hd
      · obtain ⟨_, m, _⟩ := ok.exactReports
        exact ⟨resolved older m, fun a ha => nomatch ok.directAssumptions a ha⟩
      · exact ih hd
  exact ⟨combined.left, combined.right, noneReported⟩

/-- For the model consumer, the submitted goal is the one prepared from
the independent capture and plan, at the single valuation used throughout. -/
theorem Verified.prepared {i : SourceFiles.Input} {p : Plan} {r s : Request}
    {ds : List CheckedDeclaration} (h : Verified i p r ds)
    (src : prepare i p = some s) :
    s = r ∧ Derivable limits s.root.goal := by
  have e := Option.some.inj (src.symm.trans h.source)
  subst s
  exact ⟨rfl, h.rootLimits ▸ h.root⟩

end RzkCore.Verify
