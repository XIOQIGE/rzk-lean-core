import RzkCore.Verify
import RzkCore.PathReplay
import RzkCore.ShapeReplay
import RzkCore.BinderReplay
import RzkCore.AdaptReplay

/-!
# Compositional certificates for the ordinary fragment

This is the ordinary-judgment layer of #705. Use BR-1's plans at the
instance's own bounds and allow a named dependency at any premise.
A conversion subtree charges *all* of its references to the conversion
ledger, even when one premise is proved by ordinary introduction.

The checker consumes resolved judgments. Parsing, source elaboration and
general interactions with data, lock and lattice judgments remain outside
this layer. An allowed postulate still needs evidence at its own bounds
for the projection to unconditional derivability.
-/

namespace RzkCore.FullVerify

inductive Rule where
  | core (rule : Verify.Rule)
  | refineType (source : TopeCtx) (A B : Expr) (l : Level) (evidence : List TopeCert)
  | refineTerm (source : TopeCtx) (a b A : Expr) (evidence : List TopeCert)
  | unitType
  | unit
  | recBot (A : Expr) (l : Level) (empty : TopeCert)
  | subRefl (A : Expr) (l : Level)
  | subConv (A B : Expr) (l : Level)
  | forget (A : Expr) (φ : Tope) (a : Expr) (l : Level)
  | coerce (A B c t : Expr) (l : Level)
  | letTerm (A B body arg : Expr) (l k : Level)
  | fstBeta (A B a b : Expr)
  | sndConvert (B a b : Expr) (k : Level)
  | convType (A : Expr) (l : Level)
  | convTerm (a A : Expr)
  | piCongr (A A' B B' : Expr) (l k i : Level)
  | familyCongr (A B a b : Expr) (l k : Level)
  | pathLaw (request : PathStep)
  | shapePoint (request : ShapeStep)
  | shapeMatch (request : ShapeMatch) (compute : Bool)
  | binder (request : BinderStep)
  | faceList (request : FaceStep) (admission : Admission) (extra : Nat)
  | facePairs (request : FaceStep) (admission : Admission) (extra : Nat)
  | boundaries (request : BoundaryStep) (extra : Nat)
  | restrictedCase (request : RestrictedCase)
  | boundaryChange (request : BoundaryChange)
  | adapt (v S T : Expr) (request : Adapt)
  | commonCase (request : CommonCase)

def Rule.planAt (L : UniverseLimits) (prior : List CheckedDeclaration) (Γ : Context) :
    Rule → Option (ConversionPlan L)
  | .core r => Verify.compile L Γ r
  -- The indexed compiler starts at the premise context. Tree replay
  -- starts at the goal, so retain the original face hypotheses.
  | .refineType source A B l evidence =>
      ConversionRule.plan L {Γ with topes := source} (.refineType A B l Γ.topes evidence)
  | .refineTerm source a b A evidence =>
      ConversionRule.plan L {Γ with topes := source} (.refineTerm a b A Γ.topes evidence)
  | .unitType =>
      if h : L.checkLevel .zero then
        some ⟨.isType Γ .unitType .zero, [.isContext Γ],
          fun ⟨c, _⟩ => .unitForm c (UniverseLimits.checkLevel_sound h)⟩
      else none
  | .unit =>
      if h : L.checkLevel .zero then
        some ⟨.hasType Γ .unit .unitType, [.isContext Γ],
          fun ⟨c, _⟩ => .unitIntro c (UniverseLimits.checkLevel_sound h)⟩
      else none
  | .recBot A l empty =>
      if h : verifyTopeCert Γ.cubes Γ.topes empty .bot then
        some ⟨.hasType Γ .recBot A, [.isType Γ A l],
          fun ⟨ha, _⟩ => .recBot ha (verifyTopeCert_sound h)⟩
      else none
  | .subRefl A l =>
      some ⟨.subType Γ A A (.lam A (.var 0)), [.isType Γ A l],
        fun ⟨ha, _⟩ => .subRefl ha⟩
  | .subConv A B l =>
      some ⟨.subType Γ A B (.lam A (.var 0)), [.typeEq Γ A B l],
        fun ⟨e, _⟩ => .subConv e⟩
  | .forget A φ a l =>
      let R := Expr.restrict A φ a
      some ⟨.subType Γ R A (.lam R (.var 0)), [.isType Γ R l],
        fun ⟨hr, _⟩ => .restrictForget hr⟩
  | .coerce A B c t l =>
      some ⟨.hasType Γ (.coerce c B t) B,
        [.subType Γ A B c, .isType Γ B l, .hasType Γ t A],
        fun ⟨hc, hb, ht, _⟩ => .coerceApp hc hb ht⟩
  | .letTerm A B body arg l k =>
      if h : arg.checkScope Γ.cubes Γ.types.length then
        let Δ := Γ.withTerm A
        let σ := TermSubst.single arg
        some ⟨.hasType Γ (body.substTerm Γ.cubes σ) (B.substTerm Γ.cubes σ),
          [.isType Γ A l, .isType Δ B k, .hasType Δ body B, .hasType Γ arg A],
          fun ⟨_, _, hb, hx, _⟩ => .piBetaRhs hb hx h⟩
      else none
  -- The second projection needs the primitive comparison of the first
  -- component, before the lifted equality of elements is formed.
  | .fstBeta A B a b =>
      some ⟨.convTerm Γ (.fst (.pair a b)) a A,
        [.hasType Γ (.pair a b) (.sigma A B), .hasType Γ a A],
        fun ⟨hp, ha, _⟩ => .sigmaFstBeta hp ha⟩
  | .sndConvert B a b k =>
      let src := B.substTerm Γ.cubes (.single a)
      let dst := B.substTerm Γ.cubes (.single (.fst (.pair a b)))
      some ⟨.hasType Γ b dst, [.hasType Γ b src, .isType Γ dst k, .convType Γ dst src],
        fun ⟨hb, hd, e, _⟩ => .sigmaSndConvert hb hd e⟩
  | .convType A l =>
      if h : A.checkScope Γ.cubes Γ.types.length then
        some ⟨.convType Γ A A, [.isType Γ A l],
          fun ⟨a, _⟩ => .typeRefl a h⟩
      else none
  | .convTerm a A =>
      some ⟨.convTerm Γ a a A, [.hasType Γ a A], fun ⟨ha, _⟩ => .termRefl ha⟩
  | .piCongr A A' B B' l k i =>
      some ⟨.convType Γ (.pi A B) (.pi A' B'),
        [.isType Γ A i, .isType Γ (.pi A B) l, .isType Γ (.pi A' B') k,
          .convType Γ A A', .convType (Γ.withTerm A) B B'],
        fun ⟨ha, hf, hg, e, d, _⟩ => .piCongr ha hf hg e d⟩
  | .familyCongr A B a b l k =>
      if h : B.checkScope Γ.cubes (Γ.types.length + 1) = true ∧
          a.checkScope Γ.cubes Γ.types.length = true ∧ b.checkScope Γ.cubes Γ.types.length = true then
        some ⟨.convType Γ (B.substTerm Γ.cubes (.single a)) (B.substTerm Γ.cubes (.single b)),
          [.isType Γ A l, .isType (Γ.withTerm A) B k, .hasType Γ a A, .hasType Γ b A,
            .convTerm Γ a b A],
          fun ⟨ha, hb, x, y, e, _⟩ => .familyCongr ha hb x y e h.1 h.2.1 h.2.2⟩
      else none
  | .shapePoint q => q.plan L prior Γ
  | .shapeMatch q compute => q.plan compute L prior Γ
  | .binder q => q.plan L Γ
  | .faceList q admission extra => q.plan admission extra L Γ
  | .facePairs q admission extra => q.plan admission extra L Γ .pairwise
  | .boundaries q extra => q.plan extra L Γ
  | .restrictedCase q => q.plan L Γ
  | .boundaryChange q => q.plan L Γ
  | .adapt v S T q => q.plan L Γ v S T
  | .commonCase q => q.plan L Γ
  | .pathLaw q => do
      let r ← q.prepare L prior Γ
      return ⟨q.goal Γ, q.obligations Γ, fun kids => (q.derive r.down kids).2⟩

def Rule.plan (L : UniverseLimits) (Γ : Context) : Rule → Option (ConversionPlan L) :=
  Rule.planAt L [] Γ

mutual
inductive Proof where
  | ref (use : CertificateReference)
  | step (rule : Rule) (children : Children)
inductive Children where
  | nil
  | cons (first : Proof) (rest : Children)
end

def Proof.node (rule : Rule) (children : List Proof := []) : Proof :=
  .step rule (children.foldr Children.cons .nil)

/-- A named family and method in a match must resolve to these earlier
instances. Replay below checks their exact specialized judgments and
bounds, and charges both references to the appropriate ledger. -/
def Rule.references : Rule → Children → Bool
  | .shapeMatch q _, .cons _ (.cons (.ref (.earlier f)) (.cons (.ref (.earlier m)) .nil)) =>
      decide (f.key = q.family ∧ m.key = q.method)
  | .shapeMatch .., _ => false
  | _, _ => true

private def empty : DeclarationDependencies := ⟨[], []⟩

private def join (a b : DeclarationFootprint) : DeclarationFootprint :=
  ⟨a.proofDeps.append b.proofDeps, a.conversionDeps.append b.conversionDeps⟩

def Supports (L : UniverseLimits) (fp : DeclarationFootprint) : Prop :=
  ReplaySupport L fp.proofDeps ∧ ReplaySupport L fp.conversionDeps

structure Result (L : UniverseLimits) (P : Prop) where
  footprint : DeclarationFootprint
  sound : Supports L footprint → P

/-- Comparison judgments charge local references and their descendants to conversion. -/
protected def comparison : Judgment → Bool
  | .convType .. | .convTerm .. | .typeEq .. | .termEq .. => true
  | _ => false

/-- These rules put their premises in conversion even for other goal forms. -/
protected def convert : Rule → Bool
  | .core (.conversion _) | .sndConvert .. | .subConv .. => true
  | _ => false

mutual
def replay (L : UniverseLimits) (prior : List CheckedDeclaration) (inConversion : Bool)
    (j : Judgment) (p : Proof) : Option (Result L (Derivable L j)) := do
  guard (j.checkObjectScope && j.levels.all L.checkLevel)
  let conv := inConversion || FullVerify.comparison j
  match p with
  | .ref use =>
      let checked ← use.checkAt L prior j
      if conv then
        return ⟨⟨empty, checked.dependencies⟩, fun h => checked.sound h.2⟩
      else
        return ⟨⟨checked.dependencies, empty⟩, fun h => checked.sound h.1⟩
  | .step r cs =>
      guard (r.references cs)
      let plan ← r.planAt L prior j.context
      if e : plan.goal = j then
        let kids ← premises L prior (conv || FullVerify.convert r) plan.premises cs
        return ⟨kids.footprint, fun h => e ▸ plan.derive (kids.sound h)⟩
      else none
termination_by structural p

def premises (L : UniverseLimits) (prior : List CheckedDeclaration) (conv : Bool)
    (js : List Judgment) (cs : Children) : Option (Result L (ConversionPlan.Premises L js)) :=
  match js, cs with
  | [], .nil => some ⟨⟨empty, empty⟩, fun _ => True.intro⟩
  | j :: rest, .cons p tail => do
      let x ← replay L prior conv j p
      let xs ← premises L prior conv rest tail
      return ⟨join x.footprint xs.footprint, fun h =>
        ⟨x.sound ⟨h.1.left, h.2.left⟩, xs.sound ⟨h.1.right, h.2.right⟩⟩⟩
  | _, _ => none
termination_by structural cs
end

/-- A closed consumer has no external hypotheses. -/
def checker (L : UniverseLimits) : CertifyingChecker L Proof where
  verify j p :=
    match replay L [] false j p with
    | some ⟨⟨⟨[], []⟩, ⟨[], []⟩⟩, _⟩ => true
    | _ => false
  sound {j p} h := by
    split at h
    next proof _ => exact proof ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
    next => contradiction

structure Certificate where
  tree : Proof
  schemaReferences : List CertificateReference := []

def same (i : SchemaInstance) (k : DeclarationKey) : Prop :=
  k.levelValues = i.values ∧ k.height = i.height

private instance (i : SchemaInstance) (k : DeclarationKey) : Decidable (same i k) := by
  unfold same
  infer_instance

/-- The dependency key carries the exact valuation, including unused
parameters. The projection lemma below uses this even for mixed runs. -/
structure Valid (_prior : List CheckedDeclaration) (d : DeclarationInstance)
    (fp : DeclarationFootprint) : Prop where
  imports : ∀ u ∈ fp.declarations, same d.instanceData u.key
  assumptions : ∀ a ∈ fp.assumptions, same d.instanceData a.use.key
  derive : Supports d.instanceData.limits fp →
    Derivable d.instanceData.limits d.instanceData.judgment

private def entry (prior : List CheckedDeclaration) (d : DeclarationInstance) (c : Certificate) :
    Option {fp // Valid prior d fp} := do
  let i := d.instanceData
  guard (i.check d.schemaKinds d.signature)
  let res ← replay i.limits prior false i.judgment c.tree
  let args ← checkSchemaReferences prior d i.args c.schemaReferences
  let fp := {res.footprint with proofDeps := res.footprint.proofDeps.append args}
  if h : fp.declarations.all (fun u => decide (same i u.key)) = true ∧
      fp.assumptions.all (fun a => decide (same i a.use.key)) = true then
    return ⟨fp, fun u hu => of_decide_eq_true (List.all_eq_true.mp h.1 u hu),
      fun a ha => of_decide_eq_true (List.all_eq_true.mp h.2 a ha),
      fun s => res.sound ⟨s.1.left, s.2⟩⟩
  else none

def verifier : DeclarationVerifier Certificate Valid where
  verify prior d c := (entry prior d c).map Subtype.val
  sound {prior d c fp} h := by
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact p.property

/-- A verified footprint combines the actual tree replay with the schema
references in the proof ledger, preserving the conversion ledger verbatim. -/
theorem verifier_replay {prior : List CheckedDeclaration} {d : DeclarationInstance}
    {c : Certificate} {fp : DeclarationFootprint}
    (ok : verifier.verify prior d c = some fp) :
    ∃ res args, replay d.instanceData.limits prior false d.instanceData.judgment c.tree = some res ∧
      checkSchemaReferences prior d d.instanceData.args c.schemaReferences = some args ∧
      fp = {res.footprint with proofDeps := res.footprint.proofDeps.append args} := by
  obtain ⟨p, h, rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold entry at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
    exact ⟨r, a, hr, ha, rfl⟩
  · contradiction

abbrev run := checkDeclarations verifier

def atKey (k : DeclarationKey) : UniverseLimits :=
  ⟨k.levelValues.length, fun i => k.levelValues[i]?.getD 0, k.height⟩

private theorem matching {i : SchemaInstance} {k : DeclarationKey} (h : same i k) :
    atKey k = i.limits := by
  simp only [atKey, SchemaInstance.limits, h.1, h.2]

def Proven (d : CheckedDeclaration) : Prop :=
  Derivable d.declaration.instanceData.limits d.declaration.instanceData.judgment

private theorem resolved {prior : List CheckedDeclaration} {uses parents}
    (ih : ∀ d ∈ prior, Proven d) (m : UsesResolved prior uses parents) :
    ∀ u ∈ uses, Derivable (atKey u.key) u.expected := by
  induction uses generalizing parents with
  | nil => simp
  | cons u us rec =>
    cases parents with
    | nil => cases m
    | cons d ds =>
      obtain ⟨hd, key, goal, tail⟩ := m
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · rw [← key, ← goal]
        exact ih d hd
      · exact rec tail v h

/-- The only remaining leaves are the named external assumptions at
their own valuation. Each earlier use is discharged by induction. -/
theorem project {allowed ds} (hist : CheckedHistory Valid allowed ds)
    (external : ∀ a ∈ allowed, Derivable (atKey a.use.key) a.use.expected) :
    ∀ d ∈ ds, Proven d := by
  induction hist with
  | empty => simp
  | @extend earlier d _ ok ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · obtain ⟨_, matches', _, _⟩ := ok.exactReports
      apply ok.certificateValid.derive
      have deps : ReplaySupport x.declaration.instanceData.limits
          (x.footprint.proofDeps.append x.footprint.conversionDeps) := by
        constructor
        · intro u hu
          rw [← matching (ok.certificateValid.imports u hu)]
          exact resolved ih matches' u hu
        · intro a ha
          rw [← matching (ok.certificateValid.assumptions a ha)]
          exact external a (ok.directAssumptions a ha)
      exact ⟨deps.left, deps.right⟩
    · exact ih x mem

theorem run_sound {allowed inputs ds} (h : run allowed inputs = some ds) :
    CheckedHistory Valid allowed ds ∧
      ∀ d ∈ ds, ReportsValid allowed ds d := by
  have hist := checkDeclarations_sound verifier h
  exact ⟨hist, hist.reports⟩

theorem closed_sound {inputs ds} (h : run [] inputs = some ds) :
    ∀ d ∈ ds, Derivable d.declaration.instanceData.limits d.declaration.instanceData.judgment :=
  project (run_sound h).1 (by simp)

end RzkCore.FullVerify
