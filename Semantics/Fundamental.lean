import Semantics.ProductComparison

/-!
# Fundamental lemma at satisfying assignments

The kernel's induction principle fixes the fragment. Every constructor
has a named branch. Adding a rule requires extending the proof.
-/

namespace Semantics.Initial.Evaluation

open RzkCore

variable {L : UniverseLimits} {D : Operations} (E : Evaluation D L)

def Formed (Γ : Context) (A : Expr) (l : Level) : Prop :=
  L.Allows l ∧ ∀ {ρ}, E.sat Γ ρ → D.Code (l.eval L.valuation) (E.val ρ A)

def Typed (Γ : Context) (t A : Expr) : Prop :=
  ∀ {ρ}, E.sat Γ ρ → D.mem (E.val ρ t) (E.val ρ A)

def Same (Γ : Context) (s t : Expr) : Prop :=
  ∀ {ρ}, E.sat Γ ρ → E.val ρ s = E.val ρ t

def Included (Γ : Context) (A B : Expr) : Prop :=
  ∀ {ρ}, E.sat Γ ρ → ∀ {x}, D.mem x (E.val ρ A) → D.mem x (E.val ρ B)

def Checks : Judgment → Prop
  | .isContext _ => True
  | .isType Γ A l => E.Formed Γ A l
  | .hasType Γ t A => E.Typed Γ t A
  | .convType Γ A B => E.Same Γ A B
  | .typeEq Γ A B l => E.Formed Γ A l ∧ E.Same Γ A B
  | .convTerm Γ t u A | .termEq Γ t u A => E.Typed Γ t A ∧ E.Same Γ t u
  | .subType Γ A B c => c = .lam A (.var 0) ∧ E.Included Γ A B

variable {E} {Γ : Context} {A B a b t : Expr} {l k : Level} {ρ : E.Env}

private theorem principal (R : D.Laws L.height) (h : UniverseType L Γ.types A l) :
    E.Formed Γ A l := by
  obtain ⟨j, hp, hj, hl, le⟩ := h
  refine ⟨hl, fun {_} hρ => R.lift ?_ le hl.2⟩
  cases hp with
  | univ i =>
      rw [E.universeVal]
      exact R.lower hj.2
  | var get =>
      have ht := E.lookup hρ get
      rw [Expr.renameTerm, E.universeVal] at ht
      exact ht

private theorem Formed.member (h : E.Formed Γ A l) : E.Typed Γ A (.univ l) := by
  intro ρ s
  rw [E.universeVal]
  exact h.2 s

private theorem Formed.family (h : E.Formed (Γ.withTerm A) B k) (s : E.sat Γ ρ) :
    D.Family (E.val ρ A) (fun x => E.val (E.put ρ x) B) (k.eval L.valuation) :=
  ⟨E.family ρ B, fun _ hx => h.2 (E.extend s hx)⟩

private theorem Typed.body (h : E.Typed (Γ.withTerm A) t B) (s : E.sat Γ ρ) :
    D.Body (E.val ρ A) (fun x => E.val (E.put ρ x) B) (fun x => E.val (E.put ρ x) t) :=
  ⟨E.family ρ t, fun _ hx => h (E.extend s hx)⟩

private theorem Formed.motive (h : E.Formed (Γ.withPath A a) B k) (s : E.sat Γ ρ) :
    D.Motive (E.val ρ A) (E.val ρ a) (fun y p => E.val (E.put (E.put ρ y) p) B)
      (k.eval L.valuation) := by
  refine ⟨E.motive ρ B, ?_⟩
  intro y p hy hp
  apply h.2 (E.extend (E.extend s hy) _)
  rw [Expr.pathBinder, E.pathVal, E.weaken, E.weaken, E.newest]
  exact hp

private theorem Typed.convert (ht : E.Typed Γ t A) (e : E.Same Γ A B) : E.Typed Γ t B := by
  intro ρ s
  rw [← e s]
  exact ht s

private theorem Typed.equal (h : E.Typed Γ a A) (e : E.Same Γ a b) : E.Typed Γ b A := by
  intro ρ s
  rw [← e s]
  exact h s

private theorem Same.symm (e : E.Same Γ a b) : E.Same Γ b a :=
  fun {_} s => (e s).symm

private theorem Typed.applyPi (R : D.Laws L.height) (hf : E.Typed Γ t (.pi A B))
    (ha : E.Typed Γ a A) : E.Typed Γ (.app t a) (B.substTerm Γ.cubes (.single a)) := by
  intro ρ s
  have f := hf s
  rw [E.piVal] at f
  rw [E.appVal, E.single]
  exact R.applyPi f (ha s)

private theorem Typed.applyShape (R : D.Laws L.height) {J : Cube} {φ : Tope} {r : CubeTerm}
    (sorted : CubeTyping Γ.cubes r J) (hf : E.Typed Γ t (.shapePi J φ A))
    (h : TopeEntails Γ.cubes Γ.topes (φ.subst (.single sorted))) :
    E.Typed Γ (.shapeApp t r) (A.substCube (.single sorted)) := by
  intro ρ s
  have f := hf s
  rw [E.prodVal] at f
  rw [E.atVal, E.cubeSub]
  exact R.applyShape f ⟨E.sorted s sorted, (E.guardSub ρ sorted φ).mp (E.entails s h)⟩

private theorem Typed.restrict (R : D.Laws L.height) {φ : Tope}
    (h : E.Typed Γ t A) (e : E.Same (Γ.withFace φ) t a) :
    E.Typed Γ t (.restrict A φ a) := by
  intro ρ s
  rw [E.restrictVal]
  exact R.restrictMem.mpr ⟨h s, fun p => e (E.face s p)⟩

private theorem Typed.glue (R : D.Laws L.height) {φ ψ : Tope}
    (ha : E.Typed (Γ.withFace φ) a A) (hb : E.Typed (Γ.withFace ψ) b A)
    (e : E.Same ((Γ.withFace φ).withFace ψ) a b)
    (h : TopeEntails Γ.cubes Γ.topes (.disj φ ψ)) : E.Typed Γ (.recOr φ a ψ b) A := by
  intro ρ s
  rw [E.glueVal]
  exact R.glueMem (fun p => ha (E.face s p)) (fun q => hb (E.face s q))
    (fun p q => e (E.face (E.face s p) q)) (E.cover (E.entails s h))

/-- The judgment induction uses only value laws and compositional evaluation.
No interpretation, semantic validity or inversion of evaluated syntax occurs here. -/
theorem fundamental (E : Evaluation D L) (R : D.Laws L.height)
    (C : ProductComparison E) {j : Judgment} (d : Derivable L j) : E.Checks j := by
  induction d with
  | boundedContext _ _ => exact True.intro
  | extendContext _ _ _ _ _ => exact True.intro
  | @typeForm _ _ _ _ h _ => exact principal R h
  | universeMember _ h _ => exact (principal (E := E) R h).member
  | typeLift _ hj le ih => exact ⟨hj, fun {_} s => R.lift (ih.2 s) le hj.2⟩
  | typeOfMember _ hl ih =>
    refine ⟨hl, ?_⟩
    intro ρ s
    have h := ih s
    rw [E.universeVal] at h
    exact h
  | memberOfType _ ih => exact ih.member
  | memberLift _ hj le ih =>
    intro ρ s
    have h := ih s
    rw [E.universeVal] at h ⊢
    exact R.lift h le hj.2
  | var _ get _ => exact fun {_} s => E.lookup s get
  | piForm _ _ h hA hB =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.piVal]
    exact R.piSmall (hA.2 s) (hB.family s)
  | piLam _ _ _ hA hB hf =>
    intro ρ s
    rw [E.lamVal, E.piVal]
    exact R.introPi (hA.2 s) (hB.family s) (hf.body s)
  | @piApp _ _ _ _ _ _ _ hf ha => exact hf.applyPi R ha
  | typeRefl _ _ _ => exact fun {_} _ => rfl
  | termRefl _ h => exact ⟨h, fun {_} _ => rfl⟩
  | piCongr _ _ _ _ _ _ _ _ e e' =>
    intro ρ s
    rw [E.piVal, E.piVal, ← e s]
    exact R.piExt fun _ hx => e' (E.extend s hx)
  | @piBeta _ _ _ _ _ _ _ _ _ _ _ _ hA hB hf ha =>
    constructor
    · intro ρ s
      rw [E.appVal, E.lamVal, E.single]
      exact R.applyPi (R.introPi (hA.2 s) (hB.family s) (hf.body s)) (ha s)
    · intro ρ s
      rw [E.appVal, E.lamVal, E.single]
      exact R.beta (hA.2 s) (hB.family s) (hf.body s) (ha s)
  | sigmaForm _ _ h hA hB =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.sigmaVal]
    exact R.sigmaSmall (hA.2 s) (hB.family s)
  | @sigmaPair _ _ _ _ _ _ _ _ _ _ _ hA hB ha hb =>
    intro ρ s
    have b := hb s
    rw [E.single] at b
    rw [E.pairVal, E.sigmaVal]
    exact R.pairMem (hA.2 s) (hB.family s) (ha s) b
  | sigmaFst _ hp =>
    intro ρ s
    have h := hp s
    rw [E.sigmaVal] at h
    rw [E.fstVal]
    exact R.first h
  | @sigmaSnd _ _ _ _ _ hp =>
    intro ρ s
    have h := hp s
    rw [E.sigmaVal] at h
    rw [E.sndVal, E.single, E.fstVal]
    exact R.second h
  | sigmaFstBeta _ _ hp ha =>
    constructor
    · intro ρ s
      have h := hp s
      rw [E.sigmaVal] at h
      rw [E.fstVal]
      exact R.first h
    · intro ρ s
      have h := hp s
      rw [E.sigmaVal, E.pairVal] at h
      rw [E.fstVal, E.pairVal]
      exact R.firstBeta h
  | @familyCongr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e =>
    intro ρ s
    rw [E.single, E.single, e.2 s]
  | @sigmaSndConvert _ _ _ _ _ _ _ _ hb _ e => exact hb.convert e.symm
  | @sigmaSndBeta _ _ _ _ _ _ _ hp hb =>
    constructor
    · intro ρ s
      have h := hp s
      rw [E.sigmaVal] at h
      rw [E.sndVal, E.single, E.fstVal]
      exact R.second h
    · intro ρ s
      have h := hp s
      rw [E.sigmaVal, E.pairVal] at h
      rw [E.sndVal, E.pairVal]
      exact R.secondBeta h
  | shapeForm _ _ _ h =>
    refine ⟨h.1, ?_⟩
    intro ρ s
    rw [E.prodVal]
    exact R.prodSmall h.1.2 ⟨E.shapeFamily ρ _, fun _ hx => h.2 (E.guard s hx)⟩
  | shapeLam _ _ _ _ h hf =>
    intro ρ s
    rw [E.absVal, E.prodVal]
    exact R.introShape h.1.2 ⟨E.shapeFamily ρ _, fun _ hx => h.2 (E.guard s hx)⟩
      ⟨E.shapeFamily ρ _, fun _ hx => hf (E.guard s hx)⟩
  | shapeApp sorted _ h hf => exact hf.applyShape R sorted h
  | @shapeBeta _ _ _ _ _ _ _ sorted _ _ _ h _ hA hf =>
    constructor
    · intro ρ s
      rw [E.atVal, E.absVal, E.cubeSub]
      apply R.applyShape (R.introShape hA.1.2 ⟨E.shapeFamily ρ _, fun _ hx => hA.2 (E.guard s hx)⟩
        ⟨E.shapeFamily ρ _, fun _ hx => hf (E.guard s hx)⟩)
      exact ⟨E.sorted s sorted, (E.guardSub ρ sorted _).mp (E.entails s h)⟩
    · intro ρ s
      rw [E.atVal, E.absVal, E.cubeSub]
      exact R.shapeBeta hA.1.2 ⟨E.shapeFamily ρ _, fun _ hx => hA.2 (E.guard s hx)⟩
        ⟨E.shapeFamily ρ _, fun _ hx => hf (E.guard s hx)⟩
        ⟨E.sorted s sorted, (E.guardSub ρ sorted _).mp (E.entails s h)⟩
  | subRefl _ _ => exact ⟨rfl, fun {_} _ {_} hx => hx⟩
  | restrictForget _ _ =>
    refine ⟨rfl, ?_⟩
    intro ρ _ x hx
    rw [E.restrictVal] at hx
    exact (R.restrictMem.mp hx).1
  | restrictForm _ _ h ha =>
    refine ⟨h.1, ?_⟩
    intro ρ s
    rw [E.restrictVal]
    exact R.restrictSmall (h.2 s) fun p => ha (E.face s p)
  | restrictIntro _ _ _ _ ht e => exact ht.restrict R e.2
  | coerceApp _ _ _ hc _ ht =>
    intro ρ s
    rw [hc.1, E.coerceVal]
    exact hc.2 s (ht s)
  | restrictBoundary _ _ _ ent _ _ ht =>
    constructor
    · intro ρ s
      have h := ht s
      rw [E.restrictVal] at h
      rw [E.coerceVal]
      exact (R.restrictMem.mp h).1
    · intro ρ s
      have h := ht s
      rw [E.restrictVal] at h
      rw [E.coerceVal]
      exact (R.restrictMem.mp h).2 (E.entails s ent)
  | unitForm _ h _ =>
    refine ⟨h, ?_⟩
    intro ρ _
    rw [E.unitTypeVal]
    exact R.unitSmall h.2
  | unitIntro _ _ _ =>
    intro ρ _
    rw [E.unitTypeVal, E.starVal]
    exact R.unitMem
  | unitEta _ ht =>
    refine ⟨ht, ?_⟩
    intro ρ s
    have h := ht s
    rw [E.unitTypeVal] at h
    rw [E.starVal]
    exact R.unitUnique h
  | recBot _ ent _ => exact fun {_} s => (E.empty (E.entails s ent)).elim
  | termEqOfBot _ _ ent ha _ => exact ⟨ha, fun {_} s => (E.empty (E.entails s ent)).elim⟩
  | recOr _ _ _ _ h _ ha hb e => exact ha.glue R hb e.2 h
  | recOrBetaLeft _ _ ent ht _ =>
    refine ⟨ht, ?_⟩
    intro ρ s
    have h := ht s
    rw [E.glueVal] at h ⊢
    exact R.glueLeft h (E.entails s ent)
  | recOrBetaRight _ _ ent ht _ =>
    refine ⟨ht, ?_⟩
    intro ρ s
    have h := ht s
    rw [E.glueVal] at h ⊢
    exact R.glueRight h (E.entails s ent)
  | idForm _ _ _ h ha hy =>
    refine ⟨h.1, ?_⟩
    intro ρ s
    rw [E.pathVal]
    exact R.pathSmall (h.2 s) (ha s) (hy s)
  | idRefl _ _ h ha =>
    intro ρ s
    rw [E.pathVal, E.reflVal]
    exact R.reflexive (h.2 s) (ha s)
  | @idElim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ha _ hB hd hy hp =>
    intro ρ s
    have p := hp s
    have base := hd s
    rw [E.pathVal] at p
    rw [E.pathSub, E.reflVal] at base
    rw [E.elimVal, E.pathSub]
    exact R.inductionPath (h.2 s) (ha s) (hB.motive s) base (hy s) p
  | @idBeta _ _ _ _ _ _ _ _ _ _ _ _ h ha _ hB hd =>
    suffices e : E.Same _ _ _ from ⟨hd.equal e.symm, e⟩
    intro ρ s
    have base := hd s
    rw [E.pathSub, E.reflVal] at base
    rw [E.elimVal, E.reflVal]
    exact R.computePath (h.2 s) (ha s) (hB.motive s) base
  | typeEqStep _ _ _ h _ e => exact ⟨h, e⟩
  | termEqStep _ _ _ _ _ e => exact e
  | typeSymm _ h =>
    refine ⟨⟨h.1.1, ?_⟩, Same.symm h.2⟩
    intro ρ s
    rw [← h.2 s]
    exact h.1.2 s
  | typeTrans _ _ h k => exact ⟨h.1, fun {_} s => (h.2 s).trans (k.2 s)⟩
  | termSymm _ h => exact ⟨Typed.equal h.1 h.2, Same.symm h.2⟩
  | termTrans _ _ h k => exact ⟨h.1, fun {_} s => (h.2 s).trans (k.2 s)⟩
  | codeCongr _ _ _ _ _ h _ e => exact ⟨h, e.2⟩
  | typeEqCodes _ h => exact ⟨h.1.member, h.2⟩
  | typeEqLift _ hk le h => exact ⟨⟨hk, fun {_} s => R.lift (h.1.2 s) le hk.2⟩, h.2⟩
  | piTypeCongr _ _ _ _ _ _ h _ e f =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.piVal, E.piVal, ← e.2 s]
    exact R.piExt fun _ hx => f.2 (E.extend s hx)
  | sigmaCongr _ _ _ _ _ _ h _ e f =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.sigmaVal, E.sigmaVal, ← e.2 s]
    exact R.sigmaExt fun _ hx => f.2 (E.extend s hx)
  | @familyTypeCongr _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB e =>
    refine ⟨⟨hB.1, ?_⟩, ?_⟩
    · intro ρ s
      rw [E.single]
      exact hB.2 (E.extend s (e.1 s))
    · intro ρ s
      rw [E.single, E.single, e.2 s]
  | shapeCongr _ _ _ h _ e =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.prodVal, E.prodVal]
    exact R.prodExt fun _ hx => e.2 (E.guard s hx)
  | reflCongr _ _ _ h _ e =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.reflVal, E.reflVal, e.2 s]
  | idElimCongr _ _ _ _ _ h _ ed ey ep =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.elimVal, E.elimVal, ed.2 s, ey.2 s, ep.2 s]
  | idCongr _ _ _ _ _ _ _ h _ e ea eb =>
    refine ⟨h, ?_⟩
    intro ρ s
    rw [E.pathVal, E.pathVal, e.2 s, ea.2 s, eb.2 s]
  | @restrictCongr _ _ _ _ _ φ ψ _ _ _ _ _ f g _ _ h _ e ea =>
    refine ⟨h, ?_⟩
    intro ρ s
    have both : E.holds ρ φ ↔ E.holds ρ ψ :=
      ⟨fun p => E.entails (E.face s p) f, fun q => E.entails (E.face s q) g⟩
    rw [E.restrictVal, E.restrictVal, e.2 s, propext both]
    exact R.restrictExt fun q => ea.2 (E.face (E.face s (both.mpr q)) q)
  | lamCongr _ _ _ hA hB e =>
    constructor
    · intro ρ s
      rw [E.lamVal, E.piVal]
      exact R.introPi (hA.2 s) (hB.family s) (Typed.body e.1 s)
    · intro ρ s
      rw [E.lamVal, E.lamVal]
      exact R.lamExt fun _ hx => e.2 (E.extend s hx)
  | pairCongr _ _ _ _ hp _ first second =>
    refine ⟨hp, ?_⟩
    intro ρ s
    rw [E.pairVal, E.pairVal, first.2 s, second.2 s]
  | fstCongr _ e =>
    constructor
    · intro ρ s
      have h := e.1 s
      rw [E.sigmaVal] at h
      rw [E.fstVal]
      exact R.first h
    · intro ρ s
      rw [E.fstVal, E.fstVal, e.2 s]
  | sndCongr _ _ _ e _ =>
    constructor
    · intro ρ s
      have h := e.1 s
      rw [E.sigmaVal] at h
      rw [E.sndVal, E.single, E.fstVal]
      exact R.second h
    · intro ρ s
      rw [E.sndVal, E.sndVal, e.2 s]
  | appCongrAt _ _ _ _ funEq argEq _ =>
    refine ⟨Typed.applyPi R funEq.1 argEq.1, ?_⟩
    intro ρ s
    rw [E.appVal, E.appVal, funEq.2 s, argEq.2 s]
  | @appCongr _ _ _ _ _ _ _ _ e ha =>
    refine ⟨Typed.applyPi R e.1 ha, ?_⟩
    intro ρ s
    rw [E.appVal, E.appVal, e.2 s]
  | @sigmaEta Γ A B p _ _ _ _ _ hA hB hp =>
    have eta : E.Same Γ (.pair (.fst p) (.snd p)) p := by
      intro ρ s
      have member := hp s
      rw [E.sigmaVal] at member
      rw [E.pairVal, E.fstVal, E.sndVal]
      exact C.sigma hA.1.2 hB.1.2 (hA.2 s) (hB.family s) member
    refine ⟨?_, eta⟩
    intro ρ s
    rw [eta s]
    exact hp s
  | @piEta Γ A B f g _ _ _ _ _ _ _ hA hB hf hg e =>
    refine ⟨hf, ?_⟩
    intro ρ s
    have u := hf s
    have v := hg s
    rw [E.piVal] at u v
    exact C.pi hA.1.2 hB.1.2 (hA.2 s) (hB.family s) u v
      (ProductComparison.applyTerm (E := E) (f := f) (g := g) e.2 s)
  | @shapeEta Γ J φ A f g _ _ _ _ _ hA hf hg e =>
    refine ⟨hf, ?_⟩
    intro ρ s
    have u := hf s
    have v := hg s
    rw [E.prodVal] at u v
    exact C.shape hA.1.2 ⟨E.shapeFamily ρ A, fun _ hx => hA.2 (E.guard s hx)⟩ u v
      (C.applyCube (f := f) (g := g) (J := J) (φ := φ) e.2 s)
  | shapeAppCongr sorted _ h e =>
    refine ⟨Typed.applyShape R sorted e.1 h, ?_⟩
    intro ρ s
    rw [E.atVal, E.atVal, e.2 s]
  | @shapeAppCongrAt _ _ _ A _ _ _ left right _ _ _ hleft hright eq _ _ hf _ =>
    refine ⟨hf.applyShape R left hleft, ?_⟩
    intro ρ s
    exact (C.shapeAppAt (A := A) left right hleft hright eq s).1
  | forgetCongr _ _ _ _ _ e =>
    constructor
    · intro ρ s
      have h := e.1 s
      rw [E.restrictVal] at h
      rw [E.coerceVal]
      exact (R.restrictMem.mp h).1
    · intro ρ s
      rw [E.coerceVal, E.coerceVal, e.2 s]
  | forgetIntro _ _ _ _ _ _ _ ht =>
    constructor
    · intro ρ s
      rw [E.coerceVal]
      exact ht s
    · intro ρ _
      rw [E.coerceVal]
  | restrictExt _ _ _ _ _ _ _ ht _ e =>
    refine ⟨ht, ?_⟩
    intro ρ s
    have h := e.2 s
    rw [E.coerceVal, E.coerceVal] at h
    exact h
  | castCongr _ _ h e =>
    constructor
    · intro ρ s
      rw [E.coerceVal]
      exact Typed.convert e.1 h.2 s
    · intro ρ s
      rw [E.coerceVal, E.coerceVal, e.2 s]
  | termCover _ _ _ _ h ha _ f g =>
    refine ⟨ha, ?_⟩
    intro ρ s
    exact (E.cover (E.entails s h)).elim (fun p => f.2 (E.face s p)) (fun q => g.2 (E.face s q))
  | subConv _ e =>
    refine ⟨rfl, ?_⟩
    intro ρ s x hx
    rw [← e.2 s]
    exact hx
  | transport _ _ _ ha e => exact ha.convert e.2
  | restrictIntroEq _ _ _ _ ht e => exact ht.restrict R e.2
  | recOrEq _ _ _ _ h _ ha hb e => exact ha.glue R hb e.2 h

end Semantics.Initial.Evaluation
