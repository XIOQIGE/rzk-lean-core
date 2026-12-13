import Semantics.Fundamental
import Semantics.Soundness

/-!
# Integration with the partial interpretation

A presentation realizes traces of values by actual types, sections and
maps. The induction is independent of this representation. In particular,
the presentation never receives a derivation or a validity hypothesis.
-/

namespace Semantics.Initial

open RzkCore

variable {L : UniverseLimits} {D : Operations} {M : CCTTWithShapes}
  {I : PartialInterpretation M L} {E : Evaluation D L}

/-- Structural scope, independently of semantic assignments. -/
def InRange (Γ : Context) (t : Expr) : Prop := t.checkScope Γ.cubes Γ.types.length = true

private def Bounds : Judgment → Prop
  | .isContext _ => True
  | .isType Γ A _ => InRange Γ A
  | .hasType Γ a A => InRange Γ a ∧ InRange Γ A
  | .convType Γ A B | .typeEq Γ A B _ => InRange Γ A ∧ InRange Γ B
  | .convTerm Γ a b A | .termEq Γ a b A => InRange Γ a ∧ InRange Γ b ∧ InRange Γ A
  | .subType Γ A B c => InRange Γ A ∧ InRange Γ B ∧ InRange Γ c

private theorem lookupScope {Ξ : CubeCtx} {Γ : TyCtx} {i : Nat} {A : Expr}
    (hs : TyCtx.checkScope Ξ Γ = true) (h : Γ[i]? = some (.id, A)) :
    (A.renameTerm (· + (i + 1))).checkScope Ξ Γ.length = true := by
  induction Γ generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    simp only [TyCtx.checkScope, Bool.and_eq_true] at hs
    cases i with
    | zero =>
      have e : x = (.id, A) := Option.some.inj h
      subst x
      exact Expr.checkScope_renameTerm (fun {_} hi => Nat.succ_lt_succ hi) hs.2
    | succ i =>
      have older := Expr.checkScope_renameTerm (ρ := Nat.succ) (fun {_} hi => Nat.succ_lt_succ hi)
        (ih hs.1 (i := i) h)
      rw [Expr.renameTerm_comp] at older
      exact older

private theorem bounds {j : Judgment} (d : Derivable L j) : Bounds j := by
  induction d <;> simp only [Bounds, InRange, Expr.checkScope, Bool.and_eq_true,
    Context.withTerm, Context.withPath, Context.withFace, Context.withCubeGuard,
    Context.substCube, List.length_cons, List.length_map, and_self, true_and, and_true,
    decide_eq_true_eq, Nat.zero_lt_succ] at *
  all_goals try assumption
  all_goals try solve | grind only

  case typeForm h _ | universeMember h _ =>
    obtain ⟨_, p, _⟩ := h
    exact p.checkScope
  case var hc get _ =>
    exact ⟨(List.getElem?_eq_some_iff.mp get).choose,
      lookupScope (Bool.and_eq_true_iff.mp (CheckedContext.checkScope hc)).2 get⟩
  case piApp ha hf =>
    exact ⟨⟨hf.1, ha.1⟩, Expr.checkScope_substTerm (TermSubst.single_scoped ha.1) hf.2.2⟩
  case piBeta hA hB hf ha =>
    have s := TermSubst.single_scoped ha.1
    exact ⟨⟨⟨hA, hf.1⟩, ha.1⟩, Expr.checkScope_substTerm s hf.1, Expr.checkScope_substTerm s hB⟩
  case sigmaSnd hp =>
    refine ⟨hp.1, Expr.checkScope_substTerm (TermSubst.single_scoped ?_) hp.2.2⟩
    exact hp.1
  case familyCongr hs a b _ _ _ _ _ | familyTypeCongr hs a b _ _ _ =>
    exact ⟨Expr.checkScope_substTerm (TermSubst.single_scoped a) hs,
      Expr.checkScope_substTerm (TermSubst.single_scoped b) hs⟩
  case shapeForm h _ hA => exact ⟨h.guardScope, hA⟩
  case shapeLam h _ _ hA hf => exact ⟨⟨h.guardScope, hf.1⟩, h.guardScope, hA⟩
  case shapeApp sorted _ _ hf =>
    exact ⟨⟨hf.1, by rw [inferCubeType_complete sorted]; rfl⟩,
      Expr.checkScope_substCube (.single sorted) hf.2.2⟩
  case shapeBeta sorted _ h _ _ _ hA hf =>
    exact ⟨⟨⟨h.guardScope, hf.1⟩, by rw [inferCubeType_complete sorted]; rfl⟩,
      Expr.checkScope_substCube (.single sorted) hf.1, Expr.checkScope_substCube (.single sorted) hA⟩
  case restrictForm h hA ha => exact ⟨⟨hA, h.checkedContext.faceScope⟩, ha.1⟩
  case recOr a b _ _ hA ha hb _ | recOrEq a b _ _ hA ha hb _ =>
    exact ⟨⟨⟨⟨a.checkedContext.faceScope, ha.1⟩, b.checkedContext.faceScope⟩, hb.1⟩, hA⟩
  case idElim hA ha _ hB hd hy hp =>
    refine ⟨⟨⟨⟨⟨⟨hA, ha.1⟩, hB⟩, hd.1⟩, hy.1⟩, hp.1⟩, Expr.checkScope_substTerm ?_ hB⟩
    intro i hi
    match i with
    | 0 => exact hp.1
    | 1 => exact hy.1
    | i + 2 => exact decide_eq_true (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))
  case shapeAppCongr sorted _ _ e =>
    exact ⟨⟨e.1, by rw [inferCubeType_complete sorted]; rfl⟩,
      ⟨e.2.1, by rw [inferCubeType_complete sorted]; rfl⟩,
      Expr.checkScope_substCube (.single sorted) e.2.2.2⟩
  case shapeAppCongrAt left right _ _ _ _ _ _ _ _ _ hf =>
    exact ⟨⟨hf.1, by rw [inferCubeType_complete left]; rfl⟩,
      ⟨hf.1, by rw [inferCubeType_complete right]; rfl⟩,
      Expr.checkScope_substCube (.single left) hf.2.2⟩
  case appCongr ha e =>
    exact ⟨⟨e.1, ha.1⟩, ⟨e.2.1, ha.1⟩, Expr.checkScope_substTerm (TermSubst.single_scoped ha.1) e.2.2.2⟩

namespace Evaluation

abbrev Trace (E : Evaluation D L) (Γ : Context) := {ρ // E.sat Γ ρ} → D.V

def trace (E : Evaluation D L) (Γ : Context) (e : Expr) : E.Trace Γ :=
  fun ρ => E.val ρ.val e

theorem Same.trace_eq {Γ a b} (h : E.Same Γ a b) : E.trace Γ a = E.trace Γ b :=
  funext fun ρ => h ρ.property

end Evaluation

/-- Realization in the fixed model. Types factor through traces. Membership
is representable by a section, at codes by the specified classifier. The
read and other equations concern existing model values. In particular
a value cannot override the section obtained by actual variable lookup.
Inclusions must act by the identity on values, including for forgetting. -/
structure Presentation (I : PartialInterpretation M L) (E : Evaluation D L) where
  ctx : Context → InterpretedContext M.toSplitComprehensionCat
  depth (Γ : Context) : (ctx Γ).2.depth = Γ.types.length
  context (Γ : Context) : Γ.checkScope = true → I.interpCtx Γ = some (ctx Γ)
  ty (Γ : Context) : E.Trace Γ → M.Ty (ctx Γ).1
  value (Γ : Context) : E.Trace Γ → I.values.Value (ctx Γ).1
  types (Γ : Context) (A : Expr) : I.interpType Γ (ctx Γ) A = some (ty Γ (E.trace Γ A))
  realize {Γ} (t A : E.Trace Γ) : (∀ ρ, D.mem (t ρ) (A ρ)) →
    ∃ a : Section M.toSplitComprehensionCat (ty Γ A), I.values.encode a = value Γ t
  classifier (Γ : Context) (i : Fin L.height) :
    ty Γ (fun _ => D.univ i.val) = I.universes.universes.stack.univCode i
  decode {Γ} (i : Fin L.height) (A : E.Trace Γ)
      (c : I.universes.universes.Code (ctx Γ).1 i) :
    I.values.encode c = value Γ A → I.universes.decode i c = ty Γ A
  read (Γ : Context) (i : Nat) : i < Γ.types.length →
    I.values.read (ctx Γ).2 i = some (value Γ (E.trace Γ (.var i)))
  other {Γ} {A : M.Ty (ctx Γ).1} (t : Expr) (a : Section M.toSplitComprehensionCat A) :
    (∀ i, t ≠ .var i) → I.values.encode a = value Γ (E.trace Γ t) →
    I.interpOtherTerm Γ (ctx Γ) A t = some a
  inclusion {Γ} (A B : E.Trace Γ) : (∀ ρ x, D.mem x (A ρ) → D.mem x (B ρ)) →
    M.TyHom (ty Γ A) (ty Γ B)
  preserve {Γ} (A B : E.Trace Γ) (h : ∀ ρ x, D.mem x (A ρ) → D.mem x (B ρ))
      (a : Section M.toSplitComprehensionCat (ty Γ A)) :
    I.values.encode (I.comprehension.mapSection (inclusion A B h) a) = I.values.encode a
  coercion (Γ : Context) (A B : Expr) (h : ∀ ρ x, D.mem x (E.trace Γ A ρ) →
      D.mem x (E.trace Γ B ρ)) :
    I.interpCoercion Γ (ctx Γ) (ty Γ (E.trace Γ A)) (ty Γ (E.trace Γ B)) (.lam A (.var 0)) =
      some (inclusion (E.trace Γ A) (E.trace Γ B) h)

namespace Presentation

variable (P : Presentation I E) {Γ : Context} {A a b : Expr}

private theorem ready (h : CheckedContext L Γ) : I.ContextReady Γ (P.ctx Γ) :=
  ⟨P.context Γ h.checkScope, h, P.depth Γ⟩

private theorem small {l : Level} (h : E.Formed Γ A l) :
    ∃ i : Fin L.height, i.val = l.eval L.valuation ∧
      I.universes.Small i (P.ty Γ (E.trace Γ A)) := by
  let i : Fin L.height := ⟨_, h.1.2⟩
  have code := P.realize (E.trace Γ A) (fun _ => D.univ i.val) (fun ρ => h.2 ρ.property)
  rw [P.classifier] at code
  obtain ⟨c, hc⟩ := code
  refine ⟨i, rfl, ?_⟩
  rw [← P.decode i _ c hc]
  exact I.universes.decodeSmall i c

private theorem denotes {T : M.Ty (P.ctx Γ).1} {t : Expr}
    {s : Section M.toSplitComprehensionCat T}
    (ht : InRange Γ t) (hs : I.values.encode s = P.value Γ (E.trace Γ t)) :
    I.TermDenotes Γ (P.ctx Γ) T t s := by
  cases t
  case var i =>
    rw [PartialInterpretation.TermDenotes, P.read Γ i (of_decide_eq_true ht), hs]
  all_goals exact P.other _ s (by intro i e; cases e) hs

include P in
private theorem comparison (hc : CheckedContext L Γ) (h : E.Typed Γ a A)
    (e : E.Same Γ a b) (ha : InRange Γ a) (hb : InRange Γ b) :
    I.Valid (.convTerm Γ a b A) := by
  obtain ⟨s, hs⟩ := P.realize (E.trace Γ a) (E.trace Γ A) (fun ρ => h ρ.property)
  exact ⟨_, P.ready hc, _, P.types Γ A, s, P.denotes ha hs,
    P.denotes hb (hs.trans (congrArg (P.value Γ) e.trace_eq))⟩

/-- Soundness of exactly the rules enumerated by the fundamental lemma.
The same valuation, stack, interpretation and evaluation are used throughout. -/
theorem sound (P : Presentation I E) (R : D.Laws L.height) (C : ProductComparison E) : IsSoundModel I := by
  intro j d
  have h := E.fundamental R C d
  have hc := d.checkedContext
  have range := bounds d
  cases j <;> dsimp only [Evaluation.Checks, Bounds, Judgment.context] at h hc range
  case isContext => exact ⟨_, P.ready hc⟩
  case isType Γ A l => exact ⟨_, P.ready hc, _, P.types Γ A, h.1.1, P.small h⟩
  case hasType Γ a A =>
    obtain ⟨s, hs⟩ := P.realize (E.trace Γ a) (E.trace Γ A) (fun ρ => h ρ.property)
    exact ⟨_, P.ready hc, _, P.types Γ A, s, P.denotes range.1 hs⟩
  case convType Γ A B =>
    have b := P.types Γ B
    rw [← h.trace_eq] at b
    exact ⟨_, P.ready hc, _, P.types Γ A, b⟩
  case typeEq Γ A B l =>
    have b := P.types Γ B
    rw [← Evaluation.Same.trace_eq h.2] at b
    exact ⟨_, P.ready hc, _, P.types Γ A, b, h.1.1.1, P.small h.1⟩
  case convTerm | termEq => exact P.comparison hc h.1 h.2 range.1 range.2.1
  case subType Γ A B c =>
    obtain ⟨rfl, inc⟩ := h
    exact ⟨_, P.ready hc, _, _, P.types Γ A, P.types Γ B, _,
      P.coercion Γ A B fun ρ _ hx => inc ρ.property hx⟩

/-- Extra data for comparing a syntactic substitution with a *particular*
model arrow. Both equations range over scoped expressions.
Term transport will follow from naturality of section values. -/
structure Change (P : Presentation I E) (Δ Γ : Context) (σ : Expr → Expr) where
  map : M.Subst (P.ctx Δ).1 (P.ctx Γ).1
  types (A : Expr) : InRange Γ A →
    M.reindexTy map (P.ty Γ (E.trace Γ A)) = P.ty Δ (E.trace Δ (σ A))
  values (t : Expr) : InRange Γ t →
    I.values.pull map (P.value Γ (E.trace Γ t)) = P.value Δ (E.trace Δ (σ t))

/-- Both expressions denote the same section, and their substitutions
denote the pullback of that section. -/
def Pulled {Δ : Context} {σ : Expr → Expr} (f : P.Change Δ Γ σ) (a b A : Expr) : Prop :=
    ∃ scope : InRange Γ A, ∃ s : Section M.toSplitComprehensionCat (P.ty Γ (E.trace Γ A)),
      I.TermDenotes Γ (P.ctx Γ) _ a s ∧ I.TermDenotes Γ (P.ctx Γ) _ b s ∧
      let t := (I.comprehension.reindex f.map s).transport (f.types A scope)
      I.TermDenotes Δ (P.ctx Δ) _ (σ a) t ∧ I.TermDenotes Δ (P.ctx Δ) _ (σ b) t

private theorem transport {Δ : Context} {σ : Expr → Expr} (f : P.Change Δ Γ σ)
    (h : E.Typed Γ a A ∧ E.Same Γ a b)
    (hs : InRange Γ a ∧ InRange Γ b ∧ InRange Γ A)
    (hd : InRange Δ (σ a) ∧ InRange Δ (σ b) ∧ InRange Δ (σ A)) :
    P.Pulled f a b A := by
  obtain ⟨s, ha⟩ := P.realize (E.trace Γ a) (E.trace Γ A) (fun ρ => h.1 ρ.property)
  have hb := ha.trans (congrArg (P.value Γ) (Evaluation.Same.trace_eq h.2))
  refine ⟨hs.2.2, s, P.denotes hs.1 ha, P.denotes hs.2.1 hb, P.denotes hd.1 ?_, P.denotes hd.2.1 ?_⟩
  · rw [encode_transport, I.values.natural, ha, f.values a hs.1]
  · rw [encode_transport, I.values.natural, hb, f.values b hs.2.1]
where
  encode_transport {X} {U V : M.Ty X} (e : U = V) (s : Section M.toSplitComprehensionCat U) :
      I.values.encode (s.transport e) = I.values.encode s := by cases e; rfl

/-- Ordinary substitution, including under a restriction boundary. -/
theorem pullTerm {Δ τ} (f : P.Change (Γ.retype Δ) Γ (Expr.substTerm Γ.cubes τ))
    (R : D.Laws L.height) (C : ProductComparison E) (d : Derivable L (.convTerm Γ a b A))
    (h : CheckedTermSubst L Γ Δ τ) : P.Pulled f a b A :=
  P.transport f (E.fundamental R C d) (bounds d) (bounds (d.substTerm h))

/-- Cube substitution changes the face as well as its section. -/
theorem pullCube {Ξ} {σ : CubeSubst Ξ Γ.cubes}
    (f : P.Change (Γ.substCube σ) Γ (Expr.substCube σ))
    (R : D.Laws L.height) (C : ProductComparison E) (d : Derivable L (.convTerm Γ a b A)) :
    P.Pulled f a b A :=
  P.transport f (E.fundamental R C d) (bounds d) (bounds (d.substCube σ))

include P in
theorem substTerm (R : D.Laws L.height) (C : ProductComparison E) {j : Judgment} (d : Derivable L j)
    {Δ τ} (h : CheckedTermSubst L j.context Δ τ) : I.Valid (j.substTerm Δ τ) :=
  P.sound R C (d.substTerm h)

include P in
theorem substCube (R : D.Laws L.height) (C : ProductComparison E) {j : Judgment} (d : Derivable L j)
    {Ξ} (σ : CubeSubst Ξ j.context.cubes) :
    I.Valid (j.reindexCube (.substitution σ d.checkedContext.topeScope)) :=
  P.sound R C (d.substCube σ)

/-- Typed comparison, including η, identifies the actual reindexed
section after changing the ordinary telescope. -/
theorem pullTermEq {Δ τ} (f : P.Change (Γ.retype Δ) Γ (Expr.substTerm Γ.cubes τ))
    (R : D.Laws L.height) (C : ProductComparison E) (d : Derivable L (.termEq Γ a b A))
    (h : CheckedTermSubst L Γ Δ τ) : P.Pulled f a b A :=
  P.transport f (E.fundamental R C d) (bounds d) (bounds (d.substTerm h))

/-- Typed comparison also identifies the actual section after cube
substitution, including specialization of a guard. -/
theorem pullCubeEq {Ξ} {σ : CubeSubst Ξ Γ.cubes}
    (f : P.Change (Γ.substCube σ) Γ (Expr.substCube σ))
    (R : D.Laws L.height) (C : ProductComparison E) (d : Derivable L (.termEq Γ a b A)) :
    P.Pulled f a b A :=
  P.transport f (E.fundamental R C d) (bounds d) (bounds (d.substCube σ))

/-- The interpreted forgetful map applied to the actual restricted section
is the interpreted boundary on an entailed face. This also identifies the
section chosen by the explicit coercion with that map's action. -/
theorem boundary (P : Presentation I E) (R : D.Laws L.height) (C : ProductComparison E) {φ : Tope} {l : Level}
    (hA : Derivable L (.isType Γ A l))
    (ha : Derivable L (.hasType (Γ.withFace φ) a A))
    (hb : Derivable L (.hasType Γ b (.restrict A φ a)))
    (ent : TopeEntails Γ.cubes Γ.topes φ) :
    let T := Expr.restrict A φ a
    let c := Expr.lam T (.var 0)
    ∃ (m : M.TyHom (P.ty Γ (E.trace Γ T)) (P.ty Γ (E.trace Γ A)))
      (s : Section M.toSplitComprehensionCat (P.ty Γ (E.trace Γ T))),
      I.interpCoercion Γ (P.ctx Γ) _ _ c = some m ∧ I.TermDenotes Γ (P.ctx Γ) _ b s ∧
      I.TermDenotes Γ (P.ctx Γ) _ (.coerce c A b) (I.comprehension.mapSection m s) ∧
      I.TermDenotes Γ (P.ctx Γ) _ a (I.comprehension.mapSection m s) := by
  let T := Expr.restrict A φ a
  let c := Expr.lam T (.var 0)
  have inc : ∀ ρ x, D.mem x (E.trace Γ T ρ) → D.mem x (E.trace Γ A ρ) := by
    intro ρ x hx
    unfold Evaluation.trace T at hx
    rw [E.restrictVal] at hx
    exact (R.restrictMem.mp hx).1
  have typed : E.Typed Γ b T := E.fundamental R C hb
  obtain ⟨s, hs⟩ := P.realize (E.trace Γ b) (E.trace Γ T) (fun ρ => typed ρ.property)
  have d := Derivable.restrictBoundary hA ha hb ent
  have e : E.Typed Γ (.coerce c A b) A ∧ E.Same Γ (.coerce c A b) a := E.fundamental R C d
  have eq : E.trace Γ b = E.trace Γ (.coerce c A b) := funext fun ρ => (E.coerceVal ρ.val T A b).symm
  have mapped := (P.preserve _ _ inc s).trans (hs.trans (congrArg (P.value Γ) eq))
  have range : InRange Γ (.coerce c A b) ∧ InRange Γ a ∧ InRange Γ A := bounds d
  exact ⟨_, s, P.coercion Γ T A inc, P.denotes (bounds hb).1 hs, P.denotes range.1 mapped,
    P.denotes range.2.1 (mapped.trans (congrArg (P.value Γ) (Evaluation.Same.trace_eq e.2)))⟩

end Presentation

end Semantics.Initial
