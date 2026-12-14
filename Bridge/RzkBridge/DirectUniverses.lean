import RzkBridge.CumulativeValues
import Semantics.DependentValidity

/-!
# Ordinary universe telescopes by direct evaluation

Read the annotation of a code variable from the raw telescope, then
decode its actual semantic lookup. No operation assigns a section to
an arbitrary function on environments. The horizontal base is a
parameter throughout.
-/

open CategoryTheory Semantics RzkCore
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.Direct

universe u
noncomputable section

variable {μ : Cardinal.{u}} {L : UniverseLimits} (H : OrdinalHierarchy μ L.height)
  {B D : BisimplicialSet.{u}} {Γ : TyCtx} {k : ℕ} {l j : Level}

abbrev Tel (μ : Cardinal.{u}) := InterpretedContext (ordinalSplit μ)

def index (L : UniverseLimits) (l : Level) (h : L.Allows l) : Fin L.height :=
  ⟨l.eval L.valuation, h.2⟩

/-- A slot at a universe type, with the exact section read at that index. -/
structure Slot (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (G : Tel μ) (k : ℕ) (l : Level) where
  allowed : L.Allows l
  code : H.Code G.1 (index L l allowed)
  lookup : G.2.lookup (ordinalComprehension μ) k = some ⟨_, code⟩

def Slots (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (Γ : TyCtx) (G : Tel μ) : Prop :=
  ∀ {k l}, Γ[k]? = some (.id, Expr.univ l) → Nonempty (Slot L H G k l)

def codeAt (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (G : Tel μ) (k : ℕ) (l : Level) (h : L.Allows l) :
    Option (H.Code G.1 (index L l h)) := by
  classical
  exact (G.2.lookup (ordinalComprehension μ) k).bind fun t =>
    if e : t.1 = (H.family (index L l h)).U G.1 then some (t.2.transport e) else none

def evalType (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (Γ : TyCtx) (G : Tel μ) : Expr → Option (RealizedTable μ μ G.1)
  | .univ l => by
    classical
    exact if h : L.Allows l then some ((H.family (index L l h)).U G.1) else none
  | .var k => by
    classical
    exact match Γ[k]? with
    | some (.id, .univ l) =>
      if h : L.Allows l then (codeAt L H G k l h).map (H.decode _) else none
    | _ => none
  | _ => none

def evalTel (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (B : BisimplicialSet.{u}) : TyCtx → Option (Tel μ)
  | [] => some ⟨B, .base (M := ordinalSplit μ) B⟩
  | (.id, A) :: Γ => (evalTel L H B Γ).bind fun G =>
    (evalType L H Γ G A).map (fun T => G.extend T)
  | _ => none

variable {H} {G : Tel μ}

theorem eval_univ (h : L.Allows l) :
    evalType L H Γ G (.univ l) = some ((H.family (index L l h)).U G.1) := by
  simp only [evalType, dite_eq_left h]

theorem Slot.eval (s : Slot L H G k l) (hk : Γ[k]? = some (.id, .univ l)) :
    evalType L H Γ G (.var k) = some (H.decode _ s.code) := by
  simp only [evalType, hk, dite_eq_left s.allowed, codeAt, s.lookup, Option.bind_some]
  rfl

private theorem pack {A T : RealizedTable μ μ B} (e : A = T) (z : Section (ordinalSplit μ) A) :
    (⟨A, z⟩ : InterpretedTerm (ordinalSplit μ) B) = ⟨T, z.transport e⟩ := by cases e; rfl

def Slot.weaken (s : Slot L H G k l) (T : RealizedTable μ μ G.1) :
    Slot L H (G.extend T) (k+1) l where
  allowed := s.allowed
  code := H.subst T.display.proj s.code
  lookup := by
    change (G.2.lookup (ordinalComprehension μ) k).map _ = _
    rw [s.lookup, Option.map_some]
    exact congrArg some (pack ((H.family _).stable T.display.proj)
      ((ordinalComprehension μ).reindex T.display.proj s.code))

theorem Slot.eval_weaken (s : Slot L H G k l) {A : Expr} (T : RealizedTable μ μ G.1)
    (hk : Γ[k]? = some (.id, .univ l)) :
    evalType L H ((.id, A) :: Γ) (G.extend T) (.var (k+1)) =
      some ((H.decode _ s.code).reindex T.display.proj) := by
  rw [(s.weaken T).eval (by exact hk)]
  exact congrArg some (H.decode_subst T.display.proj s.code)

theorem Slots.extend (s : Slots L H Γ G) {A : Expr} {T : RealizedTable μ μ G.1}
    (ht : evalType L H Γ G A = some T) :
    Slots L H ((.id, A) :: Γ) (G.extend T) := by
  intro k l hk
  cases k with
  | succ i =>
    obtain ⟨a⟩ := s (k := i) hk
    exact ⟨a.weaken T⟩
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain rfl := hk.2
    by_cases h : L.Allows l
    · rw [eval_univ h] at ht
      have e := Option.some.inj ht
      subst T
      let U := (H.family (index L l h)).U G.1
      let a := (ordinalComprehension μ).generic U
      exact ⟨h, a.transport ((H.family (index L l h)).stable U.display.proj),
        congrArg some (pack _ a)⟩
    · simp only [evalType, dite_eq_right h, reduceCtorEq] at ht

theorem Slots.form (s : Slots L H Γ G) {A : Expr} (h : UniverseType L Γ A l) :
    ∃ (hl : L.Allows l) (a : H.Code G.1 (index L l hl)),
      evalType L H Γ G A = some (H.decode _ a) := by
  obtain ⟨k, p, bound, hl, le⟩ := h
  refine ⟨hl, ?_⟩
  cases p with
  | univ m =>
    have hm : L.Allows m := ⟨bound.1, Nat.lt_of_succ_lt bound.2⟩
    have lt : index L m hm < index L l hl := le
    exact ⟨H.lower lt _, by rw [H.decode_lower, eval_univ hm]⟩
  | var hv =>
    obtain ⟨v⟩ := s hv
    have inc : index L _ v.allowed ≤ index L l hl := le
    exact ⟨H.lift inc v.code, by rw [H.decode_lift, v.eval hv]⟩

/-- The weakened raw type of a variable, accounting for its own binder. -/
def annotation (A : Expr) (k : ℕ) := A.renameTerm (fun j => j + (k+1))

theorem Slots.weaken (s : Slots L H Γ G) {A C : Expr} (T : RealizedTable μ μ G.1)
    {X : RealizedTable μ μ G.1} (p : UniverseType L Γ A l)
    (e : evalType L H Γ G A = some X) :
    UniverseType L ((.id, C) :: Γ) (A.renameTerm Nat.succ) l ∧
    evalType L H ((.id, C) :: Γ) (G.extend T) (A.renameTerm Nat.succ) =
      some (X.reindex T.display.proj) := by
  obtain ⟨m, pm, hm, hl, le⟩ := p
  cases pm with
  | univ j =>
    have hj : L.Allows j := ⟨hm.1, Nat.lt_of_succ_lt hm.2⟩
    have ex := Option.some.inj ((eval_univ hj).symm.trans e)
    subst X
    refine ⟨⟨_, .univ j, hm, hl, le⟩, ?_⟩
    exact (eval_univ hj).trans (congrArg some ((H.family _).stable T.display.proj).symm)
  | @var i _ h =>
    obtain ⟨v⟩ := s h
    have ex := Option.some.inj ((v.eval h).symm.trans e)
    subst X
    exact ⟨⟨_, .var (i := i+1) h, hm, hl, le⟩, v.eval_weaken T h⟩

private theorem annotation_succ {A : Expr} (k : ℕ)
    (h : UniverseType L Γ (annotation A k) l) :
    (annotation A k).renameTerm Nat.succ = annotation A (k+1) := by
  obtain ⟨_, p, _⟩ := h
  cases A <;> simp only [annotation, Expr.renameTerm] at p ⊢ <;> first | rfl | cases p

def Variables (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (Γ : TyCtx) (G : Tel μ) : Prop :=
  ∀ {k A}, Γ[k]? = some (.id, A) →
    ∃ (l : Level) (X : RealizedTable μ μ G.1) (a : Section (ordinalSplit μ) X),
      UniverseType L Γ (annotation A k) l ∧
      evalType L H Γ G (annotation A k) = some X ∧
      G.2.lookup (ordinalComprehension μ) k = some ⟨X, a⟩

theorem Variables.extend (v : Variables L H Γ G) (s : Slots L H Γ G)
    {A : Expr} {T : RealizedTable μ μ G.1}
    (p : UniverseType L Γ A l) (ht : evalType L H Γ G A = some T) :
    Variables L H ((.id, A) :: Γ) (G.extend T) := by
  intro k C hk
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain rfl := hk.2
    have w := s.weaken (C := A) T p ht
    exact ⟨l, _, (ordinalComprehension μ).generic T, w.1, w.2, rfl⟩
  | succ k =>
    obtain ⟨m, X, a, f, e, r⟩ := v (k := k) hk
    have w := s.weaken (C := A) T f e
    rw [annotation_succ k f] at w
    refine ⟨m, _, (ordinalComprehension μ).reindex T.display.proj a, w.1, w.2, ?_⟩
    change (G.2.lookup (ordinalComprehension μ) k).map _ = _
    rw [r, Option.map_some]
    rfl

theorem eval_checked (B : BisimplicialSet.{u}) (h : CheckedTelescope L Γ) :
    ∃ G, evalTel L H B Γ = some G ∧ G.2.depth = Γ.length ∧ Slots L H Γ G ∧ Variables L H Γ G := by
  induction h with
  | nil =>
    refine ⟨_, rfl, rfl, ?_, ?_⟩ <;> intro k l hk <;> simp at hk
  | cons _ ht ih =>
    obtain ⟨G, hG, d, s, v⟩ := ih
    obtain ⟨hl, a, ha⟩ := s.form ht
    refine ⟨G.extend (H.decode _ a), ?_, congrArg Nat.succ d, s.extend ha, v.extend s ht ha⟩
    simp only [evalTel, hG, Option.bind_some, ha, Option.map_some]

variable (H)

/-- Read back a selected type as a code at the requested semantic universe.
If the base is empty, the index need not be unique but the section is. -/
def asCode (X T : RealizedTable μ μ B) : Option (Section (ordinalSplit μ) T) := by
  classical
  exact if h : ∃ i, (H.family i).U B = T ∧ X.Small (H.size i) then
    some ((H.name _ X h.choose_spec.2).transport h.choose_spec.1)
  else none

private theorem name_eq {i j : Fin L.height} (a : H.Code B j)
    (e : (H.family i).U B = (H.family j).U B)
    (s : (H.decode j a).Small (H.size i)) :
    (H.name i _ s).transport e = a := by
  by_cases h : ∃ (m n : Degree), Nonempty ((B.obj m).obj n)
  · obtain ⟨m, n, ⟨x⟩⟩ := h
    have hij := H.level_eq x e
    subst i
    exact H.decode_injective j (H.decode_name _ s)
  · apply Subtype.ext
    ext m n x
    exact (h ⟨m, n, ⟨x⟩⟩).elim

theorem asCode_decode {i : Fin L.height} (a : H.Code B i) :
    asCode H (H.decode i a) ((H.family i).U B) = some a := by
  have h : ∃ j, (H.family j).U B = (H.family i).U B ∧ (H.decode i a).Small (H.size j) :=
    ⟨i, rfl, ordinalDecode_small (H.le i) _⟩
  unfold asCode
  rw [dite_eq_left h]
  exact congrArg some (name_eq H a h.choose_spec.1 h.choose_spec.2)

/-- The initial universe fragment has no shape or restriction constructors.
Use just the empty prescription, imposing no constraint on any type.
Typed horizontal boundaries are interpreted separately. -/
def ordinary (μ : Cardinal.{u}) : CCTTWithShapes.{u+1,u,u} where
  toSplitComprehensionCat := ordinalSplit μ
  Shape _ := PUnit
  Restrict A _ := A
  restrictForget A _ := (ordinalSplit μ).idTyHom A
  reindexShape _ _ := PUnit.unit
  reindexRestrict _ _ _ := rfl

/-- A single raw partial interpretation at a specified horizontal base
for each cube and face context. Variables always take the lookup path. -/
def initial (L : UniverseLimits) (H : OrdinalHierarchy μ L.height)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) :
    PartialInterpretation (ordinary μ) L where
  comprehension := ordinalComprehension μ
  universes := H.decoded _ rfl
  values := H.cumulativeValues
  interpCtx ctx := evalTel L H (base ctx.cubes ctx.topes) ctx.types
  interpType ctx G := evalType L H ctx.types G
  interpOtherTerm ctx G T e := (evalType L H ctx.types G e).bind (fun X => asCode H X T)
  interpCoercion _ _ _ _ _ := none

variable {H} {ctx : Context} {base : CubeCtx → TopeCtx → BisimplicialSet.{u}}

theorem Slots.member (s : Slots L H ctx.types G) {A : Expr} (h : UniverseType L ctx.types A l) :
    ∃ (hl : L.Allows l) (a : H.Code G.1 (index L l hl)),
      evalType L H ctx.types G A = some (H.decode _ a) ∧
      (initial L H base).TermDenotes ctx G ((H.family (index L l hl)).U G.1) A a := by
  obtain ⟨k, p, bound, hl, le⟩ := h
  refine ⟨hl, ?_⟩
  cases p with
  | univ m =>
    have hm : L.Allows m := ⟨bound.1, Nat.lt_of_succ_lt bound.2⟩
    have lt : index L m hm < index L l hl := le
    let a := H.lower lt G.1
    have he : evalType L H ctx.types G (.univ m) = some (H.decode _ a) := by
      rw [eval_univ hm, show H.decode _ a = _ from H.decode_lower lt G.1]
    refine ⟨a, he, ?_⟩
    change (evalType L H ctx.types G (.univ m)).bind (fun X =>
      asCode H X ((H.family (index L l hl)).U G.1)) = some a
    rw [he, Option.bind_some, asCode_decode]
  | @var i _ hv =>
    obtain ⟨v⟩ := s hv
    have inc : index L _ v.allowed ≤ index L l hl := le
    refine ⟨H.lift inc v.code, by rw [H.decode_lift, v.eval hv], ?_⟩
    change H.cumulativeValues.read G.2 i = some (H.cumulativeValues.encode (H.lift inc v.code))
    rw [SectionValues.read, v.lookup, Option.map_some, H.encode_lift]

/-- The initial rules, retaining the expression and the actual limits.
The supported judgment can be used independently of a particular model. -/
inductive Initial (L : UniverseLimits) (ctx : Context) : Judgment → Prop where
  | context : Initial L ctx (.isContext ctx)
  | form {A l} : UniverseType L ctx.types A l → Initial L ctx (.isType ctx A l)
  | member {A l} : UniverseType L ctx.types A l → Initial L ctx (.hasType ctx A (.univ l))
  | var {k : ℕ} {A} : ctx.types[k]? = some (.id, A) →
      Initial L ctx (.hasType ctx (.var k) (annotation A k))
  | liftType {A l j} : Initial L ctx (.isType ctx A l) → L.Allows j →
      l.eval L.valuation ≤ j.eval L.valuation → Initial L ctx (.isType ctx A j)
  | liftMember {A l j} : Initial L ctx (.hasType ctx A (.univ l)) → L.Allows j →
      l.eval L.valuation ≤ j.eval L.valuation → Initial L ctx (.hasType ctx A (.univ j))
  | typeOfMember {A l} : Initial L ctx (.hasType ctx A (.univ l)) → L.Allows l →
      Initial L ctx (.isType ctx A l)
  | memberOfType {A l} : Initial L ctx (.isType ctx A l) → Initial L ctx (.hasType ctx A (.univ l))

variable {q : Judgment}

theorem Initial.erase (h : Initial L ctx q) (c : CheckedContext L ctx) : Derivable L q := by
  induction h with
  | context => exact c
  | form p => exact .typeForm c p
  | member p => exact .universeMember c p
  | var p => exact .var c p
  | liftType _ b e ih => exact .typeLift ih b e
  | liftMember _ b e ih => exact .memberLift ih b e
  | typeOfMember _ b ih => exact .typeOfMember ih b
  | memberOfType _ ih => exact .memberOfType ih

private def Normal (L : UniverseLimits) (ctx : Context) : Judgment → Prop
  | .isType _ A l => UniverseType L ctx.types A l
  | .hasType _ t (.univ l) => UniverseType L ctx.types t l
  | .hasType _ (.var i) T => ∃ A, ctx.types[i]? = some (.id, A) ∧ T = annotation A i
  | .isContext _ => True
  | _ => False

private theorem Initial.normal (h : Initial L ctx q) (s : Slots L H ctx.types G) :
    Normal L ctx q := by
  induction h with
  | context => trivial
  | form p | member p => exact p
  | @var k A p =>
    cases A with
    | univ l =>
      obtain ⟨v⟩ := s p
      exact (PrincipalLevel.var p).universeType v.allowed
    | _ => exact ⟨_, p, rfl⟩
  | liftType _ b e ih | liftMember _ b e ih => exact UniverseType.lift ih b e
  | typeOfMember _ _ ih | memberOfType _ ih => exact ih

/-- At every generalized test, the actual term denoted at the requested
level decodes to the pullback of the interpreted type. -/
theorem Slots.classify (s : Slots L H ctx.types G) {A : Expr}
    (p : UniverseType L ctx.types A l) :
    ∃ (h : L.Allows l) (T : RealizedTable μ μ G.1) (a : H.Code G.1 (index L l h)),
      evalType L H ctx.types G A = some T ∧
      (initial L H base).TermDenotes ctx G ((H.family (index L l h)).U G.1) A a ∧
      ∀ {D : BisimplicialSet.{u}} (g : D ⟶ G.1), H.decode _ (H.subst g a) = T.reindex g := by
  obtain ⟨h, a, e, d⟩ := s.member (base := base) p
  exact ⟨h, _, a, e, d, fun g => H.decode_subst g a⟩

theorem Initial.sound (H : OrdinalHierarchy μ L.height)
    (base : CubeCtx → TopeCtx → BisimplicialSet.{u}) (d : Initial L ctx q)
    (faces : ctx.topes.all (Tope.checkScope ctx.cubes) = true)
    (checked : CheckedTelescope L ctx.types) :
    Derivable L q ∧ (initial L H base).Valid q := by
  have c : CheckedContext L ctx := .boundedContext faces checked
  refine ⟨d.erase c, ?_⟩
  obtain ⟨G, e, depth, s, v⟩ := eval_checked (H := H) (base ctx.cubes ctx.topes) checked
  have ready : (initial L H base).ContextReady ctx G := ⟨e, c, depth⟩
  have form {A l} (p : UniverseType L ctx.types A l) :
      (initial L H base).Valid (.isType ctx A l) := by
    obtain ⟨h, a, eq⟩ := s.form p
    exact ⟨G, ready, _, eq, h.1, index L l h, rfl, ordinalDecode_small (H.le _) _⟩
  have member {A l} (p : UniverseType L ctx.types A l) :
      (initial L H base).Valid (.hasType ctx A (.univ l)) := by
    obtain ⟨h, a, _, term⟩ := s.member (base := base) p
    exact ⟨G, ready, _, eval_univ (Γ := ctx.types) h, a, term⟩
  have norm := d.normal s
  cases d with
  | context => exact ⟨G, ready⟩
  | var p =>
    obtain ⟨_, _, a, _, ty, lookup⟩ := v p
    exact (initial L H base).valid_variable ready ty (a := a) lookup
  | form | liftType | typeOfMember => exact form norm
  | member | liftMember | memberOfType => exact member norm

end
end RzkBridge.Direct
