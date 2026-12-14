import RzkBridge.IntervalRestriction
import Semantics.CoreSoundness
import RzkCore.TopeElimination
import RzkCore.Verify

/-!
# The bounded interval judgment and unrestricted trace realization

The syntax and membership calculation follow the reviewed Hub #1402
probe, based on tests/recor/Examples.lean. The external conditional
defines a trace. It gives no derivation of a term of the restriction.
-/

open RzkCore Semantics Semantics.Initial

namespace RzkBridge.IntervalObstruction

-- Adapt the endpoint data of tests/recor/Examples.lean at the actual BR-1 limits.
abbrev L := RzkCore.Verify.limits
def U : Expr := .univ .zero
def left : Tope := .eq (.var 0) .zero
def right : Tope := .eq (.var 0) .one
def face := Tope.disj left right
def X : Context := ⟨[.interval], [], []⟩
def Γ := ((X.withTerm U).withTerm (.var 0)).withTerm (.var 1)
def A : Expr := .var 2
def x : Expr := .var 1
def y : Expr := .var 0
def b : Expr := .recOr left x right y
def T : Expr := .restrict A face b

theorem zero : L.Allows .zero := ⟨trivial, by decide⟩
theorem ctx : CheckedContext L Γ := by
  have h : CheckedContext L X := .boundedContext rfl .nil
  have u : CheckedContext L (X.withTerm U) :=
    .extendContext h (.univForm h ⟨trivial, by decide⟩) rfl
  have a : CheckedContext L ((X.withTerm U).withTerm (.var 0)) :=
    .extendContext u (.typeOfMember (.var (A := U) u rfl) zero) rfl
  exact .extendContext a (.typeOfMember (.var (A := U) a rfl) zero) rfl

theorem form : Derivable L (.isType Γ A .zero) :=
  .typeOfMember (.var (A := U) (i := 2) ctx rfl) zero
theorem first : Derivable L (.hasType Γ x A) :=
  .var (A := .var 0) (i := 1) ctx rfl
theorem second : Derivable L (.hasType Γ y A) :=
  .var (A := .var 1) (i := 0) ctx rfl

theorem boundary : Derivable L (.hasType (Γ.withFace face) b A) := by
  have a := (first.assumeFace (φ := face) rfl).assumeFace (φ := left) rfl
  have d := second.assumeFace (φ := face) rfl
  have both := (d.assumeFace (φ := left) rfl).assumeFace (φ := right) rfl
  have empty : TopeEntails Γ.cubes (((Γ.withFace face).withFace left).withFace right).topes .bot :=
    verifyTopeCert_sound (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  exact .recOrOfCert (c := .assume 0) (form.assumeFace (φ := face) rfl) a
    (d.assumeFace (φ := right) rfl)
    (.termEqOfBot (a.assumeFace (φ := right) rfl) both empty) rfl

theorem formed : Derivable L (.isType Γ T .zero) := .restrictForm form boundary

-- No derivation of a term of T is used.
variable {D : Operations} {M : CCTTWithShapes} {I : PartialInterpretation M L}
  {E : Evaluation D L}

/-- External case analysis gives pointwise membership. -/
theorem pointwise (E : Evaluation D L) (R : D.Laws L.height) (C : ProductComparison E) :
    ∃ t : E.Trace Γ, ∀ ρ, D.mem (t ρ) (E.trace Γ T ρ) := by
  classical
  have ha : E.Typed Γ x A := E.fundamental R C first
  have hb : E.Typed (Γ.withFace face) b A := E.fundamental R C boundary
  let t : E.Trace Γ := fun ρ =>
    if E.holds ρ.val face then E.val ρ.val b else E.val ρ.val x
  have good : ∀ ρ, D.mem (t ρ) (E.trace Γ T ρ) := by
    intro ρ
    unfold Evaluation.trace T
    rw [E.restrictVal, R.restrictMem]
    by_cases h : E.holds ρ.val face
    · exact ⟨by simpa [t, h] using hb (E.face ρ.property h), fun _ => by simp [t, h]⟩
    · exact ⟨by simpa [t, h] using ha ρ.property, fun e => (h e).elim⟩
  exact ⟨t, good⟩

theorem forced (P : Presentation I E) (R : D.Laws L.height) (C : ProductComparison E) :
    Nonempty (Section M.toSplitComprehensionCat (P.ty Γ (E.trace Γ T))) := by
  obtain ⟨t, good⟩ := pointwise E R C
  obtain ⟨s, _⟩ := P.realize t _ good
  exact ⟨s⟩

open CategoryTheory Cardinal
open HorizontalEnds IntervalTelescope

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

def telescope : InterpretedTelescope (ordinalSplit μ) (context K) :=
  (((InterpretedTelescope.base (M := ordinalSplit μ) H).extend (universeTy K)).extend
    (firstTy K)).extend (secondTy K)

theorem depth : (telescope K).depth = Γ.types.length := rfl

theorem lookup_x : (telescope K).lookup (ordinalComprehension μ) 1 =
    some ⟨lookupTy K, older K⟩ := rfl

theorem lookup_y : (telescope K).lookup (ordinalComprehension μ) 0 =
    some ⟨lookupTy K, newest K⟩ := rfl

theorem lookup_missing : (telescope K).lookup (ordinalComprehension μ) 3 = none := rfl

private theorem pack {N : SplitComprehensionCat} {Y : N.Ctx} {U V : N.Ty Y}
    {s : Section N U} {t : Section N V} (e : U = V) (h : s.transport e = t) :
    (⟨U, s⟩ : InterpretedTerm N Y) = ⟨V, t⟩ := by
  subst V
  subst t
  rfl

private theorem transport_reindex {N : SplitComprehensionCat} (P : Comprehension N)
    {Y Z : N.Ctx} (f : N.Subst Y Z) {U V : N.Ty Z} (e : U = V) (s : Section N U) :
    P.reindex f (s.transport e) =
      (P.reindex f s).transport (congrArg (N.reindexTy f) e) := by
  cases e
  rfl

theorem lookup_A : (telescope K).lookup (ordinalComprehension μ) 2 =
    some ⟨(K.family 0).U (context K), lookupCode K⟩ := by
  let P := ordinalComprehension μ
  let U := (universeTy K).reindex (dropCode K)
  let a := P.generic (universeTy K)
  change some (⟨(U.reindex (dropFirst K)).reindex (dropSecond K),
    P.reindex (dropSecond K) (P.reindex (dropFirst K) a)⟩ :
      InterpretedTerm (ordinalSplit μ) (context K)) = _
  refine congrArg some (pack (N := ordinalSplit μ) (Y := context K)
    (s := P.reindex (dropSecond K) (P.reindex (dropFirst K) a)) (t := lookupCode K)
    ((K.family 0).stable (toCode K ≫ dropCode K)) ?_)
  · unfold lookupCode OrdinalHierarchy.subst genericCode
    rw [transport_reindex, Section.transport_trans]
    unfold toCode
    rw [← P.reindex_comp]
    rfl

/-- Pull the actual tagged result of a variable lookup along an assignment. -/
def readAt (u v : Bool) (i : Nat) : Option (InterpretedTerm (ordinalSplit μ) H) :=
  let V := SectionValues.tagged (ordinalComprehension μ)
  ((telescope K).lookup (ordinalComprehension μ) i).map (V.pull (assign K u v))

theorem readAt_A (u v : Bool) :
    readAt K u v 2 = some ⟨(K.family 0).U H, SelectedBool.code K 0 H⟩ := by
  unfold readAt
  rw [lookup_A]
  exact congrArg some (pack (N := ordinalSplit μ) (Y := H)
    (s := (ordinalComprehension μ).reindex (assign K u v) (lookupCode K))
    (t := SelectedBool.code K 0 H) ((K.family 0).stable (assign K u v))
    (lookupCode_assign K u v))

theorem readAt_x (u v : Bool) :
    readAt K u v 1 = some ⟨DecodedInterval.ambient K, SelectedBool.value K 0 H u⟩ := by
  unfold readAt
  rw [lookup_x]
  exact congrArg some (pack (N := ordinalSplit μ) (Y := H)
    (s := (ordinalComprehension μ).reindex (assign K u v) (older K))
    (t := SelectedBool.value K 0 H u) (lookupTy_assign K u v) (older_assign K u v))

theorem readAt_y (u v : Bool) :
    readAt K u v 0 = some ⟨DecodedInterval.ambient K, SelectedBool.value K 0 H v⟩ := by
  unfold readAt
  rw [lookup_y]
  exact congrArg some (pack (N := ordinalSplit μ) (Y := H)
    (s := (ordinalComprehension μ).reindex (assign K u v) (newest K))
    (t := SelectedBool.value K 0 H v) (lookupTy_assign K u v) (newest_assign K u v))

/-- Even existence of a section for every pointwise trace of this one
type is too strong for the selected geometric interpretation. -/
theorem no_realization (E : Evaluation D L) (R : D.Laws L.height) (C : ProductComparison E) :
    ¬ (∀ t : E.Trace Γ, (∀ ρ, D.mem (t ρ) (E.trace Γ T ρ)) →
      Nonempty (Section (ordinalSplit μ) (IntervalRestriction.interpreted K))) := by
  intro realize
  obtain ⟨t, ht⟩ := pointwise E R C
  obtain ⟨s⟩ := realize t ht
  exact (IntervalRestriction.no_section K).false s

/-- A one-way comparison on the substituted instance already suffices.
Neither the model nor this comparison is produced by the presentation laws. -/
theorem incompatible (P : Presentation I E) (R : D.Laws L.height) (C : ProductComparison E)
    {J : M.Ctx} (σ : M.Subst J (P.ctx Γ).1)
    (compare : Section M.toSplitComprehensionCat (M.reindexTy σ (P.ty Γ (E.trace Γ T))) →
      IntervalRestriction.Assigned K false true) : False := by
  obtain ⟨s⟩ := forced P R C
  exact Bool.false_ne_true ((IntervalRestriction.assigned_iff K false true).mp
    ⟨compare (I.comprehension.reindex σ s)⟩)

/-- Package the telescope with the table it carries for strict comparison. -/
abbrev TypedContext (N : SplitComprehensionCat) :=
  Σ G : InterpretedContext N, N.Ty G.1

def selected : TypedContext (ordinalSplit μ) :=
  ⟨⟨context K, telescope K⟩, IntervalRestriction.interpreted K⟩

private theorem transport_section {N N' : SplitComprehensionCat}
    (e : N = N') (G : TypedContext N) (G' : TypedContext N')
    (h : e ▸ G = G') (s : Section N G.2) : Nonempty (Section N' G'.2) := by
  subst N'
  change G = G' at h
  subst G'
  exact ⟨s⟩

/-- A strict match of the interpreted context and type is impossible for
a presentation satisfying these laws. This does not assume an inhabitant of T. -/
theorem no_strict_match {N : CCTTWithShapes.{1,0,0}} {J : PartialInterpretation N L}
    (P : Presentation J E) (R : D.Laws L.height) (C : ProductComparison E)
    (e : N.toSplitComprehensionCat = ordinalSplit μ) :
    (e ▸ (⟨P.ctx Γ, P.ty Γ (E.trace Γ T)⟩ : TypedContext N.toSplitComprehensionCat) :
      TypedContext (ordinalSplit μ)) ≠ selected K := by
  intro h
  obtain ⟨s⟩ := forced P R C
  obtain ⟨z⟩ := transport_section e ⟨P.ctx Γ, P.ty Γ (E.trace Γ T)⟩ (selected K) h s
  exact (IntervalRestriction.no_section K).false z

/-- State the incompatibility directly for the partial interpreter's output
on the raw context and restriction expression. -/
theorem no_interpretation {N : CCTTWithShapes.{1,0,0}} {J : PartialInterpretation N L}
    (P : Presentation J E) (R : D.Laws L.height) (C : ProductComparison E)
    (e : N.toSplitComprehensionCat = ordinalSplit μ)
    (G : TypedContext N.toSplitComprehensionCat)
    (hc : J.interpCtx Γ = some G.1) (ht : J.interpType Γ G.1 T = some G.2) :
    (e ▸ G : TypedContext (ordinalSplit μ)) ≠ selected K := by
  obtain ⟨g, t⟩ := G
  have eq : g = P.ctx Γ := Option.some.inj (hc.symm.trans (P.context Γ ctx.checkScope))
  subst g
  have et : t = P.ty Γ (E.trace Γ T) := Option.some.inj (ht.symm.trans (P.types Γ T))
  subst t
  exact no_strict_match K P R C e

end

end RzkBridge.IntervalObstruction
