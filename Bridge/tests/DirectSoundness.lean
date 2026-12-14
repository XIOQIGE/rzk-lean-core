import RzkBridge.DirectSoundness
import RzkBridge.IntervalObstruction

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Mounted
open RzkBridge.IntervalCoercion

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

local notation "J" => replay K hμ pointContext

-- These really erase to the two judgments of the bounded obstruction.
example :
    (sound (interval K hμ pointContext).1).1 = czd ∧
    (sound (interval K hμ pointContext).2).1 = czbd := ⟨rfl, rfl⟩

example :
    (J).model.Valid (.hasType Γz cz Az) ∧
    (J).model.Valid (.convTerm Interval.onFace cz bz Az) ∧
    IsEmpty (Section (ordinalSplit μ) (IntervalRestriction.interpreted K)) :=
  ⟨(sound (interval K hμ pointContext).1).2.1, (sound (interval K hμ pointContext).2).2.1,
    IntervalRestriction.no_section K⟩

private theorem action : Mounted.BoundaryLaw (J) :=
  (sound (interval K hμ pointContext).2).2.2.1

example {D : BisimplicialSet.{0}} (σ : D ⟶ IntervalTelescope.context (tower (J)))
    (v : EvaluateRestriction.Element (tower (J)) (IntervalBoundary.recOr (tower (J))) σ) :
    Mounted.read (J) ((ordinalComprehension μ).pair σ (table (tower (J)))
      (v.transport (EvaluateRestriction.decode_test (tower (J)) _ σ))).val =
      some (EvaluateRestriction.forgetTerm (tower (J)) _ σ v).val :=
  (action K hμ).1.2.2.2 σ v

open RzkBridge.IntervalCoercionFace

-- Compare the actual two raw reads on a single mixed test.
example :
    let t := assigned K false true (𝟙 HorizontalEnds.Bit)
    faceRead (J) bz t = faceRead (J) cz t ∧
    faceRead (J) cz t =
      some ((DecodedInterval.boundary K false true).val ≫ IntervalBoundary.ambientMap K false true) := by
  intro t
  have h := action K hμ
  have e := h.2.2.2 t
  refine ⟨e.1, e.2.trans ((h.1.2.1 _).trans ?_)⟩
  exact (assigned_test K false true (𝟙 HorizontalEnds.Bit)).trans (congrArg some (Category.id_comp _))

example {D E : BisimplicialSet.{0}} (f : D ⟶ IntervalCoercionFace.context (tower (J))) (g : E ⟶ D) :
    faceRead (J) cz (g ≫ f) = (faceRead (J) bz f).map (g ≫ ·) := by
  have h := action K hμ
  rw [(h.2.2.2 (g ≫ f)).2, (h.2.2.2 f).1, (h.2.2.2 f).2]
  erw [Category.assoc]
  exact h.1.2.2.1 _ g


-- The same interpretation sees different fibers of the motive.
private theorem onPoints : ApplicationLaw (J) pointContext :=
  (sound (pointed K hμ pointContext).1).2.2.1

open PointedDomain

example :
    (J).model.Valid
      (.hasType PointedSyntax.Γ PointedSyntax.applied PointedSyntax.B) ∧
    (J).model.Valid
      (.convTerm PointedSyntax.Γ PointedSyntax.applied PointedSyntax.d PointedSyntax.B) :=
  ⟨(sound (pointed K hμ pointContext).1).2.1, (sound (pointed K hμ pointContext).2).2.1⟩

example {T : RealizedTable μ μ (Pointed.telescope K hμ pointContext).1}
    (h : (J).model.interpType PointedSyntax.Γ (Pointed.telescope K hμ pointContext)
      PointedSyntax.B = some T) :
    T.reindex (unitArgument K hμ).val ≠ T.reindex (boolArgument K hμ).val := by
  have eq : T = Y K hμ pointContext := Option.some.inj (h.symm.trans (onPoints K hμ).2.1)
  subst T
  exact motive_ne K hμ

example {c : K.Code pointContext 0}
    (v : Section (ordinalSplit μ) (K.decode 0 c))
    {s : Section (ordinalSplit μ) (Y K hμ pointContext)}
    (h : (J).model.interpOtherTerm PointedSyntax.Γ (Pointed.telescope K hμ pointContext)
      (Y K hμ pointContext) PointedSyntax.applied = some s) :
    ((ordinalComprehension μ).reindex (PointedDomain.argument K hμ c v).val s).transport
      (motive_argument K hμ c v) = v := by
  have law := onPoints K hμ
  have eq : s = PointedDomain.body K hμ pointContext := Option.some.inj (h.symm.trans law.2.2.1)
  subst s
  exact law.2.2.2.1 v

-- Neither chart may be used to make an incorrect term true.
example : ¬ (J).model.Valid (.hasType Γz bz Az) :=
  fun e => Direct.Interval.no_ambient_recOr K ((replay_full (K := K) (hμ := hμ) (C := pointContext) rfl).mp e)

example : ¬ (J).model.Valid (.hasType PointedSyntax.Γ
    (.app (.lam PointedSyntax.A PointedSyntax.B) PointedSyntax.z) PointedSyntax.B) := by
  intro e
  apply Application.reject_first hμ (X K hμ pointContext)
    (Y K hμ pointContext) (PointedDomain.body K hμ pointContext) K
  exact (replay_pointed (K := K) (hμ := hμ) (C := pointContext) rfl).mp e


-- The shared induction still interprets generic judgments away from
-- the interval and pointed entries.
example : (J).model.Valid (.isType PointedSyntax.empty PointedSyntax.U PointedSyntax.one) := by
  have d : Derivation (J) (.form PointedSyntax.empty PointedSyntax.U PointedSyntax.one) :=
    .form (oldPoint K hμ pointContext)
      (.basic ((PrincipalLevel.univ .zero).universeType PointedSyntax.allowed))
  exact (sound (.shared d)).2.1

open RzkBridge.IntervalObstruction RzkBridge.Direct.Interval

-- Keeping the output and argument but replacing the restriction
-- annotation by its ambient type does not produce a forgetful map.
private def wrong : Expr := .coerce (.lam Az (.var 0)) Az z

example : ¬ (J).model.Valid (.hasType Γz wrong Az) := by
  apply (replay_full (q := .hasType Γz wrong Az) (K := K) (hμ := hμ) (C := pointContext) rfl).not.mpr
  let F := full K
  have lo : lower Az = some A := by
    simp only [lower, show Az.renameTerm Nat.pred = A from rfl, weaken_A, ite_true]
  have miss : F.term F.ambient wrong = none := by
    unfold wrong z
    rw [Frame.term, Frame.apply, ite_eq_left rfl, F.lookup, Option.bind_some,
      Frame.hom, Frame.source, lo, Option.bind_some]
    rfl
  exact (select_full K).reject (L := PointedSyntax.L) (H := K) (G := F.G) (A := Az) (X := F.ambient)
    (t := wrong) ((F.ops_ty Az).trans F.ambient_type) trivial ((F.ops_term _ _).trans miss)


-- Both witnesses extend the ordinary evaluator. Read the actual
-- context and type from the shared interpretation before extension.
example {W : World μ PointedSyntax.L} (d : Mounted.Proof W .boundary) :
    W.model.interpCtx IntervalObstruction.Γ = some (initial W) ∧
    W.model.interpType IntervalObstruction.Γ (initial W) IntervalObstruction.A =
      some (IntervalTelescope.lookupTy (tower W)) :=
  (sound d).2.2.2.2.2

example : PrefixLaw (J) := (sound (interval K hμ pointContext).2).2.2.2

example :
    (J).model.interpCtx PointedSyntax.empty =
      some ⟨pointContext, .base (M := ordinalSplit μ) pointContext⟩ :=
  (sound (pointed K hμ pointContext).1).2.2.2.2.2

end
