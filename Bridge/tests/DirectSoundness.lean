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

section CompositeControls

open RzkBridge.Direct.Composite RzkBridge.IntervalObstruction
open RzkBridge.IntervalCoercion

noncomputable section
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

local notation "R" => Mounted.replay K hμ pointContext
local notation "I" => Composite.model (R)
local notation "GP" => Mounted.initial (R)
local notation "U" => Mounted.tower (R)

-- The same interpretation now reads the restriction before extending
-- by z and still validates both extended examples.
example :
    Derivable L (.isType Γ T .zero) ∧ (I).Valid (.isType Γ T .zero) ∧
    (I).Valid (.convTerm Direct.Interval.onFace cz bz Az) ∧
    (I).Valid (.hasType PointedSyntax.Γ PointedSyntax.applied PointedSyntax.B) :=
  ⟨(restriction K hμ pointContext).sound.1, (restriction K hμ pointContext).sound.2.1,
    (shared (interval K hμ pointContext).2).2.1, (shared (pointed K hμ pointContext).1).2.1⟩

example : (I).interpCtx Γz = some (Direct.Substitution.push (GP) (table (U))) :=
  joinInterval K hμ pointContext (old K hμ pointContext).2.2.1 (atPrefix K hμ pointContext)

example (hi : (K.size 0).IsInaccessible) :
    Derivable L (.isType Γ (.pi T Az) (.max .zero .zero)) ∧
    (I).Valid (.isType Γ (.pi T Az) (.max .zero .zero)) ∧
    (I).Valid (.isType Γ (.sigma T Az) (.max .zero .zero)) :=
  ⟨(product K hμ pointContext hi).sound.1, (product K hμ pointContext hi).sound.2.1,
    (Composite.sum K hμ pointContext hi.isRegular).sound.2.1⟩

example {D : BisimplicialSet.{0}} (σ : D ⟶ (GP).1) :
    Composite.test (R) Γ (GP) σ (.pi T Az) =
      some (((table (U)).pi (source (R)).ambient hμ).reindex σ) :=
  Composite.natural σ (productRead K hμ pointContext)

example {D : BisimplicialSet.{0}} (σ : D ⟶ (GP).1) :
    Composite.test (R) Γ (GP) σ (.sigma T Az) =
      some (((table (U)).sigma (source (R)).ambient hμ.isRegular).reindex σ) :=
  Composite.natural σ (sumRead K hμ pointContext)

-- Keep the domain and change only the family to the newest variable,
-- which holds a restriction element.
private theorem wrongFamily :
    Composite.read (R) Γz (Direct.Substitution.push (GP) (table (U))) (.var 0) = none := by
  have p : Input (R) := World.joined_full K hμ pointContext
  have h := Interval.select_full (U)
  have live : (Interval.program (U) Γz).isSome := by rw [h.found]; rfl
  have bad : (R).model.interpType Γz (source (R)).G (.var 0) = none := by
    rw [World.type_at (W := R) (P := Interval.program (U)) (ctx := Γz) p live,
      h.type (L := L) (H := U) (G := (source (R)).G)]
    rfl
  change Composite.read (R) Γz (source (R)).G _ = _
  unfold Composite.read
  rw [Composite.prefer, bad]
  rfl

example : ¬ (I).Valid (.isType Γ (.pi T (.var 0)) (.max .zero .zero)) := by
  rintro ⟨F, ok, X, t, _⟩
  have e := Option.some.inj (ok.1.symm.trans (old K hμ pointContext).2.2.1)
  subst F
  have miss : (R).model.interpType Γ (GP) (.pi T (.var 0)) = none := by
    change ((R).atContext Γ).interpType Γ (GP) (.pi T (.var 0)) = none
    rw [World.atContext, (old K hμ pointContext).1.1.2.2.1]
    rfl
  change Composite.read (R) Γ (GP) (.pi T (.var 0)) = some X at t
  rw [Composite.read, Composite.prefer, miss, Composite.extra] at t
  have x := atPrefix K hμ pointContext
  have y := wrongFamily K hμ
  unfold Composite.read at x y
  erw [x, Option.bind_some, y] at t
  cases t

-- An arbitrary two-colour assignment recovers the prescribed table.
-- With opposed endpoints that very table has no global section.
example (u v : Bool) :
    Composite.test (R) Γ (GP) (IntervalTelescope.assign (U) u v) T =
      some (DecodedInterval.restricted (U) u v) := by
  refine (Composite.natural _ (atPrefix K hμ pointContext)).trans ?_
  have e := IntervalRestriction.interpreted_assign (U) u v
  rw [IntervalRestriction.decode_name] at e
  exact congrArg some e

example (X : RealizedTable μ μ HorizontalEnds.H)
    (e : Composite.test (R) Γ (GP) (IntervalTelescope.assign (U) false true) T = some X) :
    IsEmpty (Section (ordinalSplit μ) X) := by
  have eq := IntervalRestriction.interpreted_assign (U) false true
  rw [IntervalRestriction.decode_name] at eq
  have t := (Composite.natural _ (atPrefix K hμ pointContext)).trans (congrArg some eq)
  have w := Option.some.inj (e.symm.trans t)
  subst X
  exact ⟨fun z => Bool.false_ne_true ((DecodedInterval.section_iff (U) false true).mp ⟨z⟩)⟩

end
end CompositeControls

section OriginalControls

open RzkBridge.IntervalObstruction
noncomputable section
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

local notation "R" => Mounted.replay K hμ pointContext
local notation "U" => Mounted.tower (R)
local notation "F" => Mounted.prefixFace (R)

example :
    Derivable L (.hasType PrefixFace.key b A) ∧
    (Composite.model (R)).Valid (.hasType PrefixFace.key b A) ∧
    OriginalLaw (R) :=
  Composite.shared (Mounted.original K hμ pointContext)

-- Test the original boundary without supplying any value for z.
example :
    PrefixFace.read (U) (F) (R) (IntervalBoundary.onFace (U) false true ≫ PrefixFace.lift (U) (F)) =
      some ((DecodedInterval.boundary (U) false true).val ≫ IntervalBoundary.ambientMap (U) false true) :=
  PrefixFace.assigned _ _ _ (show Original (R) from rfl) false true

example {D : BisimplicialSet.{0}} (g : D ⟶ IntervalCoercionFace.context (U)) :
    PrefixFace.read (U) (F) (R) (g ≫ PrefixFace.drop (U) (F)) = faceRead (R) cz g :=
  (((interval K hμ pointContext).2.boundary_weaken).2 g).trans
    (((sound (interval K hμ pointContext).2).2.2.1.2.2.2 g).1)

-- A chart must still support ordinary universe membership at the same
-- raw key as the new endpoint judgment.
example :
    Derivable L (.hasType PrefixFace.key IntervalObstruction.U (.univ PointedSyntax.one)) ∧
    (Composite.model (R)).Valid
      (.hasType PrefixFace.key IntervalObstruction.U (.univ PointedSyntax.one)) ∧
    Action (R) (.faceMember IntervalObstruction.U PointedSyntax.one) := by
  have f : Formation.Form (R).H PrefixFace.key.types IntervalObstruction.U PointedSyntax.one :=
    .basic ((PrincipalLevel.univ .zero).universeType PointedSyntax.allowed)
  exact Composite.shared (Proof.faceMember (W := R) rfl f)

local notation "Old" => Mounted.prior K hμ pointContext

private theorem oldCtx : Derivation (Old) (.context PrefixFace.key) := by
  have t := (Mounted.oldForm K hμ pointContext).sound.2.2.1.1
  have n : PrefixFace.key ≠ Γz := by decide
  have e : PrefixFace.key ≠ Interval.onFace := by decide
  have d : PrefixFace.key ≠ PointedSyntax.Γ := by decide
  refine .context t rfl ?_
  simp [Mounted.prior, World.bounded, World.joined, Interval.program, World.pointedProgram,
    Application.program, n, e, d]

-- The prior ambient formation still enters the composite derivation.
private theorem ambientForm : Composite.Form (R) PrefixFace.key A .zero := by
  have f : Derivation (Old) (.form PrefixFace.key A .zero) :=
    .form (oldCtx K hμ) (.basic ((PrincipalLevel.var (i := 2) rfl).universeType zero))
  exact .previous (replayPrior K hμ pointContext f rfl) rfl

example : Derivable L (.isType PrefixFace.key A .zero) ∧
    (Composite.model (R)).Valid (.isType PrefixFace.key A .zero) :=
  (ambientForm K hμ).valid

private theorem priorX : Derivation (Old) (.term PrefixFace.key x A) :=
  .term (oldCtx K hμ) (.var (i := 1) (A := .var 0) rfl)

example : Derivable L (.hasType PrefixFace.key x A) ∧
    (Composite.model (R)).Valid (.hasType PrefixFace.key x A) ∧
    Action (R) (.pulled pointContext (.term PrefixFace.key x A)) :=
  Composite.shared (replayPrior K hμ pointContext (priorX K hμ) rfl)

-- The slot for the type code cannot stand for its own element.
private theorem bad (M : OrdinalHierarchy μ 3) (G : PrefixFace.Change M) (large : μ.IsInaccessible) :
    ¬ (interpret L M (PrefixFace.program M G large)).Valid
      (.hasType PrefixFace.key (IntervalRecOr.branches 2 0) A) := by
  have ty : (PrefixFace.ops M G large).ty A = some (PrefixFace.ambient M G) :=
    PrefixFace.ambient_type M G
  refine (PrefixFace.select M G large).reject (H := M) (L := L) (ctx := PrefixFace.key)
    (G := PrefixFace.tel M G) (X := PrefixFace.ambient M G) (A := A)
    (t := IntervalRecOr.branches 2 0) ty trivial ?_
  have e : IntervalRecOr.evaluate M (IntervalRecOr.branches 2 0) = none := by
    simp [IntervalRecOr.branches, IntervalRecOr.evaluate, IntervalRecOr.element_out M (le_refl 2)]
  change (IntervalRecOr.evaluate M (IntervalRecOr.branches 2 0)).bind (fun v =>
    Direct.check (PrefixFace.ambient M G) ⟨PrefixFace.ambient M G, PrefixFace.value M G v⟩) = none
  rw [e, Option.bind_none]

example : ¬ (R).model.Valid (.hasType PrefixFace.key (IntervalRecOr.branches 2 0) A) := by
  have h : Original (R) := rfl
  have eq := World.same_chart (W := R) (ctx := PrefixFace.key)
    (P := PrefixFace.program (U) (F) hμ)
    (j := .hasType PrefixFace.key (IntervalRecOr.branches 2 0) A) h
    (by rw [(PrefixFace.select _ _ _).found]; rfl) rfl
  exact fun v => bad (U) (F) hμ (eq.mp v)

end
end OriginalControls

section ExtensionControls

open RzkBridge.Direct.Extensions RzkBridge.IntervalObstruction RzkBridge.Direct.Substitution
noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

local notation "R" => Mounted.replay K hμ pointContext
local notation "S" => Mounted.source (R)
local notation "I" => Extensions.model (R)

-- The former missing entry now has the extension of the real four-slot prefix.
example : (Composite.model (R)).interpCtx two = none ∧
    (I).interpCtx two = some (push (S).G (S).restricted) :=
  ⟨Extensions.missing K hμ pointContext Tz, secondRead K hμ pointContext⟩

example :
    Derivable L (.isContext two) ∧ (I).Valid (.isContext two) ∧
    (I).Valid (.isContext (two.withTerm (.var 4))) :=
  ⟨(second K hμ pointContext).1, (second K hμ pointContext).2.1,
    (another K hμ pointContext).sound.1⟩

-- On a test into the extended prefix, assigning a value to the
-- last slot returns the supplied section, and old indices shift.
example {D : BisimplicialSet.{0}} (f : D ⟶ (S).G.1)
    (v : Section (ordinalSplit μ) ((S).restricted.reindex f)) :
    ∃ G, (I).interpCtx two = some G ∧ G = push (S).G (S).restricted ∧
      Renames (S).G (push (S).G (S).restricted) Nat.succ (S).restricted.display.proj ∧
      pull ((ordinalComprehension μ).pair f (S).restricted v).val (top (S).restricted) =
        ⟨(S).restricted.reindex f, v⟩ :=
  ⟨_, secondRead K hμ pointContext, rfl, Renames.drop _ _, top_pair _ _ _⟩

example :
    (I).Valid (.hasType PrefixFace.key b A) ∧
    (I).Valid (.convTerm Direct.Interval.onFace cz bz Az) ∧
    (I).Valid (.hasType PointedSyntax.Γ PointedSyntax.applied PointedSyntax.B) :=
  ⟨Extensions.preserve (Composite.shared (Mounted.original K hμ pointContext)).2.1,
    Extensions.preserve (Composite.shared (interval K hμ pointContext).2).2.1,
    Extensions.preserve (Composite.shared (pointed K hμ pointContext).1).2.1⟩

-- The restricted variable cannot supply a code for the next binder.
example : (I).interpCtx (Γz.withTerm z) = none := by
  have p : (R).model.interpCtx Γz = some (S).G :=
    Composite.joinInterval K hμ pointContext (Composite.old K hμ pointContext).2.2.1
      (Composite.atPrefix K hμ pointContext)
  apply Extensions.miss (W := R) (γ := Γz) (a := z) (Extensions.keep p)
  · have i : Input (R) := World.joined_full K hμ pointContext
    have live : (Interval.program (tower (R)) Γz).isSome := by
      rw [(Interval.select_full _).found]
      rfl
    have m : (R).model.interpType Γz (S).G z = none := by
      apply (World.type_at (W := R) («P» := Interval.program (tower (R))) (ctx := Γz)
        (G := (S).G) (a := z) i live).trans
      apply ((Interval.select_full _).type (H := (R).H) z).trans
      rfl
    rw [Composite.read, Composite.prefer, m]
    rfl
  · exact Extensions.missing K hμ pointContext z

end
end ExtensionControls

section WeakenedControls

open RzkBridge.Direct.Extensions RzkBridge.Direct.Substitution RzkBridge.Direct.Restricted.Extension
open RzkBridge.IntervalObstruction
noncomputable section
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
local notation "J" => replay K hμ pointContext
local notation "S" => source (J)

-- Lowering an expression that mentions the newest slot fails the round trip.
example : Weakened.back (.var 0) = none := rfl
example : Weakened.back (.var 1) = some (.var 0) := rfl

example :
    let j := Judgment.hasType two (.var 0) (weak Tz)
    let k := Judgment.hasType two (.var 1) (weak Tz)
    ¬ (Extensions.model (J)).Valid j ∧
      (Derivable L j ∧ (Weakened.model (J)).Valid j) ∧
      (Derivable L k ∧ (Weakened.model (J)).Valid k) :=
  ⟨Weakened.before K hμ pointContext, Weakened.repeated K hμ pointContext⟩

-- The new entry follows the supplied argument. The other follows
-- the old generic section along the map to the four-slot prefix.
example {D : BisimplicialSet.{0}} (σ : D ⟶ (S).G.1)
    (v : Section (ordinalSplit μ) ((S).restricted.reindex σ)) :
    let H := push (S).G (S).restricted
    let f := ((ordinalComprehension μ).pair σ (S).restricted v).val
    (slot H 0).map (pull f) = some ⟨(S).restricted.reindex σ, v⟩ ∧
    (slot H 1).map (pull f) = some (pull σ ⟨(S).restricted, (S).variableZ⟩) :=
  Weakened.repeated_test K hμ pointContext σ v

example : (Weakened.model (J)).Valid (.convTerm Direct.Interval.onFace cz bz Az) :=
  Weakened.preserve (Extensions.preserve (Composite.shared (interval K hμ pointContext).2).2.1)

end
end WeakenedControls
