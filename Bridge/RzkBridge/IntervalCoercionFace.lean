import RzkBridge.IntervalCoercion
import Semantics.SectionValues

/-!
# The endpoint-face telescope of the extended interval context

Reindex each extension over the endpoint inclusion. The chosen comprehension
squares compose to the geometric pullback and preserve every variable lookup.
-/

open CategoryTheory Limits Cardinal RzkCore Semantics
open LeanFormalizations.CompleteSegalSpaces

namespace Semantics.InterpretedTelescope

variable {M : SplitComprehensionCat} (P : Comprehension M)

/-- Compare corresponding slots across a single reindexed extension. -/
theorem lookup_reindex_extend {X Y : M.Ctx}
    {original : InterpretedTelescope M Y} {pulled : InterpretedTelescope M X}
    (σ : M.Subst X Y) (A : M.Ty Y)
    (h : ∀ i, pulled.lookup P i =
      (original.lookup P i).map ((SectionValues.tagged P).pull σ)) (i : Nat) :
    (pulled.extend (M.reindexTy σ A)).lookup P i =
      ((original.extend A).lookup P i).map ((SectionValues.tagged P).pull (P.square σ A).map) := by
  let V := SectionValues.tagged P
  let q := M.proj (M.reindexTy σ A)
  let p := M.proj A
  let s := P.square σ A
  cases i with
  | zero =>
    change some (V.encode (P.generic (M.reindexTy σ A))) =
      some (V.pull s.map (V.encode (P.generic A)))
    rw [← V.natural]
    exact congrArg some
      ((congrArg (fun a => V.encode a) (P.generic_square σ A)).symm.trans
        (V.encode_transport _ _))
  | succ i =>
    change (pulled.lookup P i).map (V.pull q) =
      ((original.lookup P i).map (V.pull p)).map (V.pull s.map)
    rw [h i]
    cases original.lookup P i with
    | none => rfl
    | some b =>
      let b' : V.Value Y := b
      change some (V.pull q (V.pull σ b')) = some (V.pull s.map (V.pull p b'))
      exact congrArg some ((V.pull_comp σ q b').symm.trans
        ((congrArg (fun f => V.pull f b') s.commutes.symm).trans (V.pull_comp p s.map b')))

end Semantics.InterpretedTelescope

namespace RzkBridge.OrdinalTelescope

noncomputable section

variable {μ : Cardinal.{0}}

/-- The base before the telescope's first term extension. -/
def base {Y : BisimplicialSet.{0}} :
    InterpretedTelescope (ordinalSplit μ) Y → BisimplicialSet.{0}
  | .base X => X
  | .extend T _ => base T

/-- The composite of all comprehension projections. -/
def projection {Y : BisimplicialSet.{0}} :
    (T : InterpretedTelescope (ordinalSplit μ) Y) → Y ⟶ base T
  | .base X => 𝟙 X
  | .extend T A => A.display.proj ≫ projection T

/-- Base change of all extensions and its projection and lookup comparisons. -/
structure BaseChange {X Y : BisimplicialSet.{0}}
    (T : InterpretedTelescope (ordinalSplit μ) Y) (σ : X ⟶ base T) where
  obj : BisimplicialSet.{0}
  telescope : InterpretedTelescope (ordinalSplit μ) obj
  map : obj ⟶ Y
  toBase : obj ⟶ X
  square : IsPullback map toBase (projection T) σ
  depth : telescope.depth = T.depth
  lookup (i : Nat) :
    telescope.lookup (ordinalComprehension μ) i =
      (T.lookup (ordinalComprehension μ) i).map
        ((SectionValues.tagged (ordinalComprehension μ)).pull map)

/-- Extend both telescopes across the chosen comprehension square. -/
def BaseChange.extend {X Y : BisimplicialSet.{0}}
    {T : InterpretedTelescope (ordinalSplit μ) Y} {σ : X ⟶ base T}
    (b : BaseChange T σ) (A : RealizedTable μ μ Y) : BaseChange (T.extend A) σ where
  obj := (A.reindex b.map).display.total
  telescope := b.telescope.extend (A.reindex b.map)
  map := ((ordinalComprehension μ).square b.map A).map
  toBase := (A.reindex b.map).display.proj ≫ b.toBase
  square := (A.display_reindex b.map).paste_vert b.square
  depth := congrArg (· + 1) b.depth
  lookup := InterpretedTelescope.lookup_reindex_extend (ordinalComprehension μ) b.map A b.lookup

/-- Reindex each annotation along the map induced on its prefix. -/
def baseChange {X : BisimplicialSet.{0}} :
    {Y : BisimplicialSet.{0}} → (T : InterpretedTelescope (ordinalSplit μ) Y) →
      (σ : X ⟶ base T) → BaseChange T σ
  | _, .base Y, σ =>
    { obj := X
      telescope := .base (M := ordinalSplit μ) X
      map := σ
      toBase := 𝟙 X
      square := by
        let Y' : BisimplicialSet.{0} := Y
        let σ' : X ⟶ Y' := σ
        exact (IsPullback.of_horiz_isIso (fst := 𝟙 X) (g := 𝟙 Y')
          ⟨(Category.id_comp σ').trans (Category.comp_id σ').symm⟩).flip
      depth := rfl
      lookup := fun _ => rfl }
  | _, .extend T A, σ => (baseChange T σ).extend A

end

end RzkBridge.OrdinalTelescope

namespace RzkBridge.IntervalCoercionFace

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

abbrev raw := IntervalCoercion.Γz.withFace IntervalObstruction.face

/-- The code and two element slots over the endpoint face, before adjoining z. -/
def prefixChange :=
  OrdinalTelescope.baseChange (IntervalObstruction.telescope K) HorizontalEnds.ends

abbrev restrictionTy : RealizedTable μ μ (prefixChange K).obj :=
  (IntervalCoercion.table K).reindex (prefixChange K).map

private def pulled := (prefixChange K).extend (IntervalCoercion.table K)

abbrev context := (pulled K).obj
abbrev telescope := (pulled K).telescope
abbrev forget := (pulled K).map
abbrev toEndpoints := (pulled K).toBase

theorem checked : CheckedContext IntervalObstruction.L raw :=
  IntervalCoercion.czbd.checkedContext

theorem depth : (telescope K).depth = raw.types.length := (pulled K).depth

theorem lookup (i : Nat) :
    (telescope K).lookup (ordinalComprehension μ) i =
      ((IntervalCoercion.telescopeZ K).lookup (ordinalComprehension μ) i).map
        ((SectionValues.tagged (ordinalComprehension μ)).pull (forget K)) :=
  (pulled K).lookup i

theorem telescope_eq :
    telescope K = (prefixChange K).telescope.extend (restrictionTy K) := rfl

abbrev toTerms := forget K ≫ IntervalCoercion.drop K

theorem lookup_z :
    (telescope K).lookup (ordinalComprehension μ) 0 =
      some ⟨_, (ordinalComprehension μ).generic (restrictionTy K)⟩ := rfl

theorem lookup_y :
    (telescope K).lookup (ordinalComprehension μ) 1 =
      some ⟨(IntervalTelescope.lookupTy K).reindex (toTerms K),
        (ordinalComprehension μ).reindex (toTerms K) (IntervalTelescope.newest K)⟩ := by
  rw [lookup, IntervalCoercion.lookup_old, IntervalObstruction.lookup_y]
  exact congrArg some (((SectionValues.tagged (ordinalComprehension μ)).pull_comp
    (IntervalCoercion.drop K) (forget K) ⟨_, IntervalTelescope.newest K⟩).symm)

theorem lookup_x :
    (telescope K).lookup (ordinalComprehension μ) 2 =
      some ⟨(IntervalTelescope.lookupTy K).reindex (toTerms K),
        (ordinalComprehension μ).reindex (toTerms K) (IntervalTelescope.older K)⟩ := by
  rw [lookup, IntervalCoercion.lookup_old, IntervalObstruction.lookup_x]
  exact congrArg some (((SectionValues.tagged (ordinalComprehension μ)).pull_comp
    (IntervalCoercion.drop K) (forget K) ⟨_, IntervalTelescope.older K⟩).symm)

theorem lookup_A :
    (telescope K).lookup (ordinalComprehension μ) 3 =
      some ⟨((K.family 0).U (IntervalTelescope.context K)).reindex (toTerms K),
        (ordinalComprehension μ).reindex (toTerms K) (IntervalTelescope.lookupCode K)⟩ := by
  rw [lookup, IntervalCoercion.lookup_old, IntervalObstruction.lookup_A]
  exact congrArg some (((SectionValues.tagged (ordinalComprehension μ)).pull_comp
    (IntervalCoercion.drop K) (forget K) ⟨_, IntervalTelescope.lookupCode K⟩).symm)

/-- The outer pullback includes all four reindexed term extensions. -/
theorem endpointsSquare :
    IsPullback (forget K) (toEndpoints K)
      (IntervalCoercion.drop K ≫ IntervalTelescope.interval K) HorizontalEnds.ends := by
  have e : OrdinalTelescope.projection (IntervalCoercion.telescopeZ K) =
      IntervalCoercion.drop K ≫ IntervalTelescope.interval K := by
    change IntervalCoercion.drop K ≫
        (IntervalTelescope.dropSecond K ≫ (IntervalTelescope.dropFirst K ≫
          (IntervalTelescope.dropCode K ≫ 𝟙 HorizontalEnds.H))) = _
    simp [IntervalTelescope.interval, IntervalTelescope.toCode, Category.assoc]
  exact e ▸ (pulled K).square

/-- Factor the projection through the endpoint face of the three-slot context. -/
def toBoundary : context K ⟶ IntervalBoundary.face K :=
  (IntervalBoundary.faceSquare K).lift (toEndpoints K) (forget K ≫ IntervalCoercion.drop K)
    (by rw [← Category.assoc]; exact (endpointsSquare K).w.symm)

theorem toBoundary_vertex :
    toBoundary K ≫ IntervalBoundary.vertex K = toEndpoints K :=
  (IntervalBoundary.faceSquare K).lift_fst _ _ _

theorem toBoundary_inc :
    toBoundary K ≫ IntervalBoundary.inc K = forget K ≫ IntervalCoercion.drop K :=
  (IntervalBoundary.faceSquare K).lift_snd _ _ _

/-- The extended face is the inverse image of the original three-slot face. -/
theorem boundarySquare : IsPullback (forget K) (toBoundary K)
    (IntervalCoercion.drop K) (IntervalBoundary.inc K) := by
  apply IsPullback.flip
  apply IsPullback.of_right _ (toBoundary_inc K) (IntervalBoundary.faceSquare K)
  rw [toBoundary_vertex]
  exact (endpointsSquare K).flip

abbrev ambientTy := (IntervalTelescope.lookupTy K).reindex (toTerms K)

/-- The coercion on the face is the pullback of the generic forgetful term. -/
def coerced : Section (ordinalSplit μ) (ambientTy K) :=
  ((ordinalComprehension μ).reindex (forget K) (IntervalCoercion.weakenedSection K)).transport
    ((IntervalTelescope.lookupTy K).reindex_comp (IntervalCoercion.drop K) (forget K)).symm

private def boundaryArrow :
    ArrowOver (ordinalSplit μ) (toTerms K) (IntervalTelescope.lookupTy K) :=
  ⟨toBoundary K ≫ (IntervalBoundary.recOr K).val, by
    change (toBoundary K ≫ (IntervalBoundary.recOr K).val) ≫
        (IntervalTelescope.lookupTy K).display.proj = _
    rw [Category.assoc, TypedBoundary.over, toBoundary_inc]⟩

/-- The weakened recursor gives a section of the same ambient table. -/
def glued : Section (ordinalSplit μ) (ambientTy K) :=
  (ordinalComprehension μ).unpair (toTerms K) (IntervalTelescope.lookupTy K) (boundaryArrow K)

theorem coerced_pair :
    ((ordinalComprehension μ).pair (toTerms K) (IntervalTelescope.lookupTy K)
      (coerced K)).val =
      forget K ≫ ((ordinalComprehension μ).pair (IntervalCoercion.drop K)
        (IntervalTelescope.lookupTy K) (IntervalCoercion.weakenedSection K)).val :=
  ((ordinalComprehension μ).pair_precomp (IntervalCoercion.drop K) (forget K)
    (IntervalTelescope.lookupTy K) (IntervalCoercion.weakenedSection K)).symm

theorem glued_pair :
    ((ordinalComprehension μ).pair (toTerms K) (IntervalTelescope.lookupTy K) (glued K)).val =
      toBoundary K ≫ (IntervalBoundary.recOr K).val :=
  congrArg Subtype.val ((ordinalComprehension μ).pair_unpair
    (toTerms K) (IntervalTelescope.lookupTy K) (boundaryArrow K))

/-- The equality in the checked boundary judgment is equality of sections. -/
theorem coercion_boundary : coerced K = glued K := by
  have h := IntervalCoercion.boundary_test K (forget K) (toBoundary K) (toBoundary_inc K).symm
  rw [IntervalCoercion.test_typed, IntervalCoercion.weak_bz, IntervalRecOr.test,
    IntervalRecOr.original, Option.map_some] at h
  have hp : (ordinalComprehension μ).pair (toTerms K) (IntervalTelescope.lookupTy K) (coerced K) =
      (ordinalComprehension μ).pair (toTerms K) (IntervalTelescope.lookupTy K) (glued K) :=
    Subtype.ext ((coerced_pair K).trans ((Option.some.inj h).trans (glued_pair K).symm))
  have heq := congrArg ((ordinalComprehension μ).unpair (toTerms K)
    (IntervalTelescope.lookupTy K)) hp
  simpa only [Comprehension.unpair_pair] using heq

variable {D : BisimplicialSet.{0}}

/-- Evaluate the weakened recursor on any bisimplicial test of the face. -/
theorem test_glued (g : D ⟶ context K) :
    IntervalCoercion.weakTest K IntervalCoercion.bz (g ≫ toBoundary K) =
      some (g ≫ ((ordinalComprehension μ).pair (toTerms K)
        (IntervalTelescope.lookupTy K) (glued K)).val) := by
  rw [IntervalCoercion.weak_bz, IntervalRecOr.test, IntervalRecOr.original, Option.map_some,
    glued_pair, Category.assoc]

/-- Evaluate the generic coercion on the same arbitrary tests. -/
theorem test_coerced (g : D ⟶ context K) :
    IntervalCoercion.test K IntervalCoercion.cz (g ≫ forget K) =
      some (g ≫ ((ordinalComprehension μ).pair (toTerms K)
        (IntervalTelescope.lookupTy K) (coerced K)).val) := by
  rw [IntervalCoercion.test_typed, coerced_pair, Category.assoc]

/-- Every compatible test has a unique lift to the interpreted face context. -/
def lift (f : D ⟶ IntervalCoercion.extended K) (p : D ⟶ IntervalBoundary.face K)
    (w : f ≫ IntervalCoercion.drop K = p ≫ IntervalBoundary.inc K) : D ⟶ context K :=
  (boundarySquare K).lift f p w

@[reassoc]
theorem lift_forget (f : D ⟶ IntervalCoercion.extended K) (p : D ⟶ IntervalBoundary.face K)
    (w : f ≫ IntervalCoercion.drop K = p ≫ IntervalBoundary.inc K) :
    lift K f p w ≫ forget K = f := (boundarySquare K).lift_fst _ _ _

@[reassoc]
theorem lift_toBoundary (f : D ⟶ IntervalCoercion.extended K) (p : D ⟶ IntervalBoundary.face K)
    (w : f ≫ IntervalCoercion.drop K = p ≫ IntervalBoundary.inc K) :
    lift K f p w ≫ toBoundary K = p := (boundarySquare K).lift_snd _ _ _

theorem lift_unique (f : D ⟶ IntervalCoercion.extended K) (p : D ⟶ IntervalBoundary.face K)
    (w : f ≫ IntervalCoercion.drop K = p ≫ IntervalBoundary.inc K)
    (g : D ⟶ context K) (hf : g ≫ forget K = f) (hp : g ≫ toBoundary K = p) :
    g = lift K f p w :=
  (boundarySquare K).hom_ext (hf.trans (lift_forget K f p w).symm)
    (hp.trans (lift_toBoundary K f p w).symm)

/-- The prescribed boundary itself supplies a value of z over the original face. -/
def boundaryValue : IntervalBoundary.face K ⟶ IntervalCoercion.extended K :=
  (IntervalBoundary.recOr K).boundary ≫ (IntervalTelescope.lookupTy K).restrictionComparison
    (IntervalBoundary.recOr K) (IntervalBoundary.reedy K)

theorem boundaryValue_proj : boundaryValue K ≫ IntervalCoercion.drop K = IntervalBoundary.inc K := by
  have w := ((IntervalTelescope.lookupTy K).restriction_pullback
    (IntervalBoundary.recOr K) (IntervalBoundary.reedy K)).w
  rw [Category.comp_id] at w
  rw [boundaryValue, Category.assoc, w]
  exact (IntervalBoundary.recOr K).cartesian.w.trans (Category.id_comp _)

/-- The original endpoint face maps into the extended face via its prescribed z. -/
def includeBoundary : IntervalBoundary.face K ⟶ context K :=
  lift K (boundaryValue K) (𝟙 _) ((boundaryValue_proj K).trans (Category.id_comp _).symm)

theorem includeBoundary_toBoundary : includeBoundary K ≫ toBoundary K = 𝟙 _ :=
  lift_toBoundary _ _ _ _

/-- Arbitrary color maps into the two endpoints give tests of the four-slot face. -/
def assigned (u v : Bool) (color : D ⟶ HorizontalEnds.Bit) : D ⟶ context K :=
  color ≫ IntervalBoundary.onFace K u v ≫ includeBoundary K

theorem assigned_toBoundary (u v : Bool) (color : D ⟶ HorizontalEnds.Bit) :
    assigned K u v color ≫ toBoundary K = color ≫ IntervalBoundary.onFace K u v := by
  simp only [assigned, Category.assoc, includeBoundary_toBoundary, Category.comp_id]

/-- A test may use both colors, with its prescribed value computed across the union. -/
theorem assigned_test (u v : Bool) (color : D ⟶ HorizontalEnds.Bit) :
    IntervalCoercion.test K IntervalCoercion.cz (assigned K u v color ≫ forget K) =
      some (color ≫ (DecodedInterval.boundary K u v).val ≫ IntervalBoundary.ambientMap K u v) := by
  rw [test_coerced, coercion_boundary, glued_pair, ← Category.assoc, assigned_toBoundary,
    Category.assoc, ← IntervalBoundary.boundary_map]

end

end RzkBridge.IntervalCoercionFace
