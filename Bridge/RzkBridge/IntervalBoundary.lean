import RzkBridge.IntervalTelescope

/-!
# The two-branch prescription over the interval telescope

Pull back the union and its two pieces along the interval projection.
The first generic section is prescribed over zero and the second over one.
Compute this glued value after substituting the selected two-point family.
-/

open CategoryTheory Limits Cardinal Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.DecodedInterval RzkBridge.IntervalTelescope

namespace RzkBridge.IntervalBoundary

noncomputable section

variable {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3)

abbrev face := pullback ends (interval L)
abbrev vertex := pullback.fst ends (interval L)
abbrev inc := pullback.snd ends (interval L)

theorem faceSquare : IsPullback (vertex L) (inc L) ends (interval L) :=
  IsPullback.of_hasPullback _ _

abbrev side (k : Pt ⟶ Bit) := pullback k (vertex L)
abbrev point (k : Pt ⟶ Bit) := pullback.fst k (vertex L)
abbrev intoFace (k : Pt ⟶ Bit) := pullback.snd k (vertex L)

theorem sideSquare (k : Pt ⟶ Bit) :
    IsPullback (point L k) (intoFace L k) k (vertex L) :=
  IsPullback.of_hasPullback _ _

theorem endpointSquare (k : Pt ⟶ Bit) :
    IsPullback (point L k) (intoFace L k ≫ inc L) (k ≫ ends) (interval L) :=
  (sideSquare L k).paste_vert (faceSquare L)

theorem covered : Covers (intoFace L left) (intoFace L right) := by
  intro m n x
  have lift (k : Pt ⟶ Bit) (z : Fiber k (((vertex L).app m).app n x)) :
      Nonempty (Fiber (intoFace L k) x) := by
    obtain ⟨y, _, e⟩ := Types.exists_of_isPullback (((sideSquare L k).app m).app n)
      z.val x z.property
    exact ⟨⟨y, e⟩⟩
  exact (cover (((vertex L).app m).app n x)).imp
    (fun h => h.elim (lift left)) (fun h => h.elim (lift right))

abbrev intersection := pullback (intoFace L left) (intoFace L right)
abbrev fst := pullback.fst (intoFace L left) (intoFace L right)
abbrev snd := pullback.snd (intoFace L left) (intoFace L right)

theorem intersectionSquare :
    IsPullback (fst L) (snd L) (intoFace L left) (intoFace L right) :=
  IsPullback.of_hasPullback _ _

def toEmpty : intersection L ⟶ EmptyContext :=
  meet.lift (fst L ≫ point L left) (snd L ≫ point L right) (by
    rw [Category.assoc, Category.assoc, (sideSquare L left).w, (sideSquare L right).w,
      ← Category.assoc, (intersectionSquare L).w, Category.assoc])

theorem empty (m n : Degree) : IsEmpty (((intersection L).obj m).obj n) :=
  ⟨fun x => Empty.elim (((toEmpty L).app m).app n x)⟩

def branch (k : Pt ⟶ Bit) (s : Section (ordinalSplit μ) (lookupTy L)) :
    TypedBoundary (intoFace L k ≫ inc L) (lookupTy L).display.proj where
  val := (intoFace L k ≫ inc L) ≫ s.val
  over := by
    have e : s.val ≫ (lookupTy L).display.proj = 𝟙 (context L) := s.property
    rw [Category.assoc, e, Category.comp_id]

theorem compatible :
    fst L ≫ (branch L left (older L)).val = snd L ≫ (branch L right (newest L)).val := by
  ext m n x
  exact ((empty L m n).false x).elim

def recOr : TypedBoundary (inc L) (lookupTy L).display.proj :=
  TypedBoundary.glue (intersectionSquare L) (covered L) _ _ (compatible L)

theorem recOr_left :
    intoFace L left ≫ (recOr L).val = (intoFace L left ≫ inc L) ≫ (older L).val :=
  TypedBoundary.glue_left (intersectionSquare L) (covered L) _ _ (compatible L)

theorem recOr_right :
    intoFace L right ≫ (recOr L).val = (intoFace L right ≫ inc L) ≫ (newest L).val :=
  TypedBoundary.glue_right (intersectionSquare L) (covered L) _ _ (compatible L)

theorem reedy : IsReedyFibration (recOr L).proj :=
  (recOr L).horizontal_reedy (i := inclusion) (faceSquare L) (lookupTy L).display.reedy

variable (u v : Bool)

def onFace : Bit ⟶ face L :=
  pullback.lift (𝟙 Bit) (ends ≫ assign L u v) (by
    rw [Category.assoc, interval_assign, Category.comp_id, Category.id_comp])

theorem onFace_vertex : onFace L u v ≫ vertex L = 𝟙 Bit := pullback.lift_fst _ _ _

theorem onFace_inc : onFace L u v ≫ inc L = ends ≫ assign L u v := pullback.lift_snd _ _ _

theorem face_assign : IsPullback (onFace L u v) ends (inc L) (assign L u v) := by
  apply IsPullback.of_right ?_ (onFace_inc L u v) (faceSquare L)
  rw [onFace_vertex, interval_assign]
  exact horizontalSquare

/-- Computation on every test whose vertex factors through the chosen side. -/
theorem on_side {X : BisimplicialSet.{0}} (k : Pt ⟶ Bit)
    (s : Section (ordinalSplit μ) (lookupTy L))
    (e : intoFace L k ≫ (recOr L).val = (intoFace L k ≫ inc L) ≫ s.val)
    (t : X ⟶ face L) (p : X ⟶ Pt) (w : p ≫ k = t ≫ vertex L) :
    t ≫ (recOr L).val = (t ≫ inc L) ≫ s.val := by
  have a := sideSquare L k
  rw [← a.lift_snd p t w, Category.assoc, e, Category.assoc, Category.assoc, Category.assoc]

theorem assigned_side (k : Pt ⟶ Bit) (s : Section (ordinalSplit μ) (lookupTy L))
    (e : intoFace L k ≫ (recOr L).val = (intoFace L k ≫ inc L) ≫ s.val) :
    k ≫ onFace L u v ≫ (recOr L).val = (k ≫ ends) ≫ assign L u v ≫ s.val := by
  have h := on_side L k s e (k ≫ onFace L u v) (𝟙 Pt)
    (by rw [Category.assoc, onFace_vertex, Category.id_comp, Category.comp_id])
  simpa only [Category.assoc, onFace_inc] using h

/-- The chosen comparison into the original total, with source transported. -/
def displayMap {X Y : BisimplicialSet.{0}} (g : X ⟶ Y)
    (A : RealizedTable μ μ Y) {B : RealizedTable μ μ X} (e : A.reindex g = B) :
    B.display.total ⟶ A.display.total :=
  changeSource (M := ordinalSplit μ) e (A.property.regular.reindexMap g)

private theorem transported_square {X Y : BisimplicialSet.{0}} (g : X ⟶ Y)
    (A : RealizedTable μ μ Y) {B : RealizedTable μ μ X} (e : A.reindex g = B) :
    IsPullback (displayMap g A e) B.display.proj A.display.proj g := by
  subst B
  exact A.display_reindex g

private theorem transported_section {X Y : BisimplicialSet.{0}} (g : X ⟶ Y)
    (A : RealizedTable μ μ Y) {B : RealizedTable μ μ X} (e : A.reindex g = B)
    (s : Section (ordinalSplit μ) A) :
    (((ordinalComprehension μ).reindex g s).transport e).val ≫ displayMap g A e = g ≫ s.val :=
  A.reindexMap_section g e s

abbrev ambientMap := displayMap (assign L u v) (lookupTy L) (lookupTy_assign L u v)

theorem ambientSquare : IsPullback (ambientMap L u v) (ambient L).display.proj
    (lookupTy L).display.proj (assign L u v) :=
  transported_square (assign L u v) (lookupTy L) (lookupTy_assign L u v)

theorem older_map :
    (SelectedBool.value L 0 H u).val ≫ ambientMap L u v = assign L u v ≫ (older L).val := by
  rw [← older_assign L u v]
  exact transported_section (assign L u v) (lookupTy L) (lookupTy_assign L u v) (older L)

theorem newest_map :
    (SelectedBool.value L 0 H v).val ≫ ambientMap L u v = assign L u v ≫ (newest L).val := by
  rw [← newest_assign L u v]
  exact transported_section (assign L u v) (lookupTy L) (lookupTy_assign L u v) (newest L)

/-- Both branches of the prescribed union commute with the ambient comparison. -/
theorem boundary_map :
    (boundary L u v).val ≫ ambientMap L u v = onFace L u v ≫ (recOr L).val := by
  apply (cover.isPushout meet).hom_ext
  · rw [← Category.assoc, boundary_left, Category.assoc (left ≫ ends), older_map,
      assigned_side L u v left (older L) (recOr_left L)]
  · rw [← Category.assoc, boundary_right, Category.assoc (right ≫ ends), newest_map,
      assigned_side L u v right (newest L) (recOr_right L)]

private theorem boundary_ext {X Y Z : BisimplicialSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a b : TypedBoundary f g} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

/-- Pullback of the generic recursor along the actual two-point assignment. -/
theorem recOr_assign :
    (recOr L).pull (face_assign L u v) (ambientSquare L u v) = boundary L u v := by
  apply boundary_ext
  apply (ambientSquare L u v).hom_ext
  · rw [TypedBoundary.pull_val, boundary_map]
  · rw [TypedBoundary.over, TypedBoundary.over]

end

end RzkBridge.IntervalBoundary
