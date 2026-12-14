module
public import RzkBridge.Endpoints
public import RzkBridge.HornHomotopy
public import RzkBridge.ReedyLifting
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Vertical homotopies on Reedy generators

A vertical horn-preserving homotopy of the standard simplex acts on both
pieces of the exterior pushout product. It restricts on the horn piece and
leaves the horizontal boundary coordinate fixed on the other piece.
The cylinder is again a pushout, so the two actions descend to the actual
generator domain.
-/

public section

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u

private abbrev exterior : SSet.{u} ⥤ SSet.{u} ⥤ BisimplicialSet.{u} :=
  simplicialSpaceExternalProduct.{u}
private abbrev hConst : SSet.{u} ⥤ BisimplicialSet.{u} :=
  (Functor.whiskeringRight Degree (Type u) SSet.{u}).obj (Functor.const Degree)
private abbrev vConst : SSet.{u} ⥤ BisimplicialSet.{u} := Functor.const Degree

/-- Apply a simplicial cylinder map in the vertical direction of an exterior product. -/
noncomputable def exteriorVerticalHomotopy (K : SSet.{u}) {A B : SSet.{u}}
    (h : A ⊗ Δ[1] ⟶ B) :
    (simplicialSpaceExternalProduct.obj K).obj A ⊗ verticalInterval ⟶
      (simplicialSpaceExternalProduct.obj K).obj B :=
  (α_ (hConst.obj K) (vConst.obj A) verticalInterval).hom ≫ (exterior.obj K).map h

/-- In bidegree `(m, d)`, the exterior cylinder map leaves the horizontal simplex fixed. -/
@[simp]
theorem exteriorVerticalHomotopy_app_apply (K : SSet.{u}) {A B : SSet.{u}}
    (h : A ⊗ Δ[1] ⟶ B) (m d : Degree)
    (x : K.obj m) (a : A.obj d) (t : (Δ[1] : SSet.{u}).obj d) :
    ((exteriorVerticalHomotopy K h).app m).app d ((x, a), t) = (x, h.app d (a, t)) := by
  rfl

private theorem exteriorHomotopy_horiz {K L A B : SSet.{u}} (k : K ⟶ L) (h : A ⊗ Δ[1] ⟶ B) :
    ((exterior.map k).app A ▷ verticalInterval) ≫ exteriorVerticalHomotopy L h =
      exteriorVerticalHomotopy K h ≫ (exterior.map k).app B := by
  ext m d ⟨⟨x, a⟩, t⟩
  rfl

private theorem exteriorHomotopy_precomp {A B C : SSet.{u}} (K : SSet.{u})
    (j : A ⟶ B) (h : B ⊗ Δ[1] ⟶ C) :
    ((exterior.obj K).map j ▷ verticalInterval) ≫ exteriorVerticalHomotopy K h =
      exteriorVerticalHomotopy K ((j ▷ Δ[1]) ≫ h) := by
  ext m d ⟨⟨x, a⟩, t⟩
  rfl

private theorem exteriorHomotopy_postcomp {A B C : SSet.{u}} (K : SSet.{u})
    (h : A ⊗ Δ[1] ⟶ B) (j : B ⟶ C) :
    exteriorVerticalHomotopy K h ≫ (exterior.obj K).map j =
      exteriorVerticalHomotopy K (h ≫ j) := by
  ext m d ⟨⟨x, a⟩, t⟩
  rfl

private theorem exteriorHomotopy_zero {A B : SSet.{u}} (K : SSet.{u}) (h : A ⊗ Δ[1] ⟶ B) :
    verticalEndpoint ((exterior.obj K).obj A) 0 ≫ exteriorVerticalHomotopy K h =
      (exterior.obj K).map (SSet.ι₀ ≫ h) := by
  ext m d ⟨x, a⟩
  rfl

private theorem exteriorHomotopy_one {A B : SSet.{u}} (K : SSet.{u}) (h : A ⊗ Δ[1] ⟶ B) :
    verticalEndpoint ((exterior.obj K).obj A) 1 ≫ exteriorVerticalHomotopy K h =
      (exterior.obj K).map (SSet.ι₁ ≫ h) := by
  ext m d ⟨x, a⟩
  rfl

variable {K L A B : SSet.{u}} {k : K ⟶ L} {j : A ⟶ B}
    (P : simplicialSpaceExternalProduct.{u}.PushoutObjObj k j)

-- In each horizontal degree the cylinder is given by tensoring with Δ[1].
private theorem cylinderPushout :
    IsPushout ((exterior.map k).app A ▷ verticalInterval)
      ((exterior.obj K).map j ▷ verticalInterval)
      (P.inl ▷ verticalInterval) (P.inr ▷ verticalInterval) := by
  have hp := P.isPushout
  exact Functor.map_isPushout ((Functor.whiskeringRight Degree SSet.{u} SSet.{u}).obj
    (tensorRight (Δ[1] : SSet.{u}))) hp

private theorem exteriorHomotopy_compat [Mono P.ι]
    (hA : A ⊗ Δ[1] ⟶ A) (hB : B ⊗ Δ[1] ⟶ B)
    (hc : hA ≫ j = (j ▷ Δ[1]) ≫ hB) :
    ((exterior.map k).app A ▷ verticalInterval) ≫ exteriorVerticalHomotopy L hA ≫ P.inl =
      ((exterior.obj K).map j ▷ verticalInterval) ≫ exteriorVerticalHomotopy K hB ≫ P.inr := by
  rw [← cancel_mono P.ι]
  simp only [Category.assoc, P.inl_ι, P.inr_ι]
  rw [exteriorHomotopy_postcomp, hc, ← exteriorHomotopy_precomp]
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← (exterior.map k).naturality,
    MonoidalCategory.comp_whiskerRight, Category.assoc, exteriorHomotopy_horiz]

-- The horn restriction and the unrestricted boundary homotopy agree on the overlap.
private noncomputable def restrictExteriorHomotopy [Mono P.ι]
    (hA : A ⊗ Δ[1] ⟶ A) (hB : B ⊗ Δ[1] ⟶ B)
    (hc : hA ≫ j = (j ▷ Δ[1]) ≫ hB) :
    P.pt ⊗ verticalInterval ⟶ P.pt :=
  (cylinderPushout P).desc
    (exteriorVerticalHomotopy L hA ≫ P.inl) (exteriorVerticalHomotopy K hB ≫ P.inr)
    (exteriorHomotopy_compat P hA hB hc)

private theorem restrictExteriorHomotopy_ι [Mono P.ι]
    (hA : A ⊗ Δ[1] ⟶ A) (hB : B ⊗ Δ[1] ⟶ B)
    (hc : hA ≫ j = (j ▷ Δ[1]) ≫ hB) :
    restrictExteriorHomotopy P hA hB hc ≫ P.ι =
      (P.ι ▷ verticalInterval) ≫ exteriorVerticalHomotopy L hB := by
  apply (cylinderPushout P).hom_ext
  · rw [restrictExteriorHomotopy, ← Category.assoc, (cylinderPushout P).inl_desc]
    rw [Category.assoc, P.inl_ι, exteriorHomotopy_postcomp, hc, ← exteriorHomotopy_precomp]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, P.inl_ι]
  · rw [restrictExteriorHomotopy, ← Category.assoc, (cylinderPushout P).inr_desc]
    rw [Category.assoc, P.inr_ι]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, P.inr_ι, exteriorHomotopy_horiz]

private theorem restrictExteriorHomotopy_zero [Mono P.ι]
    (hA : A ⊗ Δ[1] ⟶ A) (hB : B ⊗ Δ[1] ⟶ B)
    (hc : hA ≫ j = (j ▷ Δ[1]) ≫ hB) :
    (verticalEndpoint P.pt 0 ≫ restrictExteriorHomotopy P hA hB hc) ≫ P.ι =
      P.ι ≫ (exterior.obj L).map (SSet.ι₀ ≫ hB) := by
  rw [Category.assoc, restrictExteriorHomotopy_ι, verticalEndpoint_whiskerRight_assoc,
    exteriorHomotopy_zero]

private theorem restrictExteriorHomotopy_one [Mono P.ι]
    (hA : A ⊗ Δ[1] ⟶ A) (hB : B ⊗ Δ[1] ⟶ B)
    (hc : hA ≫ j = (j ▷ Δ[1]) ≫ hB) :
    (verticalEndpoint P.pt 1 ≫ restrictExteriorHomotopy P hA hB hc) ≫ P.ι =
      P.ι ≫ (exterior.obj L).map (SSet.ι₁ ≫ hB) := by
  rw [Category.assoc, restrictExteriorHomotopy_ι, verticalEndpoint_whiskerRight_assoc,
    exteriorHomotopy_one]

/-- A vertical zigzag from the identity of a generator's domain to its reset. -/
structure GeneratorHomotopy {X Y : BisimplicialSet.{u}} (j : X ⟶ Y) where
  reset : Y ⟶ X
  first : X ⊗ verticalInterval ⟶ X
  second : X ⊗ verticalInterval ⟶ X
  start : verticalEndpoint X 0 ≫ first = 𝟙 X
  finish : verticalEndpoint X 0 ≫ second = j ≫ reset
  meet : verticalEndpoint X 1 ≫ first = verticalEndpoint X 1 ≫ second

/-- The chosen exterior pushout product of a horizontal boundary and a vertical horn. -/
noncomputable abbrev boundaryHornPushout (m n : ℕ) (i : Fin (n + 2)) :=
  Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct.{u}
    (SSet.boundary m).ι (SSet.horn (n + 1) i).ι

private theorem mono_boundaryHornPushout (m n : ℕ) (i : Fin (n + 2)) :
    Mono (boundaryHornPushout.{u} m n i).ι :=
  mono_of_reedyGeneratingTrivialCofibrations
    (MorphismProperty.ofHoms.mk (⟨m, n, i⟩ : ℕ × (k : ℕ) × Fin (k + 2)))

/-- Reset to vertex `i` in the vertical direction, and restrict the vertical
homotopy zigzag to the boundary–horn domain. -/
noncomputable def generatorHomotopy (m n : ℕ) (i : Fin (n + 2)) :
    GeneratorHomotopy (boundaryHornPushout.{u} m n i).ι := by
  let P := boundaryHornPushout.{u} m n i
  letI : Mono P.ι := mono_boundaryHornPushout m n i
  let F := simplicialSpaceExternalProduct.{u}.obj (Δ[m] : SSet.{u})
  let r := F.map (hornReset n i) ≫ P.inl
  refine
    { reset := r
      first := restrictExteriorHomotopy P (hornHomotopyH n i) (simplexHornHomotopyH n i)
        (hornHomotopyH_ι n i)
      second := restrictExteriorHomotopy P (hornHomotopyK n i) (simplexHornHomotopyK n i)
        (hornHomotopyK_ι n i)
      start := ?_
      finish := ?_
      meet := ?_ }
  · apply (cancel_mono P.ι).1
    rw [restrictExteriorHomotopy_zero, simplexHornHomotopyH_zero]
    change P.ι ≫ F.map (𝟙 _) = 𝟙 _ ≫ P.ι
    rw [F.map_id, Category.comp_id, Category.id_comp]
  · apply (cancel_mono P.ι).1
    rw [restrictExteriorHomotopy_zero, simplexHornHomotopyK_zero]
    change P.ι ≫ F.map (hornReset n i ≫ (SSet.horn (n + 1) i).ι) = (P.ι ≫ r) ≫ P.ι
    simp only [r, F, Category.assoc, P.inl_ι, Functor.map_comp]
  · apply (cancel_mono P.ι).1
    rw [restrictExteriorHomotopy_one, restrictExteriorHomotopy_one, simplexHornHomotopy_one]

/-- The reset fixes the horizontal coordinate and resets the vertical coordinate to `i`. -/
theorem generatorHomotopy_reset_ι (m n : ℕ) (i : Fin (n + 2)) :
    (generatorHomotopy.{u} m n i).reset ≫ (boundaryHornPushout m n i).ι =
      (simplicialSpaceExternalProduct.obj (Δ[m] : SSet.{u})).map
        (hornReset n i ≫ (SSet.horn (n + 1) i).ι) := by
  change (_ ≫ (boundaryHornPushout m n i).inl) ≫ (boundaryHornPushout m n i).ι = _
  rw [Category.assoc, Functor.PushoutObjObj.inl_ι, Functor.map_comp]

/-- The first cylinder map agrees with the ambient exterior homotopy after inclusion. -/
theorem generatorHomotopy_first_ι (m n : ℕ) (i : Fin (n + 2)) :
    (generatorHomotopy.{u} m n i).first ≫ (boundaryHornPushout m n i).ι =
      ((boundaryHornPushout m n i).ι ▷ verticalInterval) ≫
        exteriorVerticalHomotopy (Δ[m] : SSet.{u}) (simplexHornHomotopyH n i) := by
  let P := boundaryHornPushout.{u} m n i
  let : Mono P.ι := mono_boundaryHornPushout m n i
  exact restrictExteriorHomotopy_ι P _ _ (hornHomotopyH_ι n i)

/-- The second cylinder map agrees with the ambient exterior homotopy after inclusion. -/
theorem generatorHomotopy_second_ι (m n : ℕ) (i : Fin (n + 2)) :
    (generatorHomotopy.{u} m n i).second ≫ (boundaryHornPushout m n i).ι =
      ((boundaryHornPushout m n i).ι ▷ verticalInterval) ≫
        exteriorVerticalHomotopy (Δ[m] : SSet.{u}) (simplexHornHomotopyK n i) := by
  let P := boundaryHornPushout.{u} m n i
  let : Mono P.ι := mono_boundaryHornPushout m n i
  exact restrictExteriorHomotopy_ι P _ _ (hornHomotopyK_ι n i)

/-- Every actual Reedy generating trivial cofibration has the vertical reset zigzag. -/
theorem exists_generatorHomotopy {X Y : BisimplicialSet.{u}} {j : X ⟶ Y}
    (hj : reedyGeneratingTrivialCofibrations j) : Nonempty (GeneratorHomotopy j) := by
  rcases hj with ⟨⟨m, n, i⟩⟩
  exact ⟨generatorHomotopy m n i⟩

variable {X Y : BisimplicialSet.{u}}

/-- The ambient homotopies preserve the subobject but need not fix it. -/
structure VerticalDeformation (j : X ⟶ Y) where
  reset : Y ⟶ X
  ambient : GeneratorHomotopy (𝟙 Y)
  factor : ambient.reset = reset ≫ j
  first : X ⊗ verticalInterval ⟶ X
  second : X ⊗ verticalInterval ⟶ X
  first_over : first ≫ j = (j ▷ verticalInterval) ≫ ambient.first
  second_over : second ≫ j = (j ▷ verticalInterval) ≫ ambient.second

/-- A generator admits a vertical deformation of the pair. -/
theorem exists_generatorDeformation {j : X ⟶ Y} (hj : reedyGeneratingTrivialCofibrations j) :
    Nonempty (VerticalDeformation j) := by
  rcases hj with ⟨⟨m, n, i⟩⟩
  let g := generatorHomotopy.{u} m n i
  let H := exteriorVerticalHomotopy (Δ[m] : SSet.{u}) (simplexHornHomotopyH n i)
  let K := exteriorVerticalHomotopy (Δ[m] : SSet.{u}) (simplexHornHomotopyK n i)
  let r := g.reset ≫ (boundaryHornPushout m n i).ι
  refine ⟨g.reset, ⟨r, H, K, ?_, ?_, ?_⟩, rfl, g.first, g.second,
    generatorHomotopy_first_ι m n i, generatorHomotopy_second_ι m n i⟩
  · rw [exteriorHomotopy_zero, simplexHornHomotopyH_zero, CategoryTheory.Functor.map_id]
  · rw [Category.id_comp, exteriorHomotopy_zero, simplexHornHomotopyK_zero]
    exact (generatorHomotopy_reset_ι m n i).symm
  · rw [exteriorHomotopy_one, exteriorHomotopy_one, simplexHornHomotopy_one]

end RzkBridge
