module

public import RzkBridge.VerticalLifting
public import RzkBridge.VerticalSides
import Mathlib.CategoryTheory.Adhesive.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Relative comparison of vertical lifts

Two lifts of a vertical homotopy that agree on a subobject can be compared at
either end. A relative path at one end extends in the homotopy direction,
fixing both sides of the path and the entire cylinder on the subobject.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u

variable {A B E X : BisimplicialSet.{u}}

/-- A vertical path between two lifts over the same base, constant on the
subobject given by `i`. -/
@[expose] def RelativeVerticalPath (i : A ⟶ B) (p : E ⟶ X) (x : B ⟶ X)
    (u v : B ⟶ E) : Prop :=
  ∃ h : B ⊗ verticalInterval ⟶ E,
    verticalEndpoint B 0 ≫ h = u ∧ verticalEndpoint B 1 ≫ h = v ∧
    h ≫ p = fst B verticalInterval ≫ x ∧
    (i ▷ verticalInterval) ≫ h = fst A verticalInterval ≫ i ≫ u

private noncomputable abbrev sidePushout (i : A ⟶ B) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i verticalSidesInclusion

-- Taking the cylinder of the prescribed boundary again gives a pushout.
private theorem sideCylinderPushout (i : A ⟶ B) :
    IsPushout ((i ▷ verticalSides) ▷ verticalInterval)
      ((A ◁ verticalSidesInclusion) ▷ verticalInterval)
      ((sidePushout i).inl ▷ verticalInterval) ((sidePushout i).inr ▷ verticalInterval) :=
  Functor.map_isPushout ((Functor.whiskeringRight Degree SSet.{u} SSet.{u}).obj
    (tensorRight (Δ[1] : SSet.{u}))) (sidePushout i).isPushout

private theorem side_cases : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide

/-- A relative comparison of two lifts at vertex `e` extends to vertex `e'`.
The lifts must agree along `i` throughout the original vertical homotopy. -/
theorem compare_vertical_lifts (i : A ⟶ B) [Mono i] {p : E ⟶ X}
    (hp : IsReedyFibration p) (H : B ⊗ verticalInterval ⟶ X)
    (u v : B ⊗ verticalInterval ⟶ E) (hu : u ≫ p = H) (hv : v ≫ p = H)
    (hi : (i ▷ verticalInterval) ≫ u = (i ▷ verticalInterval) ≫ v) (e e' : Fin 2)
    (h : RelativeVerticalPath i p (verticalEndpoint B e ≫ H)
      (verticalEndpoint B e ≫ u) (verticalEndpoint B e ≫ v)) :
    RelativeVerticalPath i p (verticalEndpoint B e' ≫ H)
      (verticalEndpoint B e' ≫ u) (verticalEndpoint B e' ≫ v) := by
  obtain ⟨a, ha₀, ha₁, hap, hai⟩ := h
  let P := sidePushout i
  let : Mono P.ι := show Mono ((Arrow.mk i □ Arrow.mk verticalSidesInclusion).hom) by
    let : Mono (Arrow.mk i).hom := inferInstanceAs (Mono i)
    let : Mono (Arrow.mk verticalSidesInclusion.{u}).hom :=
      inferInstanceAs (Mono verticalSidesInclusion.{u})
    infer_instance
  let stationary := (fst A verticalInterval ▷ verticalInterval) ≫ (i ▷ verticalInterval) ≫ u
  let base := (fst B verticalInterval ▷ verticalInterval) ≫ H
  let push := sideCylinderPushout i
  have agree : ((i ▷ verticalSides) ▷ verticalInterval) ≫ verticalSideCylinder u v =
      ((A ◁ verticalSidesInclusion) ▷ verticalInterval) ≫ stationary := by
    apply verticalSideCylinder_hom_ext
    intro j
    simp only [stationary, ← comp_whiskerRight_assoc, verticalSide_whiskerRight,
      verticalSide_inclusion_assoc, verticalEndpoint_fst_assoc]
    rw [comp_whiskerRight, Category.assoc]
    rcases side_cases j with rfl | rfl
    · rw [verticalSideCylinder_zero]
    · rw [verticalSideCylinder_one, hi]
  let boundary := push.desc (verticalSideCylinder u v) stationary agree
  have left : (P.inl ▷ verticalInterval) ≫ boundary = verticalSideCylinder u v :=
    push.inl_desc _ _ _
  have right : (P.inr ▷ verticalInterval) ≫ boundary = stationary := push.inr_desc _ _ _
  have boundary_a : P.ι ≫ a = verticalEndpoint P.pt e ≫ boundary := by
    apply P.hom_ext
    · rw [P.inl_ι_assoc, ← verticalEndpoint_whiskerRight_assoc P.inl, left]
      apply verticalSide_hom_ext
      intro j
      change verticalSide B j ≫ (B ◁ verticalSidesInclusion) ≫ a =
        verticalSide B j ≫ verticalEndpoint (B ⊗ verticalSides) e ≫ verticalSideCylinder u v
      rw [verticalSide_inclusion_assoc, ← verticalEndpoint_whiskerRight_assoc (verticalSide B j)]
      rcases side_cases j with rfl | rfl
      · rw [ha₀, verticalSideCylinder_zero]
      · rw [ha₁, verticalSideCylinder_one]
    · rw [P.inr_ι_assoc, curriedTensor_map_app, ← verticalEndpoint_whiskerRight_assoc P.inr, right]
      simpa only [stationary, verticalEndpoint_whiskerRight_assoc] using hai
  have boundary_p : boundary ≫ p = (P.ι ▷ verticalInterval) ≫ base := by
    apply push.hom_ext
    · rw [← Category.assoc, left, ← comp_whiskerRight_assoc, P.inl_ι, curriedTensor_obj_map]
      apply verticalSideCylinder_hom_ext
      intro j
      simp only [base, ← comp_whiskerRight_assoc, verticalSide_inclusion_assoc,
        verticalEndpoint_fst, id_whiskerRight, Category.id_comp]
      rcases side_cases j with rfl | rfl
      · rw [verticalSideCylinder_zero_assoc, hu]
      · rw [verticalSideCylinder_one_assoc, hv]
    · rw [← Category.assoc, right, ← comp_whiskerRight_assoc, P.inr_ι, curriedTensor_map_app]
      simp only [stationary, base, Category.assoc, hu, ← comp_whiskerRight_assoc,
        CartesianMonoidalCategory.whiskerRight_fst]
  have a_p : a ≫ p = verticalEndpoint (B ⊗ verticalInterval) e ≫ base := by
    simpa only [base, verticalEndpoint_whiskerRight_assoc] using hap
  obtain ⟨k, _, hk, hkp⟩ := exists_relativeVerticalHomotopyLift P.ι e hp a boundary base
    boundary_a a_p boundary_p
  have hkLeft : ((B ◁ verticalSidesInclusion) ▷ verticalInterval) ≫ k =
      verticalSideCylinder u v := by
    rw [← left, ← hk, ← comp_whiskerRight_assoc, P.inl_ι, curriedTensor_obj_map]
  have hkRight : ((i ▷ verticalInterval) ▷ verticalInterval) ≫ k = stationary := by
    rw [← right, ← hk, ← comp_whiskerRight_assoc, P.inr_ι, curriedTensor_map_app]
  have side (j : Fin 2) :
      verticalEndpoint B j ≫ verticalEndpoint (B ⊗ verticalInterval) e' ≫ k =
        verticalEndpoint B e' ≫ (verticalSide B j ▷ verticalInterval) ≫ verticalSideCylinder u v := by
    rw [← verticalEndpoint_whiskerRight_assoc (verticalEndpoint B j), ← verticalSide_inclusion B j,
      comp_whiskerRight, Category.assoc, hkLeft]
  refine ⟨verticalEndpoint (B ⊗ verticalInterval) e' ≫ k, (side 0).trans ?_,
    (side 1).trans ?_, ?_, ?_⟩
  · rw [verticalSideCylinder_zero]
  · rw [verticalSideCylinder_one]
  · simp only [Category.assoc, hkp, base, verticalEndpoint_whiskerRight_assoc]
  · rw [← verticalEndpoint_whiskerRight_assoc, hkRight]
    simp only [stationary, verticalEndpoint_whiskerRight_assoc]

end RzkBridge
