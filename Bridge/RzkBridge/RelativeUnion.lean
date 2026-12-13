module

public import RzkBridge.VerticalComparison
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Relative extension from a union

A vertical path on one subobject extends to a homotopy on the ambient object
that fixes a second subobject, provided the path is constant on their intersection.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u

variable {T B U F Y : BisimplicialSet.{u}}

/-- Replace the restriction of a lift on `B` along the prescribed vertical path,
retaining its restriction on `T` when the path is stationary on their intersection. -/
theorem exists_relativeUnion {q : F ⟶ Y} (l : T ⟶ U) (k : B ⟶ U) [Mono l] [Mono k]
    (hq : IsReedyFibration q) (y : U ⟶ Y) (s : U ⟶ F) (a : B ⟶ F) (hs : s ≫ q = y)
    (h : RelativeVerticalPath (pullback.snd l k) q (k ≫ y) (k ≫ s) a) :
    ∃ s' : U ⟶ F, s' ≫ q = y ∧ l ≫ s' = l ≫ s ∧ k ≫ s' = a := by
  obtain ⟨path, h₀, h₁, hqPath, hIntersection⟩ := h
  let P := pushout (pullback.fst l k) (pullback.snd l k)
  let i : P ⟶ U := pushout.desc l k pullback.condition
  let : Mono i := Adhesive.desc_mono_of_mono
  let left : T ⟶ P := pushout.inl _ _
  let right : B ⟶ P := pushout.inr _ _
  have hLeft : left ≫ i = l := pushout.inl_desc _ _ _
  have hRight : right ≫ i = k := pushout.inr_desc _ _ _
  have union : IsPushout (pullback.fst l k) (pullback.snd l k) left right :=
    IsPushout.of_hasPushout _ _
  have cylinder : IsPushout (pullback.fst l k ▷ verticalInterval)
      (pullback.snd l k ▷ verticalInterval) (left ▷ verticalInterval)
      (right ▷ verticalInterval) :=
    Functor.map_isPushout ((Functor.whiskeringRight Degree SSet.{u} SSet.{u}).obj
      (tensorRight (Δ[1] : SSet.{u}))) union
  let stationary := fst T verticalInterval ≫ l ≫ s
  have agree : (pullback.fst l k ▷ verticalInterval) ≫ stationary =
      (pullback.snd l k ▷ verticalInterval) ≫ path := by
    dsimp only [stationary]
    rw [hIntersection, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      pullback.condition_assoc]
  let boundary := cylinder.desc stationary path agree
  have hBoundaryLeft : (left ▷ verticalInterval) ≫ boundary = stationary :=
    cylinder.inl_desc _ _ _
  have hBoundaryRight : (right ▷ verticalInterval) ≫ boundary = path :=
    cylinder.inr_desc _ _ _
  have hStart : i ≫ s = verticalEndpoint P 0 ≫ boundary := by
    apply union.hom_ext
    · rw [← Category.assoc, hLeft, ← verticalEndpoint_whiskerRight_assoc, hBoundaryLeft]
      simp only [stationary, verticalEndpoint_fst_assoc]
    · rw [← Category.assoc, hRight, ← verticalEndpoint_whiskerRight_assoc,
        hBoundaryRight, h₀]
  let base := fst U verticalInterval ≫ y
  have hBaseBoundary : boundary ≫ q = (i ▷ verticalInterval) ≫ base := by
    dsimp only [base]
    apply cylinder.hom_ext
    · rw [← Category.assoc, hBoundaryLeft, ← comp_whiskerRight_assoc, hLeft,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      simp only [stationary, Category.assoc, hs]
    · rw [← Category.assoc, hBoundaryRight, hqPath, ← comp_whiskerRight_assoc, hRight,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
  obtain ⟨H, _, hRestrict, hBase⟩ := exists_relativeVerticalHomotopyLift i 0 hq s boundary base
    hStart (by simpa only [base, verticalEndpoint_fst_assoc] using hs)
    hBaseBoundary
  have hLiftLeft : (l ▷ verticalInterval) ≫ H = stationary := by
    rw [← hLeft, comp_whiskerRight, Category.assoc, hRestrict, hBoundaryLeft]
  have hLiftRight : (k ▷ verticalInterval) ≫ H = path := by
    rw [← hRight, comp_whiskerRight, Category.assoc, hRestrict, hBoundaryRight]
  refine ⟨verticalEndpoint U 1 ≫ H, ?_, ?_, ?_⟩
  · simp only [Category.assoc, hBase, base, verticalEndpoint_fst_assoc]
  · rw [← verticalEndpoint_whiskerRight_assoc, hLiftLeft]
    simp only [stationary, verticalEndpoint_fst_assoc]
  · rw [← verticalEndpoint_whiskerRight_assoc, hLiftRight, h₁]

end RzkBridge
