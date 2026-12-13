module

public import RzkBridge.GeneratorTransport
public import RzkBridge.VerticalComparison

/-!
# Relative correction of generator transport

Start with a lift on the reset pullback. Lift the two legs in reverse
order with prescribed values on the subobject. Comparing these lifts to
the chosen forward transport gives a path over the fixed base. This
path is stationary on the prescribed part of the test.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {A B X Y E : BisimplicialSet.{u}} {p : E ⟶ X}

/-- A path in the first projection of a pullback gives a path upstairs
when the second coordinate is fixed. -/
theorem RelativeVerticalPath.inPullback {i : A ⟶ B} {r : Y ⟶ X} {y : B ⟶ Y}
    {v v' : B ⟶ pullback p r}
    (h : RelativeVerticalPath i p (y ≫ r) (v ≫ pullback.fst p r) (v' ≫ pullback.fst p r))
    (hv : v ≫ pullback.snd p r = y) (hv' : v' ≫ pullback.snd p r = y) :
    RelativeVerticalPath i (pullback.snd p r) y v v' := by
  obtain ⟨a, a₀, a₁, ha, hi⟩ := h
  let b := pullback.lift a (fst B verticalInterval ≫ y) (ha.trans (Category.assoc _ _ _).symm)
  have bf : b ≫ pullback.fst p r = a := pullback.lift_fst _ _ _
  have bs : b ≫ pullback.snd p r = fst B verticalInterval ≫ y := pullback.lift_snd _ _ _
  refine ⟨b, ?_, ?_, bs, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, bf, a₀]
    · rw [Category.assoc, bs, verticalEndpoint_fst_assoc, hv]
  · apply pullback.hom_ext
    · rw [Category.assoc, bf, a₁]
    · rw [Category.assoc, bs, verticalEndpoint_fst_assoc, hv']
  · apply pullback.hom_ext
    · simp only [Category.assoc, bf, hi]
    · simp only [Category.assoc, bs, hv, CartesianMonoidalCategory.whiskerRight_fst_assoc]

namespace GeneratorTransport

variable {j : X ⟶ Y} {g : GeneratorHomotopy j}

/-- The transported comparison has relative lifting up to a vertical
homotopy over the target. No retraction of the generator is needed. -/
theorem exists_correction (t : GeneratorTransport g p) (hp : IsReedyFibration p)
    (i : A ⟶ B) [Mono i] (x : B ⟶ X) (u : A ⟶ E) (v : B ⟶ pullback p g.reset)
    (hu : u ≫ p = i ≫ x) (hv : v ≫ pullback.snd p g.reset = x ≫ j)
    (hc : u ≫ t.comparison = i ≫ v) :
    ∃ b : B ⟶ E, b ≫ p = x ∧ i ≫ b = u ∧
      RelativeVerticalPath i (pullback.snd p g.reset) (x ≫ j) v (b ≫ t.comparison) := by
  let v₀ := v ≫ pullback.fst p g.reset
  let H := (x ▷ verticalInterval) ≫ g.first
  let K := (x ▷ verticalInterval) ≫ g.second
  have H₀ : verticalEndpoint B 0 ≫ H = x := by
    simp only [H, verticalEndpoint_whiskerRight_assoc, g.start, Category.comp_id]
  have K₀ : verticalEndpoint B 0 ≫ K = (x ≫ j) ≫ g.reset := by
    simp only [K, verticalEndpoint_whiskerRight_assoc, g.finish, Category.assoc]
  have meetHK : verticalEndpoint B 1 ≫ H = verticalEndpoint B 1 ≫ K := by
    simp only [H, K, verticalEndpoint_whiskerRight_assoc, g.meet]
  -- Lift K starting at the reset point and H from the shared endpoint.
  obtain ⟨k, k₀, ki, kp⟩ := exists_relativeVerticalHomotopyLift i 0 hp v₀
    ((u ▷ verticalInterval) ≫ t.second) K
    (by simp only [v₀, ← Category.assoc i v, ← hc, Category.assoc u t.comparison,
          comparison_fst, endpoint, verticalEndpoint_whiskerRight_assoc])
    (by rw [K₀, show v₀ = v ≫ _ from rfl, Category.assoc, pullback.condition, ← Category.assoc, hv])
    (by simp only [K, Category.assoc, t.second_proj, ← MonoidalCategory.comp_whiskerRight_assoc, hu])
  obtain ⟨h, h₁, hi, hp'⟩ := exists_relativeVerticalHomotopyLift i 1 hp
    (verticalEndpoint B 1 ≫ k) ((u ▷ verticalInterval) ≫ t.first) H
    (by rw [← verticalEndpoint_whiskerRight_assoc, ki, verticalEndpoint_whiskerRight_assoc,
          verticalEndpoint_whiskerRight_assoc, t.meet])
    (by rw [Category.assoc, kp, meetHK])
    (by simp only [H, Category.assoc, t.first_proj, ← MonoidalCategory.comp_whiskerRight_assoc, hu])
  let b := verticalEndpoint B 0 ≫ h
  have bp : b ≫ p = x := by simp only [b, Category.assoc, hp', H₀]
  have bi : i ≫ b = u := by
    simp only [b, ← verticalEndpoint_whiskerRight_assoc i, hi,
      verticalEndpoint_whiskerRight_assoc u, t.start, Category.comp_id]
  refine ⟨b, bp, bi, RelativeVerticalPath.inPullback ?_ hv
    (by rw [Category.assoc, comparison_snd, ← Category.assoc, bp])⟩
  -- Compare h and k with the forward choices, relative to A.
  let h' := (b ▷ verticalInterval) ≫ t.first
  let k' := (b ▷ verticalInterval) ≫ t.second
  have h'₀ : verticalEndpoint B 0 ≫ h' = b := by
    simp only [h', verticalEndpoint_whiskerRight_assoc, t.start, Category.comp_id]
  have h'₁ : verticalEndpoint B 1 ≫ h' = verticalEndpoint B 1 ≫ k' := by
    simp only [h', k', verticalEndpoint_whiskerRight_assoc, t.meet]
  have initial : RelativeVerticalPath i p (verticalEndpoint B 0 ≫ H)
      (verticalEndpoint B 0 ≫ h) (verticalEndpoint B 0 ≫ h') := by
    rw [H₀, h'₀]
    refine ⟨fst B verticalInterval ≫ b, verticalEndpoint_fst_assoc _ _ _,
      verticalEndpoint_fst_assoc _ _ _, ?_, ?_⟩
    · rw [Category.assoc, bp]
    · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have firstPath := compare_vertical_lifts i hp H h h' hp'
    (by simp only [h', H, Category.assoc, t.first_proj,
      ← MonoidalCategory.comp_whiskerRight_assoc, bp])
    (by simp only [h', hi, ← MonoidalCategory.comp_whiskerRight_assoc, bi])
    0 1 initial
  rw [meetHK, h₁, h'₁] at firstPath
  have secondPath := compare_vertical_lifts i hp K k k' kp
    (by simp only [k', K, Category.assoc, t.second_proj,
      ← MonoidalCategory.comp_whiskerRight_assoc, bp])
    (by simp only [k', ki, ← MonoidalCategory.comp_whiskerRight_assoc, bi])
    1 0 firstPath
  rw [K₀, k₀] at secondPath
  rw [Category.assoc b, comparison_fst]
  simpa only [k', verticalEndpoint_whiskerRight_assoc, endpoint] using secondPath

end GeneratorTransport
end RzkBridge
