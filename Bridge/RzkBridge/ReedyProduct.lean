import RzkBridge.GeneratorTransport
import RzkBridge.SectionAdjunction

/-!
# Relative Reedy fibrancy of the dependent product

A boundary–horn generator has an ambient zigzag from the identity to
a map factoring through its domain. Both legs preserve that domain.
Lift the zigzag through a Reedy fibration. On the resulting pullback
the preserved subobject is the entire inverse image of the original one.
Lifting in reverse relative to that subobject gives the required diagonal.
-/

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u v

variable {A B X Y E F Γ : BisimplicialSet.{u}}

namespace VerticalDeformation

variable {i : A ⟶ B} {j : X ⟶ Y} {a : A ⟶ X} {b : B ⟶ Y}

private theorem restrictLeg (s : IsPullback i a b j)
    {H : Y ⊗ verticalInterval ⟶ Y} {h : X ⊗ verticalInterval ⟶ X}
    (hj : h ≫ j = (j ▷ verticalInterval) ≫ H)
    {k : B ⊗ verticalInterval ⟶ B} (hk : k ≫ b = (b ▷ verticalInterval) ≫ H) :
    ∃ l : A ⊗ verticalInterval ⟶ A, l ≫ i = (i ▷ verticalInterval) ≫ k := by
  have eq : (i ▷ verticalInterval) ≫ k ≫ b =
      (a ▷ verticalInterval) ≫ h ≫ j := by
    rw [hk, hj, ← comp_whiskerRight_assoc, s.w, comp_whiskerRight_assoc]
  exact ⟨s.lift ((i ▷ verticalInterval) ≫ k) ((a ▷ verticalInterval) ≫ h)
    (by simpa only [Category.assoc] using eq), s.lift_fst _ _ _⟩

/-- Both lifted legs restrict by the pullback property. The final endpoint
lands in the subobject. No retraction is required. -/
theorem baseChange (d : VerticalDeformation j) (s : IsPullback i a b j)
    (hb : IsReedyFibration b) : Nonempty (VerticalDeformation i) := by
  obtain ⟨t⟩ := d.ambient.transport hb
  obtain ⟨h, hh⟩ := restrictLeg s d.first_over t.first_proj
  obtain ⟨k, hk⟩ := restrictLeg s d.second_over t.second_proj
  have eq : t.endpoint ≫ b = (b ≫ d.reset) ≫ j := by
    rw [t.endpoint_proj, Category.id_comp, d.factor, Category.assoc]
  let r := s.lift t.endpoint (b ≫ d.reset) eq
  refine ⟨r, ⟨t.endpoint, t.first, t.second, t.start, ?_, t.meet⟩,
    (s.lift_fst _ _ _).symm, h, k, hh, hk⟩
  rw [Category.id_comp]
  rfl

/-- Reverse the two legs through the right-hand fibration. At every time
on the side use the prescribed top map after the restricted homotopy. -/
theorem lifting [Mono i] (d : VerticalDeformation i) {q : F ⟶ E}
    (hq : IsReedyFibration q) : HasLiftingProperty i q := by
  refine ⟨fun {u v} sq => ?_⟩
  have finish : verticalEndpoint B 0 ≫ d.ambient.second = d.reset ≫ i := by
    rw [d.ambient.finish, Category.id_comp, d.factor]
  have sideFinish : verticalEndpoint A 0 ≫ d.second = i ≫ d.reset := by
    apply (cancel_mono i).1
    rw [Category.assoc, d.second_over, verticalEndpoint_whiskerRight_assoc,
      finish, Category.assoc]
  have sideMeet : verticalEndpoint A 1 ≫ d.first = verticalEndpoint A 1 ≫ d.second := by
    apply (cancel_mono i).1
    rw [Category.assoc, Category.assoc, d.first_over, d.second_over,
      verticalEndpoint_whiskerRight_assoc, verticalEndpoint_whiskerRight_assoc, d.ambient.meet]
  have sideStart : verticalEndpoint A 0 ≫ d.first = 𝟙 A := by
    apply (cancel_mono i).1
    rw [Category.assoc, d.first_over, verticalEndpoint_whiskerRight_assoc,
      d.ambient.start, Category.comp_id, Category.id_comp]
  obtain ⟨k, _, ki, kq⟩ := exists_relativeVerticalHomotopyLift i 0 hq
    (d.reset ≫ u) (d.second ≫ u) (d.ambient.second ≫ v)
    (by rw [← Category.assoc, ← Category.assoc, sideFinish])
    (by rw [Category.assoc, sq.w, ← Category.assoc, ← Category.assoc, finish])
    (by rw [Category.assoc, sq.w, ← Category.assoc, d.second_over, Category.assoc])
  obtain ⟨h, _, hi, hq'⟩ := exists_relativeVerticalHomotopyLift i 1 hq
    (verticalEndpoint B 1 ≫ k) (d.first ≫ u) (d.ambient.first ≫ v)
    (by rw [← verticalEndpoint_whiskerRight_assoc, ki, ← Category.assoc,
      ← Category.assoc, sideMeet])
    (by rw [Category.assoc, kq, ← Category.assoc, ← Category.assoc, d.ambient.meet])
    (by rw [Category.assoc, sq.w, ← Category.assoc, d.first_over, Category.assoc])
  refine CommSq.HasLift.mk' ⟨verticalEndpoint B 0 ≫ h, ?_, ?_⟩
  · rw [← verticalEndpoint_whiskerRight_assoc, hi, ← Category.assoc, sideStart, Category.id_comp]
  · rw [Category.assoc, hq', ← Category.assoc, d.ambient.start, Category.id_comp]

end VerticalDeformation

/-- Pulling a boundary–horn generator back along a relative Reedy
fibration preserves lifting against every relative Reedy fibration. -/
theorem hasLiftingProperty_of_reedyGenerator_pullback
    {i : A ⟶ B} {j : X ⟶ Y} {a : A ⟶ X} {b : B ⟶ Y} {q : F ⟶ E}
    (s : IsPullback i a b j) (hj : reedyGeneratingTrivialCofibrations j)
    (hb : IsReedyFibration b) (hq : IsReedyFibration q) : HasLiftingProperty i q := by
  have : Mono i := s.mono_fst_of_mono (mono_of_reedyGeneratingTrivialCofibrations hj)
  obtain ⟨d⟩ := exists_generatorDeformation hj
  obtain ⟨lifted⟩ := d.baseChange s hb
  exact lifted.lifting hq

namespace DependentProduct

open SmallReedyDisplay

variable {p : E ⟶ Γ} {q : F ⟶ E}

/-- The actual change-of-test map in the section adjunction. Its right
projection is unchanged, and its left projection is over the generator. -/
theorem generator_lifting (hp : IsReedyFibration p) (hq : IsReedyFibration q)
    {j : X ⟶ Y} (hj : reedyGeneratingTrivialCofibrations j) (y : Y ⟶ Γ) :
    HasLiftingProperty (pullback.map (j ≫ y) p y p j (𝟙 E) (𝟙 Γ) (by simp) (by simp)) q := by
  let i := pullback.map (j ≫ y) p y p j (𝟙 E) (𝟙 Γ) (by simp) (by simp)
  have s : IsPullback (pullback.fst (j ≫ y) p) i j (pullback.fst y p) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback y p)
    · rw [show i ≫ pullback.snd y p = pullback.snd (j ≫ y) p by simp [i, pullback.map]]
      exact IsPullback.of_hasPullback _ _
    · simp [i, pullback.map]
  exact hasLiftingProperty_of_reedyGenerator_pullback s.flip hj
    (isReedyFibration_of_isPullback (IsPullback.of_hasPullback y p).flip hp) hq

/-- Relative Π closure needs both fibrations. The base can be arbitrary
and the indexing family need not be monic. -/
theorem reedy (hp : IsReedyFibration p) (hq : IsReedyFibration q) :
    IsReedyFibration (proj p q) := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
  intro X Y j hj
  refine ⟨fun {x y} sq => ?_⟩
  let top : Over (proj p q) (j ≫ y) := ⟨x, sq.w⟩
  let u := applyLift p q (j ≫ y) top
  let i := pullback.map (j ≫ y) p y p j (𝟙 E) (𝟙 Γ) (by simp) (by simp)
  have s : CommSq u.val i q (pullback.snd y p) :=
    ⟨by rw [u.property]; simp [i, pullback.map]⟩
  have : s.HasLift := (generator_lifting hp hq hj y).sq_hasLift s
  let t : Over q (pullback.snd y p) := ⟨s.lift, s.fac_right⟩
  have restriction : pullLift p q y j t = u := Subtype.ext s.fac_left
  refine CommSq.HasLift.mk' ⟨(abstractLift p q y t).val, ?_, (abstractLift p q y t).property⟩
  have eq := abstract_natural p q y j t
  rw [restriction, show u = applyLift p q (j ≫ y) top from rfl, abstract_apply] at eq
  exact congrArg Subtype.val eq.symm

end DependentProduct

/-- At an inaccessible bound, the same projection has small fibers. -/
noncomputable def SmallReedyDisplay.pi {κ : Cardinal.{v}} (hκ : κ.IsInaccessible)
    (P : SmallReedyDisplay Γ κ) (Q : SmallReedyDisplay P.total κ) : SmallReedyDisplay Γ κ where
  total := DependentProduct.total P.proj Q.proj
  proj := DependentProduct.proj P.proj Q.proj
  reedy := DependentProduct.reedy P.reedy Q.reedy
  small := DependentProduct.small P.proj Q.proj hκ P.small Q.small

end RzkBridge
