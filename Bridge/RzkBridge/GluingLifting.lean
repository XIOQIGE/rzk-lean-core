module

public import RzkBridge.GluingSquare
public import RzkBridge.RelativeUnion

/-!
# Reedy lifting for a glued display

Lift into the new display first. Over the old base, the comparison
corrects this lift up to a vertical path. Extend the correction relative
to the original lifting domain and then classify the compatible pair.
-/

public section

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.DisplayGluing

universe u

variable {X Y E F : BisimplicialSet.{u}}

/-- A fiberwise correction relative to arbitrary subobjects suffices for
the glued projection to inherit the Reedy lifting property of `q`. -/
theorem isReedyFibration (j : X ⟶ Y) [Mono j] (p : E ⟶ X) (q : F ⟶ Y) (c : E ⟶ F)
    (w : c ≫ q = p ≫ j) (hq : IsReedyFibration q)
    (correct : ∀ {A B : BisimplicialSet.{u}} (i : A ⟶ B) [Mono i]
      (x : B ⟶ X) (u : A ⟶ E) (v : B ⟶ F),
      u ≫ p = i ≫ x → v ≫ q = x ≫ j → u ≫ c = i ≫ v →
      ∃ b : B ⟶ E, b ≫ p = x ∧ i ≫ b = u ∧
        RelativeVerticalPath i q (x ≫ j) v (b ≫ c)) :
    IsReedyFibration (forget j p q c ≫ q) := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
  intro T U l hl
  have : Mono l := mono_of_reedyGeneratingTrivialCofibrations hl
  refine ⟨fun {a y} sq => ?_⟩
  let test : CommSq (a ≫ forget j p q c) l q y := ⟨(Category.assoc _ _ _).trans sq.w⟩
  let : test.HasLift :=
    ((isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp q).mp hq l hl).sq_hasLift test
  -- B is the old part of U. Its intersection with T is the old part of T.
  let k := pullback.fst y j
  let x := pullback.snd y j
  let d := pullback.fst l k
  let i := pullback.snd l k
  have old : IsPullback k x y j := IsPullback.of_hasPullback y j
  have overlap : IsPullback d i l k := IsPullback.of_hasPullback l k
  have domain := overlap.paste_vert old
  have cart := isPullback j p q c w
  have comm : (d ≫ a) ≫ forget j p q c ≫ q = (i ≫ x) ≫ j := by
    rw [Category.assoc, sq.w]
    exact domain.w
  let u := cart.lift (d ≫ a) (i ≫ x) comm
  have ua : u ≫ includeOld j p q c w = d ≫ a := cart.lift_fst _ _ _
  have up : u ≫ p = i ≫ x := cart.lift_snd _ _ _
  have compat : u ≫ c = d ≫ a ≫ forget j p q c := by
    rw [← Category.assoc d, ← ua, Category.assoc, includeOld_forget]
  have uc : u ≫ c = i ≫ k ≫ test.lift := by
    rw [compat, ← Category.assoc i, ← overlap.w, Category.assoc d l, test.fac_left]
  obtain ⟨b, bp, bi, path⟩ := correct i x u (k ≫ test.lift) up
    (by rw [Category.assoc, test.fac_right, old.w]) uc
  rw [← old.w] at path
  obtain ⟨s, sy, sl, sk⟩ := exists_relativeUnion l k hq y test.lift (b ≫ c) test.fac_right path
  obtain ⟨z, ⟨zs, zb⟩, _⟩ := existsUnique_map j p q c w old s b sy bp sk.symm
  refine CommSq.HasLift.mk' ⟨z, ?_, ?_⟩
  · -- Uniqueness on T needs both the new map and the prescribed old lift.
    apply (existsUnique_map j p q c w domain (a ≫ forget j p q c) u
      (by rw [Category.assoc, sq.w]) up compat).unique
    · constructor
      · rw [Category.assoc, zs, sl, test.fac_left]
      · rw [← Category.assoc, overlap.w, Category.assoc, zb, ← Category.assoc, bi]
    · exact ⟨rfl, ua.symm⟩
  · rw [← Category.assoc, zs, sy]

end RzkBridge.DisplayGluing
