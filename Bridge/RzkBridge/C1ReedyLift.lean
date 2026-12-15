import RzkBridge.C1MovingGuard
import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration

/-!
# Lifting column-anodyne maps against Reedy fibrations

This gives the unmarked lift used in Phase III, split-guards §§3–4
(specification `8c97f8ab716bc372`, reading edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`)
at the terminal external index.

We use Keima Akasaka's [relative latching stages](https://github.com/higher-category-formalization/lean-formalizations/blob/db44b88b44d9e2020a6b55a57e3ff26b874a93ab/LeanFormalizations/CompleteSegalSpaces/RelativeLatchingDomain.lean)
and [Reedy lift iteration](https://github.com/higher-category-formalization/lean-formalizations/blob/db44b88b44d9e2020a6b55a57e3ff26b874a93ab/LeanFormalizations/CompleteSegalSpaces/ReedyLiftIteration.lean).
These are copyright 2026 the lean-formalizations contributors (`MIT OR Apache-2.0`,
MIT option, retained in `Bridge/tests/LEAN-FORMALIZATIONS-LICENSE-MIT`).
-/

open CategoryTheory HomotopicalAlgebra Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.C1ReedyLift

universe u

private theorem stageAnodyne {A B : BisimplicialSet.{u}} {i : A ⟶ B}
    (hi : C1Guard.ColumnAnodyne i) (n k : ℕ) (hk : k ≤ n) :
    SSet.anodyneExtensions (relativeLatchingStage i n k).ι := by
  induction k generalizing n with
  | zero =>
    rw [relativeLatchingStage_zero]
    let f := i.app (op ⦋n⦌)
    let : Mono f := C1Guard.anodyne_le_monomorphisms f (hi _)
    exact C1MovingGuard.anodyne_of_comp
      (SSet.anodyneExtensions.of_isIso (SSet.Subcomplex.toRange f)) (hi _)
  | succ k previous =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero k hk).elim
    | succ n =>
      let d : Fin (n + 1) := ⟨k, hk⟩
      have lower := previous n (Nat.le_of_succ_le_succ hk)
      have old := previous (n + 1) (Nat.le_of_succ_le hk)
      have transition := SSet.anodyneExtensions.of_isPushout
        (relativeLatchingStage.isPushout i d) lower
      apply C1MovingGuard.anodyne_of_comp transition
      change SSet.anodyneExtensions (relativeLatchingStage.step i d ≫
        (relativeLatchingStage i (n + 1) (d.val + 1)).ι)
      rw [relativeLatchingStage.step_ι]
      exact old

/-- Columnwise Kan anodyne maps lift against vertical Reedy fibrations. -/
theorem lifting {A B E X : BisimplicialSet.{u}} {i : A ⟶ B} {q : E ⟶ X}
    (hi : C1Guard.ColumnAnodyne i) (hq : IsReedyFibration q) : HasLiftingProperty i q := by
  apply hasLiftingProperty_of_relativeLatching_relativeMatching
  · intro n
    exact C1Guard.anodyne_le_monomorphisms _ (hi (op ⦋n⦌))
  · intro n
    exact stageAnodyne hi n n le_rfl (relativeMatchingMap q n)
      ((SSet.modelCategoryQuillen.fibration_iff _).mp (hq n))

end RzkBridge.C1ReedyLift
