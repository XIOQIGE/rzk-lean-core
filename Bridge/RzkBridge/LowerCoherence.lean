import RzkBridge.HeightComparison
import Semantics.LowerCoherence

/-!
# Agreement of actual lower-universe sections in the ordinal model

The table contains the chosen labels. Recovering the classifying map
from this table uses more than the generic law for decoding a name.
-/

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.OrdinalHierarchy

universe u

variable {μ : Cardinal.{u}} {height : ℕ} (H : OrdinalHierarchy μ height)
  {i j k : Fin height} {B : BisimplicialSet.{u}}

/-- Equality here is equality of selected tables, including the labels. -/
theorem decode_injective (i : Fin height) :
    Function.Injective (H.decode (B := B) i) := by
  intro a b eq
  apply ((H.family i).sections B).injective
  apply ordinalCodeEquiv.symm.injective
  exact RealizedTable.raiseBound_injective (H.le i) eq

/-- The names already selected by this hierarchy satisfy the triangle. -/
theorem lift_lower (h : i < j) (e : j ≤ k) (B : BisimplicialSet.{u}) :
    H.lift e (H.lower h B) = H.lower (h.trans_le e) B := by
  apply H.decode_injective k
  rw [H.decode_lift, H.decode_lower, H.decode_lower]

/-- No replacement of the existing lower-code operation is necessary. -/
theorem coherentLower (M : Semantics.CCTTWithShapes.{u+1,u,u})
    (eq : M.toSplitComprehensionCat = ordinalSplit μ) :
    (H.decoded M eq).CoherentLower := by
  cases M with
  | mk base shape restrict forget reindex law =>
    change base = ordinalSplit μ at eq
    subst base
    intro B i j k h e
    exact H.lift_lower (i := i) (j := j) (k := k) h e B

/-- Dependent substitution along the two actual code paths agrees even
before installing a shape layer on the split category. -/
theorem reindex_lift_lower (h : i < j) (e : j ≤ k)
    (A : RealizedTable μ μ ((ordinalSplit μ).ext B ((H.family k).U B))) :
    A.reindex (H.lift e (H.lower h B)).val = A.reindex (H.lower (h.trans_le e) B).val := by
  rw [H.lift_lower]

end RzkBridge.OrdinalHierarchy
