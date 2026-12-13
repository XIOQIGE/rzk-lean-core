import RzkBridge.OrdinalHierarchy
import Semantics.HeightComparison

/-!
# Restriction of the selected ordinal hierarchy

The ambient ordinal stays fixed. Choosing a fresh ambient ordinal from
the shorter length would change the underlying comprehension category.
-/

open Cardinal

namespace RzkBridge.OrdinalHierarchy

universe u

variable {μ : Cardinal.{u}} {k n : ℕ} (H : OrdinalHierarchy μ k) (h : n ≤ k)

/-- Use the original size bounds and display extensions, including the
outer bound for each of the surviving levels. -/
def «prefix» (H : OrdinalHierarchy μ k) (h : n ≤ k) : OrdinalHierarchy μ n where
  size i := H.size (i.castLE h)
  infinite i := H.infinite (i.castLE h)
  gap {i j} e := H.gap (i := i.castLE h) (j := j.castLE h) e
  outer i := H.outer (i.castLE h)
  extension i := H.extension (i.castLE h)

/-- Restriction commutes with the entire decoded structure, including
the selected names for lower classifiers and reindexing of sections. -/
theorem decoded_prefix (M : Semantics.CCTTWithShapes.{u+1,u,u})
    (e : M.toSplitComprehensionCat = ordinalSplit μ) :
    (H.prefix h).decoded M e = (H.decoded M e).prefix h := by
  cases M with
  | mk base shape restrict forget reindex law =>
    change base = ordinalSplit μ at e
    subst base
    rfl

end RzkBridge.OrdinalHierarchy
