import RzkBridge.LowerCoherence

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private abbrev ambient := OrdinalHierarchy.bound.{0} 4
private abbrev tower := OrdinalHierarchy.standard.{0} 4
private abbrev three := tower.prefix (show 3 ≤ 4 by decide)
private theorem low : (0 : Fin 3) < 1 := by decide
private theorem high : (1 : Fin 3) ≤ 2 := by decide

variable {B D : BisimplicialSet.{0}}

-- Compare exact sections after base change in a proper prefix.
example (g : D ⟶ B) :
    three.subst g (three.lift high (three.lower low B)) =
      three.lower (low.trans_le high) D := by
  rw [three.subst_lift, three.subst_lower, three.lift_lower]

-- A family on the extended context may depend on the code itself.
example (A : RealizedTable ambient ambient ((ordinalSplit ambient).ext B
    ((three.family 2).U B))) :
    A.reindex (three.lift high (three.lower low B)).val =
      A.reindex (three.lower (low.trans_le high) B).val :=
  three.reindex_lift_lower low high A

example (M : Semantics.CCTTWithShapes.{1,0,0})
    (e : M.toSplitComprehensionCat = ordinalSplit ambient) :
    (three.decoded M e).CoherentLower := by
  rw [tower.decoded_prefix]
  exact Semantics.DecodedUniverses.CoherentLower.prefix (tower.coherentLower M e) _

end
