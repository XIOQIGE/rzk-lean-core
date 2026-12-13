import RzkBridge.HeightComparison

open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private abbrev tall := OrdinalHierarchy.standard.{0} 3
private abbrev short := tall.prefix (show 2 ≤ 3 by decide)
private theorem lowerPair : (0 : Fin 2) < 1 := by decide
private theorem lastStep : (1 : Fin 3) < 2 := by decide

variable {B D : BisimplicialSet.{0}}

private def pulled (g : D ⟶ B) : tall.Code D 1 :=
  short.subst (i := 1) g (short.lower lowerPair B)

-- The exact section chosen in the prefix survives substitution.
private theorem pulled_eq (g : D ⟶ B) :
    pulled g =
      tall.lower (show (0 : Fin 3) < 1 by decide) D :=
  short.subst_lower g lowerPair

-- Substitute the shorter section and lift it to an index only available
-- in the taller stack. Decoding still gives the original lower universe.
example (g : D ⟶ B) :
    tall.decode 2 (tall.lift lastStep.le (pulled g)) =
      (tall.family 0).U D := by
  rw [tall.decode_lift, pulled_eq, tall.decode_lower]

example (a : short.Code B 0) (g : D ⟶ B) :
    short.subst g (short.lift lowerPair.le a) =
      tall.lift (show (0 : Fin 3) ≤ 1 by decide) (tall.subst (i := 0) g a) :=
  short.subst_lift g lowerPair.le a

example : ¬ ∃ i : Fin 2, i.val = 2 := by decide

example : OrdinalHierarchy (OrdinalHierarchy.bound.{0} 3) 0 :=
  tall.prefix (Nat.zero_le 3)

end
