import RzkBridge.OrdinalSplit

/-!
# Substitution after identifying a selected presentation
-/

open CategoryTheory LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge.RealizedTable

universe u

variable {μ : Cardinal.{u}} {Γ X : BisimplicialSet.{u}}

/-- The comparison after transport changes the base and fixes the ordinal label. -/
theorem reindexMap_cell (T : RealizedTable μ μ Γ) (f : X ⟶ Γ)
    {S : RealizedTable μ μ X} (h : T.reindex f = S) {m n : Degree}
    (z : (S.display.total.obj m).obj n) :
    let g : S.display.total ⟶ T.display.total :=
      changeSource (M := ordinalSplit μ) h (T.property.regular.reindexMap f)
    ((g.app m).app n z).1 = (f.app m).app n z.1 ∧
      ((g.app m).app n z).2.1 = z.2.1 := by
  subst S
  exact ⟨rfl, rfl⟩

/-- A transported substituted term still lies over the original term. -/
theorem reindexMap_section (T : RealizedTable μ μ Γ) (f : X ⟶ Γ)
    {S : RealizedTable μ μ X} (h : T.reindex f = S) (z : Section (ordinalSplit μ) T) :
    (((ordinalComprehension μ).reindex f z).transport h).val ≫
      changeSource (M := ordinalSplit μ) h (T.property.regular.reindexMap f) = f ≫ z.val := by
  subst S
  exact (ordinalComprehension μ).pair_reindex f z

end RzkBridge.RealizedTable
