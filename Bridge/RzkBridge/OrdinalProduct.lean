import RzkBridge.SectionLabels
import RzkBridge.RangeChart

/-!
# Strict substitution for selected dependent product tables

Enumerate the image of the section graph embedding, with one order for
each range. The ambient bound supplies charts. A separate argument
transfers any admissible level bound through the comparison.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.RealizedTable

universe u

variable {μ κ : Cardinal.{u}} {Γ Δ : BisimplicialSet.{u}}
    (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)
    (hμ : μ.IsInaccessible)

noncomputable def piCharts (hμ : μ.IsInaccessible) :
    OrdinalCharts μ μ (DependentProduct.proj A.display.proj B.display.proj) where
  chart x := OrdinalChart.ofRange (A.productLabels B x)
    (Cardinal.lift_lt.mp ((SmallReedyDisplay.pi hμ A.display B.display).small x))

noncomputable def pi (hμ : μ.IsInaccessible) : RealizedTable μ μ Γ :=
  ofCharts (SmallReedyDisplay.pi hμ A.display B.display) (A.piCharts B hμ)

/-- From the actual section object to its selected presentation. -/
noncomputable def piComparison (hμ : μ.IsInaccessible) :
    DependentProduct.total A.display.proj B.display.proj ⟶ (A.pi B hμ).display.total :=
  (A.piCharts B hμ).comparison

theorem piComparison_isIso : IsIso (A.piComparison B hμ) :=
  (A.piCharts B hμ).comparison_isIso

theorem piComparison_pullback :
    IsPullback (A.piComparison B hμ) (DependentProduct.proj A.display.proj B.display.proj)
      (A.pi B hμ).display.proj (𝟙 Γ) :=
  (A.piCharts B hμ).comparison_isPullback

theorem pi_small (hκ : κ.IsInaccessible) (a : A.Small κ) (b : B.Small κ) :
    (A.pi B hμ).Small κ := by
  intro m n x
  have eq := Cardinal.mk_congr (fiberEquiv (A.piComparison_pullback B hμ) x)
  change Cardinal.mk (Fiber (DependentProduct.proj A.display.proj B.display.proj) x) =
    Cardinal.mk (Fiber (A.pi B hμ).display.proj x) at eq
  rw [← eq]
  exact DependentProduct.small A.display.proj B.display.proj hκ a b x

/-- The comparison preserves the chosen coordinates, including the
enumeration of each common range of graphs. -/
theorem piCharts_reindex (σ : Δ ⟶ Γ) :
    (A.piCharts B hμ).restrict (DependentProduct.pull_cartesian (A.display_reindex σ)
      (B.display_reindex (A.property.regular.reindexMap σ))) =
    (A.reindex σ).piCharts (B.reindex (A.property.regular.reindexMap σ)) hμ := by
  have h := DependentProduct.pull_cartesian (A.display_reindex σ)
    (B.display_reindex (A.property.regular.reindexMap σ))
  apply OrdinalCharts.ext
  funext m n x
  let D := SmallReedyDisplay.pi hμ A.display B.display
  let D' := SmallReedyDisplay.pi hμ (A.reindex σ).display
    (B.reindex (A.property.regular.reindexMap σ)).display
  exact OrdinalChart.ofRange_comap (A.productLabels B ((σ.app m).app n x))
    (Cardinal.lift_lt.mp (D.small ((σ.app m).app n x))) (fiberEquiv h x) _
    (Cardinal.lift_lt.mp (D'.small x)) (A.productLabels_compare B σ x)

/-- Equality of realized tables, including both action graphs. -/
theorem pi_reindex (σ : Δ ⟶ Γ) :
    (A.pi B hμ).reindex σ =
      (A.reindex σ).pi (B.reindex (A.property.regular.reindexMap σ)) hμ := by
  have h := DependentProduct.pull_cartesian (A.display_reindex σ)
    (B.display_reindex (A.property.regular.reindexMap σ))
  refine (ofCharts_reindex (SmallReedyDisplay.pi hμ A.display B.display)
    (A.piCharts B hμ) h).trans ?_
  apply Subtype.ext
  apply congrArg OrdinalCharts.table
  exact A.piCharts_reindex B hμ σ

end RzkBridge.RealizedTable
