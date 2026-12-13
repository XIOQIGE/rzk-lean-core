module

public import RzkBridge.OrdinalCodes
public import RzkBridge.OrdinalComparison

/-!
# Classification of small Reedy displays with ordinal charts

Local tables glue by assembling the total space of labels. The identity
on the space of codes gives a generic small relative Reedy fibration.
For ℵ₀ ≤ κ ≤ μ, `ordinalCodes_fibrant` in `GeneratorExtension` proves
that the base of this display is Reedy fibrant.
-/

@[expose] public section

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {κ μ : Cardinal.{u}} {B X : BisimplicialSet.{u}}

/-- Decode by reading at the identity pair of every bisimplex. -/
def decodeOrdinal (f : B ⟶ ordinalCodes κ μ) : RealizedTable κ μ B :=
  ⟨ordinalTableOf f, OrdinalTable.realizable_of_bisimplex _ (ordinalTableOf_locally_realizable f)⟩

theorem decodeOrdinal_precomp (g : X ⟶ B) (f : B ⟶ ordinalCodes κ μ) :
    decodeOrdinal (g ≫ f) = (decodeOrdinal f).reindex g := rfl

theorem decodeOrdinal_code (T : RealizedTable κ μ B) : decodeOrdinal T.code = T :=
  Subtype.ext T.ordinalTableOf_code

theorem code_decodeOrdinal (f : B ⟶ ordinalCodes κ μ) : (decodeOrdinal f).code = f :=
  (RealizedTable.code_eq_iff _ _).mpr rfl

/-- Classification is exact for the selected data, including their graphs. -/
def ordinalCodeEquiv : RealizedTable κ μ B ≃ (B ⟶ ordinalCodes κ μ) :=
  ⟨RealizedTable.code, decodeOrdinal, decodeOrdinal_code, code_decodeOrdinal⟩

namespace RealizedTable

theorem projection_small (T : RealizedTable κ μ B) :
    IsReedyFibration T.property.regular.proj ∧ HasSmallFibers T.property.regular.proj κ :=
  T.val.projection_of_bisimplex fun _ _ b => T.property.reindex b

/-- Use the canonical total space of labels at the selected cuts. -/
noncomputable def display (T : RealizedTable κ μ B) : SmallReedyDisplay B κ :=
  ⟨_, T.property.regular.proj, T.projection_small.1, T.projection_small.2⟩

noncomputable def charts (T : RealizedTable κ μ B) : OrdinalCharts κ μ T.display.proj :=
  T.property.regular.charts (T.property.regular.bounded T.projection_small.2)

theorem ofCharts_display (T : RealizedTable κ μ B) : ofCharts T.display T.charts = T :=
  Subtype.ext (T.property.regular.charts_table (T.property.regular.bounded T.projection_small.2))

theorem display_reindex (T : RealizedTable κ μ B) (g : X ⟶ B) :
    IsPullback (T.property.regular.reindexMap g) (T.reindex g).display.proj T.display.proj g :=
  T.property.regular.reindex_isPullback g

end RealizedTable

/-- The generic family is the decoding of the identity map. -/
noncomputable def ordinalGeneric (κ μ : Cardinal.{u}) :
    SmallReedyDisplay (ordinalCodes κ μ) κ :=
  (decodeOrdinal (𝟙 (ordinalCodes κ μ))).display

theorem decodeOrdinal_isPullback (f : B ⟶ ordinalCodes κ μ) :
    ∃ a : (decodeOrdinal f).display.total ⟶ (ordinalGeneric κ μ).total,
      IsPullback a (decodeOrdinal f).display.proj (ordinalGeneric κ μ).proj f := by
  have h : decodeOrdinal f = (decodeOrdinal (𝟙 (ordinalCodes κ μ))).reindex f := by
    rw [← decodeOrdinal_precomp, Category.comp_id]
  rw [h]
  exact ⟨_, (decodeOrdinal (𝟙 (ordinalCodes κ μ))).display_reindex f⟩

/-- The original display, before choosing ordinal coordinates, is classified
by a cartesian square. The comparison carries each point to its label. -/
theorem OrdinalCharts.classifies {A : SmallReedyDisplay B κ} (C : OrdinalCharts κ μ A.proj) :
    ∃ a : A.total ⟶ (ordinalGeneric κ μ).total,
      IsPullback a A.proj (ordinalGeneric κ μ).proj (RealizedTable.ofCharts A C).code := by
  have h := decodeOrdinal_isPullback (RealizedTable.ofCharts A C).code
  rw [decodeOrdinal_code] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨C.comparison ≫ a, ?_⟩
  simpa only [Category.id_comp] using C.comparison_isPullback.paste_horiz ha

end RzkBridge
