import RzkBridge.VerticalEdgeColors
import RzkBridge.SelectedBool
import RzkBridge.Endpoints
import RzkBridge.ReedyLifting

open CategoryTheory Limits Cardinal Semantics MonoidalCategory Opposite
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.VerticalControl

noncomputable section

private abbrev Pt := pointContext.{0}
private abbrev z := zeroDegree

variable {μ : Cardinal.{0}}

open SelectedBool

/-- The two cofaces of the vertical edge have the same image in the discrete family. -/
theorem necessary (L : OrdinalHierarchy μ 3) (u v : Bool)
    (f : pointContext ⊗ verticalInterval ⟶ (decoded L 0 pointContext).display.total)
    (h₀ : verticalEndpoint _ 0 ≫ f = (value L 0 pointContext u).val)
    (h₁ : verticalEndpoint _ 1 ≫ f = (value L 0 pointContext v).val) : u = v := by
  let g := f ≫ read L 0 Pt
  let t : ((Pt ⊗ verticalInterval).obj z).obj (op ⦋1⦌) :=
    (PUnit.unit, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have left : ((Pt ⊗ verticalInterval).obj z).map (SimplexCategory.δ (1 : Fin 2)).op t =
      ((verticalEndpoint Pt 0).app z).app z PUnit.unit := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl
  have right : ((Pt ⊗ verticalInterval).obj z).map (SimplexCategory.δ (0 : Fin 2)).op t =
      ((verticalEndpoint Pt 1).app z).app z PUnit.unit := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl
  have natural (i : Fin 2) :
      (g.app z).app z (((Pt ⊗ verticalInterval).obj z).map (SimplexCategory.δ i).op t) =
        (g.app z).app (op ⦋1⦌) t :=
    types_congr_hom ((g.app z).naturality (SimplexCategory.δ i).op) t
  have h := (natural 1).trans (natural 0).symm
  rw [left, right] at h
  change ((verticalEndpoint Pt 0 ≫ g).app z).app z PUnit.unit =
    ((verticalEndpoint Pt 1 ≫ g).app z).app z PUnit.unit at h
  unfold g at h
  rw [← Category.assoc, h₀, value_read, ← Category.assoc, h₁, value_read] at h
  exact h

/-- The loop remains different from reflexivity after projection weakening. -/
theorem loop_test (hμ : μ.IsInaccessible) :
    let D := ordinalIdentityTypes hμ
    let P := ordinalComprehension μ
    let σ := fst Pt verticalInterval
    ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
        (p : Section (ordinalSplit μ) (D.form a a)),
      p ≠ D.refl a ∧
      (P.reindex σ p).transport (D.form_reindex σ a a) ≠ D.refl (P.reindex σ a) ∧
      (P.reindex σ (D.refl a)).transport (D.form_reindex σ a a) = D.refl (P.reindex σ a) := by
  intro D P σ
  obtain ⟨A, a, p, distinct⟩ := nonreflexive hμ
  refine ⟨A, a, p, distinct, ?_, D.refl_reindex σ a⟩
  intro eq
  have back (t : Section (ordinalSplit μ) (D.form a a)) :=
    RealizedTable.reindexMap_section (D.form a a) σ (D.form_reindex σ a a) t
  have same := eq.trans (D.refl_reindex σ a).symm
  have h := back p
  rw [same] at h
  have q := h.symm.trans (back (D.refl a))
  apply distinct
  apply Subtype.ext
  have e := congrArg (verticalEndpoint Pt 0 ≫ ·) q
  simp only [← Category.assoc, verticalEndpoint_fst, Category.id_comp, σ] at e
  exact e

theorem no_discrete_path (L : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) :
    IsEmpty (Section (ordinalSplit μ) ((ordinalIdentityTypes hμ).form
      (value L 0 Pt false) (value L 0 Pt true))) := by
  refine ⟨fun p => ?_⟩
  let f := VerticalPath.sections (decoded L 0 Pt) (value L 0 Pt false)
    (value L 0 Pt true) hμ p
  exact Bool.false_ne_true (necessary L _ _ f.val
    (f.property.2.1.trans (Category.id_comp _)) (f.property.2.2.trans (Category.id_comp _)))

end

end RzkBridge.VerticalControl

open RzkBridge

example {Γ Δ : BisimplicialSet.{0}} (g : Δ ⟶ Γ) :
    let H := OrdinalHierarchy.standard.{0} 1
    H.subst g (H.unitName Γ) = H.unitName Δ :=
  (OrdinalHierarchy.standard 1).subst_unitName g

example {Γ Δ : BisimplicialSet.{0}} (g : Δ ⟶ Γ) :
    let U := ordinalUnitFamily (μ := 2) (by norm_num)
    ((ordinalComprehension 2).reindex g (U.element Γ)).transport (U.form_reindex g) =
      U.element Δ := by
  exact UnitFamily.element_reindex _ _ _

open SelectedBool

/-- A bottom-level name for the empty path type still decodes to that
type. This uses inaccessibility at that level explicitly. -/
example {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
    (h₀ : (L.size 0).IsInaccessible) :
    IsEmpty (Section (ordinalSplit μ) (L.decode 0 (L.idName 0 (decoded L 0 pointContext)
      (value L 0 pointContext false) (value L 0 pointContext true)
      hμ h₀ (decoded_small L 0 pointContext)))) := by
  rw [L.decode_idName]
  exact VerticalControl.no_discrete_path L hμ
