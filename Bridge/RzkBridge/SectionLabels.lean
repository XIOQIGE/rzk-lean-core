import RzkBridge.ProductBaseChange
import RzkBridge.OrdinalSelected

/-!
# Base-independent coordinates of dependent sections

The graph remembers the test cell, the label of the index above that
cell, and the dependent value label in every bidegree. For a representable
test this includes all restrictions of its distinguished point.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay RzkBridge.DependentProduct

namespace RzkBridge.RealizedTable

universe u

variable {μ : Cardinal.{u}} {Γ Δ T : BisimplicialSet.{u}}
    (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)

/-- Common codomain for graphs before and after reindexing. -/
abbrev SectionGraph (μ : Cardinal.{u}) (T : BisimplicialSet.{u}) :=
  ∀ m n : Degree, Set ((T.obj m).obj n × μ.ord.ToType × μ.ord.ToType)

noncomputable def sectionGraph (τ : T ⟶ Γ)
    (s : Over B.display.proj (pullback.snd τ A.display.proj)) : SectionGraph μ T :=
  fun m n => Set.range fun z =>
    (((pullback.fst τ A.display.proj).app m).app n z,
      (((pullback.snd τ A.display.proj).app m).app n z).2.1,
      ((s.val.app m).app n z).2.1)

theorem sectionGraph_injective (τ : T ⟶ Γ) : Function.Injective (A.sectionGraph B τ) := by
  intro s t h
  apply Subtype.ext
  ext m n z
  have eq := congrFun (congrFun h m) n
  obtain ⟨w, hw⟩ := (congrArg (fun S => _ ∈ S) eq).mp
    (show _ ∈ A.sectionGraph B τ s m n from Set.mem_range_self z)
  obtain ⟨hz, hi, hv⟩ := Prod.mk.inj hw |>.imp_right Prod.mk.inj
  have cart := (IsPullback.of_hasPullback τ A.display.proj).map (bidegree m n)
  have same : w = z := by
    apply Types.ext_of_isPullback cart hz
    apply OrdinalTable.cell_ext (T := A.val) _ hi
    exact (ConcreteCategory.congr_hom cart.w w).symm.trans
      ((congrArg ((τ.app m).app n ·) hz).trans (ConcreteCategory.congr_hom cart.w z))
  subst w
  apply OrdinalTable.cell_ext (T := B.val) _ hv.symm
  exact (congrArg (fun k => (k.app m).app n z) (s.property.trans t.property.symm))

/-- Both label projections survive the two reindex maps. -/
theorem sectionGraph_change (σ : Δ ⟶ Γ) (τ : T ⟶ Δ)
    (s : Over (B.reindex (A.property.regular.reindexMap σ)).display.proj
      (pullback.snd τ (A.reindex σ).display.proj)) :
    A.sectionGraph B (τ ≫ σ) (changeSection (A.display_reindex σ)
        (B.display_reindex (A.property.regular.reindexMap σ)) τ s) =
      (A.reindex σ).sectionGraph (B.reindex (A.property.regular.reindexMap σ)) τ s := by
  let h := indexSquare (A.display_reindex σ) τ
  funext m n
  let e := (bidegree m n).mapIso h.isoPullback
  have fst (z) := ConcreteCategory.congr_hom
    (congrArg (fun g => (g.app m).app n) h.isoPullback_inv_fst) z
  have snd (z) := ConcreteCategory.congr_hom
    (congrArg (fun g => (g.app m).app n) h.isoPullback_inv_snd) z
  unfold sectionGraph
  refine Eq.trans ?_ ((ConcreteCategory.bijective_of_isIso e.inv).2.range_comp _)
  apply congrArg Set.range
  funext z
  exact Prod.ext (fst z).symm (Prod.ext (congrArg (fun w => w.2.1) (snd z)).symm rfl)

/-- Encode a product term by the graph of its actual evaluation. -/
noncomputable def termGraph (τ : T ⟶ Γ)
    (t : Over (proj A.display.proj B.display.proj) τ) : SectionGraph μ T :=
  A.sectionGraph B τ (applyLift A.display.proj B.display.proj τ t)

theorem termGraph_compare (σ : Δ ⟶ Γ) (τ : T ⟶ Δ)
    (t : Over (proj (A.reindex σ).display.proj
      (B.reindex (A.property.regular.reindexMap σ)).display.proj) τ) :
    A.termGraph B (τ ≫ σ) (compareTerm (A.display_reindex σ)
      (B.display_reindex (A.property.regular.reindexMap σ)) τ t) =
    (A.reindex σ).termGraph (B.reindex (A.property.regular.reindexMap σ)) τ t := by
  unfold termGraph
  exact (congrArg (A.sectionGraph B (τ ≫ σ)) (apply_compare (A.display_reindex σ)
    (B.display_reindex (A.property.regular.reindexMap σ)) τ t)).trans
      (A.sectionGraph_change B σ τ _)

/-- Graphs of corresponding maps agree across an equality of base maps. -/
private theorem termGraph_congr {τ τ' : T ⟶ Γ}
    {t : Over (proj A.display.proj B.display.proj) τ}
    {t' : Over (proj A.display.proj B.display.proj) τ'} (h : t.val = t'.val) :
    A.termGraph B τ t = A.termGraph B τ' t' := by
  have eq := t.property.symm.trans ((congrArg (· ≫ proj A.display.proj B.display.proj) h).trans
    t'.property)
  subst τ'
  rw [show t = t' from Subtype.ext h]

/-- A product fiber embeds in a type independent of the base and the
two tables. The section adjunction ensures injectivity on all cells. -/
noncomputable def productLabels {m n : Degree} (x : (Γ.obj m).obj n) :
    Fiber (proj A.display.proj B.display.proj) x ↪
      SectionGraph μ (bisimplex m.unop.len n.unop.len) where
  toFun z := A.termGraph B (bisimplexMap x) (probeOver A.display.proj B.display.proj x z)
  inj' := by
    intro z w h
    apply (DependentProduct.fiberEquiv A.display.proj B.display.proj x).injective
    rw [← sectionEquiv_probe, ← sectionEquiv_probe]
    exact A.sectionGraph_injective B (bisimplexMap x) h

/-- The actual comparison of the two products preserves each graph.
In particular the same local labels suffice after any base change. -/
theorem productLabels_compare (σ : Δ ⟶ Γ) {m n : Degree} (x : (Δ.obj m).obj n)
    (z : Fiber (proj (A.reindex σ).display.proj
      (B.reindex (A.property.regular.reindexMap σ)).display.proj) x) :
    A.productLabels B ((σ.app m).app n x)
      (RzkBridge.fiberEquiv (pull_cartesian (A.display_reindex σ)
        (B.display_reindex (A.property.regular.reindexMap σ))) x z) =
      (A.reindex σ).productLabels (B.reindex (A.property.regular.reindexMap σ)) x z := by
  refine Eq.trans ?_ (A.termGraph_compare B σ (bisimplexMap x) (probeOver _ _ x z))
  apply A.termGraph_congr B
  exact bisimplexMap_natural (pullMap (A.display_reindex σ)
    (B.display_reindex (A.property.regular.reindexMap σ))) z.val

end RzkBridge.RealizedTable
