import RzkBridge.OrdinalProduct
import RzkBridge.OrdinalReindex
import RzkBridge.LowerCoherence
import RzkBridge.PairSubstitution

/-!
# Terms and level codes for selected dependent products

Use the section adjunction at the identity for abstraction and its inverse.
The actual comparison maps must commute even after we have identified the
reindexed tables. This relates substitution of terms to the change of test.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces Semantics
open RzkBridge.SmallReedyDisplay

namespace RzkBridge

universe u

variable {μ : Cardinal.{u}} {Γ Δ : BisimplicialSet.{u}}

namespace DependentProduct

variable {E F : BisimplicialSet.{u}} (p : E ⟶ Γ) (q : F ⟶ E)

/-- Restrict a body along the identity pullback of the index. -/
private noncomputable def overIdentity :
    Over q (𝟙 E) ≃ Over q (pullback.snd (𝟙 Γ) p) := by
  let e := asIso (pullback.snd (𝟙 Γ) p)
  refine ⟨fun b => ⟨e.hom ≫ b.val, ?_⟩, fun t => ⟨e.inv ≫ t.val, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, b.property, Category.comp_id]
    rfl
  · rw [Category.assoc, t.property]
    exact e.inv_hom_id
  · intro b
    exact Subtype.ext (e.inv_hom_id_assoc b.val)
  · intro t
    exact Subtype.ext (e.hom_inv_id_assoc t.val)

/-- Abstraction at the identity test, before choosing ordinal labels. -/
noncomputable def currySection : Over q (𝟙 E) ≃ Over (proj p q) (𝟙 Γ) :=
  (overIdentity p q).trans (sectionEquiv p q (𝟙 Γ)).symm

theorem uncurry_section (b : Over q (𝟙 E)) :
    (applyLift p q (𝟙 Γ) (currySection p q b)).val =
      pullback.snd (𝟙 Γ) p ≫ b.val :=
  congrArg Subtype.val (apply_abstract p q _ (overIdentity p q b))

private theorem apply_curry_over {a : Δ ⟶ Γ}
    (b : Over q (𝟙 E)) (z : Over (proj p q) a) (σ : Δ ⟶ Γ)
    (w : z.val = σ ≫ (currySection p q b).val) :
    (applyLift p q a z).val = pullback.snd a p ≫ b.val := by
  have ha : a = σ ≫ 𝟙 Γ := by rw [← z.property, w, Category.assoc, (currySection p q b).property]
  subst a
  rw [show z = precomp p q (𝟙 Γ) σ (currySection p q b) from Subtype.ext w, apply_natural]
  dsimp only [pullLift]
  rw [uncurry_section, ← Category.assoc, pullback.lift_snd, Category.comp_id (pullback.snd _ _)]

/-- The adjunction at the identity sends a commuting square of bodies
to a commuting square of abstractions. -/
theorem currySection_map {E' F' : BisimplicialSet.{u}} {σ : Δ ⟶ Γ}
    {p' : E' ⟶ Δ} {q' : F' ⟶ E'} {e : E' ⟶ E} {f : F' ⟶ F}
    (hp : IsPullback e p' p σ) (hq : IsPullback f q' q e)
    (b : Over q (𝟙 E)) (b' : Over q' (𝟙 E')) (w : b'.val ≫ f = e ≫ b.val) :
    (currySection p' q' b').val ≫ pullMap hp hq = σ ≫ (currySection p q b).val := by
  let z : Over (proj p q) (𝟙 Δ ≫ σ) :=
    ⟨σ ≫ (currySection p q b).val, by rw [Category.assoc, (currySection p q b).property,
      Category.comp_id, Category.id_comp]⟩
  refine congrArg Subtype.val (show compareTerm hp hq (𝟙 Δ) (currySection p' q' b') = z from ?_)
  apply (sectionEquiv p q (𝟙 Δ ≫ σ)).injective
  apply Subtype.ext
  change (applyLift p q _ (compareTerm hp hq _ _)).val = (applyLift p q _ z).val
  rw [apply_compare, apply_curry_over p q b z σ rfl]
  dsimp only [changeSection, Equiv.coe_fn_mk]
  rw [uncurry_section, Category.assoc, w, ← Category.assoc _ e, ← Category.assoc,
    (indexSquare hp (𝟙 Δ)).isoPullback_inv_snd]

end DependentProduct

namespace RealizedTable

variable (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)
    (hμ : μ.IsInaccessible)

/-- The product comparison is natural after transport along table equality. -/
theorem piComparison_reindex (σ : Δ ⟶ Γ) :
    (A.reindex σ).piComparison (B.reindex (A.property.regular.reindexMap σ)) hμ ≫
      changeSource (M := ordinalSplit μ) (A.pi_reindex B hμ σ)
        ((A.pi B hμ).property.regular.reindexMap σ) =
    DependentProduct.pullMap (A.display_reindex σ)
      (B.display_reindex (A.property.regular.reindexMap σ)) ≫ A.piComparison B hμ := by
  let g : (A.reindex σ).display.total ⟶ A.display.total := A.property.regular.reindexMap σ
  have h := DependentProduct.pull_cartesian (A.display_reindex σ) (B.display_reindex g)
  ext m n z
  have k := reindexMap_cell (A.pi B hμ) σ (A.pi_reindex B hμ σ)
    ((((A.reindex σ).piComparison (B.reindex g) hμ).app m).app n z)
  refine OrdinalTable.cell_ext (T := (A.pi B hμ).val)
    (k.1.trans (congrArg (fun f => (f.app m).app n z) h.w.symm)) (k.2.trans ?_)
  let x := ((DependentProduct.proj (A.reindex σ).display.proj (B.reindex g).display.proj).app m).app n z
  change (((A.reindex σ).piCharts (B.reindex g) hμ).chart x).label ⟨z, rfl⟩ = _
  rw [← A.piCharts_reindex B hμ σ]
  exact (A.piCharts B hμ).label_congr (fiberEquiv h x ⟨z, rfl⟩) ⟨_, rfl⟩ rfl

/-- Postcompose actual sections with the presentation isomorphism. -/
private noncomputable def presentSections :
    SmallReedyDisplay.Over (DependentProduct.proj A.display.proj B.display.proj) (𝟙 Γ) ≃
      Section (ordinalSplit μ) (A.pi B hμ) := by
  letI := A.piComparison_isIso B hμ
  let e := asIso (A.piComparison B hμ)
  have h : e.hom ≫ (A.pi B hμ).display.proj = DependentProduct.proj A.display.proj B.display.proj :=
    (A.piComparison_pullback B hμ).w.trans (Category.comp_id _)
  refine ⟨fun z => ⟨z.val ≫ e.hom, ?_⟩, fun z => ⟨z.val ≫ e.inv, ?_⟩, ?_, ?_⟩
  · change (z.val ≫ e.hom) ≫ (A.pi B hμ).display.proj = 𝟙 Γ
    rw [Category.assoc, h, z.property]
  · rw [Category.assoc, ← h, e.inv_hom_id_assoc]
    exact z.property
  · intro z
    exact Subtype.ext (by dsimp only; rw [Category.assoc, e.hom_inv_id, Category.comp_id])
  · intro z
    exact Subtype.ext (by dsimp only; rw [Category.assoc, e.inv_hom_id, Category.comp_id])

/-- Abstract the whole body and then select its ordinal presentation. -/
noncomputable def piSections :
    Section (ordinalSplit μ) B ≃ Section (ordinalSplit μ) (A.pi B hμ) :=
  (DependentProduct.currySection A.display.proj B.display.proj).trans (A.presentSections B hμ)

theorem piSections_val (b : Section (ordinalSplit μ) B) :
    (A.piSections B hμ b).val =
      (DependentProduct.currySection A.display.proj B.display.proj b).val ≫
        A.piComparison B hμ :=
  rfl

theorem piSections_reindex (σ : Δ ⟶ Γ) (b : Section (ordinalSplit μ) B) :
    ((ordinalComprehension μ).reindex σ (A.piSections B hμ b)).transport
      (A.pi_reindex B hμ σ) =
    (A.reindex σ).piSections (B.reindex (A.property.regular.reindexMap σ)) hμ
      ((ordinalComprehension μ).reindex (A.property.regular.reindexMap σ) b) := by
  apply (ordinalComprehension μ).reindex_of_map
  let g : (A.reindex σ).display.total ⟶ A.display.total := A.property.regular.reindexMap σ
  let b' := (ordinalComprehension μ).reindex g b
  change ((DependentProduct.currySection (A.reindex σ).display.proj
      (B.reindex g).display.proj b').val ≫ (A.reindex σ).piComparison (B.reindex g) hμ) ≫
      changeSource (M := ordinalSplit μ) (A.pi_reindex B hμ σ)
        ((A.pi B hμ).property.regular.reindexMap σ) =
    σ ≫ (A.piSections B hμ b).val
  erw [piSections_val, Category.assoc, A.piComparison_reindex,
    ← Category.assoc, ← Category.assoc σ]
  exact congrArg (fun k => k ≫ A.piComparison B hμ)
    (DependentProduct.currySection_map A.display.proj B.display.proj
      (A.display_reindex σ) (B.display_reindex g) b b'
      ((ordinalComprehension μ).pair_reindex g b))

end RealizedTable

/-- Abstraction and its inverse on the selected split model. -/
noncomputable def ordinalDependentProducts (hμ : μ.IsInaccessible) :
    DependentProducts (ordinalComprehension μ) where
  form A B := RealizedTable.pi A B hμ
  intro {_} {A} {B} := RealizedTable.piSections A B hμ
  body {_} {A} {B} := (RealizedTable.piSections A B hμ).symm
  body_intro {_} {A} {B} := (RealizedTable.piSections A B hμ).symm_apply_apply
  intro_body {_} {A} {B} := (RealizedTable.piSections A B hμ).apply_symm_apply
  form_reindex σ A B := RealizedTable.pi_reindex A B hμ σ
  body_reindex {_} {_} σ {A} {B} z := by
    let e := RealizedTable.piSections A B hμ
    refine (Equiv.symm_apply_eq _).mpr ?_
    have h := RealizedTable.piSections_reindex A B hμ σ (e.symm z)
    rw [show RealizedTable.piSections A B hμ (e.symm z) = z from e.apply_symm_apply z] at h
    exact h

namespace OrdinalHierarchy

variable {n : ℕ} (H : OrdinalHierarchy μ n) (i : Fin n)
    (A : RealizedTable μ μ Γ) (B : RealizedTable μ μ A.display.total)
    (hμ : μ.IsInaccessible) (hi : (H.size i).IsInaccessible)
    (a : A.Small (H.size i)) (b : B.Small (H.size i))

/-- Name the selected product in the specified level. -/
noncomputable def piName (hμ : μ.IsInaccessible) (hi : (H.size i).IsInaccessible)
    (a : A.Small (H.size i)) (b : B.Small (H.size i)) : H.Code Γ i :=
  H.name i (A.pi B hμ) (A.pi_small B hμ hi a b)

theorem decode_piName :
    H.decode i (H.piName i A B hμ hi a b) = (ordinalDependentProducts hμ).form A B :=
  H.decode_name _ (A.pi_small B hμ hi a b)

theorem subst_piName (σ : Δ ⟶ Γ) :
    H.subst σ (H.piName i A B hμ hi a b) =
      H.piName i (A.reindex σ) (B.reindex (A.property.regular.reindexMap σ))
        hμ hi (a.reindex σ) (b.reindex _) := by
  apply H.decode_injective
  rw [H.decode_subst, H.decode_piName, H.decode_piName]
  exact (ordinalDependentProducts hμ).form_reindex σ A B

theorem lift_piName {j : Fin n} (le : i ≤ j) (hj : (H.size j).IsInaccessible) :
    H.lift le (H.piName i A B hμ hi a b) =
      H.piName j A B hμ hj (a.mono (H.mono le)) (b.mono (H.mono le)) := by
  apply H.decode_injective
  rw [H.decode_lift, H.decode_piName, H.decode_piName]

end OrdinalHierarchy

end RzkBridge
