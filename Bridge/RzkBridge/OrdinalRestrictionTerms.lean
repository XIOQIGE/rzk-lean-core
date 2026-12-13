import RzkBridge.OrdinalRestriction
import RzkBridge.OrdinalReindex
import RzkBridge.PairSubstitution

/-!
# Terms at a selected typed restriction

The constrained display embeds in the original one. Transport this embedding
through the chart comparison. The resulting type map computes the prescribed
value on the face and identifies sections with exactly the agreeing terms.
-/

open CategoryTheory LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge.RealizedTable

universe u

variable {μ : Cardinal.{u}} {Γ Δ S S' : BisimplicialSet.{u}} {j : S ⟶ Γ}
    {j' : S' ⟶ Δ} {k : S' ⟶ S} {σ : Δ ⟶ Γ}
    (A : RealizedTable μ μ Γ) (a : TypedBoundary j A.display.proj)
    (ha : IsReedyFibration a.proj)

noncomputable def restrictionForget (ha : IsReedyFibration a.proj) :
    Hom (A.restriction a ha) A := by
  letI := A.restrictionComparison_isIso a ha
  refine ⟨inv (A.restrictionComparison a ha) ≫ a.forget, ?_⟩
  rw [Category.assoc]
  change inv (A.restrictionComparison a ha) ≫ a.proj = _
  rw [← (A.restriction_pullback a ha).w.trans (Category.comp_id _), IsIso.inv_hom_id_assoc]

theorem restrictionComparison_forget :
    A.restrictionComparison a ha ≫ (A.restrictionForget a ha).val = a.forget := by
  let := A.restrictionComparison_isIso a ha
  exact IsIso.hom_inv_id_assoc _ _

theorem restrictionForget_mono : Mono (A.restrictionForget a ha).val := by
  let := A.restrictionComparison_isIso a ha
  change Mono (inv (A.restrictionComparison a ha) ≫ a.forget)
  infer_instance

variable [Mono j]

theorem restrictionForget_boundary (z : Section (ordinalSplit μ) (A.restriction a ha)) :
    j ≫ ((ordinalComprehension μ).mapSection (A.restrictionForget a ha) z).val = a.val := by
  let := A.restrictionComparison_isIso a ha
  let u := z.val ≫ inv (A.restrictionComparison a ha)
  have hu : u ≫ a.proj = 𝟙 Γ := by
    have eq := ((A.restriction_pullback a ha).w.trans (Category.comp_id _))
    change (z.val ≫ inv (A.restrictionComparison a ha)) ≫ a.proj = 𝟙 Γ
    rw [← eq, Category.assoc, IsIso.inv_hom_id_assoc]
    exact z.property
  have e := a.compute (j ≫ u) (𝟙 S) (by rw [Category.assoc, hu, Category.comp_id, Category.id_comp])
  change j ≫ z.val ≫ inv (A.restrictionComparison a ha) ≫ a.forget = a.val
  rw [← Category.assoc z.val, ← Category.assoc j, e, Category.id_comp, a.boundary_forget]

/-- Introduction exists precisely for sections satisfying the typed prescription. -/
noncomputable def restrictionSections (ha : IsReedyFibration a.proj) :
    Section (ordinalSplit μ) (A.restriction a ha) ≃
      {z : Section (ordinalSplit μ) A // j ≫ z.val = a.val} := by
  letI := A.restrictionForget_mono a ha
  refine Equiv.ofBijective (fun z =>
    ⟨(ordinalComprehension μ).mapSection (A.restrictionForget a ha) z,
      A.restrictionForget_boundary a ha z⟩) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext ((cancel_mono (A.restrictionForget a ha).val).mp
      (congrArg (fun t => t.val.val) h))
  · rintro ⟨z, hz⟩
    have ok : a.Agrees (σ := 𝟙 Γ) z := by
      intro D i x h
      rw [Category.comp_id] at h
      change i ≫ z.val = x ≫ a.val
      rw [h, Category.assoc, hz]
    let u := (a.sections (𝟙 Γ)).symm ⟨z, ok⟩
    refine ⟨⟨u.val ≫ A.restrictionComparison a ha, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · change (u.val ≫ A.restrictionComparison a ha) ≫ (A.restriction a ha).display.proj = 𝟙 Γ
      rw [Category.assoc, (A.restriction_pullback a ha).w, Category.comp_id, u.property]
    · change (u.val ≫ A.restrictionComparison a ha) ≫ (A.restrictionForget a ha).val = z.val
      rw [Category.assoc, A.restrictionComparison_forget]
      exact congrArg (fun t => t.val.val) ((a.sections (𝟙 Γ)).apply_symm_apply ⟨z, ok⟩)

theorem restrictionSections_apply (z : Section (ordinalSplit μ) (A.restriction a ha)) :
    (A.restrictionSections a ha z).val =
      (ordinalComprehension μ).mapSection (A.restrictionForget a ha) z := rfl

theorem restriction_compute (z : Section (ordinalSplit μ) (A.restriction a ha)) :
    (ordinalComprehension μ).reindex j (A.restrictionSections a ha z).val =
      (ordinalComprehension μ).unpair j A ⟨a.val, a.over⟩ :=
  congrArg ((ordinalComprehension μ).unpair j A) (Subtype.ext (A.restrictionSections a ha z).property)

variable (face : IsPullback k j' j σ)
    (hb : IsReedyFibration (a.pull face (A.display_reindex σ)).proj)

theorem restrictionComparison_reindex :
    (A.reindex σ).restrictionComparison (a.pull face (A.display_reindex σ)) hb ≫
      changeSource (M := ordinalSplit μ) (A.restriction_reindex a ha face hb)
        ((A.restriction a ha).property.regular.reindexMap σ) =
    a.pullMap face (A.display_reindex σ) ≫ A.restrictionComparison a ha := by
  ext m n z
  let b := a.pull face (A.display_reindex σ)
  let h := a.pull_cartesian face (A.display_reindex σ)
  let x := (b.proj.app m).app n z
  have e := reindexMap_cell (A.restriction a ha) σ (A.restriction_reindex a ha face hb)
    ((((A.reindex σ).restrictionComparison b hb).app m).app n z)
  refine OrdinalTable.cell_ext (T := (A.restriction a ha).val) (e.1.trans ?_) (e.2.trans ?_)
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app h.w m) n) z).symm
  · change (((A.reindex σ).restrictionCharts b).chart x).label ⟨z, rfl⟩ =
      ((A.restrictionCharts a).chart _).label
        ⟨((a.pullMap face (A.display_reindex σ)).app m).app n z, rfl⟩
    erw [← A.restrictionCharts_reindex a face, OrdinalCharts.restrict_label]
    exact (A.restrictionCharts a).label_congr _ _ rfl

private theorem descend_square {X Y Z X' Y' Z' : BisimplicialSet.{u}}
    {c : X ⟶ Y} {c' : X' ⟶ Y'} [Epi c'] {f : Y ⟶ Z} {f' : Y' ⟶ Z'}
    {d : X ⟶ Z} {d' : X' ⟶ Z'} {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z}
    (e : c ≫ f = d) (e' : c' ≫ f' = d') (h : c' ≫ y = x ≫ c)
    (w : x ≫ d = d' ≫ z) : f' ≫ z = y ≫ f := by
  apply (cancel_epi c').mp
  rw [← Category.assoc, e', ← Category.assoc, h, Category.assoc, e, w]

theorem restrictionForget_reindex :
    ((A.reindex σ).restrictionForget (a.pull face (A.display_reindex σ)) hb).val ≫
      A.property.regular.reindexMap σ =
    changeSource (M := ordinalSplit μ) (A.restriction_reindex a ha face hb)
        ((A.restriction a ha).property.regular.reindexMap σ) ≫
      (A.restrictionForget a ha).val := by
  let := (A.reindex σ).restrictionComparison_isIso (a.pull face (A.display_reindex σ)) hb
  exact descend_square (A.restrictionComparison_forget a ha)
    ((A.reindex σ).restrictionComparison_forget (a.pull face (A.display_reindex σ)) hb)
    (A.restrictionComparison_reindex a ha face hb) (a.pullMap_forget face (A.display_reindex σ))

theorem restrictionSections_reindex (z : Section (ordinalSplit μ) (A.restriction a ha)) :
    letI := face.mono_snd_of_mono
    ((A.reindex σ).restrictionSections (a.pull face (A.display_reindex σ)) hb
      (((ordinalComprehension μ).reindex σ z).transport (A.restriction_reindex a ha face hb))).val =
    (ordinalComprehension μ).reindex σ (A.restrictionSections a ha z).val := by
  let := face.mono_snd_of_mono
  symm
  let P := ordinalComprehension μ
  let b := a.pull face (A.display_reindex σ)
  let t := (P.reindex σ z).transport (A.restriction_reindex a ha face hb)
  apply P.reindex_of_map σ (S := A) rfl
  change (t.val ≫ ((A.reindex σ).restrictionForget b hb).val) ≫ A.property.regular.reindexMap σ =
    σ ≫ z.val ≫ (A.restrictionForget a ha).val
  erw [Category.assoc, A.restrictionForget_reindex a ha face hb, ← Category.assoc,
    reindexMap_section, Category.assoc]

omit [Mono j] in
/-- The pullback of an agreeing term again satisfies the prescribed equation. -/
theorem restriction_agrees_reindex
    (z : {z : Section (ordinalSplit μ) A // j ≫ z.val = a.val}) :
    j' ≫ ((ordinalComprehension μ).reindex σ z.val).val =
      (a.pull face (A.display_reindex σ)).val := by
  let t := (ordinalComprehension μ).reindex σ z.val
  have h : t.val ≫ A.property.regular.reindexMap σ = σ ≫ z.val.val :=
    (ordinalComprehension μ).pair_reindex σ z.val
  have ht : t.val ≫ (A.reindex σ).display.proj = 𝟙 Δ := t.property
  apply (A.display_reindex σ).hom_ext
  · erw [Category.assoc, h, a.pull_val, ← Category.assoc, ← face.w, Category.assoc, z.property]
    rfl
  · erw [Category.assoc, ht, Category.comp_id, (a.pull face (A.display_reindex σ)).over]

theorem restrictionIntro_reindex
    (z : {z : Section (ordinalSplit μ) A // j ≫ z.val = a.val}) :
    letI := face.mono_snd_of_mono
    ((ordinalComprehension μ).reindex σ ((A.restrictionSections a ha).symm z)).transport
      (A.restriction_reindex a ha face hb) =
    ((A.reindex σ).restrictionSections (a.pull face (A.display_reindex σ)) hb).symm
      ⟨(ordinalComprehension μ).reindex σ z.val, A.restriction_agrees_reindex a face z⟩ := by
  let := face.mono_snd_of_mono
  apply (Equiv.eq_symm_apply _).mpr
  apply Subtype.ext
  rw [A.restrictionSections_reindex, Equiv.apply_symm_apply]

end RzkBridge.RealizedTable
