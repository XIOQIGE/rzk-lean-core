import RzkBridge.OrdinalExtensionIntro
import RzkBridge.DecodedInterval

/-! Substitute a horizontal interval for the point context. The pulled guard
still specifies both endpoint values of the shape interval. -/

open CategoryTheory Limits Cardinal Semantics RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.DecodedInterval
open scoped Simplicial

noncomputable section

private abbrev drop : H ⟶ Pt := pointContextIsTerminal.from H
private abbrev first : H ⨯ H ⟶ H := prod.fst
private abbrev second : H ⨯ H ⟶ H := prod.snd

example : ¬ IsIso drop := by
  intro inst
  exact vertices_ne ((cancel_mono drop).mp (pointContextIsTerminal.hom_ext _ _))

private theorem intervalSquare :
    IsPullback (𝟙 H) drop drop (pointContextIsTerminal.from Pt) := by
  have eq : pointContextIsTerminal.from Pt = 𝟙 Pt := pointContextIsTerminal.hom_ext _ _
  rw [eq]
  exact IsPullback.of_horiz_isIso ⟨by simp [drop]⟩

private theorem weaken : IsPullback second first drop drop :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit (pair H H))
    pointContextIsTerminal).flip

private theorem face :
    IsPullback (pullback.snd second ends) (pullback.fst second ends) ends second :=
  (IsPullback.of_hasPullback second ends).flip

variable {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

private theorem intervalSmall (L : OrdinalHierarchy μ 3) (m : Degree) :
    Cardinal.mk ((Δ[1] : SSet.{0}).obj m) < μ :=
  Cardinal.mk_lt_aleph0.trans_le ((L.infinite 0).trans (L.le 0))

private def interval : HorizontalShape μ (Δ[1] : SSet.{0}) drop :=
  ⟨𝟙 H, intervalSquare, intervalSmall L⟩

private theorem endpointGuard :
    IsPullback (𝟙 Bit) ends (verticallyDiscrete.map inclusion) (interval L).coord :=
  horizontalSquare

private theorem pulledGuard :
    IsPullback (pullback.snd second ends ≫ 𝟙 Bit) (pullback.fst second ends)
      (verticallyDiscrete.map inclusion) ((interval L).pull weaken).coord :=
  face.paste_horiz (endpointGuard L)

private abbrev agreeingBody (u : Bool) :
    {b : Section (ordinalSplit μ) (ambient L) // ends ≫ b.val = (boundary L u u).val} :=
  ⟨underlying L u u (constant L u), underlying_boundary L u u (constant L u)⟩

private abbrev pulledBoundary (u v : Bool) :=
  (boundary L u v).pull face ((ambient L).display_reindex second)

private abbrev pulledBody (u : Bool) :
    {b : Section (ordinalSplit μ) ((ambient L).reindex second) //
      pullback.fst second ends ≫ b.val = (pulledBoundary L u u).val} :=
  ⟨(ordinalComprehension μ).reindex second (agreeingBody L u).val,
    (ambient L).restriction_agrees_reindex (boundary L u u) face (agreeingBody L u)⟩

private abbrev introEdge :=
  (interval L).extensionIntro (m := inclusion) (s := 𝟙 Bit) (ambient L) hμ
    (endpointGuard L) (boundary L true true) (agreeingBody L true)

private abbrev introPulled :=
  ((interval L).pull weaken).extensionIntro (m := inclusion) ((ambient L).reindex second) hμ
    (pulledGuard L) (pulledBoundary L true true) (pulledBody L true)

example :
    ((ordinalComprehension μ).reindex drop (introEdge L hμ)).transport
      ((interval L).extension_reindex (m := inclusion) (s := 𝟙 Bit) (ambient L) hμ
        (endpointGuard L) (boundary L true true) weaken face) = introPulled L hμ :=
  (interval L).extensionIntro_reindex (m := inclusion) (s := 𝟙 Bit) (ambient L) hμ
    (endpointGuard L) (boundary L true true) weaken face (agreeingBody L true)

example :
    (((interval L).pull weaken).extensionSections (m := inclusion) ((ambient L).reindex second) hμ
      (pulledGuard L) (pulledBoundary L true true) (introPulled L hμ)).val =
    (ordinalComprehension μ).reindex second (agreeingBody L true).val :=
  congrArg Subtype.val (((interval L).pull weaken).extensionIntro_beta (m := inclusion)
    ((ambient L).reindex second) hμ (pulledGuard L)
    (pulledBoundary L true true) (pulledBody L true))

private abbrev diagonal : H ⟶ H ⨯ H := prod.lift (𝟙 H) (𝟙 H)

private theorem diagonal_second : diagonal ≫ second = 𝟙 H := prod.lift_snd _ _

private def liftEnds : Bit ⟶ pullback second ends :=
  face.lift (𝟙 Bit) (ends ≫ diagonal) (by
    rw [Category.id_comp, Category.assoc, diagonal_second, Category.comp_id])

private theorem liftEnds_fst : liftEnds ≫ pullback.snd second ends = 𝟙 Bit :=
  face.lift_fst _ _ _

private theorem liftEnds_snd : liftEnds ≫ pullback.fst second ends = ends ≫ diagonal :=
  face.lift_snd _ _ _

example (x : Pt ⟶ Bit) :
    ((x ≫ liftEnds) ≫ pullback.fst second ends) ≫
      (((interval L).pull weaken).extensionSections (m := inclusion) ((ambient L).reindex second)
        hμ (pulledGuard L) (pulledBoundary L true true) (introPulled L hμ)).val.val =
      (x ≫ liftEnds) ≫ (pulledBoundary L true true).val :=
  ((interval L).pull weaken).extensionIntro_boundary (m := inclusion) ((ambient L).reindex second)
    hμ (pulledGuard L) (pulledBoundary L true true) (pulledBody L true) (x ≫ liftEnds)

-- The same substituted type has no section when its endpoints disagree.
example :
    ¬ Nonempty (Section (ordinalSplit μ)
      (((interval L).pull weaken).extension (m := inclusion) ((ambient L).reindex second) hμ
        (pulledGuard L) (pulledBoundary L false true))) := by
  rintro ⟨t⟩
  let b := ((interval L).pull weaken).extensionSections (m := inclusion) ((ambient L).reindex second)
    hμ (pulledGuard L) (pulledBoundary L false true) t
  let toAmbient : ((ambient L).reindex second).display.total ⟶ (ambient L).display.total :=
    (ambient L).property.regular.reindexMap second
  have ambientSquare : toAmbient ≫ (ambient L).display.proj =
      ((ambient L).reindex second).display.proj ≫ second :=
    ((ambient L).display_reindex second).w
  let bMap : H ⨯ H ⟶ ((ambient L).reindex second).display.total := b.val.val
  have bOver : bMap ≫ ((ambient L).reindex second).display.proj = 𝟙 (H ⨯ H) := b.val.property
  let endpointValue : pullback second ends ⟶ ((ambient L).reindex second).display.total :=
    (pulledBoundary L false true).val
  have bBoundary : pullback.fst second ends ≫ bMap = endpointValue := b.property
  have pulledValue : endpointValue ≫ toAmbient =
      pullback.snd second ends ≫ (boundary L false true).val :=
    (boundary L false true).pull_val face ((ambient L).display_reindex second)
  let z : Section (ordinalSplit μ) (ambient L) := ⟨diagonal ≫ bMap ≫ toAmbient, by
    change (diagonal ≫ bMap ≫ toAmbient) ≫ (ambient L).display.proj = 𝟙 H
    rw [Category.assoc, Category.assoc, ambientSquare, ← Category.assoc bMap, bOver,
      Category.id_comp, diagonal_second]⟩
  apply Bool.false_ne_true (necessary L false true z ?_)
  change ends ≫ diagonal ≫ bMap ≫ toAmbient = (boundary L false true).val
  rw [← Category.assoc ends, ← liftEnds_snd, Category.assoc, ← Category.assoc
    (pullback.fst second ends), bBoundary, pulledValue,
    ← Category.assoc, liftEnds_fst, Category.id_comp]

end
