import RzkBridge.OrdinalShapeProduct
import RzkBridge.DecodedInterval

/-! The two endpoint colors are held fixed while the context is weakened
by a horizontal interval. The shape coordinate is independent of this
extra variable, but evaluation may use the variable as its argument. -/

open CategoryTheory Limits Cardinal Semantics RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.DecodedInterval
open scoped Simplicial

noncomputable section

private theorem interval_small {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (m : Degree) :
    Cardinal.mk ((Δ[1] : SSet.{0}).obj m) < κ := by
  exact Cardinal.mk_lt_aleph0.trans_le hκ

private abbrev drop : H ⟶ Pt := pointContextIsTerminal.from H

private theorem interval_square :
    IsPullback (𝟙 H) drop (pointContextIsTerminal.from H) (pointContextIsTerminal.from Pt) := by
  have e : pointContextIsTerminal.from Pt = 𝟙 Pt := pointContextIsTerminal.hom_ext _ _
  rw [e]
  exact IsPullback.of_horiz_isIso ⟨by simp [drop]⟩

private abbrev first : H ⨯ H ⟶ H := prod.fst
private abbrev second : H ⨯ H ⟶ H := prod.snd

private theorem square :
    IsPullback second first (pointContextIsTerminal.from H) (pointContextIsTerminal.from H) :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal (limit.isLimit (pair H H))
    pointContextIsTerminal).flip

private theorem weaken : IsPullback second first drop drop := square

variable {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3) (u v : Bool)

private theorem weakened_iff :
    Nonempty (Section (ordinalSplit μ) ((restricted L u v).reindex second)) ↔ u = v := by
  constructor
  · rintro ⟨s⟩
    apply (section_iff L u v).mp
    have e : ((restricted L u v).reindex second).reindex (prod.lift (𝟙 H) (𝟙 H)) =
        restricted L u v := by
      rw [← RealizedTable.reindex_comp, second, prod.lift_snd, RealizedTable.reindex_id]
    exact ⟨((ordinalComprehension μ).reindex (prod.lift (𝟙 H) (𝟙 H)) s).transport e⟩
  · rintro rfl
    exact ⟨(ordinalComprehension μ).reindex second (constant L u)⟩

variable (hμ : μ.IsInaccessible)

private def interval (L : OrdinalHierarchy μ 3) : HorizontalShape μ (Δ[1] : SSet.{0}) drop :=
  ⟨𝟙 H, interval_square, interval_small ((L.infinite 0).trans (L.le 0))⟩

private abbrev edge := (interval L).shapePi (restricted L u v) hμ
private abbrev weakened := ((interval L).pull weaken).shapePi
  ((restricted L u v).reindex second) hμ

-- This computes the extension using the actual horizontal boundary square.
example : edge L u v hμ =
    (interval L).extension (m := inclusion) (s := 𝟙 Bit) (ambient L) hμ
      horizontalSquare (boundary L u v) := by
  unfold edge HorizontalShape.extension
  rw [decode_restricted]

example : Nonempty (Section (ordinalSplit μ) (edge L u v hμ)) ↔ u = v :=
  ((interval L).shapePiSections (restricted L u v) hμ).symm.nonempty_congr.trans
    (section_iff L u v)

-- Introduce an outer interval variable, keeping the original edge as the
-- second coordinate. Restriction along the diagonal detects unequal colors.
example : (edge L u v hμ).reindex drop = weakened L u v hμ :=
  (interval L).shapePi_reindex _ hμ weaken

private theorem weakened_sections :
    Nonempty (Section (ordinalSplit μ) (weakened L u v hμ)) ↔ u = v :=
  (((interval L).pull weaken).shapePiSections _ hμ).symm.nonempty_congr.trans
    (weakened_iff L u v)

example : ¬ Nonempty (Section (ordinalSplit μ) (weakened L false true hμ)) :=
  fun z => Bool.noConfusion ((weakened_sections L false true hμ).mp z)

example : Nonempty (Section (ordinalSplit μ) (weakened L true true hμ)) :=
  (weakened_sections L true true hμ).mpr rfl

private abbrev body := (ordinalComprehension μ).reindex second (constant L u)
private abbrev absEdge := (interval L).shapePiSections (restricted L u u) hμ (constant L u)

example :
    ((ordinalComprehension μ).reindex drop (absEdge L u hμ)).transport
      ((interval L).shapePi_reindex (restricted L u u) hμ weaken) =
    ((interval L).pull weaken).shapePiSections _ hμ (body L u) :=
  (interval L).shapePiSections_reindex _ hμ weaken (constant L u)

-- Evaluate at the outer variable itself. Pairing must be the diagonal.
example : ((interval L).pull weaken).pair (𝟙 H) (𝟙 H) = prod.lift (𝟙 H) (𝟙 H) := by
  let P := (interval L).pull weaken
  apply prod.hom_ext
  · rw [prod.lift_fst]
    exact P.pair_base _ _
  · rw [prod.lift_snd]
    have h := P.pair_coord (𝟙 H) (𝟙 H)
    change P.pair _ _ ≫ second ≫ 𝟙 H = _ at h
    rw [Category.comp_id] at h
    exact h

example :
    let P := (interval L).pull weaken
    let B := (restricted L u u).reindex second
    P.evaluate B hμ (𝟙 H) (𝟙 H) (P.shapePiSections B hμ (body L u)) =
      (ordinalComprehension μ).reindex (P.pair (𝟙 H) (𝟙 H)) (body L u) :=
  ((interval L).pull weaken).beta _ hμ (𝟙 H) (𝟙 H) (body L u)

example (z : Section (ordinalSplit μ) (weakened L u u hμ)) :
    let F := ((interval L).pull weaken).shapePiSections ((restricted L u u).reindex second) hμ
    F (F.symm z) = z :=
  ((interval L).pull weaken).eta _ hμ z

-- The prescribed section after change of base is exactly the pullback
-- of the original section, including its endpoint values.
example (t : Section (ordinalSplit μ)
    ((interval L).extension (m := inclusion) (s := 𝟙 Bit) (ambient L) hμ
      horizontalSquare (boundary L u v))) :
    let face := (IsPullback.of_hasPullback second ends).flip
    let a := boundary L u v
    let P := interval L
    let w : IsPullback (𝟙 Bit) ends (verticallyDiscrete.map inclusion) P.coord := horizontalSquare
    ((P.pull weaken).extensionSections ((ambient L).reindex second) hμ
      (face.paste_horiz w) (a.pull face ((ambient L).display_reindex second))
      (((ordinalComprehension μ).reindex drop t).transport
        (P.extension_reindex (ambient L) hμ w a weaken face))).val =
    (ordinalComprehension μ).reindex second (P.extensionSections (ambient L) hμ w a t).val :=
  (interval L).extensionSections_reindex (m := inclusion) (s := 𝟙 Bit) (ambient L) hμ
    horizontalSquare (boundary L u v) weaken (IsPullback.of_hasPullback second ends).flip t

example (hi : (L.size 0).IsInaccessible) :
    let b : (ambient L).Small (L.size 0) := SelectedBool.decoded_small L 0 H
    L.subst drop (L.shapePiName 0 (interval L) (ambient L) hμ hi
      (interval_small (L.infinite 0)) b) =
    L.shapePiName 0 ((interval L).pull weaken) ((ambient L).reindex second)
      hμ hi (interval_small (L.infinite 0)) (b.reindex second) :=
  L.subst_shapePiName 0 (interval L) (ambient L) hμ hi _ _ weaken

end
