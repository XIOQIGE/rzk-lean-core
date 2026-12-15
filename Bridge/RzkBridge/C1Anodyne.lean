module

import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over

public section

/-!
# Pulling back anodyne extensions through a reflecting mono

The simplicial lifting argument for Phase III S §3, specification
`8c97f8ab716bc372`, applies separately in every horizontal degree.

The slice adjunction argument follows
[the right-horn criterion](https://github.com/higher-category-formalization/lean-formalizations/blob/db44b88b44d9e2020a6b55a57e3ff26b874a93ab/LeanFormalizations/Quasicategories/SmoothMapsRightHornCriterion.lean),
using all vertical horns. The adapted slice lifting argument is copyright
2026 the lean-formalizations contributors and is used under the MIT grant
retained in `Bridge/tests/LEAN-FORMALIZATIONS-LICENSE-MIT`.
-/

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.C1Guard

universe u

abbrev InRange {A B : SSet.{u}} (p : A ⟶ B) {n : SimplexCategoryᵒᵖ} (b : B.obj n) :=
  b ∈ Set.range (p.app n)

/-- Pullback of a horn over a simplicial set through a reflecting mono is either
the same horn up to isomorphism or a map between empty presheaves. -/
private theorem hornPull {A B : SSet.{u}} (p : A ⟶ B) [Mono p]
    (reflects : ∀ ⦃n k : SimplexCategoryᵒᵖ⦄ (β : n ⟶ k) (b : B.obj n),
      InRange p (B.map β b) → InRange p b)
    {n : ℕ} (i : Fin (n + 2)) (b : (Δ[n + 1] : SSet.{u}) ⟶ B) :
    SSet.anodyneExtensions ((Over.pullback p).map
      (Over.homMk (SSet.horn (n + 1) i).ι :
        Over.mk ((SSet.horn (n + 1) i).ι ≫ b) ⟶ Over.mk b)).left := by
  classical
  let j := (SSet.horn (n + 1) i).ι
  let g := ((Over.pullback p).map
    (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b)).left
  change SSet.anodyneExtensions g
  have square : IsPullback (pullback.fst (j ≫ b) p) g j (pullback.fst b p) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback b p)
    · rw [show g ≫ pullback.snd b p = pullback.snd (j ≫ b) p from Over.w _]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst _ _ _).symm
  by_cases h : InRange p (SSet.yonedaEquiv b)
  · obtain ⟨x, hx⟩ := h
    have fac : SSet.yonedaEquiv.symm x ≫ p = b := by
      rw [SSet.yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
    have : IsSplitEpi (pullback.fst b p) :=
      ⟨⟨pullback.lift (𝟙 _) (SSet.yonedaEquiv.symm x) (by rw [Category.id_comp, fac]),
        pullback.lift_fst _ _ _⟩⟩
    have : IsIso (pullback.fst b p) := isIso_of_mono_of_isSplitEpi _
    have : IsIso (pullback.fst (j ≫ b) p) := square.isIso_fst_of_isIso
    let e : Arrow.mk g ≅ Arrow.mk j :=
      Arrow.isoMk (asIso (pullback.fst (j ≫ b) p)) (asIso (pullback.fst b p)) square.w
    exact (SSet.anodyneExtensions.arrow_mk_iso_iff e).2 (SSet.anodyneExtensions.horn_ι i)
  · have empty (k : SimplexCategoryᵒᵖ) : IsEmpty ((pullback b p).obj k) := ⟨fun z => by
      obtain ⟨⟨k⟩⟩ := k
      let a := (pullback.fst b p).app _ z
      let β := (SSet.stdSimplex.objEquiv a).op
      have point : InRange p (B.map β (SSet.yonedaEquiv b)) := by
        refine ⟨(pullback.snd b p).app _ z, ?_⟩
        rw [← SSet.yonedaEquiv_symm_app, Equiv.symm_apply_apply]
        exact (types_congr_hom (NatTrans.congr_app pullback.condition _) z).symm
      exact h (reflects β _ point)⟩
    have : IsIso g := (NatTrans.isIso_iff_isIso_app g).2 fun k => by
      rw [isIso_iff_bijective]
      exact ⟨fun x _ _ => ((empty k).false (g.app k x)).elim,
        fun y => ((empty k).false y).elim⟩
    exact SSet.anodyneExtensions.of_isIso g

private theorem pullbackAnodyne {X Y : SSet.{u}} (p : X ⟶ Y) [Mono p]
    (reflects : ∀ ⦃n k : SimplexCategoryᵒᵖ⦄ (β : n ⟶ k) (b : Y.obj n),
      InRange p (Y.map β b) → InRange p b)
    {A B : Over Y} (i : A ⟶ B) (hi : SSet.anodyneExtensions i.left) :
    SSet.anodyneExtensions ((Over.pullback p).map i).left := by
  let Q := Over.pullback p
  let : Q.IsLeftAdjoint :=
    LeanFormalizations.Quasicategories.simplicialSlicePullback_isLeftAdjoint p
  let R := Q.rightAdjoint
  let adj : Q ⊣ R := Adjunction.ofIsLeftAdjoint Q
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hi ⊢
  have rightAdjoint_fibration {C D : Over X} (r : C ⟶ D)
      (hr : SSet.modelCategoryQuillen.J.rlp r.left) :
      SSet.modelCategoryQuillen.J.rlp (R.map r).left := by
    intro L N j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨k⟩⟩ := hj
    let j := (SSet.horn (n + 1) k).ι
    refine ⟨fun {f g} sq => ?_⟩
    let b := g ≫ (R.obj D).hom
    let jOver : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    let fOver : Over.mk (j ≫ b) ⟶ R.obj C := Over.homMk f (by
      change f ≫ (R.obj C).hom = j ≫ (g ≫ (R.obj D).hom)
      rw [← Over.w (R.map r), ← Category.assoc, sq.w, Category.assoc])
    let gOver : Over.mk b ⟶ R.obj D := Over.homMk g rfl
    let sqOver : CommSq fOver jOver (R.map r) gOver := ⟨Over.OverMorphism.ext sq.w⟩
    have hh := hornPull p reflects k b
    rw [SSet.anodyneExtensions_eq_llp_rlp] at hh
    let : HasLiftingProperty (Q.map jOver).left r.left := hh _ hr
    have lifts := (adj.hasLiftingProperty_iff jOver r).1 (HasLiftingProperty.over _ _)
    obtain ⟨l⟩ := (lifts.sq_hasLift sqOver).exists_lift
    exact CommSq.HasLift.mk' ⟨l.l.left, congrArg Over.Hom.left l.fac_left,
      congrArg Over.Hom.left l.fac_right⟩
  intro C D q hq
  let r := (Over.star X).map q
  have hr : SSet.modelCategoryQuillen.J.rlp r.left := by
    let e : Arrow.mk (prod.map (𝟙 X) q) ≅ Arrow.mk (prod.map q (𝟙 X)) :=
      Arrow.isoMk (prod.braiding X C) (prod.braiding X D) (braid_natural (𝟙 X) q).symm
    exact (SSet.modelCategoryQuillen.J.rlp.arrow_mk_iso_iff e).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_prod_fst_with_id q X) hq)
  let : HasLiftingProperty i.left (R.map r).left := hi _ (rightAdjoint_fibration r hr)
  have lifts := (adj.hasLiftingProperty_iff i r).2 (HasLiftingProperty.over _ _)
  exact ((Over.forgetAdjStar X).hasLiftingProperty_iff (Q.map i) q).2 lifts

/-- In a parameterized pullback, a mono reflecting simplex restrictions preserves
all Kan–Quillen anodyne maps. -/
theorem anodyne_of_cartesian {X Y A B U V : SSet.{u}} {p : X ⟶ Y} [Mono p]
    (reflects : ∀ ⦃n k : SimplexCategoryᵒᵖ⦄ (β : n ⟶ k) (b : Y.obj n),
      InRange p (Y.map β b) → InRange p b)
    {h : A ⟶ B} {f : B ⟶ Y} {a : U ⟶ A} {b : V ⟶ B} {v : V ⟶ X}
    {i : U ⟶ V} (target : IsPullback b v f p) (test : IsPullback a i h b)
    (hh : SSet.anodyneExtensions h) : SSet.anodyneExtensions i := by
  let j : Over.mk (h ≫ f) ⟶ Over.mk f := Over.homMk h rfl
  let g := ((Over.pullback p).map j).left
  let source := test.paste_vert target
  have eq : source.isoPullback.hom ≫ g = i ≫ target.isoPullback.hom := by
    apply pullback.hom_ext
    · have gf : g ≫ pullback.fst f p = pullback.fst (h ≫ f) p ≫ h :=
        pullback.lift_fst _ _ _
      change (source.isoPullback.hom ≫ g) ≫ pullback.fst f p =
        (i ≫ target.isoPullback.hom) ≫ pullback.fst f p
      rw [Category.assoc, Category.assoc, gf, target.isoPullback_hom_fst,
        ← Category.assoc, source.isoPullback_hom_fst, test.w]
    · have gs : g ≫ pullback.snd f p = pullback.snd (h ≫ f) p :=
        pullback.lift_snd _ _ _
      change (source.isoPullback.hom ≫ g) ≫ pullback.snd f p =
        (i ≫ target.isoPullback.hom) ≫ pullback.snd f p
      rw [Category.assoc, Category.assoc, gs, source.isoPullback_hom_snd,
        target.isoPullback_hom_snd]
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk source.isoPullback target.isoPullback eq)).2 (pullbackAnodyne p reflects j hh)

/-- Each anodyne map is a mono by the horn generation theorem. -/
theorem anodyne_le_monomorphisms :
    SSet.anodyneExtensions.{u} ≤ monomorphisms _ := by
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositions]
  exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
    (pushouts_le_iff.mpr (coproducts_le_iff.mpr SSet.modelCategoryQuillen.J_le_monomorphisms)))

end RzkBridge.C1Guard
