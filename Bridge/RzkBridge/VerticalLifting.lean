module

public import RzkBridge.Endpoints
import RzkBridge.VerticalSides
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.PushoutProduct

/-!
# Vertical homotopy lifting

The vertical Leibniz cotensor of a Reedy fibration by an anodyne
extension is Reedy trivial. Associativity moves the anodyne extension
onto the vertical factor of each exterior pushout product. The resulting
simplicial pushout product is anodyne, so it lifts against the relative
horizontal restriction, a Kan fibration.
When the first map is a Reedy generator, its vertical factor is already
anodyne. This allows a monomorphism as the second vertical factor, in
particular the two endpoints together for vertical path lifting.

At either endpoint, the resulting lift extends an entire homotopy on the
subobject. The endpoint argument adapts Keima Akasaka's
[`PullbackRelativeDeformation`](https://github.com/higher-category-formalization/lean-formalizations/blob/0bb42177c82e871c4fb893f1091acb0057179442/LeanFormalizations/Quasicategories/PullbackRelativeDeformation.lean)
under the MIT option. Copyright (c) 2026 The lean-formalizations contributors.
See `Bridge/tests/LEAN-FORMALIZATIONS-LICENSE-MIT`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge

universe u

private abbrev hConst : SSet.{u} ⥤ BisimplicialSet.{u} :=
  (Functor.whiskeringRight Degree (Type u) SSet.{u}).obj (Functor.const Degree)

private abbrev vConst : SSet.{u} ⥤ BisimplicialSet.{u} := Functor.const Degree

private abbrev verticalTensor : SSet.{u} ⥤ BisimplicialSet.{u} ⥤ BisimplicialSet.{u} :=
  curriedTensor SSet ⋙ Functor.whiskeringRight Degree SSet SSet

private noncomputable abbrev verticalCotensor :
    SSet.{u}ᵒᵖ ⥤ BisimplicialSet.{u} ⥤ BisimplicialSet.{u} :=
  MonoidalClosed.internalHom ⋙ Functor.whiskeringRight Degree SSet SSet

private noncomputable def verticalAdjunction : verticalTensor.{u} ⊣₂ verticalCotensor.{u} :=
  ParametrizedAdjunction.mk' (fun K =>
    Adjunction.whiskerRight Degree (MonoidalClosed.internalHomAdjunction₂.adj K)) (by
      intro K L j A X g
      apply NatTrans.ext
      funext m
      simp only [Adjunction.homEquiv_unit, NatTrans.comp_app,
        Adjunction.whiskerRight_unit_app_app]
      exact MonoidalClosed.internalHomAdjunction₂.homEquiv_naturality_one j
        (X₂ := A.obj m) (X₃ := X.obj m) (g.app m))

variable {A B E X : BisimplicialSet.{u}} {K L M N : SSet.{u}}

private theorem verticalLifting_iff (i : A ⟶ B) (j : K ⟶ L) (p : E ⟶ X) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      i (vConst.map j)).ι p ↔
    HasLiftingProperty i (Functor.PullbackObjObj.ofHasPullback verticalCotensor j p).π := by
  let e := Arrow.PushoutProduct.braiding (Arrow.mk i) (Arrow.mk (vConst.map j))
  let P := Functor.PushoutObjObj.ofHasPushout verticalTensor j i
  exact (HasLiftingProperty.iff_of_arrow_iso_left (i' := P.ι) e p).trans
    (verticalAdjunction.hasLiftingProperty_iff P _)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def vConstProductIso (i : K ⟶ L) (j : M ⟶ N) :
    (Arrow.mk (vConst.map i) □ Arrow.mk (vConst.map j)) ≅
      Arrow.mk (vConst.map (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j).ι) := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet)
    (vConst.map i) (vConst.map j)
  have h := vConst.map_isPushout P.isPushout
  refine Arrow.isoMk h.isoPushout.symm (Iso.refl _) ?_
  change h.isoPushout.inv ≫ vConst.map P.ι = Q.ι ≫ 𝟙 _
  rw [Category.comp_id]
  apply Q.hom_ext
  · rw [← Category.assoc, show Q.inl ≫ h.isoPushout.inv = vConst.map P.inl from
      h.inl_isoPushout_inv, ← Functor.map_comp, P.inl_ι, Q.inl_ι]
    rfl
  · rw [← Category.assoc, show Q.inr ≫ h.isoPushout.inv = vConst.map P.inr from
      h.inr_isoPushout_inv, ← Functor.map_comp, P.inr_ι, Q.inr_ι]
    rfl

-- In bidegree (m, n), the exterior tensor of K and L is the pointwise tensor
-- of the two diagrams obtained by keeping K and L constant in opposite directions.
private noncomputable def externalAssoc (i : K ⟶ L) (j : M ⟶ N) {U V : SSet.{u}} (k : U ⟶ V) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j).ι
      (vConst.map k)).ι ≅
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j k).ι).ι := by
  let e := Arrow.PushoutProduct.associator (Arrow.mk (hConst.map i)) (Arrow.mk (vConst.map j))
    (Arrow.mk (vConst.map k))
  let f := (Arrow.pushoutProduct.obj (Arrow.mk (hConst.map i))).mapIso (vConstProductIso j k)
  exact e ≪≫ f

private theorem isReedyTrivialFibration_verticalCotensor {p : E ⟶ X}
    (j : K ⟶ L) (hj : SSet.anodyneExtensions j) (hp : IsReedyFibration p) :
    IsReedyTrivialFibration (Functor.PullbackObjObj.ofHasPullback verticalCotensor j p).π := by
  apply (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono _).2
  intro P Q a ha U V b hb
  let : Mono b := hb
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct a b _).2
  apply (verticalLifting_iff _ j p).1
  apply (HasLiftingProperty.iff_of_arrow_iso_left (externalAssoc a b j) p).2
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct a _ p).1
  have h := (isReedyFibration_iff_relativeHorizontalRestriction_mono p).1 hp a
  exact SSet.anodyneExtensions_pushoutObjObjι
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) b j)
    hj _ ((HomotopicalAlgebra.fibration_iff _).1 h)

/-- Every Reedy fibration lifts against the pushout product of a monomorphism
with an anodyne extension taken in the vertical direction. -/
theorem hasLiftingProperty_verticalPushoutProduct
    {p : E ⟶ X} (i : A ⟶ B) [Mono i] (j : K ⟶ L) (hj : SSet.anodyneExtensions j)
    (hp : IsReedyFibration p) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      i ((Functor.const Degree).map j)).ι p := by
  apply (verticalLifting_iff i j p).2
  exact (isReedyTrivialFibration_iff_rlp_monomorphisms _).1
    (isReedyTrivialFibration_verticalCotensor j hj hp) i inferInstance

private theorem verticalFace (A : BisimplicialSet.{u}) (e : Fin 2) :
    A ◁ (Functor.const Degree).map (SSet.stdSimplex.δ e.rev) =
      fst A ((Functor.const Degree).obj (Δ[0] : SSet.{u})) ≫ verticalEndpoint A e := by
  have hδ : SSet.stdSimplex.δ.{u} e.rev = SSet.const (SSet.stdSimplex.obj₀Equiv.symm e) := by
    fin_cases e
    · exact SSet.stdSimplex.δ_one_eq_const
    · exact SSet.stdSimplex.δ_zero_eq_const
  rw [hδ]
  rfl

open SSet in
private theorem anodyneEndpoint (e : Fin 2) :
    anodyneExtensions (stdSimplex.δ.{u} e) := by
  have he : horn.{u} 1 e.rev = stdSimplex.face {e}ᶜ := by
    apply le_antisymm _ (face_le_horn _ _ ((by decide : ∀ x : Fin 2, x ≠ x.rev) e))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    obtain rfl := (by decide : ∀ x y : Fin 2, x ≠ y.rev → x = y) k e hk
    exact le_rfl
  rw [← stdSimplex.faceSingletonComplIso_hom_ι]
  apply anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _)
  rw [← he]
  exact anodyneExtensions.horn_ι _

/-- Each coface into the vertical interval has the vertical pushout-product lifting
property. The coface omitting `e` includes the vertex `e.rev`. -/
theorem hasLiftingProperty_verticalEndpointPushoutProduct {p : E ⟶ X}
    (i : A ⟶ B) [Mono i] (e : Fin 2) (hp : IsReedyFibration p) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      i ((Functor.const Degree).map (SSet.stdSimplex.δ e))).ι p :=
  hasLiftingProperty_verticalPushoutProduct i _ (anodyneEndpoint e) hp

private theorem liftFaces {p : E ⟶ X} {i : A ⟶ B} {U V : BisimplicialSet.{u}} {j : U ⟶ V}
    (P : (curriedTensor BisimplicialSet).PushoutObjObj i j) (hP : HasLiftingProperty P.ι p)
    (f : B ⊗ U ⟶ E) (h : A ⊗ V ⟶ E) (H : B ⊗ V ⟶ X)
    (hc : (i ▷ U) ≫ f = (A ◁ j) ≫ h) (hf : f ≫ p = (B ◁ j) ≫ H)
    (hh : h ≫ p = (i ▷ V) ≫ H) :
    ∃ k : B ⊗ V ⟶ E, (B ◁ j) ≫ k = f ∧ (i ▷ V) ≫ k = h ∧ k ≫ p = H := by
  let top := P.isPushout.desc f h hc
  have hl : P.inl ≫ top = f := P.isPushout.inl_desc _ _ _
  have hr : P.inr ≫ top = h := P.isPushout.inr_desc _ _ _
  let s : CommSq top P.ι p H := ⟨P.hom_ext
    (by rw [← Category.assoc, hl, P.inl_ι_assoc]; exact hf)
    (by rw [← Category.assoc, hr, P.inr_ι_assoc]; exact hh)⟩
  let : s.HasLift := hP.sq_hasLift s
  refine ⟨s.lift, ?_, ?_, s.fac_right⟩
  · exact (P.inl_ι_assoc _).symm.trans ((congrArg (P.inl ≫ ·) s.fac_left).trans hl)
  · exact (P.inr_ι_assoc _).symm.trans ((congrArg (P.inr ≫ ·) s.fac_left).trans hr)

/-- Lift a vertical homotopy through a Reedy fibration, retaining its prescribed
lift on a subobject and its prescribed value at vertex `e` on the full object. -/
theorem exists_relativeVerticalHomotopyLift {p : E ⟶ X} (i : A ⟶ B) [Mono i]
    (e : Fin 2) (hp : IsReedyFibration p) (f : B ⟶ E) (h : A ⊗ verticalInterval ⟶ E)
    (H : B ⊗ verticalInterval ⟶ X)
    (hc : i ≫ f = verticalEndpoint A e ≫ h)
    (hf : f ≫ p = verticalEndpoint B e ≫ H)
    (hh : h ≫ p = (i ▷ verticalInterval) ≫ H) :
    ∃ k : B ⊗ verticalInterval ⟶ E,
      verticalEndpoint B e ≫ k = f ∧ (i ▷ verticalInterval) ≫ k = h ∧ k ≫ p = H := by
  let U := (Functor.const Degree).obj (Δ[0] : SSet.{u})
  let d := (Functor.const Degree).map (SSet.stdSimplex.δ.{u} e.rev)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet) i d
  have hP := hasLiftingProperty_verticalEndpointPushoutProduct i e.rev hp
  obtain ⟨k, hk, hki, hkp⟩ := liftFaces P hP (fst B U ≫ f) h H
    (by rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hc, verticalFace, Category.assoc])
    (by rw [Category.assoc, hf, verticalFace, Category.assoc]) hh
  refine ⟨k, ?_, hki, hkp⟩
  let t := (Functor.isTerminalConst Degree SSet.stdSimplex.isTerminalObj₀).from B
  rw [verticalFace, Category.assoc] at hk
  dsimp only [U] at hk
  simpa only [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp] using
    congrArg (lift (𝟙 B) t ≫ ·) hk

/-- A Reedy generator can be paired with any vertical monomorphism in
the lifting test. Reassociate to pair its vertical horn with that mono. -/
theorem hasLiftingProperty_generator_verticalPushoutProduct {p : E ⟶ X}
    {i : A ⟶ B} (hi : reedyGeneratingTrivialCofibrations i)
    (j : K ⟶ L) [Mono j] (hp : IsReedyFibration p) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      i ((Functor.const Degree).map j)).ι p := by
  rcases hi with ⟨⟨m, n, k⟩⟩
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (externalAssoc (SSet.boundary m).ι (SSet.horn (n + 1) k).ι j) p).2
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
    (SSet.boundary m).ι _ p).1
  have h := (isReedyFibration_iff_relativeHorizontalRestriction_boundary p).1 hp m
  exact SSet.anodyneExtensions_pushoutObjObjι'
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) (SSet.horn (n + 1) k).ι j)
    (SSet.anodyneExtensions.horn_ι k) _ ((HomotopicalAlgebra.fibration_iff _).1 h)

namespace VerticalPath

/-- Lift a vertical path over a Reedy generator, keeping both endpoints
fixed at the given sections. No fibrancy of the base is required. -/
theorem exists_lift {E Γ X Y : BisimplicialSet.{u}} {p : E ⟶ Γ}
    (hp : IsReedyFibration p) {a b : Γ ⟶ E} (ha : a ≫ p = 𝟙 Γ) (hb : b ≫ p = 𝟙 Γ)
    {i : X ⟶ Y} (hi : reedyGeneratingTrivialCofibrations i) (τ : Y ⟶ Γ)
    (f : X ⊗ verticalInterval ⟶ E) (hf : f ≫ p = fst X verticalInterval ≫ i ≫ τ)
    (h₀ : verticalEndpoint X 0 ≫ f = i ≫ τ ≫ a)
    (h₁ : verticalEndpoint X 1 ≫ f = i ≫ τ ≫ b) :
    ∃ g : Y ⊗ verticalInterval ⟶ E, (i ▷ verticalInterval) ≫ g = f ∧
      g ≫ p = fst Y verticalInterval ≫ τ ∧ verticalEndpoint Y 0 ≫ g = τ ≫ a ∧
      verticalEndpoint Y 1 ≫ g = τ ≫ b := by
  let H := fst Y verticalInterval ≫ τ
  let sides := verticalEndpoint (Y ⊗ verticalSides) 0 ≫
    verticalSideCylinder (H ≫ a) (H ≫ b)
  have s₀ : verticalSide Y 0 ≫ sides = τ ≫ a := by
    simp [sides, H, ← verticalEndpoint_whiskerRight_assoc]
  have s₁ : verticalSide Y 1 ≫ sides = τ ≫ b := by
    simp [sides, H, ← verticalEndpoint_whiskerRight_assoc]
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet)
    i verticalSidesInclusion
  have hP : HasLiftingProperty P.ι p :=
    hasLiftingProperty_generator_verticalPushoutProduct hi
      (verticalSidesInclusion.app (op ⦋0⦌)) hp
  obtain ⟨g, hs, hg, hgp⟩ := liftFaces P hP sides f H
    (by
      apply verticalSide_hom_ext
      intro k
      fin_cases k <;> simp [s₀, s₁, h₀, h₁])
    (by
      apply verticalSide_hom_ext
      intro k
      rw [← Category.assoc]
      fin_cases k <;> simp [s₀, s₁, H, ha, hb])
    (by rw [hf, CartesianMonoidalCategory.whiskerRight_fst_assoc])
  exact ⟨g, hg, hgp, by rw [← verticalSide_inclusion, Category.assoc, hs, s₀],
    by rw [← verticalSide_inclusion, Category.assoc, hs, s₁]⟩

end VerticalPath

end RzkBridge
