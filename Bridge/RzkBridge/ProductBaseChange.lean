import RzkBridge.ReedyProduct

/-!
# Cartesian base change of bisimplicial dependent products

Given cartesian squares for the index and the family, compare their
section objects by evaluating, changing the indexing pullback and
abstracting. The argument uses arbitrary test objects over the new base.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.DependentProduct

universe u

variable {Γ Δ E E' F F' T : BisimplicialSet.{u}} {σ : Δ ⟶ Γ}
    {p : E ⟶ Γ} {p' : E' ⟶ Δ} {q : F ⟶ E} {q' : F' ⟶ E'}
    {e : E' ⟶ E} {f : F' ⟶ F} (hp : IsPullback e p' p σ) (hq : IsPullback f q' q e)
    (τ : T ⟶ Δ)

/-- Both tests pull back the original index over the same map to Γ. -/
theorem indexSquare (hp : IsPullback e p' p σ) (τ : T ⟶ Δ) :
    IsPullback (pullback.fst τ p') (pullback.snd τ p' ≫ e) (τ ≫ σ) p :=
  (IsPullback.of_hasPullback τ p').paste_vert hp.flip

/-- Transport a whole section along the canonical indexing isomorphism
and the given map of dependent families. -/
noncomputable def changeSection (hp : IsPullback e p' p σ) (hq : IsPullback f q' q e)
    (τ : T ⟶ Δ) : Over q' (pullback.snd τ p') ≃ Over q (pullback.snd (τ ≫ σ) p) := by
  let s := indexSquare hp τ
  refine {
    toFun := fun t => ⟨s.isoPullback.inv ≫ t.val ≫ f, ?_⟩
    invFun := fun t => ⟨hq.lift (s.isoPullback.hom ≫ t.val) (pullback.snd τ p') ?_,
      hq.lift_snd _ _ _⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [Category.assoc, Category.assoc, hq.w, ← Category.assoc t.val, t.property,
      s.isoPullback_inv_snd]
  · rw [Category.assoc, t.property, s.isoPullback_hom_snd]
  · intro t
    apply Subtype.ext
    apply hq.hom_ext
    · dsimp only
      rw [hq.lift_fst, Iso.hom_inv_id_assoc]
    · dsimp only
      rw [hq.lift_snd, t.property]
  · intro t
    apply Subtype.ext
    dsimp only
    rw [hq.lift_fst, Iso.inv_hom_id_assoc]

private noncomputable def transposeEvaluation (hp : IsPullback e p' p σ)
    (hq : IsPullback f q' q e) : Over (proj p q) (proj p' q' ≫ σ) :=
  abstractLift p q _ (changeSection hp hq _ ⟨evaluation p' q', evaluation_over p' q'⟩)

/-- Transpose the transported evaluation at the new product. -/
noncomputable def pullMap (hp : IsPullback e p' p σ) (hq : IsPullback f q' q e) :
    total p' q' ⟶ total p q :=
  (transposeEvaluation hp hq).val

theorem pullMap_over : pullMap hp hq ≫ proj p q = proj p' q' ≫ σ :=
  (transposeEvaluation hp hq).property

/-- Compare terms by postcomposition over σ. -/
noncomputable def compareTerm (hp : IsPullback e p' p σ) (hq : IsPullback f q' q e)
    (τ : T ⟶ Δ) (t : Over (proj p' q') τ) : Over (proj p q) (τ ≫ σ) :=
  ⟨t.val ≫ pullMap hp hq, by rw [Category.assoc, pullMap_over, ← Category.assoc, t.property]⟩

/-- Naturality with an arbitrary presentation of the map between tests.
This also handles different parenthesizations of the base composite. -/
private theorem apply_along {S : BisimplicialSet.{u}} {a : T ⟶ Γ} {b : S ⟶ Γ}
    (x : Over (proj p q) a) (y : Over (proj p q) b)
    (u : T ⟶ S) (w : x.val = u ≫ y.val)
    (k : pullback a p ⟶ pullback b p)
    (h₁ : k ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u)
    (h₂ : k ≫ pullback.snd _ _ = pullback.snd _ _) :
    (applyLift p q a x).val = k ≫ (applyLift p q b y).val := by
  dsimp only [applyLift]
  rw [← Category.assoc k]
  apply congrArg (· ≫ evaluation p q)
  apply pullback.hom_ext <;> simp only [pullback.map, pullback.lift_fst, pullback.lift_snd,
    Category.assoc, Category.comp_id, h₂, w]
  rw [← Category.assoc k, h₁, Category.assoc]

/-- Evaluation at every generalized element, retaining its actual index. -/
theorem apply_compare (t : Over (proj p' q') τ) :
    applyLift p q (τ ≫ σ) (compareTerm hp hq τ t) =
      changeSection hp hq τ (applyLift p' q' τ t) := by
  let k := pullback.map (τ ≫ σ) p (proj p' q' ≫ σ) p t.val (𝟙 E) (𝟙 Γ)
    (by rw [← Category.assoc, t.property, Category.comp_id]) (by simp)
  apply Subtype.ext
  rw [apply_along _ (transposeEvaluation hp hq) t.val rfl k (pullback.lift_fst ..)
    ((pullback.lift_snd ..).trans (Category.comp_id _))]
  unfold transposeEvaluation
  rw [apply_abstract]
  dsimp only [changeSection, Equiv.coe_fn_mk, applyLift]
  simp only [Category.assoc]
  rw [← Category.assoc, ← Category.assoc (indexSquare hp τ).isoPullback.inv]
  apply congrArg (· ≫ evaluation p' q' ≫ f)
  apply (indexSquare hp (proj p' q')).hom_ext
  · rw [Category.assoc, (indexSquare hp _).isoPullback_inv_fst, pullback.lift_fst,
      Category.assoc, pullback.lift_fst, ← Category.assoc, (indexSquare hp τ).isoPullback_inv_fst]
  · rw [Category.assoc, (indexSquare hp _).isoPullback_inv_snd, pullback.lift_snd,
      Category.comp_id, Category.assoc, ← Category.assoc _ (pullback.snd _ _) e,
      pullback.lift_snd, Category.comp_id, (indexSquare hp τ).isoPullback_inv_snd]

/-- Abstraction commutes with the same map and change of section. -/
theorem compare_abstract (t : Over q' (pullback.snd τ p')) :
    compareTerm hp hq τ (abstractLift p' q' τ t) =
      abstractLift p q (τ ≫ σ) (changeSection hp hq τ t) := by
  apply (sectionEquiv p q (τ ≫ σ)).injective
  change applyLift _ _ _ _ = applyLift _ _ _ _
  rw [apply_compare, apply_abstract, apply_abstract]

/-- The comparison is bijective on maps over every test. -/
noncomputable def compareEquiv (hp : IsPullback e p' p σ) (hq : IsPullback f q' q e)
    (τ : T ⟶ Δ) : Over (proj p' q') τ ≃ Over (proj p q) (τ ≫ σ) where
  toFun := compareTerm hp hq τ
  invFun := fun t => abstractLift p' q' τ ((changeSection hp hq τ).symm
    (applyLift p q (τ ≫ σ) t))
  left_inv t := by
    dsimp only
    rw [apply_compare, Equiv.symm_apply_apply, abstract_apply]
  right_inv t := by
    dsimp only
    rw [compare_abstract, Equiv.apply_symm_apply, abstract_apply]

/-- The product of the two reindexed families is a pullback of the old product. -/
theorem pull_cartesian : IsPullback (pullMap hp hq) (proj p' q') (proj p q) σ := by
  apply IsPullback.of_isLimit' ⟨pullMap_over hp hq⟩
  refine PullbackCone.IsLimit.mk _
    (fun s => ((compareEquiv hp hq s.snd).symm ⟨s.fst, s.condition⟩).val) ?_ ?_ ?_
  · intro s
    exact congrArg Subtype.val ((compareEquiv hp hq s.snd).apply_symm_apply ⟨s.fst, s.condition⟩)
  · intro s
    exact ((compareEquiv hp hq s.snd).symm ⟨s.fst, s.condition⟩).property
  · intro s u h₁ h₂
    apply congrArg Subtype.val
      (show (⟨u, h₂⟩ : Over (proj p' q') s.snd) = _ from ?_)
    exact (compareEquiv hp hq s.snd).eq_symm_apply.mpr (Subtype.ext h₁)

end RzkBridge.DependentProduct

namespace RzkBridge

universe u v

/-- For small displays the new product really is the product of the
two reindexed displays, at the same inaccessible bound. -/
noncomputable def SmallReedyDisplay.piBaseChange {Γ Δ : BisimplicialSet.{u}}
    {κ : Cardinal.{v}} (hκ : κ.IsInaccessible)
    {P : SmallReedyDisplay Γ κ} {Q : SmallReedyDisplay P.total κ}
    {σ : Δ ⟶ Γ} (a : CartesianDisplay P σ) (b : CartesianDisplay Q a.original) :
    CartesianDisplay (SmallReedyDisplay.pi hκ P Q) σ where
  display := SmallReedyDisplay.pi hκ a.display b.display
  original := DependentProduct.pullMap a.cartesian b.cartesian
  cartesian := DependentProduct.pull_cartesian a.cartesian b.cartesian

end RzkBridge
