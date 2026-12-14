import RzkBridge.DependentProduct
import RzkBridge.OrdinalTotal

/-!
# The section adjunction for bisimplicial dependent products

An element of the product over a bisimplex carries a lift on the whole
pullback. Evaluate it at a *specified* point of the indexing family.
This works even when other points lie over the same base cell.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.DependentProduct

universe u

variable {Γ E F T S : BisimplicialSet.{u}} (p : E ⟶ Γ) (q : F ⟶ E)
variable {i j i' j' : Degree}

private abbrev Data (T : BisimplicialSet.{u}) :=
  DisplayGluing.Pair p q (𝟙 Γ) (q ≫ p) T

/-- Read the lift at the graph of an index over the first component. -/
private noncomputable def readAt (s : Data p q T) (g : T ⟶ E) (h : s.a = g ≫ p) : T ⟶ F :=
  pullback.lift (𝟙 T) g (by rw [Category.id_comp, Category.comp_id, h]) ≫ s.b

private theorem readAt_restrict (s : Data p q T) (g : T ⟶ E) (h : s.a = g ≫ p)
    (f : S ⟶ T) :
    readAt p q (s.restrict f) (f ≫ g) (by rw [DisplayGluing.Pair.restrict_a, h, Category.assoc]) =
      f ≫ readAt p q s g h := by
  unfold readAt
  change pullback.lift (𝟙 S) (f ≫ g)
      (show 𝟙 S ≫ (f ≫ s.a) ≫ 𝟙 Γ = (f ≫ g) ≫ p by simp [h]) ≫
      DisplayGluing.Pair.pullbackMap p (𝟙 Γ) s.a f ≫ s.b = _
  rw [← Category.assoc (pullback.lift ..), ← Category.assoc f (pullback.lift ..)]
  apply congrArg (· ≫ s.b)
  apply pullback.hom_ext <;> simp

private theorem readAt_over (s : Data p q T) (g : T ⟶ E) (h : s.a = g ≫ p) :
    readAt p q s g h ≫ q = g := by
  rw [readAt, Category.assoc, s.base, pullback.lift_snd]

private theorem readAt_congr {s t : Data p q T} {f g : T ⟶ E}
    {h : s.a = f ≫ p} {k : t.a = g ≫ p} (hs : s = t) (hf : f = g) :
    readAt p q s f h = readAt p q t g k := by
  subst t g
  rfl

private noncomputable abbrev domain := pullback (proj p q) p

private theorem compatible (z : ((domain p q).obj i).obj j) :
    (((pullback.fst (proj p q) p).app i).app j z).a =
      (bisimplexMap z ≫ pullback.snd (proj p q) p) ≫ p := by
  rw [← DisplayGluing.bisimplexMap_forget_apply, bisimplexMap_natural, bisimplexMap_natural,
    Category.assoc, Category.assoc]
  exact congrArg (bisimplexMap z ≫ ·) pullback.condition

private noncomputable def readCell (z : ((domain p q).obj i).obj j) :
    bisimplex i.unop.len j.unop.len ⟶ F :=
  readAt p q _ _ (compatible p q z)

private theorem readCell_natural (α : i ⟶ i') (β : j ⟶ j') (z : ((domain p q).obj i).obj j) :
    readCell p q (mapCell _ α β z) = bisimplexArrow α β ≫ readCell p q z := by
  refine Eq.trans ?_ (readAt_restrict p q _ _ (compatible p q z) (bisimplexArrow α β))
  refine readAt_congr p q ?_ ?_
  · exact (mapCell_natural _ α β z).trans (DisplayGluing.mapCell_total _ _ _ _ α β _)
  · rw [bisimplexMap_mapCell, Category.assoc]
    rfl

/-- Application at the universal test, over the second pullback projection. -/
noncomputable def evaluation : pullback (proj p q) p ⟶ F :=
  homOfMapCell (fun z => ((readCell p q z).app _).app _ (bisimplexId _ _)) (by
    intro i j i' j' α β z
    rw [readCell_natural, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply,
      bisimplexArrow, bisimplexMap_id, mapCell_natural])

theorem evaluation_over : evaluation p q ≫ q = pullback.snd (proj p q) p := by
  ext i j z
  have h : readCell p q z ≫ q = bisimplexMap z ≫ pullback.snd (proj p q) p := by
    exact readAt_over p q _ _ (compatible p q z)
  rw [← bisimplexMap_natural] at h
  have e := congrArg (bisimplexEquiv i.unop.len j.unop.len E) h
  rw [bisimplexEquiv_apply, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply,
    bisimplexEquiv_apply, bisimplexMap_id] at e
  exact e

variable (σ : T ⟶ Γ)

private noncomputable def pack (t : Over q (pullback.snd σ p)) : Data p q T :=
  ((pairsOver p q σ).symm t).val

/-- Abstract the supplied lift by restricting it to every bisimplex. -/
noncomputable def abstractLift (t : Over q (pullback.snd σ p)) : Over (proj p q) σ :=
  ⟨classify (DisplayGluing.presheaf p q (𝟙 Γ) (q ≫ p)) (pack p q σ t), by
    ext i j x
    change ((proj p q).app i).app j ((pack p q σ t).restrict (bisimplexMap x)) = _
    change (((bisimplexMap x ≫ σ).app i).app j) (bisimplexId _ _) = _
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, bisimplexMap_id]
    rfl⟩

/-- Apply by precomposing universal evaluation with the actual pullback map. -/
noncomputable def applyLift (h : Over (proj p q) σ) : Over q (pullback.snd σ p) :=
  ⟨pullback.map σ p (proj p q) p h.val (𝟙 E) (𝟙 Γ)
    (by rw [Category.comp_id, h.property]) (by simp) ≫ evaluation p q, by
      rw [Category.assoc, evaluation_over, pullback.lift_snd, Category.comp_id]⟩

private theorem readAt_pack (t : Over q (pullback.snd σ p)) (f : S ⟶ T) (g : S ⟶ E)
    (h : f ≫ σ = g ≫ p) :
    readAt p q ((pack p q σ t).restrict f) g h = pullback.lift f g h ≫ t.val := by
  change pullback.lift (𝟙 S) g
      (show 𝟙 S ≫ (f ≫ σ) ≫ 𝟙 Γ = g ≫ p by rw [Category.id_comp, Category.comp_id, h]) ≫
      DisplayGluing.Pair.pullbackMap p (𝟙 Γ) σ f ≫ t.val = _
  rw [← Category.assoc (pullback.lift ..)]
  apply congrArg (· ≫ t.val)
  apply pullback.hom_ext <;> simp
  · exact (pullback.lift_fst f g h).symm
  · exact (pullback.lift_snd f g h).symm

private theorem readCell_pack (t : Over q (pullback.snd σ p))
    (k : pullback σ p ⟶ pullback (proj p q) p)
    (h₁ : k ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (abstractLift p q σ t).val)
    (h₂ : k ≫ pullback.snd _ _ = pullback.snd _ _)
    (z : ((pullback σ p).obj i).obj j) :
    readCell p q ((k.app i).app j z) = bisimplexMap z ≫ t.val := by
  let f := bisimplexMap z ≫ pullback.fst σ p
  let g := bisimplexMap z ≫ pullback.snd σ p
  have h : f ≫ σ = g ≫ p := by simp only [f, g, Category.assoc, pullback.condition]
  have e : pullback.lift f g h = bisimplexMap z := by
    apply pullback.hom_ext <;> simp [f, g]
  refine Eq.trans ?_ ((readAt_pack p q σ t f g h).trans (congrArg (· ≫ t.val) e))
  refine readAt_congr p q ?_ ?_
  · have a := congrArg (fun l => (l.app i).app j z) h₁
    refine a.trans ?_
    dsimp only [f]
    rw [← bisimplexMap_natural]
    rfl
  · dsimp only [g]
    rw [bisimplexMap_natural, Category.assoc, h₂]

/-- β holds as an equality of lifts over the entire pullback. -/
theorem apply_abstract (t : Over q (pullback.snd σ p)) :
    applyLift p q σ (abstractLift p q σ t) = t := by
  let k := pullback.map σ p (proj p q) p (abstractLift p q σ t).val (𝟙 E) (𝟙 Γ)
    (by rw [Category.comp_id, (abstractLift p q σ t).property]) (by simp)
  apply Subtype.ext
  ext i j z
  change ((readCell p q ((k.app i).app j z)).app i).app j (bisimplexId _ _) = _
  rw [readCell_pack p q σ t k (pullback.lift_fst ..)
    ((pullback.lift_snd ..).trans (Category.comp_id _)), NatTrans.comp_app, NatTrans.comp_app,
    types_comp_apply, bisimplexMap_id]
  rfl

/-- Change the test object over Γ. -/
noncomputable def precomp (f : S ⟶ T) (h : Over (proj p q) σ) : Over (proj p q) (f ≫ σ) :=
  ⟨f ≫ h.val, by rw [Category.assoc, h.property]⟩

/-- Restrict a lift along the induced map of pullbacks, without choosing any fibers. -/
noncomputable def pullLift (f : S ⟶ T) (t : Over q (pullback.snd σ p)) :
    Over q (pullback.snd (f ≫ σ) p) :=
  ⟨pullback.map (f ≫ σ) p σ p f (𝟙 E) (𝟙 Γ) (by simp) (by simp) ≫ t.val, by
    rw [Category.assoc, t.property, pullback.lift_snd, Category.comp_id]⟩

theorem abstract_natural (f : S ⟶ T) (t : Over q (pullback.snd σ p)) :
    abstractLift p q (f ≫ σ) (pullLift p q σ f t) = precomp p q σ f (abstractLift p q σ t) := by
  apply Subtype.ext
  exact classify_natural (DisplayGluing.presheaf p q (𝟙 Γ) (q ≫ p)) f (pack p q σ t)

theorem apply_natural (f : S ⟶ T) (h : Over (proj p q) σ) :
    applyLift p q (f ≫ σ) (precomp p q σ f h) = pullLift p q σ f (applyLift p q σ h) := by
  apply Subtype.ext
  dsimp only [applyLift, pullLift, precomp]
  rw [← Category.assoc _ _ (evaluation p q)]
  apply congrArg (· ≫ evaluation p q)
  apply pullback.hom_ext <;> simp [pullback.map]

private theorem abstract_probe {m n : ℕ} (a : bisimplex m n ⟶ Γ)
    (s : Data p q (bisimplex m n)) (hs : s.a = a) :
    (abstractLift p q a (pairsOver p q a ⟨s, hs⟩)).val =
      bisimplexMap (B := total p q) (m := m) (n := n) s := by
  have e : pack p q a (pairsOver p q a ⟨s, hs⟩) = s :=
    congrArg Subtype.val ((pairsOver p q a).symm_apply_apply ⟨s, hs⟩)
  change classify (DisplayGluing.presheaf p q (𝟙 Γ) (q ≫ p)) (pack p q a _) = _
  rw [e]
  exact classify_bisimplex _ _

private theorem probe_surjective (h : Over (proj p q) σ) (x : (T.obj i).obj j) :
    ∃ t, abstractLift p q (bisimplexMap x ≫ σ) t = precomp p q σ (bisimplexMap x) h := by
  let s : Data p q (bisimplex i.unop.len j.unop.len) := (h.val.app i).app j x
  have hs : s.a = bisimplexMap x ≫ σ := by
    rw [← DisplayGluing.bisimplexMap_forget_apply]
    change bisimplexMap (((proj p q).app i).app j ((h.val.app i).app j x)) = _
    rw [bisimplexMap_natural, bisimplexMap_natural, Category.assoc, h.property]
  refine ⟨pairsOver p q _ ⟨s, hs⟩, Subtype.ext ?_⟩
  exact (abstract_probe p q _ s hs).trans (bisimplexMap_natural h.val x)

/-- η follows by testing on each bisimplex, where classification is Yoneda. -/
theorem abstract_apply (h : Over (proj p q) σ) :
    abstractLift p q σ (applyLift p q σ h) = h := by
  apply Subtype.ext
  ext i j x
  obtain ⟨t, e⟩ := probe_surjective p q σ h x
  have h₁ := abstract_natural p q σ (bisimplexMap x) (applyLift p q σ h)
  rw [← apply_natural, ← e, apply_abstract, e] at h₁
  have h₂ := congrArg Subtype.val h₁.symm
  dsimp only [precomp] at h₂
  have h₃ := congrArg (bisimplexEquiv i.unop.len j.unop.len (total p q)) h₂
  simp only [bisimplexEquiv_apply, NatTrans.comp_app, types_comp_apply, bisimplexMap_id] at h₃
  exact h₃

/-- The section adjunction on arbitrary tests. Naturality in both
directions is given by `apply_natural` and `abstract_natural`. -/
noncomputable def sectionEquiv : Over (proj p q) σ ≃ Over q (pullback.snd σ p) where
  toFun := applyLift p q σ
  invFun := abstractLift p q σ
  left_inv := abstract_apply p q σ
  right_inv := apply_abstract p q σ

/-- The Yoneda map of a product cell is over the specified base cell. -/
noncomputable def probeOver (y : (Γ.obj i).obj j) (z : Fiber (proj p q) y) :
    Over (proj p q) (bisimplexMap y) :=
  ⟨bisimplexMap z.val, (bisimplexMap_natural (proj p q) z.val).symm.trans
    (congrArg bisimplexMap z.property)⟩

/-- At a representable, the adjunction gives exactly the previous fiber computation. -/
theorem sectionEquiv_probe (y : (Γ.obj i).obj j) (z : Fiber (proj p q) y) :
    sectionEquiv p q (bisimplexMap y) (probeOver p q y z) = fiberEquiv p q y z := by
  have h : z.val.a = bisimplexMap y :=
    (DisplayGluing.bisimplexMap_forget_apply p q (𝟙 Γ) (q ≫ p) z.val).symm.trans
      (congrArg bisimplexMap z.property)
  apply (sectionEquiv p q (bisimplexMap y)).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (abstract_probe p q _ z.val h).symm

end RzkBridge.DependentProduct
