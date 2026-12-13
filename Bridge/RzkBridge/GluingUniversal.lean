module

public import RzkBridge.GeneratorGluing

/-!
# The universal property of display gluing

Maps to the glued bisimplicial set correspond to compatible pairs on
arbitrary bisimplicial tests. The classifying map preserves both lifts and
the correspondence commutes with restriction.
-/

public section

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.DisplayGluing

universe u

variable {X Y E F T S : BisimplicialSet.{u}}
variable (j : X ⟶ Y) [Mono j] (p : E ⟶ X) (q : F ⟶ Y) (c : E ⟶ F)
  (w : c ≫ q = p ≫ j)

omit [Mono j] in
private theorem classify_forget (s : Pair j p q c T) :
    classify (presheaf j p q c) s ≫ forget j p q c = s.a := by
  ext i k x
  change ((forget j p q c).app i).app k
    (((classify (presheaf j p q c) s).app i).app k x) = _
  change ((forget j p q c).app i).app k (s.restrict (bisimplexMap x)) = _
  rw [forget_apply]
  change (((bisimplexMap x ≫ s.a).app i).app k) (bisimplexId _ _) = _
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, bisimplexMap_id]
  rfl

private theorem restrict_fst (s : Pair j p q c T) :
    s.restrict (pullback.fst (s.a ≫ q) j) = ofOld j p q c w s.b := by
  let π := pullback.fst (s.a ≫ q) j
  refine Pair.eq_of_comp _ _ s.compat.symm ?_
  let k := Pair.comparePullbacks j q (π ≫ s.a) (s.b ≫ c) (𝟙 _)
    (by rw [Category.id_comp, s.compat])
  have hk : k ≫ pullback.fst _ _ = Pair.pullbackMap j q s.a π := by
    apply (cancel_mono π).mp
    simp only [k, Category.assoc, Pair.comparePullbacks_fst_assoc, Category.id_comp]
    exact (Pair.pullbackMap_fst j q s.a π).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.b) hk)

private theorem classify_old (s : Pair j p q c T) :
    pullback.fst (s.a ≫ q) j ≫ classify (presheaf j p q c) s =
      s.b ≫ includeOld j p q c w := by
  calc
    _ = classify (presheaf j p q c) (s.restrict (pullback.fst (s.a ≫ q) j)) :=
      (classify_natural _ _ _).symm
    _ = classify (presheaf j p q c) (ofOld j p q c w s.b) :=
      congrArg (classify (presheaf j p q c)) (restrict_fst j p q c w s)
    _ = s.b ≫ includeOld j p q c w := by
      rw [includeOld, ← classify_natural]
      change _ = classify (presheaf j p q c) ((ofOld j p q c w (𝟙 E)).restrict s.b)
      rw [restrict_ofOld, Category.comp_id]

private noncomputable def pairFromHom (h : T ⟶ total j p q c) : Pair j p q c T where
  a := h ≫ forget j p q c
  b := (isPullback j p q c w).lift (pullback.fst _ _ ≫ h) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans
      ((congrArg (pullback.fst _ _ ≫ ·) (Category.assoc h _ _).symm).trans pullback.condition))
  base := IsPullback.lift_snd _ _ _ _
  compat := by
    calc
      _ = _ ≫ (includeOld j p q c w ≫ forget j p q c) :=
        congrArg (_ ≫ ·) (includeOld_forget j p q c w).symm
      _ = (pullback.fst _ _ ≫ h) ≫ forget j p q c :=
        IsPullback.lift_fst_assoc _ _ _ _ _
      _ = _ := Category.assoc _ _ _

private theorem pairFromHom_old (h : T ⟶ total j p q c) :
    (pairFromHom j p q c w h).b ≫ includeOld j p q c w =
      pullback.fst ((pairFromHom j p q c w h).a ≫ q) j ≫ h :=
  IsPullback.lift_fst _ _ _ _

private theorem pairFromHom_classify (s : Pair j p q c T) :
    pairFromHom j p q c w (classify (presheaf j p q c) s) = s := by
  refine Pair.eq_of_comp _ _ (classify_forget j p q c s) ?_
  apply (isPullback j p q c w).hom_ext
  · rw [Category.assoc, ← classify_old j p q c w s, Pair.comparePullbacks_fst_assoc,
      Category.id_comp, pairFromHom_old]
  · rw [Category.assoc, s.base, Pair.comparePullbacks_snd, (pairFromHom j p q c w _).base]

private theorem pairFromHom_natural (f : S ⟶ T) (h : T ⟶ total j p q c) :
    pairFromHom j p q c w (f ≫ h) = (pairFromHom j p q c w h).restrict f := by
  refine Pair.eq_of_comp _ _ (Category.assoc _ _ _) ?_
  let a := (pairFromHom j p q c w h).a
  let a' := (pairFromHom j p q c w (f ≫ h)).a
  let k := Pair.comparePullbacks j q a' (f ≫ a) (𝟙 S)
    (by change ((f ≫ h) ≫ forget j p q c) ≫ q = (𝟙 S ≫ f ≫ h ≫ forget j p q c) ≫ q
        rw [Category.id_comp, Category.assoc f h])
  change k ≫ (Pair.pullbackMap j q a f ≫ (pairFromHom j p q c w h).b) = _
  apply (isPullback j p q c w).hom_ext
  · rw [Category.assoc k, Category.assoc (Pair.pullbackMap j q a f),
      pairFromHom_old j p q c w h, pairFromHom_old j p q c w (f ≫ h),
      Pair.pullbackMap_fst_assoc]
    dsimp only [k]
    rw [Pair.comparePullbacks_fst_assoc, Category.id_comp]
  · rw [Category.assoc k, Category.assoc (Pair.pullbackMap j q a f),
      (pairFromHom j p q c w h).base, Pair.pullbackMap_snd]
    dsimp only [k]
    rw [Pair.comparePullbacks_snd, (pairFromHom j p q c w (f ≫ h)).base]

private theorem classify_pairFromHom (h : T ⟶ total j p q c) :
    classify (presheaf j p q c) (pairFromHom j p q c w h) = h := by
  ext i k x
  have hx : bisimplexMap x ≫ h = classify (presheaf j p q c) ((h.app i).app k x) :=
    (bisimplexMap_natural h x).symm.trans (classify_bisimplex _ _).symm
  change (pairFromHom j p q c w h).restrict (bisimplexMap x) = (h.app i).app k x
  rw [← pairFromHom_natural, hx]
  exact pairFromHom_classify j p q c w ((h.app i).app k x)

/-- Compatible pairs on any test correspond to maps into the glued bisimplicial set. -/
noncomputable def pairEquiv (T : BisimplicialSet.{u}) :
    Pair j p q c T ≃ (T ⟶ total j p q c) where
  toFun := classify (presheaf j p q c)
  invFun := pairFromHom j p q c w
  left_inv := pairFromHom_classify j p q c w
  right_inv := classify_pairFromHom j p q c w

/-- The forward map of the equivalence is the existing classifying map. -/
theorem pairEquiv_toFun (T : BisimplicialSet.{u}) :
    (pairEquiv j p q c w T).toFun = classify (presheaf j p q c) := by
  unfold pairEquiv
  rfl

/-- The classifying map recovers the new map by composition with the projection. -/
theorem pairEquiv_forget (s : Pair j p q c T) :
    pairEquiv j p q c w T s ≫ forget j p q c = s.a :=
  classify_forget j p q c s

/-- The classifying map restricts to the included old lift over the original base. -/
theorem pairEquiv_old (s : Pair j p q c T) :
    pullback.fst (s.a ≫ q) j ≫ pairEquiv j p q c w T s =
      s.b ≫ includeOld j p q c w :=
  classify_old j p q c w s

/-- Restricting the test corresponds to precomposing the classifying map. -/
theorem pairEquiv_natural (f : S ⟶ T) (s : Pair j p q c T) :
    pairEquiv j p q c w S (s.restrict f) = f ≫ pairEquiv j p q c w T s :=
  classify_natural (presheaf j p q c) f s

/-- A map into the glued object is determined by its two prescribed
components, including the old lift on the actual pullback. -/
theorem pairEquiv_unique (s : Pair j p q c T) (h : T ⟶ total j p q c)
    (ha : h ≫ forget j p q c = s.a)
    (hb : pullback.fst (s.a ≫ q) j ≫ h = s.b ≫ includeOld j p q c w) :
    h = pairEquiv j p q c w T s := by
  obtain ⟨t, rfl⟩ := (pairEquiv j p q c w T).surjective h
  have ht := ha.symm.trans (pairEquiv_forget j p q c w t)
  apply congrArg (pairEquiv j p q c w T)
  symm
  refine Pair.eq_of_comp _ _ ht ?_
  let : Mono (includeOld j p q c w) := (isPullback j p q c w).mono_fst_of_mono
  apply (cancel_mono (includeOld j p q c w)).mp
  rw [Category.assoc, ← pairEquiv_old j p q c w t, Pair.comparePullbacks_fst_assoc,
    Category.id_comp, hb]

end RzkBridge.DisplayGluing
