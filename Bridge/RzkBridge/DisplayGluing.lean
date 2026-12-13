module

public import RzkBridge.BisimplexRestriction

/-!
# Gluing a display along a monomorphism

A map to the new display and a compatible lift over the old base form a
presheaf of pairs. Restricting it to bisimplices gives a bisimplicial set
with a projection to the new display and a map from the old one.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.DisplayGluing

universe u

variable {X Y E F S T U : BisimplicialSet.{u}}
variable (j : X ⟶ Y) (p : E ⟶ X) (q : F ⟶ Y) (c : E ⟶ F)

/-- A map into the new display together with a lift over the old base. -/
structure Pair (T : BisimplicialSet.{u}) where
  a : T ⟶ F
  b : pullback (a ≫ q) j ⟶ E
  base : b ≫ p = pullback.snd _ _
  compat : b ≫ c = pullback.fst _ _ ≫ a

namespace Pair

/-- Compare the old-base pullbacks of two compatible test maps. -/
def comparePullbacks (a' : S ⟶ F) (a : T ⟶ F) (f : S ⟶ T)
    (h : a' ≫ q = f ≫ a ≫ q) : pullback (a' ≫ q) j ⟶ pullback (a ≫ q) j :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _)
    (calc
      _ = pullback.fst (a' ≫ q) j ≫ f ≫ a ≫ q := Category.assoc _ _ _
      _ = pullback.fst (a' ≫ q) j ≫ a' ≫ q := congrArg (pullback.fst _ _ ≫ ·) h.symm
      _ = _ := pullback.condition)

@[reassoc (attr := simp)]
theorem comparePullbacks_fst (a' : S ⟶ F) (a : T ⟶ F) (f : S ⟶ T)
    (h : a' ≫ q = f ≫ a ≫ q) :
    comparePullbacks j q a' a f h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparePullbacks_snd (a' : S ⟶ F) (a : T ⟶ F) (f : S ⟶ T)
    (h : a' ≫ q = f ≫ a ≫ q) :
    comparePullbacks j q a' a f h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The map between the old-base pullbacks induced by changing the test. -/
def pullbackMap (a : T ⟶ F) (f : S ⟶ T) :
    pullback ((f ≫ a) ≫ q) j ⟶ pullback (a ≫ q) j :=
  comparePullbacks j q (f ≫ a) a f (Category.assoc _ _ _)

@[reassoc (attr := simp)]
theorem pullbackMap_fst (a : T ⟶ F) (f : S ⟶ T) :
    pullbackMap j q a f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f :=
  comparePullbacks_fst _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem pullbackMap_snd (a : T ⟶ F) (f : S ⟶ T) :
    pullbackMap j q a f ≫ pullback.snd _ _ = pullback.snd _ _ :=
  comparePullbacks_snd _ _ _ _ _ _

variable {j p q c}

/-- Restrict both components of a pair to a new test. -/
def restrict (f : S ⟶ T) (t : Pair j p q c T) : Pair j p q c S where
  a := f ≫ t.a
  b := pullbackMap j q t.a f ≫ t.b
  base := (Category.assoc _ _ _).trans
    ((congrArg (pullbackMap j q t.a f ≫ ·) t.base).trans (pullbackMap_snd _ _ _ _))
  compat := by
    calc
      _ = pullbackMap j q t.a f ≫ pullback.fst _ _ ≫ t.a :=
        (Category.assoc _ _ _).trans (congrArg (pullbackMap j q t.a f ≫ ·) t.compat)
      _ = _ := pullbackMap_fst_assoc _ _ _ _ _

theorem restrict_a (f : S ⟶ T) (t : Pair j p q c T) : (t.restrict f).a = f ≫ t.a := rfl

theorem restrict_b (f : S ⟶ T) (t : Pair j p q c T) :
    (t.restrict f).b = pullbackMap j q t.a f ≫ t.b := rfl

/-- Two pairs agree when their new maps agree and the old lifts coincide
on the canonically identified pullbacks. -/
theorem eq_of_comp (t s : Pair j p q c T) (ha : t.a = s.a)
    (hb : comparePullbacks j q t.a s.a (𝟙 T)
      (by simpa only [Category.id_comp] using congrArg (· ≫ q) ha) ≫ s.b = t.b) : t = s := by
  rcases t with ⟨a, b, _, _⟩
  rcases s with ⟨a', b', _, _⟩
  dsimp only at ha hb
  subst a'
  have hid : comparePullbacks j q a a (𝟙 T) (Category.id_comp _).symm = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [hid, Category.id_comp] at hb
  subst b'
  rfl

theorem restrict_id (t : Pair j p q c T) : t.restrict (𝟙 T) = t := by
  exact eq_of_comp _ _ (Category.id_comp _) rfl

theorem restrict_comp (f : U ⟶ S) (g : S ⟶ T) (t : Pair j p q c T) :
    t.restrict (f ≫ g) = (t.restrict g).restrict f := by
  refine eq_of_comp _ _ (Category.assoc _ _ _) ?_
  let k := comparePullbacks j q ((f ≫ g) ≫ t.a) (f ≫ g ≫ t.a) (𝟙 U)
      (by rw [Category.id_comp, Category.assoc f g t.a])
  have h : (k ≫ pullbackMap j q (g ≫ t.a) f) ≫ pullbackMap j q t.a g =
      pullbackMap j q t.a (f ≫ g) := by
    apply pullback.hom_ext
    · simp only [k, Category.assoc, pullbackMap_fst_assoc, comparePullbacks_fst_assoc,
        pullbackMap_fst, Category.id_comp]
    · simp only [k, Category.assoc, comparePullbacks_snd, pullbackMap_snd]
  have hb : k ≫ pullbackMap j q (g ≫ t.a) f ≫ pullbackMap j q t.a g ≫ t.b =
      pullbackMap j q t.a (f ≫ g) ≫ t.b := by
    simpa only [Category.assoc] using congrArg (· ≫ t.b) h
  exact hb

end Pair

/-- The presheaf of compatible pairs on all bisimplicial tests. -/
abbrev presheaf : BisimplicialSet.{u}ᵒᵖ ⥤ Type u where
  obj T := Pair j p q c T.unop
  map f := ↾fun t => t.restrict f.unop
  map_id T := by
    ext t
    exact t.restrict_id
  map_comp f g := by
    ext t
    exact t.restrict_comp g.unop f.unop

/-- The glued bisimplicial set. -/
abbrev total : BisimplicialSet.{u} := bisimplexRestriction (presheaf j p q c)

theorem mapCell_total {i i' k k' : Degree} (α : i ⟶ i') (β : k ⟶ k')
    (t : ((total j p q c).obj i).obj k) :
    mapCell (total j p q c) α β t = Pair.restrict (bisimplexArrow α β) t :=
  bisimplexRestriction_mapCell (presheaf j p q c) α β t

private theorem forget_natural {i i' k k' : Degree} (α : i ⟶ i') (β : k ⟶ k')
    (t : Pair j p q c (bisimplex i.unop.len k.unop.len)) :
    (((t.restrict (bisimplexArrow α β)).a.app i').app k')
        (bisimplexId i'.unop.len k'.unop.len) =
      mapCell F α β ((t.a.app i).app k (bisimplexId i.unop.len k.unop.len)) := by
  change (((bisimplexArrow α β ≫ t.a).app i').app k')
      (bisimplexId i'.unop.len k'.unop.len) = _
  rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply]
  unfold bisimplexArrow
  rw [bisimplexMap_id, mapCell_natural]

/-- Evaluate the first map of every pair at the identity bisimplex. -/
def forget : total j p q c ⟶ F where
  app i :=
    { app := fun k => ↾fun t => (t.a.app i).app k (bisimplexId i.unop.len k.unop.len)
      naturality := by
        intro k k' β
        ext t
        have h := forget_natural j p q c (𝟙 i) β t
        rw [mapCell, F.map_id, NatTrans.id_app, types_id_apply] at h
        exact h }
  naturality := by
    intro i i' α
    ext k t
    have h := forget_natural j p q c α (𝟙 k) t
    rw [mapCell, (F.obj i').map_id, types_id_apply] at h
    exact h

theorem forget_apply {i k : Degree} (t : ((total j p q c).obj i).obj k) :
    ((forget j p q c).app i).app k t =
      (t.a.app i).app k (bisimplexId i.unop.len k.unop.len) := rfl

theorem bisimplexMap_forget_apply {i k : Degree} (t : ((total j p q c).obj i).obj k) :
    bisimplexMap (((forget j p q c).app i).app k t) = t.a := by
  apply (bisimplexEquiv i.unop.len k.unop.len F).injective
  exact ((bisimplexEquiv _ _ F).apply_symm_apply _).trans (bisimplexEquiv_apply t.a).symm

variable [Mono j] (w : c ≫ q = p ≫ j)

/-- An old lift defines a pair by composition with the comparison map. -/
def ofOld (e : T ⟶ E) : Pair j p q c T where
  a := e ≫ c
  b := pullback.fst _ _ ≫ e
  base := by
    apply (cancel_mono j).mp
    calc
      _ = pullback.fst ((e ≫ c) ≫ q) j ≫ e ≫ p ≫ j := by
        rw [Category.assoc (pullback.fst _ _) e p, Category.assoc (pullback.fst _ _),
          Category.assoc e p j]
      _ = pullback.fst ((e ≫ c) ≫ q) j ≫ e ≫ c ≫ q :=
        congrArg (fun k => pullback.fst ((e ≫ c) ≫ q) j ≫ e ≫ k) w.symm
      _ = pullback.fst ((e ≫ c) ≫ q) j ≫ (e ≫ c) ≫ q :=
        congrArg (pullback.fst _ _ ≫ ·) (Category.assoc _ _ _).symm
      _ = _ := pullback.condition
  compat := Category.assoc _ _ _

theorem restrict_ofOld (f : S ⟶ T) (e : T ⟶ E) :
    (ofOld j p q c w e).restrict f = ofOld j p q c w (f ≫ e) := by
  refine Pair.eq_of_comp _ _ (Category.assoc _ _ _).symm ?_
  let k := Pair.comparePullbacks j q (f ≫ e ≫ c) ((f ≫ e) ≫ c) (𝟙 S)
    (by rw [Category.id_comp, Category.assoc f e c])
  have hb : k ≫ pullback.fst _ _ ≫ f ≫ e =
      Pair.pullbackMap j q (e ≫ c) f ≫ pullback.fst _ _ ≫ e := by
    simp only [k, Pair.comparePullbacks_fst_assoc, Pair.pullbackMap_fst_assoc, Category.id_comp]
  exact hb

/-- Include the old display by classifying its identity map as a pair. -/
def includeOld : E ⟶ total j p q c :=
  classify (presheaf j p q c) (ofOld j p q c w (𝟙 E))

theorem includeOld_apply {i k : Degree} (x : (E.obj i).obj k) :
    ((includeOld j p q c w).app i).app k x = ofOld j p q c w (bisimplexMap x) := by
  refine (classify_apply (presheaf j p q c) (ofOld j p q c w (𝟙 E)) x).trans ?_
  exact (restrict_ofOld j p q c w (bisimplexMap x) (𝟙 E)).trans
    (congrArg (ofOld j p q c w) (Category.comp_id _))

@[reassoc]
theorem includeOld_forget : includeOld j p q c w ≫ forget j p q c = c := by
  ext i k x
  change ((forget j p q c).app i).app k (((includeOld j p q c w).app i).app k x) =
    (c.app i).app k x
  rw [includeOld_apply]
  exact (forget_apply j p q c (ofOld j p q c w (bisimplexMap x))).trans
    (congrArg ((c.app i).app k) (bisimplexMap_id x))

end RzkBridge.DisplayGluing
