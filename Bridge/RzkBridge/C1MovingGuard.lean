import RzkBridge.C1Guard
import RzkBridge.C1Patches
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-!
# The C1 relative union test over a shared parameter

Phase III, split-guards §3 (specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`). Here the external index I is
terminal. In directed mode the horizontal simplex degree still varies. The
trivial monos are the columnwise Kan anodyne extensions of `C1Guard`.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.C1MovingGuard

open C1Guard

universe u

private abbrev vertex₀ := SSet.stdSimplex.δ.{u} (1 : Fin 2)
private abbrev vertex₁ := SSet.stdSimplex.δ.{u} (0 : Fin 2)
private noncomputable abbrev ends := coprod.desc vertex₀.{u} vertex₁.{u}

private abbrev point := (Δ[0] : SSet.{u})
private abbrev interval := (Δ[1] : SSet.{u})

private theorem ends_mono : Mono ends.{u} := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  let F : SSet.{u} ⥤ Type u := (evaluation _ _).obj n
  let A := point.{u}.obj n
  let e := (Types.binaryCoproductIso A A).symm ≪≫ PreservesColimitPair.iso F point point
  suffices hc : Mono (e.hom ≫ ends.{u}.app n) by
    constructor
    intro Z f g eq
    have w : (f ≫ e.inv) ≫ e.hom ≫ ends.app n = (g ≫ e.inv) ≫ e.hom ≫ ends.app n := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using eq
    have eq' := (cancel_mono (e.hom ≫ ends.app n)).mp w
    exact (cancel_mono e.inv).mp eq'
  apply ConcreteCategory.mono_of_injective
  have e₀ : (↾Sum.inl : A ⟶ A ⊕ A) ≫ e.hom = (coprod.inl : point.{u} ⟶ point.{u} ⨿ point.{u}).app n := by
    change (↾Sum.inl) ≫ (Types.binaryCoproductIso A A).inv ≫
      coprodComparison F point point = F.map (coprod.inl : point.{u} ⟶ point.{u} ⨿ point.{u})
    rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_inv]
    exact inl_coprodComparison F point.{u} point.{u}
  have e₁ : (↾Sum.inr : A ⟶ A ⊕ A) ≫ e.hom = (coprod.inr : point.{u} ⟶ point.{u} ⨿ point.{u}).app n := by
    change (↾Sum.inr) ≫ (Types.binaryCoproductIso A A).inv ≫
      coprodComparison F point point = F.map (coprod.inr : point.{u} ⟶ point.{u} ⨿ point.{u})
    rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_inv]
    exact inr_coprodComparison F point.{u} point.{u}
  have ev₀ (a : A) : (e.hom ≫ ends.app n) (Sum.inl a) = vertex₀.app n a := by
    have w : (coprod.inl : point.{u} ⟶ point ⨿ point).app n ≫ ends.app n = vertex₀.app n :=
      NatTrans.congr_app (coprod.inl_desc vertex₀.{u} vertex₁.{u}) n
    rw [← w, ← e₀, Category.assoc]
    rfl
  have ev₁ (a : A) : (e.hom ≫ ends.app n) (Sum.inr a) = vertex₁.app n a := by
    have w : (coprod.inr : point.{u} ⟶ point ⨿ point).app n ≫ ends.app n = vertex₁.app n :=
      NatTrans.congr_app (coprod.inr_desc vertex₀.{u} vertex₁.{u}) n
    rw [← w, ← e₁, Category.assoc]
    rfl
  have disjoint (a b : A) : vertex₀.app n a ≠ vertex₁.app n b := by
    intro eq
    have k := congrArg (fun s : interval.{u}.obj n => (SSet.stdSimplex.objEquiv s).toOrderHom 0) eq
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv a).toOrderHom 0) =
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv b).toOrderHom 0) at k
    rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv a).toOrderHom 0),
      Fin.eq_zero ((SSet.stdSimplex.objEquiv b).toOrderHom 0)] at k
    exact (by decide : (0 : Fin 2) ≠ 1) k
  rintro (a | a) (b | b) eq
  · exact congrArg Sum.inl (injective_of_mono _ ((ev₀ a).symm.trans (eq.trans (ev₀ b))))
  · exact (disjoint a b ((ev₀ a).symm.trans (eq.trans (ev₁ b)))).elim
  · exact (disjoint b a ((ev₀ b).symm.trans (eq.symm.trans (ev₁ a)))).elim
  · exact congrArg Sum.inr (injective_of_mono _ ((ev₁ a).symm.trans (eq.trans (ev₁ b))))

private noncomputable def onEnds {B E : SSet.{u}} (s t : B ⟶ E) :
    B ⊗ (point ⨿ point) ⟶ E :=
  inv (coprodComparison (tensorLeft B) point point) ≫
    coprod.desc (fst B point ≫ s) (fst B point ≫ t)

@[reassoc]
private theorem onEnds_left {B E : SSet.{u}} (s t : B ⟶ E) :
    (B ◁ coprod.inl) ≫ onEnds s t = fst B point ≫ s := by
  change (tensorLeft B).map coprod.inl ≫ _ = _
  rw [onEnds, map_inl_inv_coprodComparison_assoc, coprod.inl_desc]

@[reassoc]
private theorem onEnds_right {B E : SSet.{u}} (s t : B ⟶ E) :
    (B ◁ coprod.inr) ≫ onEnds s t = fst B point ≫ t := by
  change (tensorLeft B).map coprod.inr ≫ _ = _
  rw [onEnds, map_inr_inv_coprodComparison_assoc, coprod.inr_desc]

private theorem ends_hom_ext {B E : SSet.{u}} {s t : B ⊗ (point ⨿ point) ⟶ E}
    (left : (B ◁ coprod.inl) ≫ s = (B ◁ coprod.inl) ≫ t)
    (right : (B ◁ coprod.inr) ≫ s = (B ◁ coprod.inr) ≫ t) : s = t := by
  apply (cancel_epi (coprodComparison (tensorLeft B) point point)).1
  apply coprod.hom_ext
  · rw [inl_coprodComparison_assoc, inl_coprodComparison_assoc]
    exact left
  · rw [inr_coprodComparison_assoc, inr_coprodComparison_assoc]
    exact right

/-- Kan anodyne extensions cancel a preceding anodyne extension when
the remaining map is mono. Use the interval to adjust a lift for the
composite so that it agrees with the prescribed map on the middle object. -/
theorem anodyne_of_comp {A B C : SSet.{u}} {i : A ⟶ B} {j : B ⟶ C} [Mono j]
    (hi : SSet.anodyneExtensions i) (hij : SSet.anodyneExtensions (i ≫ j)) :
    SSet.anodyneExtensions j := by
  intro E Y p hp
  refine ⟨fun {a b} square => ?_⟩
  let composite : CommSq (i ≫ a) (i ≫ j) p b := ⟨by simp [Category.assoc, square.w]⟩
  obtain ⟨s⟩ := ((hij p hp).sq_hasLift composite).exists_lift
  let l := j ≫ s.l
  have hl : i ≫ l = i ≫ a := by simpa [l, Category.assoc] using s.fac_left
  have hb : l ≫ p = a ≫ p := by
    change (j ≫ s.l) ≫ p = _
    rw [Category.assoc, s.fac_right, square.w]
  let : Mono ends.{u} := ends_mono
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ends
  let c := pp.isPushout.desc (onEnds l a) (fst A interval ≫ i ≫ a) (by
    change (i ▷ (point ⨿ point)) ≫ onEnds l a = (A ◁ ends) ≫ fst A interval ≫ i ≫ a
    apply ends_hom_ext
    · rw [whisker_exchange_assoc, onEnds_left, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        hl]
    · rw [whisker_exchange_assoc, onEnds_right, CartesianMonoidalCategory.whiskerRight_fst_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
  let first : CommSq c pp.ι p (fst B interval ≫ a ≫ p) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [pp.inl_ι_assoc, ← Category.assoc, show pp.inl ≫ c = onEnds l a from
        pp.isPushout.inl_desc ..]
      change onEnds l a ≫ p = (B ◁ ends) ≫ fst B interval ≫ a ≫ p
      apply ends_hom_ext
      · rw [onEnds_left_assoc, hb, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      · rw [onEnds_right_assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [pp.inr_ι_assoc, ← Category.assoc, show pp.inr ≫ c = fst A interval ≫ i ≫ a from
        pp.isPushout.inr_desc ..]
      change (fst A interval ≫ i ≫ a) ≫ p = (i ▷ interval) ≫ fst B interval ≫ a ≫ p
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, Category.assoc]⟩
  obtain ⟨H⟩ := ((SSet.anodyneExtensions_pushoutObjObjι' pp hi p hp).sq_hasLift first).exists_lift
  have boundary : (B ◁ ends) ≫ H.l = onEnds l a := by
    change ((curriedTensor SSet).obj B).map ends ≫ H.l = _
    rw [← pp.inl_ι, Category.assoc, H.fac_left]
    exact pp.isPushout.inl_desc ..
  have H₀ : (B ◁ vertex₀) ≫ H.l = fst B point ≫ l := by
    simpa only [← Category.assoc, ← whiskerLeft_comp, coprod.inl_desc, onEnds_left] using
      congrArg ((B ◁ coprod.inl) ≫ ·) boundary
  have H₁ : (B ◁ vertex₁) ≫ H.l = fst B point ≫ a := by
    simpa only [← Category.assoc, ← whiskerLeft_comp, coprod.inr_desc, onEnds_right] using
      congrArg ((B ◁ coprod.inr) ≫ ·) boundary
  let qq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j vertex₀
  let d := qq.isPushout.desc (fst C point ≫ s.l) H.l (by
    change (j ▷ point) ≫ fst C point ≫ s.l = (B ◁ vertex₀) ≫ H.l
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, H₀])
  let second : CommSq d qq.ι p (fst C interval ≫ b) := ⟨by
    apply qq.isPushout.hom_ext
    · rw [qq.inl_ι_assoc, ← Category.assoc, show qq.inl ≫ d = fst C point ≫ s.l from
        qq.isPushout.inl_desc .., Category.assoc, s.fac_right]
      change fst C point ≫ b = (C ◁ vertex₀) ≫ fst C interval ≫ b
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [qq.inr_ι_assoc, ← Category.assoc, show qq.inr ≫ d = H.l from
        qq.isPushout.inr_desc .., H.fac_right]
      change fst B interval ≫ a ≫ p = (j ▷ interval) ≫ fst C interval ≫ b
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, square.w]⟩
  obtain ⟨K⟩ := ((SSet.anodyneExtensions_pushoutObjObjι qq
    anodyneExtensions_initialVertexStdSimplexOne p hp).sq_hasLift second).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ K.l, ?_, ?_⟩
  · have side : (j ▷ interval) ≫ K.l = H.l := by
      change ((curriedTensor SSet).map j).app interval ≫ K.l = _
      rw [← qq.inr_ι, Category.assoc, K.fac_left]
      exact qq.isPushout.inr_desc ..
    have endEq (D : SSet.{u}) : D ◁ vertex₁ = fst D point ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [vertex₁, SSet.stdSimplex.δ_zero_eq_const, SSet.ι₁]
    have w : SSet.ι₁ ≫ H.l = a := by
      let t := CartesianMonoidalCategory.lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B)
      have ht : t ≫ fst B point = 𝟙 B := CartesianMonoidalCategory.lift_fst _ _
      rw [endEq B, Category.assoc] at H₁
      simpa only [← Category.assoc, ht, Category.id_comp] using congrArg (t ≫ ·) H₁
    rw [← SSet.ι₁_comp_assoc, side, w]
  · rw [Category.assoc, K.fac_right]
    simp [SSet.ι₁]

section Union

variable {K X T E L N XL XN : BisimplicialSet.{u}}
variable {j : K ⟶ X} {p : X ⟶ T} {q : E ⟶ X} [Mono j]
variable {h : L ⟶ N} {f : N ⟶ T} {x : XN ⟶ X} {n : XN ⟶ N}
variable {i : XL ⟶ XN} {l : XL ⟶ L}

/-- S §3's relative union, with the test totals (X_L,X_N) given by
cartesian squares. The two good maps have the same parameter codomain. -/
theorem relativeInclusion_anodyne (a : TypedBoundary j q) (hp : Good p) (hk : Good (j ≫ p))
    (target : IsPullback x n p f) (test : IsPullback l i h n)
    (hh : ColumnAnodyne h) : ColumnAnodyne (C1Guard.relativeInclusion a i x) := by
  let face := IsPullback.of_hasPullback j x
  let meet := IsPullback.of_hasPullback i (pullback.snd j x)
  have hi := hp target.flip test hh
  have hk' := hk (face.flip.paste_horiz target.flip) (meet.paste_horiz test) hh
  have monoI : Mono i := (NatTrans.mono_iff_mono_app _).2
    (fun m => anodyne_le_monomorphisms _ (hi m))
  have monoK : Mono (pullback.snd j x) := face.mono_snd_of_mono
  let inclusion := C1Guard.relativeInclusion a i x
  let union := IsPushout.of_hasPushout (pullback.fst i (pullback.snd j x))
    (pullback.snd i (pullback.snd j x))
  have left : pushout.inl _ _ ≫ inclusion = i := pushout.inl_desc _ _ _
  have right : pushout.inr _ _ ≫ inclusion = pullback.snd j x := pushout.inr_desc _ _ _
  intro m
  let : Mono (inclusion.app m) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    Types.mono_of_isPushout_of_isPullback ((union.app m).app d) ((meet.app m).app d)
      (NatTrans.congr_app (NatTrans.congr_app left m) d)
      (NatTrans.congr_app (NatTrans.congr_app right m) d)
      (fun _ _ _ _ eq => injective_of_mono ((pullback.snd j x).app m |>.app d) eq)
  have first := SSet.anodyneExtensions.of_isPushout (union.app m) (hk' m)
  apply anodyne_of_comp first
  rw [← NatTrans.comp_app, left]
  exact hi m

/-- For the ambient parameter (T=X) the test totals can be (L,N)
themselves. Goodness of the guard suffices in this specialization. -/
theorem ambient (a : TypedBoundary j q) (hj : Good j) (f : N ⟶ X) (hh : ColumnAnodyne h) :
    ColumnAnodyne (C1Guard.relativeInclusion a h f) := by
  have idGood : Good (𝟙 X) := by
    intro L N U V h f a b v i target test hh
    let : IsIso b := target.flip.isIso_snd_of_isIso
    let : IsIso a := test.flip.isIso_snd_of_isIso
    intro m
    let e : Arrow.mk (i.app m) ≅ Arrow.mk (h.app m) :=
      Arrow.isoMk (asIso (a.app m)) (asIso (b.app m)) (NatTrans.congr_app test.w m)
    exact (SSet.anodyneExtensions.arrow_mk_iso_iff e).2 (hh m)
  exact relativeInclusion_anodyne a idGood (by simpa only [Category.comp_id] using hj)
    IsPullback.of_id_snd (IsPullback.of_id_snd (f := h)).flip hh

end Union

section ParameterChange

variable {K X E K' X' E' XL XN : BisimplicialSet.{u}}
variable {j : K ⟶ X} {q : E ⟶ X} {j' : K' ⟶ X'} {q' : E' ⟶ X'}
variable {k : K' ⟶ K} {e : E' ⟶ E} {s : X' ⟶ X} [Mono j] [Mono j']
variable (a : TypedBoundary j q) (face : IsPullback k j' j s)
variable (display : IsPullback e q' q s)
variable {i : XL ⟶ XN} {x : XN ⟶ X'}
variable (z : SmallReedyDisplay.Over (a.pull face display).proj (i ≫ x))

/-- With the test totals identified by cartesian pasting, transport the
section on (X_L) through the cartesian square of restricted displays. -/
noncomputable def transportSection :
    SmallReedyDisplay.Over a.proj (i ≫ x ≫ s) :=
  ⟨z.val ≫ a.pullMap face display, by
    rw [Category.assoc, (a.pull_cartesian face display).w, ← Category.assoc, z.property,
      Category.assoc]⟩

/-- The test face over the reindexed (X_N) is the same pullback face
over the original (X), by reassociation. -/
noncomputable def testFaceIso (face : IsPullback k j' j s) (x : XN ⟶ X') :
    pullback j' x ≅ pullback j (x ≫ s) :=
  ((IsPullback.of_hasPullback j' x).paste_horiz face).isoPullback

omit [Mono j'] in
/-- The comparison of relative domains sends the ambient leg to itself
and the face leg through the canonical reassociation of pullbacks. -/
theorem relativeInclusion_pull_legs :
    let cmp := C1Guard.relativeInclusion_pull a face display i x
    pushout.inl _ _ ≫ cmp.hom.left = pushout.inl _ _ ∧
    pushout.inr _ _ ≫ cmp.hom.left = (testFaceIso face x).hom ≫ pushout.inr _ _ := by
  dsimp only [C1Guard.relativeInclusion_pull, Arrow.isoMk, Arrow.homMk, asIso]
  constructor
  · simp [pushout.map]
  · simp [pushout.map, testFaceIso]

/-- The original lifting square pulls back along the display square.
Its top edge commutes on the ambient section and the prescribed face
separately, using the legs of the relative domain comparison. -/
theorem prescribedMap_pull :
    let cmp := C1Guard.relativeInclusion_pull a face display i x
    prescribedMap (a.pull face display) z ≫ e =
      cmp.hom.left ≫ prescribedMap a (transportSection a face display z) := by
  dsimp only
  have legs := relativeInclusion_pull_legs (i := i) (x := x) a face display
  apply pushout.hom_ext
  · rw [← Category.assoc, prescribedMap, pushout.inl_desc,
      ← Category.assoc, legs.1, prescribedMap, pushout.inl_desc]
    change (z.val ≫ (a.pull face display).forget) ≫ e =
      (z.val ≫ a.pullMap face display) ≫ a.forget
    rw [Category.assoc, Category.assoc, a.pullMap_forget]
  · rw [← Category.assoc, prescribedMap, pushout.inr_desc, ← Category.assoc, legs.2]
    rw [Category.assoc (testFaceIso face x).hom, prescribedMap, pushout.inr_desc,
      Category.assoc (pullback.fst j' x), a.pull_val,
      ← Category.assoc (pullback.fst j' x), ← Category.assoc (testFaceIso face x).hom,
      show (testFaceIso face x).hom ≫ pullback.fst j (x ≫ s) = pullback.fst j' x ≫ k from
        ((IsPullback.of_hasPullback j' x).paste_horiz face).isoPullback_hom_fst]

/-- A lift in the reindexed square is exactly a lift in the original
square with the transported prescription on the shared test totals. -/
theorem relativeTest_pull_hasLift_iff :
    (relativeTest (a.pull face display) z).HasLift ↔
      (relativeTest a (transportSection a face display z)).HasLift := by
  let cmp := C1Guard.relativeInclusion_pull a face display i x
  have w := cmp.hom.w
  change cmp.hom.left ≫ C1Guard.relativeInclusion a i (x ≫ s) =
    C1Guard.relativeInclusion (a.pull face display) i x ≫ 𝟙 XN at w
  rw [Category.comp_id] at w
  have top := prescribedMap_pull a face display z
  constructor
  · intro lift
    obtain ⟨t⟩ := lift.exists_lift
    refine CommSq.HasLift.mk' ⟨t.l ≫ e, ?_, ?_⟩
    · apply (cancel_epi cmp.hom.left).mp
      rw [← Category.assoc, w, ← Category.assoc, t.fac_left, top]
    · rw [Category.assoc, display.w, ← Category.assoc, t.fac_right]
  · intro lift
    obtain ⟨t⟩ := lift.exists_lift
    let d := display.lift t.l x t.fac_right
    refine CommSq.HasLift.mk' ⟨d, ?_, display.lift_snd _ _ _⟩
    apply display.hom_ext
    · rw [Category.assoc, display.lift_fst, ← w, Category.assoc, t.fac_left, top]
    · rw [Category.assoc, display.lift_snd]
      exact (relativeTest (a.pull face display) z).w.symm

end ParameterChange

/-- A test over a changed parameter uses the same two test totals over
the original parameter. Its relative inclusion is anodyne by the two
original goodness hypotheses, with the comparison given by
`C1Guard.relativeInclusion_pull`. -/
theorem relativeInclusion_reindex
    {K X T E K' X' T' E' L N XL XN : BisimplicialSet.{u}}
    {j : K ⟶ X} {p : X ⟶ T} {q : E ⟶ X}
    {j' : K' ⟶ X'} {p' : X' ⟶ T'} {q' : E' ⟶ X'}
    {k : K' ⟶ K} {s : X' ⟶ X} {σ : T' ⟶ T} {e : E' ⟶ E} [Mono j]
    (a : TypedBoundary j q) (hp : Good p) (hk : Good (j ≫ p))
    (parameter : IsPullback s p' p σ) (face : IsPullback k j' j s)
    (display : IsPullback e q' q s)
    {h : L ⟶ N} {f : N ⟶ T'} {x : XN ⟶ X'} {n : XN ⟶ N}
    {l : XL ⟶ L} {i : XL ⟶ XN} (target : IsPullback x n p' f)
    (test : IsPullback l i h n) (hh : ColumnAnodyne h) :
    ColumnAnodyne (C1Guard.relativeInclusion (a.pull face display) i x) := by
  have original := relativeInclusion_anodyne a hp hk (target.paste_horiz parameter) test hh
  let cmp := C1Guard.relativeInclusion_pull a face display i x
  intro m
  exact (SSet.anodyneExtensions.arrow_mk_iso_iff
    ((((evaluation _ _).obj m).mapArrow).mapIso cmp)).2 (original m)

end RzkBridge.C1MovingGuard
