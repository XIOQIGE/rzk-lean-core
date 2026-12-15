import RzkBridge.GuardClosure
import RzkBridge.HorizontalRestriction
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over

/-!
# The C1 pullback test for horizontal guards

Phase III, S §3 (edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`,
specification `8c97f8ab716bc372`). Here a vertical trivial mono means
an anodyne extension in each horizontal degree, with the Kan–Quillen
lifting definition in simplicial sets. The displays of the terminal-index
bisimplicial model are vertical Reedy fibrations. The lifting comparison
uses this anodyne class directly.

The slice adjunction argument follows
[the right-horn criterion](https://github.com/higher-category-formalization/lean-formalizations/blob/db44b88b44d9e2020a6b55a57e3ff26b874a93ab/LeanFormalizations/Quasicategories/SmoothMapsRightHornCriterion.lean),
using all vertical horns. The adapted slice lifting argument is copyright
2026 the lean-formalizations contributors and is used under the MIT grant
retained in `Bridge/tests/LEAN-FORMALIZATIONS-LICENSE-MIT`.
-/

open CategoryTheory Limits MorphismProperty Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.C1Guard

universe u

private abbrev InRange {A B : SSet.{u}} (p : A ⟶ B) {n : Degree} (b : B.obj n) :=
  b ∈ Set.range (p.app n)

/-- Pullback of a horn over a simplicial set through a reflecting mono is either
the same horn up to isomorphism or a map between empty presheaves. -/
private theorem hornPull {A B : SSet.{u}} (p : A ⟶ B) [Mono p]
    (reflects : ∀ ⦃n k : Degree⦄ (β : n ⟶ k) (b : B.obj n),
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
  · have empty (k : Degree) : IsEmpty ((pullback b p).obj k) := ⟨fun z => by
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
    (reflects : ∀ ⦃n k : Degree⦄ (β : n ⟶ k) (b : Y.obj n),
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


private theorem anodyne_of_cartesian {X Y A B U V : SSet.{u}} {p : X ⟶ Y} [Mono p]
    (reflects : ∀ ⦃n k : Degree⦄ (β : n ⟶ k) (b : Y.obj n),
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

/-- The vertical Reedy trivial monos have the Kan left lifting property
in every horizontal degree. -/
def ColumnAnodyne {L N : BisimplicialSet.{u}} (h : L ⟶ N) : Prop :=
  ∀ m, SSet.anodyneExtensions (h.app m)

private theorem mono_columnAnodyne {L N : BisimplicialSet.{u}} {h : L ⟶ N}
    (hh : ColumnAnodyne h) : Mono h :=
  (NatTrans.mono_iff_mono_app h).mpr fun m => by
    have le : SSet.anodyneExtensions.{u} ≤ monomorphisms _ := by
      rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositions]
      exact retracts_le_iff.mpr (transfiniteCompositions_le_iff.mpr
        (pushouts_le_iff.mpr (coproducts_le_iff.mpr SSet.modelCategoryQuillen.J_le_monomorphisms)))
    exact le _ (hh m)

/-- The S §3 test, for every column-anodyne map over the base. The two
cartesian squares allow arbitrary choices of pullback objects. -/
def Good {K X : BisimplicialSet.{u}} (j : K ⟶ X) : Prop :=
  ∀ ⦃L N U V : BisimplicialSet.{u}⦄ {h : L ⟶ N} {f : N ⟶ X} {a : U ⟶ L}
    {b : V ⟶ N} {v : V ⟶ K} {i : U ⟶ V},
    IsPullback b v f j → IsPullback a i h b → ColumnAnodyne h → ColumnAnodyne i

/-- Reflection of vertical restrictions makes a monomorphism good in the
terminal-index vertical Kan model. -/
theorem good_of_reflectsVertical {K X : BisimplicialSet.{u}} {j : K ⟶ X} [Mono j]
    (hj : ReflectsVertical j) : Good j := by
  intro L N U V h f a b v i target test hh m
  exact anodyne_of_cartesian (p := j.app m) (by
    intro n k β x hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨y⟩ := hj β x ⟨⟨z, hz⟩⟩
    exact ⟨y.val, y.property⟩) (target.app m) (test.app m) (hh m)

/-- The pullback of a vertically discrete mono is good. -/
theorem good_horizontal {K X : BisimplicialSet.{u}} {U V : SSet.{u}}
    {j : K ⟶ X} {k : U ⟶ V} [Mono k] {a : K ⟶ verticallyDiscrete.obj U}
    {f : X ⟶ verticallyDiscrete.obj V} (square : IsPullback a j (verticallyDiscrete.map k) f) :
    Good j := by
  let := mono_horizontal square
  exact good_of_reflectsVertical (ReflectsVertical.horizontal square)

/-- Goodness survives arbitrary parameter pullback by pasting the test
with the parameter square. -/
theorem Good.of_isPullback {K X K' X' : BisimplicialSet.{u}} {j : K ⟶ X}
    {j' : K' ⟶ X'} {a : K' ⟶ K} {f : X' ⟶ X}
    (hj : Good j) (square : IsPullback a j' j f) : Good j' := by
  intro L N U V h g s t v i target test hh
  exact hj (target.flip.paste_horiz square).flip test hh

/-- A covered union of vertical-reflecting pieces is good when its
inclusion is mono. -/
theorem good_coveredUnion {A B U X : BisimplicialSet.{u}} {l : A ⟶ U} {r : B ⟶ U}
    {j : U ⟶ X} [Mono j] (cover : Covers l r)
    (hl : ReflectsVertical (l ≫ j)) (hr : ReflectsVertical (r ≫ j)) : Good j :=
  good_of_reflectsVertical (ReflectsVertical.coveredUnion cover hl hr)


private def complement {K N : SSet.{u}} (r : K ⟶ N)
    (reflects : ∀ ⦃n k : Degree⦄ (β : n ⟶ k) (x : N.obj n),
      InRange r (N.map β x) → InRange r x) : N.Subcomplex where
  obj n := (Set.range (r.app n))ᶜ
  map β _ hx hy := hx (reflects β _ hy)

private theorem complement_reflects {K N : SSet.{u}} {r : K ⟶ N}
    (reflects : ∀ ⦃n k : Degree⦄ (β : n ⟶ k) (x : N.obj n),
      InRange r (N.map β x) → InRange r x) {n k : Degree} (β : n ⟶ k) (x : N.obj n) :
    InRange (complement r reflects).ι (N.map β x) → InRange (complement r reflects).ι x := by
  rintro ⟨⟨y, hy⟩, e⟩
  refine ⟨⟨x, ?_⟩, rfl⟩
  rintro ⟨z, rfl⟩
  exact hy ⟨K.map β z, ((types_congr_hom (r.naturality β) z).trans e.symm)⟩

/-- The complement is used only in a single vertical column. It need not
be a horizontal subobject. In that column the relative map is the pushout
of the test pulled back to the complement. -/
private theorem relativeColumn {K N L P W : SSet.{u}}
    {r : K ⟶ N} {h : L ⟶ N} [Mono r] [Mono h]
    {a : W ⟶ L} {b : W ⟶ K} {l : L ⟶ P} {k : K ⟶ P} {j : P ⟶ N}
    (meet : IsPullback a b h r) (union : IsPushout a b l k)
    (left : l ≫ j = h) (right : k ≫ j = r)
    (reflects : ∀ ⦃n d : Degree⦄ (β : n ⟶ d) (x : N.obj n),
      InRange r (N.map β x) → InRange r x)
    (hh : SSet.anodyneExtensions h) : SSet.anodyneExtensions j := by
  classical
  let c := (complement r reflects).ι
  let x := pullback.fst h c
  let y := pullback.snd h c
  have columnMono (n : Degree) : Mono (j.app n) :=
    Types.mono_of_isPushout_of_isPullback (union.app n) (meet.app n)
      (NatTrans.congr_app left n) (NatTrans.congr_app right n)
      (fun _ _ _ _ e => injective_of_mono (r.app n) e)
  have cTest : IsPullback (x ≫ l) y j c := by
    apply IsPullback.of_forall_isPullback_app
    intro n
    have sq := (IsPullback.of_hasPullback h c).app n
    apply (Types.isPullback_iff _ _ _ _).mpr
    have comm : (x ≫ l) ≫ j = y ≫ c := by
      rw [Category.assoc, left, pullback.condition]
    refine ⟨NatTrans.congr_app comm n, ?_, ?_⟩
    · intro z₁ z₂ e
      apply Types.ext_of_isPullback sq
      · apply injective_of_mono (h.app n)
        have eq := congrArg (j.app n) e.1
        change (j.app n) ((l.app n) ((x.app n) z₁)) =
          (j.app n) ((l.app n) ((x.app n) z₂)) at eq
        rwa [← types_comp_apply (l.app n), ← types_comp_apply (l.app n),
          ← NatTrans.comp_app, NatTrans.congr_app left] at eq
      · exact e.2
    · intro z t e
      rcases Types.eq_or_eq_of_isPushout (union.app n) z with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · have ev : h.app n v = c.app n t :=
          (types_congr_hom (NatTrans.congr_app left n) v).symm.trans e
        obtain ⟨w, e₁, e₂⟩ := Types.exists_of_isPullback sq v t ev
        exact ⟨w, congrArg (l.app n) e₁, e₂⟩
      · have ev : r.app n v = c.app n t :=
          (types_congr_hom (NatTrans.congr_app right n) v).symm.trans e
        exact (t.property ⟨v, ev⟩).elim
  have cUnion : IsPushout (x ≫ l) y j c := by
    apply IsPushout.of_forall_isPushout_app
    intro n
    have := columnMono n
    apply Types.isPushout_of_isPullback_of_mono' (cTest.app n)
    · apply Set.eq_univ_of_forall
      intro z
      by_cases e : InRange r z
      · obtain ⟨v, rfl⟩ := e
        exact Or.inl ⟨k.app n v, types_congr_hom (NatTrans.congr_app right n) v⟩
      · exact Or.inr ⟨⟨z, e⟩, rfl⟩
    · exact fun _ _ _ _ e => injective_of_mono (c.app n) e
  have cy : SSet.anodyneExtensions y :=
    anodyne_of_cartesian (p := c) (by intro n k β z; exact complement_reflects reflects β z)
      IsPullback.of_id_snd (IsPullback.of_hasPullback h c) hh
  exact SSet.anodyneExtensions.of_isPushout cUnion cy

/-- The section-extension test for a typed prescription restricted to a
pullback face. This is the actual map `X_L ∪_(K_L) K_N ⟶ X_N` of S §3
with `N` and `L` the tests over the domain `X`. -/
noncomputable def relativeInclusion {K X E L N : BisimplicialSet.{u}}
    {j : K ⟶ X} {q : E ⟶ X} (_a : TypedBoundary j q) (h : L ⟶ N) (f : N ⟶ X) :
    pushout (pullback.fst h (pullback.snd j f)) (pullback.snd h (pullback.snd j f)) ⟶ N :=
  pushout.desc h (pullback.snd j f) pullback.condition

section PrescribedLift

variable {K X E L N : BisimplicialSet.{u}}
variable {j : K ⟶ X} {q : E ⟶ X} [Mono j]
variable {h : L ⟶ N} {f : N ⟶ X} (a : TypedBoundary j q)
variable (z : SmallReedyDisplay.Over a.proj (h ≫ f))

private abbrev faceOfTest := IsPullback.of_hasPullback j f

private abbrev meetOfTest := IsPullback.of_hasPullback h (pullback.snd j f)

private theorem restriction_agrees :
    pullback.fst h (pullback.snd j f) ≫ (a.underlying z).val =
      (pullback.snd h (pullback.snd j f) ≫ pullback.fst j f) ≫ a.val :=
  a.underlying_agrees z _ _ ((meetOfTest (j := j) (h := h) (f := f)).paste_vert
    (faceOfTest (j := j) (f := f)).flip).w

/-- The partial section on the relative domain, with its two prescribed legs. -/
noncomputable def prescribedMap :
    pushout (pullback.fst h (pullback.snd j f)) (pullback.snd h (pullback.snd j f)) ⟶ E :=
  pushout.desc (a.underlying z).val (pullback.fst j f ≫ a.val)
    (by rw [← Category.assoc, restriction_agrees a z])

/-- S §3's transposed section-extension lifting square for the given
typed partial section. -/
theorem relativeTest : CommSq (prescribedMap a z) (relativeInclusion a h f) q f := by
  constructor
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, prescribedMap, relativeInclusion,
      pushout.inl_desc, pushout.inl_desc, (a.underlying z).property]
  · rw [← Category.assoc, ← Category.assoc, prescribedMap, relativeInclusion,
      pushout.inr_desc, pushout.inr_desc, Category.assoc, a.over, pullback.condition]

/-- Extending the restricted section is exactly the relative lifting problem
for the body display, with its value prescribed on the test face. -/
theorem relativeTest_hasLift_iff :
    (relativeTest a z).HasLift ↔ (show CommSq z.val h a.proj f from ⟨z.property⟩).HasLift := by
  constructor
  · intro lifts
    obtain ⟨t⟩ := lifts.exists_lift
    let value : SmallReedyDisplay.Over q f := ⟨t.l, t.fac_right⟩
    have agreement : a.Agrees value := by
      apply (a.agrees_iff (faceOfTest (j := j) (f := f)).flip value).2
      have eq := congrArg (pushout.inr _ _ ≫ ·) t.fac_left
      simpa only [Category.assoc, relativeInclusion, prescribedMap, pushout.inr_desc_assoc,
        pushout.inr_desc] using eq
    let w := (a.sections f).symm ⟨value, agreement⟩
    have hw : w.val ≫ a.forget = t.l :=
      congrArg (fun s => s.val.val) ((a.sections f).apply_symm_apply ⟨value, agreement⟩)
    refine CommSq.HasLift.mk' ⟨w.val, (cancel_mono a.forget).mp ?_, w.property⟩
    rw [Category.assoc, hw]
    change h ≫ t.l = (a.underlying z).val
    simpa only [Category.assoc, relativeInclusion, prescribedMap, pushout.inl_desc_assoc,
      pushout.inl_desc] using congrArg (pushout.inl _ _ ≫ ·) t.fac_left
  · intro lifts
    obtain ⟨t⟩ := lifts.exists_lift
    let w : SmallReedyDisplay.Over a.proj f := ⟨t.l, t.fac_right⟩
    refine CommSq.HasLift.mk' ⟨(a.underlying w).val, ?_, (a.underlying w).property⟩
    apply pushout.hom_ext
    · change pushout.inl _ _ ≫ relativeInclusion a h f ≫ t.l ≫ a.forget =
        pushout.inl _ _ ≫ prescribedMap a z
      rw [relativeInclusion, pushout.inl_desc_assoc, ← Category.assoc, t.fac_left,
        prescribedMap, pushout.inl_desc]
      rfl
    · rw [relativeInclusion, pushout.inr_desc_assoc, prescribedMap, pushout.inr_desc]
      exact (a.agrees_iff (faceOfTest (j := j) (f := f)).flip _).mp (a.underlying_agrees w)

end PrescribedLift

/-- The section-extension map is a trivial mono on every test. The
prescription is typed over `j` and the display hypothesis is used in
`TypedBoundary.reedy` to obtain lifts against these maps. -/
theorem relativeInclusion_anodyne {K X E L N : BisimplicialSet.{u}}
    {j : K ⟶ X} {q : E ⟶ X} [Mono j] (a : TypedBoundary j q)
    (hj : ReflectsVertical j) {h : L ⟶ N} (hh : ColumnAnodyne h) (f : N ⟶ X) :
    ColumnAnodyne (relativeInclusion a h f) := by
  have := mono_columnAnodyne hh
  have face := hj.of_isPullback (IsPullback.of_hasPullback j f)
  intro m
  exact relativeColumn ((IsPullback.of_hasPullback h (pullback.snd j f)).app m)
    ((IsPushout.of_hasPushout _ _).app m)
    (NatTrans.congr_app (pushout.inl_desc _ _ _) m)
    (NatTrans.congr_app (pushout.inr_desc _ _ _) m)
    (by
      intro n k β x hx
      obtain ⟨z, hz⟩ := hx
      obtain ⟨y⟩ := face β x ⟨⟨z, hz⟩⟩
      exact ⟨y.val, y.property⟩)
    (hh m)


/-- The same relative map after a parameter pullback. The source comparison
is induced by the canonical pullback maps on the two boundary objects and
the identity on the test domain. -/
noncomputable def relativeInclusion_pull {K X E K' X' E' L N : BisimplicialSet.{u}}
    {j : K ⟶ X} {q : E ⟶ X} {j' : K' ⟶ X'} {q' : E' ⟶ X'}
    {k : K' ⟶ K} {e : E' ⟶ E} {σ : X' ⟶ X} [Mono j]
    (a : TypedBoundary j q) (face : IsPullback k j' j σ)
    (ambient : IsPullback e q' q σ) (h : L ⟶ N) (f : N ⟶ X') :
    Arrow.mk (relativeInclusion (a.pull face ambient) h f) ≅
      Arrow.mk (relativeInclusion a h (f ≫ σ)) := by
  let faceN := (IsPullback.of_hasPullback j' f).paste_horiz face
  let α := faceN.isoPullback.hom
  have w : α ≫ pullback.snd j (f ≫ σ) = pullback.snd j' f := faceN.isoPullback_hom_snd
  let β := pullback.map h (pullback.snd j' f) h (pullback.snd j (f ≫ σ))
    (𝟙 L) α (𝟙 N) (by simp) (by rw [w, Category.comp_id])
  have b₁ : pullback.fst h (pullback.snd j' f) ≫ 𝟙 L =
      β ≫ pullback.fst h (pullback.snd j (f ≫ σ)) := (pullback.lift_fst _ _ _).symm
  have b₂ : pullback.snd h (pullback.snd j' f) ≫ α =
      β ≫ pullback.snd h (pullback.snd j (f ≫ σ)) := (pullback.lift_snd _ _ _).symm
  let γ := pushout.map _ _ _ _ (𝟙 L) α β b₁ b₂
  refine Arrow.isoMk (asIso γ) (Iso.refl N) ?_
  change γ ≫ relativeInclusion a h (f ≫ σ) =
    relativeInclusion (a.pull face ambient) h f ≫ 𝟙 N
  apply pushout.hom_ext
  · simp [γ, relativeInclusion]
  · simp [γ, relativeInclusion, w]

/-- The reindexed typed boundary retains its Reedy display and its
relative inclusion passes the column-anodyne test. -/
theorem typed_pull {K X E K' X' E' L N : BisimplicialSet.{u}}
    {j : K ⟶ X} {q : E ⟶ X} {j' : K' ⟶ X'} {q' : E' ⟶ X'}
    {k : K' ⟶ K} {e : E' ⟶ E} {σ : X' ⟶ X} [Mono j]
    (a : TypedBoundary j q) (hj : ReflectsVertical j) (hq : IsReedyFibration q)
    (face : IsPullback k j' j σ) (ambient : IsPullback e q' q σ)
    {h : L ⟶ N} (hh : ColumnAnodyne h) (f : N ⟶ X') :
    IsReedyFibration (a.pull face ambient).proj ∧
      ColumnAnodyne (relativeInclusion (a.pull face ambient) h f) := by
  let := face.mono_snd_of_mono
  exact ⟨isReedyFibration_of_isPullback (a.pull_cartesian face ambient) (a.reedy hj hq),
    relativeInclusion_anodyne _ (hj.of_isPullback face) hh f⟩

/-!
For general moving boundaries the remaining map is
`X_L ∪_(K_L) K_N ⟶ X_N` when `X ⟶ T` and `K ⟶ T` are good
and the inclusion `K ⟶ X` need not reflect vertical restrictions.
That case requires a proof beyond the column complements used here.
The working-size necessity argument and the extension to general
elegant Reedy presheaf bases remain open in Lean.
-/

end RzkBridge.C1Guard
