import RzkBridge.GuardClosure
import RzkBridge.HorizontalRestriction
import RzkBridge.C1Anodyne

/-!
# The C1 pullback test for horizontal guards

Phase III, S §3 (edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`,
specification `8c97f8ab716bc372`). Here a vertical trivial mono means
an anodyne extension in each horizontal degree, with the Kan–Quillen
lifting definition in simplicial sets. The displays of the terminal-index
bisimplicial model are vertical Reedy fibrations. The lifting comparison
uses this anodyne class directly.
-/

open CategoryTheory Limits MorphismProperty Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

namespace RzkBridge.C1Guard

universe u

/-- The vertical Reedy trivial monos have the Kan left lifting property
in every horizontal degree. -/
def ColumnAnodyne {L N : BisimplicialSet.{u}} (h : L ⟶ N) : Prop :=
  ∀ m, SSet.anodyneExtensions (h.app m)

private theorem mono_columnAnodyne {L N : BisimplicialSet.{u}} {h : L ⟶ N}
    (hh : ColumnAnodyne h) : Mono h :=
  (NatTrans.mono_iff_mono_app h).mpr fun m => anodyne_le_monomorphisms _ (hh m)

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
