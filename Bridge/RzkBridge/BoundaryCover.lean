import RzkBridge.HorizontalRestriction

/-!
# Gluing prescribed sections over two faces

The maps into the union are jointly surjective in every bidegree.
A pair of values descends to this union exactly when they agree on
the intersection. Any test of the glued restriction can likewise be
checked against both pieces.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge

universe u v

variable {W A B U Γ E T X : BisimplicialSet.{u}}

/-- Every cell of the union belongs to at least one piece. -/
def Covers (l : A ⟶ U) (r : B ⟶ U) : Prop :=
  ∀ ⦃m n : Degree⦄ (x : (U.obj m).obj n), Nonempty (Fiber l x) ∨ Nonempty (Fiber r x)

variable {l : A ⟶ U} {r : B ⟶ U} {f : W ⟶ A} {g : W ⟶ B}

/-- The union of two subobjects is a pushout of their actual intersection. -/
theorem Covers.isPushout [Mono l] [Mono r] (cover : Covers l r) (meet : IsPullback f g l r) :
    IsPushout f g l r := by
  refine IsPushout.of_forall_isPushout_app fun m =>
    IsPushout.of_forall_isPushout_app fun n => ?_
  apply Types.isPushout_of_isPullback_of_mono' ((meet.app m).app n)
  · apply Set.eq_univ_of_forall
    intro x
    rcases cover x with y | z
    · obtain ⟨a⟩ := y
      exact Or.inl ⟨a.val, a.property⟩
    · obtain ⟨b⟩ := z
      exact Or.inr ⟨b.val, b.property⟩
  · exact fun _ _ _ _ e => injective_of_mono ((r.app m).app n) e

namespace TypedBoundary

variable {j : U ⟶ Γ} {q : E ⟶ Γ} (meet : IsPullback f g l r) (cover : Covers l r)
    (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q)

theorem agree_of_glue (meet : IsPullback f g l r) (c : TypedBoundary j q)
    (ha : l ≫ c.val = a.val) (hb : r ≫ c.val = b.val) :
    f ≫ a.val = g ≫ b.val := by
  rw [← ha, ← hb, ← Category.assoc, meet.w, Category.assoc]

section

variable [Mono l] [Mono r]

/-- This is a section on the union, with no assumption that it extends
to all of the ambient context. -/
noncomputable def glue (meet : IsPullback f g l r) (cover : Covers l r)
    (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q)
    (e : f ≫ a.val = g ≫ b.val) : TypedBoundary j q where
  val := (cover.isPushout meet).desc a.val b.val e
  over := by
    apply (cover.isPushout meet).hom_ext
    · rw [← Category.assoc, IsPushout.inl_desc, a.over]
    · rw [← Category.assoc, IsPushout.inr_desc, b.over]

variable (e : f ≫ a.val = g ≫ b.val)

theorem glue_left : l ≫ (glue meet cover a b e).val = a.val :=
  (cover.isPushout meet).inl_desc _ _ _

theorem glue_right : r ≫ (glue meet cover a b e).val = b.val :=
  (cover.isPushout meet).inr_desc _ _ _

theorem glue_iff (meet : IsPullback f g l r) (cover : Covers l r)
    (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q) :
    (∃! c : TypedBoundary j q, l ≫ c.val = a.val ∧ r ≫ c.val = b.val) ↔
      f ≫ a.val = g ≫ b.val := by
  constructor
  · rintro ⟨c, ⟨ha, hb⟩, _⟩
    exact agree_of_glue a b meet c ha hb
  · intro h
    refine ⟨glue meet cover a b h, ⟨glue_left _ _ _ _ _, glue_right _ _ _ _ _⟩, ?_⟩
    rintro ⟨c, hc⟩ ⟨ha, hb⟩
    have eq : c = (glue meet cover a b h).val :=
      (cover.isPushout meet).hom_ext (ha.trans (glue_left _ _ _ _ _).symm)
        (hb.trans (glue_right _ _ _ _ _).symm)
    subst c
    rfl

end

variable {σ : T ⟶ Γ}

private theorem agrees_piece {c : TypedBoundary j q} (ha : l ≫ c.val = a.val)
    (z : Over q σ) (hz : c.Agrees z) : a.Agrees z := by
  intro D i x h
  rw [← ha, ← Category.assoc]
  exact hz i (x ≫ l) (by rw [Category.assoc, h])

private theorem agrees_cell {c : TypedBoundary j q} (ha : l ≫ c.val = a.val)
    (z : Over q σ) (hz : a.Agrees z) {m n : Degree} (t : (T.obj m).obj n)
    (u : (U.obj m).obj n) (w : (σ.app m).app n t = (j.app m).app n u)
    (mem : Nonempty (Fiber l u)) :
    (z.val.app m).app n t = (c.val.app m).app n u := by
  obtain ⟨x⟩ := mem
  have h : bisimplexMap t ≫ σ = bisimplexMap x.val ≫ l ≫ j := by
    rw [← Category.assoc, ← bisimplexMap_natural l, x.property,
      ← bisimplexMap_natural, ← bisimplexMap_natural, w]
  have e := hz _ _ h
  rw [← ha, ← Category.assoc, ← bisimplexMap_natural l, x.property,
    ← bisimplexMap_natural, ← bisimplexMap_natural] at e
  exact (bisimplexEquiv _ _ E).symm.injective e

/-- On any test, checking the glued prescription is equivalent to checking
the two given prescriptions. Different cells may use different pieces. -/
theorem agrees_iff_both (cover : Covers l r)
    (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q)
    (c : TypedBoundary j q) (ha : l ≫ c.val = a.val) (hb : r ≫ c.val = b.val)
    (z : Over q σ) : c.Agrees z ↔ a.Agrees z ∧ b.Agrees z := by
  refine ⟨fun h => ⟨agrees_piece a ha z h, agrees_piece b hb z h⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ D i x h
  ext m n d
  have w : (σ.app m).app n ((i.app m).app n d) = (j.app m).app n ((x.app m).app n d) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h m) n) d
  exact (cover ((x.app m).app n d)).elim
    (agrees_cell a ha z h₁ _ _ w) (agrees_cell b hb z h₂ _ _ w)

section

variable [Mono l] [Mono r] [Mono j] (e : f ≫ a.val = g ≫ b.val)

/-- The two conditions concern the same ambient section over σ. -/
noncomputable def coveredSections (meet : IsPullback f g l r) (cover : Covers l r)
    (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q)
    (e : f ≫ a.val = g ≫ b.val) (σ : T ⟶ Γ) :
    Over (glue meet cover a b e).proj σ ≃ {z : Over q σ // a.Agrees z ∧ b.Agrees z} :=
  ((glue meet cover a b e).sections σ).trans
    (Equiv.subtypeEquivRight fun z =>
      agrees_iff_both cover a b _ (glue_left meet cover a b e) (glue_right meet cover a b e) z)

theorem coveredSections_precompose (z : Over (glue meet cover a b e).proj σ) (p : X ⟶ T) :
    (coveredSections meet cover a b e (p ≫ σ) (precompose z p)).val =
      precompose (coveredSections meet cover a b e σ z).val p :=
  Subtype.ext (Category.assoc _ _ _)

end

/-- For a horizontal union the correspondence is on the actual small
relative Reedy display, with exactly the original bound. -/
noncomputable def horizontalSections [Mono l] [Mono r] (meet : IsPullback f g l r)
    (cover : Covers l r) (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q)
    (e : f ≫ a.val = g ≫ b.val)
    {V K : SSet.{u}} {i : V ⟶ K} [Mono i]
    {s : U ⟶ verticallyDiscrete.obj V} {p : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback s j (verticallyDiscrete.map i) p)
    {κ : Cardinal.{v}} (hq : IsReedyFibration q) (small : HasSmallFibers q κ) (σ : T ⟶ Γ) :
    Over ((glue meet cover a b e).horizontalDisplay h hq small).proj σ ≃
      {z : Over q σ // a.Agrees z ∧ b.Agrees z} := by
  have := mono_horizontal h
  exact coveredSections meet cover a b e σ

end TypedBoundary

end RzkBridge
