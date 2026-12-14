import RzkBridge.BoundaryBaseChange
import RzkBridge.BoundaryCover

/-!
# Base change of gluing over two faces

The cover, matching condition, and glued value persist under pullback.
On sections over a test, the comparison is induced by the actual maps
of the restricted and ambient displays.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge

universe u

section TestSections

variable {X Y P Q T : BisimplicialSet.{u}} {d : P ⟶ Q} {p : P ⟶ X} {q : Q ⟶ Y}
    {σ : X ⟶ Y}

/-- Sections over a test map correspond by the original leg of a pullback square. -/
noncomputable def sectionsOfPullback (square : IsPullback d p q σ) (τ : T ⟶ X) :
    Over p τ ≃ Over q (τ ≫ σ) where
  toFun z := ⟨z.val ≫ d, by rw [Category.assoc, square.w, ← Category.assoc, z.property]⟩
  invFun z := ⟨square.lift z.val τ z.property, square.lift_snd _ _ _⟩
  left_inv z := by
    apply Subtype.ext
    exact square.hom_ext (square.lift_fst ..) ((square.lift_snd ..).trans z.property.symm)
  right_inv z := Subtype.ext (square.lift_fst ..)

theorem sectionsOfPullback_val (square : IsPullback d p q σ) (τ : T ⟶ X) (z : Over p τ) :
    (sectionsOfPullback square τ z).val = z.val ≫ d := rfl

/-- Two consecutive section transports agree with transport using any pullback of the composite. -/
theorem sectionsOfPullback_comp {P₂ X₂ P₀ : BisimplicialSet.{u}}
    {d₂ : P₂ ⟶ P} {p₂ : P₂ ⟶ X₂} {σ₂ : X₂ ⟶ X} {d₀ : P₀ ⟶ Q} {p₀ : P₀ ⟶ X₂}
    (first : IsPullback d p q σ) (second : IsPullback d₂ p₂ p σ₂)
    (direct : IsPullback d₀ p₀ q (σ₂ ≫ σ)) (τ : T ⟶ X₂) (z : Over p₂ τ) :
    let cmp := (second.paste_horiz first).isoIsPullback _ _ direct
    let z₀ : Over p₀ τ := ⟨z.val ≫ cmp.hom,
      (Category.assoc _ _ _).trans <|
        (congrArg (z.val ≫ ·) (IsPullback.isoIsPullback_hom_snd _ _ _ _)).trans z.property⟩
    sectionsOfPullback direct τ z₀ =
      ⟨(sectionsOfPullback first (τ ≫ σ₂) (sectionsOfPullback second τ z)).val,
        (sectionsOfPullback first (τ ≫ σ₂) (sectionsOfPullback second τ z)).property.trans
          (Category.assoc _ _ _)⟩ := by
  apply Subtype.ext
  dsimp only [sectionsOfPullback, Equiv.coe_fn_mk]
  rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, Category.assoc]

end TestSections

namespace TypedBoundary

section CompareRestriction

variable {U U' Γ Δ E E' : BisimplicialSet.{u}}
    {p : U' ⟶ U} {j : U ⟶ Γ} {j' : U' ⟶ Δ} {q : E ⟶ Γ} {q' : E' ⟶ Δ} {e : E' ⟶ E}
    {σ : Δ ⟶ Γ} (face : IsPullback p j' j σ) (ambient : IsPullback e q' q σ) [Mono j]

private noncomputable def pullMapOfEq {c : TypedBoundary j q} {c' : TypedBoundary j' q'}
    (h : c.pull face ambient = c') : c'.total ⟶ c.total := by
  subst c'
  exact c.pullMap face ambient

private theorem pullMapOfEq_forget {c : TypedBoundary j q} {c' : TypedBoundary j' q'}
    (h : c.pull face ambient = c') :
    pullMapOfEq face ambient h ≫ c.forget = c'.forget ≫ e := by
  subst c'
  exact c.pullMap_forget face ambient

private theorem pullMapOfEq_cartesian {c : TypedBoundary j q} {c' : TypedBoundary j' q'}
    (h : c.pull face ambient = c') : IsPullback (pullMapOfEq face ambient h) c'.proj c.proj σ := by
  subst c'
  exact c.pull_cartesian face ambient

omit [Mono j] in
/-- Pulling a typed value respects the canonical comparisons of both independently
chosen pullbacks. -/
theorem pull_compare {U₀ E₀ : BisimplicialSet.{u}}
    {p₀ : U₀ ⟶ U} {j₀ : U₀ ⟶ Δ} {e₀ : E₀ ⟶ E} {q₀ : E₀ ⟶ Δ}
    (face₀ : IsPullback p₀ j₀ j σ) (ambient₀ : IsPullback e₀ q₀ q σ)
    (c : TypedBoundary j q) :
    (face.isoIsPullback _ _ face₀).hom ≫ (c.pull face₀ ambient₀).val =
      (c.pull face ambient).val ≫ (ambient.isoIsPullback _ _ ambient₀).hom := by
  apply ambient₀.hom_ext
  · rw [Category.assoc, Category.assoc, pull_val, IsPullback.isoIsPullback_hom_fst, pull_val,
      ← Category.assoc, IsPullback.isoIsPullback_hom_fst]
  · rw [Category.assoc, Category.assoc, (c.pull face₀ ambient₀).over,
      IsPullback.isoIsPullback_hom_snd, IsPullback.isoIsPullback_hom_snd, (c.pull face ambient).over]

end CompareRestriction

end TypedBoundary

section Pieces

variable {W A B U W' A' B' U' : BisimplicialSet.{u}}
    {l : A ⟶ U} {r : B ⟶ U} {l' : A' ⟶ U'} {r' : B' ⟶ U'}
    {f : W ⟶ A} {g : W ⟶ B} {f' : W' ⟶ A'} {g' : W' ⟶ B'}
    {i : A' ⟶ A} {k : B' ⟶ B} {p : U' ⟶ U}
    (left : IsPullback i l' l p) (right : IsPullback k r' r p)

/-- The two pulled subobjects cover in every bidegree. -/
theorem Covers.pull (cover : Covers l r) (left : IsPullback i l' l p)
    (right : IsPullback k r' r p) : Covers l' r' := by
  intro m n x
  rcases cover ((p.app m).app n x) with y | y
  · exact Or.inl (y.map (fiberEquiv left x).symm)
  · exact Or.inr (y.map (fiberEquiv right x).symm)

variable (meet : IsPullback f g l r) (meet' : IsPullback f' g' l' r')

include left right meet meet'

/-- The canonical map from the chosen new intersection to the old one. -/
noncomputable def coverIntersectionMap : W' ⟶ W :=
  meet.lift (f' ≫ i) (g' ≫ k) (by
    simp only [Category.assoc, left.w, right.w]
    rw [← Category.assoc, meet'.w, Category.assoc])

@[reassoc]
theorem coverIntersectionMap_fst : coverIntersectionMap left right meet meet' ≫ f = f' ≫ i :=
  meet.lift_fst _ _ _

@[reassoc]
theorem coverIntersectionMap_snd : coverIntersectionMap left right meet meet' ≫ g = g' ≫ k :=
  meet.lift_snd _ _ _

/-- The chosen intersection after base change also pulls back the intersection. -/
theorem coverIntersectionMap_cartesian :
    IsPullback (coverIntersectionMap left right meet meet') (g' ≫ r') (g ≫ r) p := by
  have outer := meet'.paste_horiz left
  rw [← coverIntersectionMap_fst left right meet meet', ← right.w] at outer
  exact (outer.of_right (coverIntersectionMap_snd left right meet meet') meet).paste_vert right

namespace TypedBoundary

variable {Γ Δ E E' T : BisimplicialSet.{u}}
    {j : U ⟶ Γ} {j' : U' ⟶ Δ} {q : E ⟶ Γ} {q' : E' ⟶ Δ} {e : E' ⟶ E} {σ : Δ ⟶ Γ}
    (face : IsPullback p j' j σ) (ambient : IsPullback e q' q σ)
    (a : TypedBoundary (l ≫ j) q) (b : TypedBoundary (r ≫ j) q)
    (h : f ≫ a.val = g ≫ b.val)

include h in
/-- Matching values still agree on the independently chosen new intersection. -/
theorem pull_match :
    f' ≫ (a.pull (left.paste_vert face) ambient).val =
      g' ≫ (b.pull (right.paste_vert face) ambient).val := by
  apply ambient.hom_ext
  · calc
      (f' ≫ (a.pull (left.paste_vert face) ambient).val) ≫ e
          = coverIntersectionMap left right meet meet' ≫ f ≫ a.val := by
              rw [Category.assoc, pull_val, coverIntersectionMap_fst_assoc]
      _ = coverIntersectionMap left right meet meet' ≫ g ≫ b.val := by rw [h]
      _ = (g' ≫ (b.pull (right.paste_vert face) ambient).val) ≫ e := by
            rw [Category.assoc, pull_val, coverIntersectionMap_snd_assoc]
  · rw [Category.assoc, Category.assoc, (a.pull (left.paste_vert face) ambient).over,
      (b.pull (right.paste_vert face) ambient).over, ← Category.assoc f',
      meet'.w, Category.assoc]

variable [Mono l] [Mono r]

/-- Glue the two prescriptions after changing the union and ambient display. -/
noncomputable abbrev glueOfPulls (cover : Covers l r) [Mono l'] [Mono r'] : TypedBoundary j' q' :=
  glue meet' (cover.pull left right) (a.pull (left.paste_vert face) ambient)
    (b.pull (right.paste_vert face) ambient) (pull_match left right meet meet' face ambient a b h)

/-- Base change of the glued value is the glue of the pulled values. -/
theorem pull_glue (cover : Covers l r) [Mono l'] [Mono r'] :
    (glue meet cover a b h).pull face ambient = glueOfPulls left right meet meet' face ambient a b h cover := by
  let c := (glue meet cover a b h).pull face ambient
  let a' := a.pull (left.paste_vert face) ambient
  let b' := b.pull (right.paste_vert face) ambient
  have hl : l' ≫ c.val = a'.val := by
    apply ambient.hom_ext
    · dsimp only [c, a']
      rw [Category.assoc, pull_val, pull_val, ← Category.assoc, ← left.w, Category.assoc,
        glue_left]
    · rw [Category.assoc, c.over, a'.over]
  have hr : r' ≫ c.val = b'.val := by
    apply ambient.hom_ext
    · dsimp only [c, b']
      rw [Category.assoc, pull_val, pull_val, ← Category.assoc, ← right.w, Category.assoc,
        glue_right]
    · rw [Category.assoc, c.over, b'.over]
  exact ((glue_iff meet' (cover.pull left right) a' b').mpr
    (pull_match left right meet meet' face ambient a b h)).unique ⟨hl, hr⟩
    ⟨glue_left .., glue_right ..⟩

/-- A different choice of all the pullbacks gives the same glued prescription via
the canonical comparisons of the union and display. -/
theorem glueOfPulls_compare [Mono l'] [Mono r'] (cover : Covers l r)
    {U₀ E₀ A₀ B₀ W₀ : BisimplicialSet.{u}}
    {p₀ : U₀ ⟶ U} {j₀ : U₀ ⟶ Δ} {e₀ : E₀ ⟶ E} {q₀ : E₀ ⟶ Δ}
    {i₀ : A₀ ⟶ A} {k₀ : B₀ ⟶ B} {l₀ : A₀ ⟶ U₀} {r₀ : B₀ ⟶ U₀}
    {f₀ : W₀ ⟶ A₀} {g₀ : W₀ ⟶ B₀} [Mono l₀] [Mono r₀]
    (left₀ : IsPullback i₀ l₀ l p₀) (right₀ : IsPullback k₀ r₀ r p₀)
    (meet₀ : IsPullback f₀ g₀ l₀ r₀)
    (face₀ : IsPullback p₀ j₀ j σ) (ambient₀ : IsPullback e₀ q₀ q σ) :
    (face.isoIsPullback _ _ face₀).hom ≫
        (glueOfPulls left₀ right₀ meet meet₀ face₀ ambient₀ a b h cover).val =
      (glueOfPulls left right meet meet' face ambient a b h cover).val ≫
        (ambient.isoIsPullback _ _ ambient₀).hom := by
  rw [← pull_glue, ← pull_glue]
  exact pull_compare face ambient face₀ ambient₀ _

section Sections

variable [Mono l'] [Mono r'] [Mono j]

/-- The map from the actual re-glued restriction to the old restriction. -/
noncomputable def gluePullMap (cover : Covers l r) :
    (glueOfPulls left right meet meet' face ambient a b h cover).total ⟶
      (glue meet cover a b h).total :=
  pullMapOfEq face ambient (pull_glue left right meet meet' face ambient a b h cover)

theorem gluePullMap_forget (cover : Covers l r) :
    gluePullMap left right meet meet' face ambient a b h cover ≫ (glue meet cover a b h).forget =
      (glueOfPulls left right meet meet' face ambient a b h cover).forget ≫ e :=
  pullMapOfEq_forget face ambient _

/-- Re-gluing gives the actual cartesian restriction of the old glued display. -/
theorem gluePullMap_cartesian (cover : Covers l r) :
    IsPullback (gluePullMap left right meet meet' face ambient a b h cover)
      (glueOfPulls left right meet meet' face ambient a b h cover).proj
      (glue meet cover a b h).proj σ :=
  pullMapOfEq_cartesian face ambient _

omit [Mono l] [Mono r] [Mono l'] [Mono r'] [Mono j] left right meet meet' in
/-- Under the ambient pullback, the section and each local condition correspond. -/
noncomputable def coveredSectionsAlong (left : IsPullback i l' l p)
    (right : IsPullback k r' r p) (τ : T ⟶ Δ) :
    {z : Over q' τ // (a.pull (left.paste_vert face) ambient).Agrees z ∧
      (b.pull (right.paste_vert face) ambient).Agrees z} ≃
      {z : Over q (τ ≫ σ) // a.Agrees z ∧ b.Agrees z} :=
  Equiv.subtypeEquiv (sectionsOfPullback ambient τ) (fun z =>
    (a.pull_agrees_iff (left.paste_vert face) ambient z).and
      (b.pull_agrees_iff (right.paste_vert face) ambient z))

variable [Mono j']

/-- The covered-section correspondence commutes with cartesian base change on every test. -/
theorem coveredSections_baseChange (cover : Covers l r) (τ : T ⟶ Δ)
    (z : Over (glueOfPulls left right meet meet' face ambient a b h cover).proj τ) :
    coveredSections meet cover a b h (τ ≫ σ)
        (sectionsOfPullback (gluePullMap_cartesian left right meet meet' face ambient a b h cover) τ z) =
      coveredSectionsAlong face ambient a b left right τ
        (coveredSections meet' (cover.pull left right) (a.pull (left.paste_vert face) ambient)
          (b.pull (right.paste_vert face) ambient)
          (pull_match left right meet meet' face ambient a b h) τ z) := by
  apply Subtype.ext
  apply Subtype.ext
  change (z.val ≫ gluePullMap left right meet meet' face ambient a b h cover) ≫
      (glue meet cover a b h).forget = _ ≫ e
  rw [Category.assoc, gluePullMap_forget, ← Category.assoc]
  rfl

omit left right meet meet' [Mono l] [Mono r] [Mono l'] [Mono r'] [Mono j] [Mono j'] in
private theorem castCoveredSection_val {τ τ' : T ⟶ Γ} (eq : τ = τ')
    (z : {z : Over q τ // a.Agrees z ∧ b.Agrees z}) :
    (cast (congrArg (fun β => {z : Over q β // a.Agrees z ∧ b.Agrees z}) eq) z).val.val =
      z.val.val := by
  subst τ'
  rfl

section Repeated

variable {W₂ A₂ B₂ U₂ Δ₂ E₂ : BisimplicialSet.{u}}
    {l₂ : A₂ ⟶ U₂} {r₂ : B₂ ⟶ U₂} {f₂ : W₂ ⟶ A₂} {g₂ : W₂ ⟶ B₂}
    {i₂ : A₂ ⟶ A'} {k₂ : B₂ ⟶ B'} {p₂ : U₂ ⟶ U'} {j₂ : U₂ ⟶ Δ₂}
    {q₂ : E₂ ⟶ Δ₂} {e₂ : E₂ ⟶ E'} {σ₂ : Δ₂ ⟶ Δ}
    (left₂ : IsPullback i₂ l₂ l' p₂) (right₂ : IsPullback k₂ r₂ r' p₂)
    (meet₂ : IsPullback f₂ g₂ l₂ r₂) (face₂ : IsPullback p₂ j₂ j' σ₂)
    (ambient₂ : IsPullback e₂ q₂ q' σ₂) [Mono l₂] [Mono r₂] [Mono j₂]

/-- The two consecutive covered-section squares compose to the square over the composite base
map. The iterated constrained display is compared to the old one by the pasted cartesian map. -/
theorem coveredSections_baseChange_comp (cover : Covers l r) (τ : T ⟶ Δ₂) :
    let a₁ := a.pull (left.paste_vert face) ambient
    let b₁ := b.pull (right.paste_vert face) ambient
    let h₁ := pull_match left right meet meet' face ambient a b h
    let cover₁ := cover.pull left right
    let c₂ := glueOfPulls left₂ right₂ meet' meet₂ face₂ ambient₂ a₁ b₁ h₁ cover₁
    let first := gluePullMap_cartesian left right meet meet' face ambient a b h cover
    let second := gluePullMap_cartesian left₂ right₂ meet' meet₂ face₂ ambient₂ a₁ b₁ h₁ cover₁
    ∀ z : Over c₂.proj τ,
      let localSections :=
        coveredSections meet₂ (cover₁.pull left₂ right₂)
          (a₁.pull (left₂.paste_vert face₂) ambient₂) (b₁.pull (right₂.paste_vert face₂) ambient₂)
          (pull_match left₂ right₂ meet' meet₂ face₂ ambient₂ a₁ b₁ h₁) τ z
      let oldSections := coveredSectionsAlong face ambient a b left right (τ ≫ σ₂)
        (coveredSectionsAlong face₂ ambient₂ a₁ b₁ left₂ right₂ τ localSections)
      coveredSections meet cover a b h (τ ≫ (σ₂ ≫ σ))
        (sectionsOfPullback (second.paste_horiz first) τ z) =
      cast (congrArg (fun β => {z : Over q β // a.Agrees z ∧ b.Agrees z})
        (Category.assoc τ σ₂ σ)) oldSections := by
  intro a₁ b₁ h₁ cover₁ c₂ first second z localSections oldSections
  apply Subtype.ext
  apply Subtype.ext
  rw [castCoveredSection_val a b (Category.assoc τ σ₂ σ)]
  have h₁' := coveredSections_baseChange left right meet meet' face ambient a b h cover
    (τ ≫ σ₂) (sectionsOfPullback second τ z)
  have h₂' := coveredSections_baseChange left₂ right₂ meet' meet₂ face₂ ambient₂ a₁ b₁ h₁ cover₁ τ z
  change (z.val ≫
      gluePullMap left₂ right₂ meet' meet₂ face₂ ambient₂ a₁ b₁ h₁ cover₁ ≫
      gluePullMap left right meet meet' face ambient a b h cover) ≫
      (glue meet cover a b h).forget = oldSections.val.val
  rw [← Category.assoc z.val]
  exact (congrArg (fun x => x.val.val) h₁').trans
    (congrArg (fun x => (coveredSectionsAlong face ambient a b left right (τ ≫ σ₂) x).val.val) h₂')

end Repeated

end Sections

end TypedBoundary
end Pieces

end RzkBridge
