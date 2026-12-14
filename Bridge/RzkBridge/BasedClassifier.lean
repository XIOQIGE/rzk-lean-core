import RzkBridge.OrdinalIdentity

/-!
# Classifying the data of based identity elimination

We implement the generic triple of directed-type-theory, language.md §4
at d36f28c4, for the based interface. The first datum includes the chosen
point. The ordinary first variable can be taken to be the generic point
over the extended context.

The total space of the generic table represents pointed families. A raw
dependent product into the presheaf of tables then represents motives on
the based path context. One more context extension adds the method at
reflexivity. These are external presheaves, so the construction never
assumes that the table classifier has a code at its own level.

The comparison of based contexts preserves both ordinal labels. The
universal property's uniqueness only concerns maps classifying triples.
A single solution for the generic triple yields a strictly stable operation.
-/

section

open CategoryTheory LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge.BasedJ

universe u

/-- An ordinal display with a chosen section. -/
structure Point (μ : Cardinal.{u}) (Γ : BisimplicialSet.{u}) where
  ty : RealizedTable μ μ Γ
  term : Section (ordinalSplit μ) ty

namespace Point

variable {μ : Cardinal.{u}} {Γ Δ T : BisimplicialSet.{u}} (x : Point μ Γ)

noncomputable def pull (σ : Δ ⟶ Γ) : Point μ Δ :=
  ⟨x.ty.reindex σ, (ordinalComprehension μ).reindex σ x.term⟩

theorem pull_comp (σ : Δ ⟶ Γ) (τ : T ⟶ Δ) :
    x.pull (τ ≫ σ) = (x.pull σ).pull τ := by
  have h := (ordinalComprehension μ).reindex_comp σ τ x.term
  exact congrArg (Point.mk _) h

theorem pull_id : x.pull (𝟙 Γ) = x := by
  have h := (ordinalComprehension μ).reindex_id x.term
  exact congrArg (Point.mk _) h

noncomputable abbrev ctx (hμ : μ.IsInaccessible) :=
  (ordinalIdentityTypes hμ).PathContext x.term

/-- Forget the path and its endpoint. -/
noncomputable def base (hμ : μ.IsInaccessible) : x.ctx hμ ⟶ Γ :=
  ((ordinalIdentityTypes hμ).pathBinder x.term).display.proj ≫ x.ty.display.proj

noncomputable abbrev r (hμ : μ.IsInaccessible) : Γ ⟶ x.ctx hμ :=
  (ordinalIdentityTypes hμ).pathTuple x.term x.term ((ordinalIdentityTypes hμ).refl x.term)

noncomputable def map (hμ : μ.IsInaccessible) (σ : Δ ⟶ Γ) {y : Point μ Δ}
    (e : x.pull σ = y) : y.ctx hμ ⟶ x.ctx hμ := by
  subst y
  exact (ordinalIdentityTypes hμ).pathMap σ x.term

private theorem display_reindex_of_eq (A : RealizedTable μ μ Γ) (σ : Δ ⟶ Γ)
    {B : RealizedTable μ μ Δ} (e : A.reindex σ = B) :
    IsPullback (changeSource (M := ordinalSplit μ) e (A.property.regular.reindexMap σ))
      B.display.proj A.display.proj σ := by
  subst B
  exact A.display_reindex σ

/-- The comparisons for the endpoint and path displays paste to a pullback. -/
theorem cartesian (hμ : μ.IsInaccessible) (σ : Δ ⟶ Γ) {y : Point μ Δ}
    (e : x.pull σ = y) :
    IsPullback (x.map hμ σ e) (y.base hμ) (x.base hμ) σ := by
  subst y
  let D := ordinalIdentityTypes hμ
  exact (display_reindex_of_eq (D.pathBinder x.term) (x.ty.property.regular.reindexMap σ)
    (D.pathBinder_reindex σ x.term)).paste_vert (x.ty.display_reindex σ)

theorem refl_map (hμ : μ.IsInaccessible) (σ : Δ ⟶ Γ) {y : Point μ Δ}
    (e : x.pull σ = y) : σ ≫ x.r hμ = y.r hμ ≫ x.map hμ σ e := by
  subst y
  exact (ordinalIdentityTypes hμ).reflexiveTuple_reindex σ x.term

private noncomputable def tableMap (A : RealizedTable μ μ Γ) (σ : Δ ⟶ Γ)
    {B : RealizedTable μ μ Δ} (e : A.reindex σ = B) :
    B.display.total ⟶ A.display.total :=
  changeSource (M := ordinalSplit μ) e (A.property.regular.reindexMap σ)

private theorem tableMap_comp (A : RealizedTable μ μ Γ) {B : RealizedTable μ μ Δ}
    {C : RealizedTable μ μ T} {σ : Δ ⟶ Γ} {τ : T ⟶ Δ} {ρ : T ⟶ Γ}
    (e : A.reindex σ = B) (f : B.reindex τ = C) (g : A.reindex ρ = C)
    (h : ρ = τ ≫ σ) : tableMap A ρ g = tableMap B τ f ≫ tableMap A σ e := by
  subst ρ
  ext m n : 2
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨directBase, directLabel⟩ := A.reindexMap_cell (τ ≫ σ) g (m := m) (n := n) a
  obtain ⟨firstBase, firstLabel⟩ := B.reindexMap_cell τ f (m := m) (n := n) a
  obtain ⟨secondBase, secondLabel⟩ := A.reindexMap_cell σ e (m := m) (n := n)
    (((tableMap B τ f).app m).app n a)
  refine OrdinalTable.cell_ext (T := A.val) ?_ (directLabel.trans (secondLabel.trans firstLabel).symm)
  exact directBase.trans (secondBase.trans (congrArg (fun b => (σ.app m).app n b) firstBase)).symm

private theorem tableMap_id (A : RealizedTable μ μ Γ) {σ : Γ ⟶ Γ}
    (e : A.reindex σ = A) (h : σ = 𝟙 Γ) : tableMap A σ e = 𝟙 _ := by
  subst σ
  exact (ordinalComprehension μ).square_id A

private theorem binder_reindex (hμ : μ.IsInaccessible) (σ : Δ ⟶ Γ) {y : Point μ Δ}
    (e : x.pull σ = y) :
    ((ordinalIdentityTypes hμ).pathBinder x.term).reindex
      (tableMap x.ty σ (congrArg Point.ty e)) = (ordinalIdentityTypes hμ).pathBinder y.term := by
  subst y
  exact (ordinalIdentityTypes hμ).pathBinder_reindex σ x.term

private theorem map_eq (hμ : μ.IsInaccessible) (σ : Δ ⟶ Γ) {y : Point μ Δ}
    (e : x.pull σ = y) :
    x.map hμ σ e = tableMap ((ordinalIdentityTypes hμ).pathBinder x.term)
      (tableMap x.ty σ (congrArg Point.ty e)) (x.binder_reindex hμ σ e) := by
  subst y
  rfl

/-- Composition preserves the base cell and each of the two ordinal labels. -/
theorem map_comp (hμ : μ.IsInaccessible) (σ : Δ ⟶ Γ) (τ : T ⟶ Δ)
    {y : Point μ Δ} {z : Point μ T} (e : x.pull σ = y) (f : y.pull τ = z)
    (g : x.pull (τ ≫ σ) = z) :
    x.map hμ (τ ≫ σ) g = y.map hμ τ f ≫ x.map hμ σ e := by
  rw [x.map_eq hμ (τ ≫ σ) g, y.map_eq hμ τ f, x.map_eq hμ σ e]
  exact tableMap_comp _ (x.binder_reindex hμ σ e) (y.binder_reindex hμ τ f)
    (x.binder_reindex hμ (τ ≫ σ) g)
    (tableMap_comp _ (congrArg Point.ty e) (congrArg Point.ty f) (congrArg Point.ty g) rfl)

theorem map_id (hμ : μ.IsInaccessible) :
    x.map hμ (𝟙 Γ) x.pull_id = 𝟙 _ := by
  rw [x.map_eq hμ (𝟙 Γ) x.pull_id]
  exact tableMap_id _ (x.binder_reindex hμ (𝟙 Γ) x.pull_id)
    (tableMap_id _ (congrArg Point.ty x.pull_id) rfl)

end Point
end RzkBridge.BasedJ
end
section

open CategoryTheory Limits MonoidalCategory LeanFormalizations.CompleteSegalSpaces
open CartesianMonoidalCategory (fst snd lift)
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.BasedJ

universe u

/-- Codes over the base for maps from its pulled-back indexing family to `U`. -/
structure FamilyCodes {K P : BisimplicialSet.{u}} (p : K ⟶ P) (U : BisimplicialSet.{u}) where
  G : BisimplicialSet.{u}
  proj : G ⟶ P
  eval : pullback proj p ⟶ U
  classify : ∀ {X Y : BisimplicialSet.{u}} {σ : X ⟶ P} {e : Y ⟶ K} {q : Y ⟶ X},
    IsPullback e q p σ → ∀ (b : Y ⟶ U), ∃! f : X ⟶ G, f ≫ proj = σ ∧
      ∃ t : Y ⟶ pullback proj p, t ≫ pullback.fst proj p = q ≫ f ∧
        t ≫ pullback.snd proj p = e ∧ t ≫ eval = b

open DependentProduct in
private theorem evaluate_on_pullback {K P X Y : BisimplicialSet.{u}}
    (p : K ⟶ P) (U : BisimplicialSet.{u}) {σ : X ⟶ P} {e : Y ⟶ K} {q : Y ⟶ X}
    (h : IsPullback e q p σ) (a : Over (proj p (fst K U)) σ)
    (t : Y ⟶ pullback (proj p (fst K U)) p)
    (ht₁ : t ≫ pullback.fst _ _ = q ≫ a.val)
    (ht₂ : t ≫ pullback.snd _ _ = e) :
    h.flip.isoPullback.hom ≫ (applyLift p (fst K U) σ a).val ≫ snd K U =
      t ≫ evaluation p (fst K U) ≫ snd K U := by
  let k := pullback.map σ p (proj p (fst K U)) p a.val (𝟙 K) (𝟙 P)
    (by rw [Category.comp_id, a.property]) (by simp)
  have hk : h.flip.isoPullback.hom ≫ k = t := by
    apply pullback.hom_ext
    · simp only [k, pullback.map, Category.assoc, pullback.lift_fst, ht₁]
      rw [h.flip.isoPullback_hom_fst_assoc]
    · simp only [k, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id, ht₂]
      exact h.flip.isoPullback_hom_snd
  change h.flip.isoPullback.hom ≫ (k ≫ evaluation p (fst K U)) ≫ snd K U = _
  simp only [← Category.assoc, hk]

/-- The raw map classifier is the section adjunction for the product projection `K ⊗ U ⟶ K`. -/
noncomputable def familyCodes {K P : BisimplicialSet.{u}} (p : K ⟶ P)
    (U : BisimplicialSet.{u}) : FamilyCodes p U where
  G := DependentProduct.total p (fst K U)
  proj := DependentProduct.proj p (fst K U)
  eval := DependentProduct.evaluation p (fst K U) ≫ snd K U
  classify := by
    intro X Y σ e q h b
    let i := h.flip.isoPullback
    let c : Over (fst K U) (pullback.snd σ p) :=
      ⟨lift (pullback.snd σ p) (i.inv ≫ b), by simp⟩
    let adj := DependentProduct.sectionEquiv p (fst K U) σ
    let a := adj.symm c
    have hc : DependentProduct.applyLift p (fst K U) σ a = c := adj.apply_symm_apply c
    have hb : i.hom ≫ c.val ≫ snd K U = b := by
      simp [c]
    refine ⟨a.val, ⟨a.property, ?_⟩, ?_⟩
    · let t := pullback.lift (q ≫ a.val) e (by rw [Category.assoc, a.property, h.w])
      refine ⟨t, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
      rw [← evaluate_on_pullback p U h a t (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
        hc, hb]
    · rintro f ⟨hf, t, ht₁, ht₂, ht₃⟩
      let s : Over (DependentProduct.proj p (fst K U)) σ := ⟨f, hf⟩
      suffices s = a from congrArg Subtype.val this
      apply adj.injective
      change DependentProduct.applyLift p (fst K U) σ s = DependentProduct.applyLift p (fst K U) σ a
      rw [hc]
      apply Subtype.ext
      apply CartesianMonoidalCategory.hom_ext
      · exact (DependentProduct.applyLift p (fst K U) σ s).property.trans c.property.symm
      · apply (cancel_epi i.hom).mp
        rw [hb, evaluate_on_pullback p U h s t ht₁ ht₂]
        exact ht₃

end RzkBridge.BasedJ
end

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge.BasedJ

universe u

variable {μ : Cardinal.{u}} {Γ Δ Θ : BisimplicialSet.{u}}

/-- The total space classifies a new section over a prescribed classifying
map. Both the base and the value must agree with the given instance. -/
private theorem classifyTerm {M : SplitComprehensionCat} (P : Comprehension M)
    {Γ Δ : M.Ctx} (B : M.Ty Γ) (σ : M.Subst Δ Γ)
    (C : M.Ty Δ) (e : M.reindexTy σ B = C) (c : Section M C) :
    ∃! f : M.Subst Δ (M.ext Γ B), M.compSubst (M.proj B) f = σ ∧
      ∃ h : M.reindexTy f (M.reindexTy (M.proj B) B) = C,
        (P.reindex f (P.generic B)).transport h = c := by
  subst C
  refine ⟨(P.pair σ B c).val, ⟨(P.pair σ B c).property, _, P.reindex_generic_pair σ B c⟩, ?_⟩
  rintro f ⟨h, e, rfl⟩
  subst σ
  let t := (P.reindex f (P.generic B)).transport (M.reindexTy_comp (M.proj B) f B).symm
  change f = (P.pair _ B t).val
  have eq := P.pair_comp (M.proj B) f B t
  have ht : t.transport (M.reindexTy_comp (M.proj B) f B) = P.reindex f (P.generic B) := by
    unfold t
    rw [Section.transport_trans]
    rfl
  rw [ht, P.pair_reindex, M.comp_assoc] at eq
  have he : M.compSubst (P.square (M.proj B) B).map (P.generic B).val = M.idSubst _ :=
    P.pair_generic B
  rw [he, M.comp_id] at eq
  exact eq.symm

private theorem point_ext {x y : Point μ Γ} (h : x.ty = y.ty)
    (e : x.term.transport h = y.term) : x = y := by
  cases x
  cases y
  cases h
  cases e
  rfl

/-- The generic point is the last variable of the ambient decoded table.
The table presheaf is an external context. -/
theorem pointClassifier (μ : Cardinal.{u}) :
    ∃ G : BisimplicialSet.{u}, ∃ x : Point μ G,
      ∀ {Δ : BisimplicialSet.{u}} (y : Point μ Δ), ∃! σ : Δ ⟶ G, x.pull σ = y := by
  let U := ordinalCodes μ μ
  let A := decodeOrdinal (𝟙 U)
  let x : Point μ A.display.total :=
    ⟨A.reindex A.display.proj, (ordinalComprehension μ).generic A⟩
  have hu (Δ : BisimplicialSet.{u}) (σ : Δ ⟶ U) :
      (A.reindex σ).code = σ :=
    (A.code_reindex σ).trans ((congrArg (σ ≫ ·) (code_decodeOrdinal (𝟙 U))).trans
      (Category.comp_id _))
  refine ⟨_, x, ?_⟩
  intro Δ y
  have e : A.reindex y.ty.code = y.ty := RealizedTable.code_injective (hu _ _)
  obtain ⟨f, ⟨_, h, hf⟩, unique⟩ := classifyTerm (ordinalComprehension μ) A y.ty.code y.ty e y.term
  refine ⟨f, point_ext h hf, ?_⟩
  intro g hg
  apply unique g
  rw [← hg]
  exact ⟨(hu Δ (g ≫ A.display.proj)).symm, rfl, rfl⟩

variable {hμ : μ.IsInaccessible}

structure Motive (hμ : μ.IsInaccessible) (Γ : BisimplicialSet.{u}) where
  x : Point μ Γ
  B : RealizedTable μ μ (x.ctx hμ)

namespace Motive

variable (X : Motive hμ Γ) (Y : Motive hμ Δ) (σ : Δ ⟶ Γ)

/-- The motive is pulled back along the comparison of both binders. -/
def Along : Prop :=
  ∃ e : X.x.pull σ = Y.x, X.B.reindex (X.x.map hμ σ e) = Y.B

noncomputable abbrev atRefl := X.B.reindex (X.x.r hμ)

noncomputable def map (w : X.Along Y σ) : Y.x.ctx hμ ⟶ X.x.ctx hμ :=
  X.x.map hμ σ w.choose

theorem map_type (w : X.Along Y σ) : X.B.reindex (X.map Y σ w) = Y.B :=
  w.choose_spec

theorem map_r (w : X.Along Y σ) : σ ≫ X.x.r hμ = Y.x.r hμ ≫ X.map Y σ w :=
  X.x.refl_map hμ σ w.choose

theorem atRefl_along (w : X.Along Y σ) : X.atRefl.reindex σ = Y.atRefl := by
  refine (X.B.reindex_comp _ _).symm.trans ?_
  rw [X.map_r Y σ w, RealizedTable.reindex_comp, X.map_type Y σ w]

theorem comp (Z : Motive hμ Θ) (τ : Θ ⟶ Δ) (w : X.Along Y σ) (v : Y.Along Z τ) :
    X.Along Z (τ ≫ σ) := by
  have e := (X.x.pull_comp σ τ).trans
    ((congrArg (fun x => x.pull τ) w.choose).trans v.choose)
  refine ⟨e, ?_⟩
  rw [X.x.map_comp hμ σ τ w.choose v.choose e, RealizedTable.reindex_comp, w.choose_spec]
  exact v.choose_spec

theorem map_comp (Z : Motive hμ Θ) (τ : Θ ⟶ Δ) (w : X.Along Y σ)
    (v : Y.Along Z τ) (u : X.Along Z (τ ≫ σ)) :
    X.map Z (τ ≫ σ) u = Y.map Z τ v ≫ X.map Y σ w :=
  X.x.map_comp hμ σ τ w.choose v.choose u.choose

/-- First classify the pointed family. Over its path projection, a raw
dependent product classifies the whole motive code. -/
theorem classifier (hμ : μ.IsInaccessible) :
    ∃ G : BisimplicialSet.{u}, ∃ X : Motive hμ G,
      ∀ {Δ : BisimplicialSet.{u}} (Y : Motive hμ Δ), ∃! f : Δ ⟶ G, X.Along Y f := by
  obtain ⟨S, x, hx⟩ := pointClassifier μ
  let F := familyCodes (x.base hμ) (ordinalCodes μ μ)
  let z := x.pull F.proj
  let j := (x.cartesian hμ F.proj (y := z) rfl).flip
  let X : Motive hμ F.G := ⟨z, decodeOrdinal (j.isoPullback.hom ≫ F.eval)⟩
  refine ⟨F.G, X, ?_⟩
  intro Δ Y
  obtain ⟨σ, hσ, unique⟩ := hx Y.x
  obtain ⟨f, ⟨hf, t, ht₁, ht₂, ht⟩, hu⟩ :=
    F.classify (x.cartesian hμ σ hσ) Y.B.code
  have square (g : Δ ⟶ F.G) (hg : g ≫ F.proj = σ) (e : z.pull g = Y.x) :
      let k := z.map hμ g e ≫ j.isoPullback.hom
      k ≫ pullback.fst F.proj (x.base hμ) = Y.x.base hμ ≫ g ∧
      k ≫ pullback.snd F.proj (x.base hμ) = x.map hμ σ hσ := by
    dsimp only
    constructor
    · rw [Category.assoc, j.isoPullback_hom_fst]
      exact (z.cartesian hμ g e).w
    · rw [Category.assoc, j.isoPullback_hom_snd]
      clear hf
      subst σ
      exact (x.map_comp hμ F.proj g rfl e hσ).symm
  refine ⟨f, ?_, ?_⟩
  · have e : z.pull f = Y.x := (x.pull_comp F.proj f).symm.trans
      ((congrArg x.pull hf).trans hσ)
    have eq : z.map hμ f e ≫ j.isoPullback.hom = t :=
      pullback.hom_ext ((square f hf e).1.trans ht₁.symm) ((square f hf e).2.trans ht₂.symm)
    refine ⟨e, RealizedTable.code_injective ?_⟩
    change ((decodeOrdinal (j.isoPullback.hom ≫ F.eval)).reindex (z.map hμ f e)).code = _
    rw [RealizedTable.code_reindex, code_decodeOrdinal, ← Category.assoc, eq, ht]
  · rintro g ⟨e, he⟩
    have hg := unique (g ≫ F.proj) ((x.pull_comp F.proj g).trans e)
    apply hu g
    refine ⟨hg, _, (square g hg e).1, (square g hg e).2, ?_⟩
    change (decodeOrdinal (j.isoPullback.hom ≫ F.eval)).reindex (z.map hμ g e) = Y.B at he
    rw [← he, RealizedTable.code_reindex, code_decodeOrdinal, Category.assoc]

end Motive

namespace Motive

variable (X : Motive hμ Γ) (σ : Δ ⟶ Γ)

noncomputable def pull : Motive hμ Δ :=
  ⟨X.x.pull σ, X.B.reindex (X.x.map hμ σ rfl)⟩

theorem along_pull : X.Along (X.pull σ) σ := ⟨rfl, rfl⟩

theorem cancel (Y : Motive hμ Θ) (τ : Θ ⟶ Δ) (w : X.Along Y (τ ≫ σ)) :
    (X.pull σ).Along Y τ := by
  obtain ⟨e, he⟩ := w
  have f : (X.x.pull σ).pull τ = Y.x := (X.x.pull_comp σ τ).symm.trans e
  refine ⟨f, ?_⟩
  rw [X.x.map_comp hμ σ τ rfl f e, RealizedTable.reindex_comp] at he
  exact he

end Motive

private theorem substTransport {M : SplitComprehensionCat} (P : Comprehension M)
    {Γ Δ : M.Ctx} {A B : M.Ty Γ} (e : A = B) (a : Section M A) (σ : M.Subst Δ Γ) :
    P.reindex σ (a.transport e) = (P.reindex σ a).transport (congrArg (M.reindexTy σ) e) := by
  subst B
  rfl

/-- The three data for the based rule are a pointed family, a motive
over its path context, and a section at the reflexive tuple. -/
structure Triple (hμ : μ.IsInaccessible) (Γ : BisimplicialSet.{u}) where
  m : Motive hμ Γ
  d : Section (ordinalSplit μ) m.atRefl

namespace Triple

variable (X : Triple hμ Γ) (Y : Triple hμ Δ) (σ : Δ ⟶ Γ)

def Along : Prop :=
  ∃ w : X.m.Along Y.m σ,
    ((ordinalComprehension μ).reindex σ X.d).transport (X.m.atRefl_along Y.m σ w) = Y.d

theorem comp (Z : Triple hμ Θ) (τ : Θ ⟶ Δ) (w : X.Along Y σ) (v : Y.Along Z τ) :
    X.Along Z (τ ≫ σ) := by
  obtain ⟨p, hp⟩ := w
  obtain ⟨q, hq⟩ := v
  refine ⟨X.m.comp Y.m σ Z.m τ p q, ?_⟩
  rw [← hq, ← hp, substTransport, Section.transport_trans, ← (ordinalComprehension μ).reindex_comp,
    Section.transport_trans]

theorem classifier (hμ : μ.IsInaccessible) :
    ∃ G : BisimplicialSet.{u}, ∃ X : Triple hμ G,
      ∀ {Δ : BisimplicialSet.{u}} (Y : Triple hμ Δ), ∃! f : Δ ⟶ G, X.Along Y f := by
  obtain ⟨S, M, hM⟩ := Motive.classifier hμ
  let p := M.atRefl.display.proj
  let Z := M.pull p
  let w := M.along_pull p
  let d := (ordinalComprehension μ).generic M.atRefl
  let X : Triple hμ M.atRefl.display.total := ⟨Z, d.transport (M.atRefl_along Z p w)⟩
  have method {Δ : BisimplicialSet.{u}} (Y : Triple hμ Δ) (f : Δ ⟶ M.atRefl.display.total)
      (e : (M.atRefl.reindex p).reindex f = Y.m.atRefl) (v : Z.Along Y.m f) :
      ((ordinalComprehension μ).reindex f X.d).transport (Z.atRefl_along Y.m f v) =
        ((ordinalComprehension μ).reindex f d).transport e := by
    change ((ordinalComprehension μ).reindex f (d.transport _)).transport _ = _
    rw [substTransport, Section.transport_trans]
  refine ⟨_, X, ?_⟩
  intro Δ Y
  obtain ⟨σ, hσ, uniq⟩ := hM Y.m
  obtain ⟨f, ⟨hf, e, hd⟩, hu⟩ := classifyTerm (ordinalComprehension μ) M.atRefl σ
    Y.m.atRefl (M.atRefl_along Y.m σ hσ) Y.d
  refine ⟨f, ?_, ?_⟩
  · have s : M.Along Y.m (f ≫ p) := by rw [show f ≫ p = σ from hf]; exact hσ
    let v := M.cancel p Y.m f s
    exact ⟨v, (method Y f e v).trans hd⟩
  · rintro g ⟨v, hv⟩
    have s := M.comp Z p Y.m g w v
    have e : (M.atRefl.reindex p).reindex g = Y.m.atRefl := M.atRefl_along Y.m (g ≫ p) s
    exact hu g ⟨uniq (g ≫ p) s, e, (method Y g e v).symm.trans hv⟩

/-- A solution of the method extension problem on one triple. -/
structure Solution where
  term : Section (ordinalSplit μ) X.m.B
  beta : (ordinalComprehension μ).reindex (X.m.x.r hμ) term = X.d

noncomputable def restrict (w : X.Along Y σ) (s : X.Solution) : Y.Solution where
  term := ((ordinalComprehension μ).reindex (X.m.map Y.m σ w.choose) s.term).transport
    (X.m.map_type Y.m σ w.choose)
  beta := by
    have hs := (ordinalComprehension μ).reindexAlongSquare
      (X.m.map_r Y.m σ w.choose) s.term
    rw [substTransport, ← hs, Section.transport_trans, s.beta]
    exact w.choose_spec

private theorem substCongr {M : SplitComprehensionCat} (P : Comprehension M) {Γ Δ : M.Ctx}
    {f g : M.Subst Γ Δ} (e : f = g) {A : M.Ty Δ} (a : Section M A) :
    (P.reindex f a).transport (congrArg (fun h => M.reindexTy h A) e) = P.reindex g a := by
  cases e
  rfl

theorem restrict_comp (Z : Triple hμ Θ) (τ : Θ ⟶ Δ)
    (w : X.Along Y σ) (v : Y.Along Z τ) (u : X.Along Z (τ ≫ σ)) (s : X.Solution) :
    (Y.restrict Z τ v (X.restrict Y σ w s)).term = (X.restrict Z (τ ≫ σ) u s).term := by
  dsimp only [restrict]
  have e := X.m.map_comp Y.m σ Z.m τ w.choose v.choose u.choose
  have he := substCongr (ordinalComprehension μ) e s.term
  rw [substTransport, Section.transport_trans, ← (ordinalComprehension μ).reindex_comp, Section.transport_trans,
    ← he, Section.transport_trans]

/-- The one choice made at the generic triple is pulled back along
the unique classifying map of each given instance. -/
structure Universal (hμ : μ.IsInaccessible) where
  G : BisimplicialSet.{u}
  gen : Triple hμ G
  classify : ∀ {Δ : BisimplicialSet.{u}} (_ : Triple hμ Δ), Δ ⟶ G
  along : ∀ {Δ : BisimplicialSet.{u}} (Y : Triple hμ Δ), gen.Along Y (classify Y)
  unique : ∀ {Δ : BisimplicialSet.{u}} (Y : Triple hμ Δ) (f : Δ ⟶ G),
    gen.Along Y f → f = classify Y
  chosen : gen.Solution

namespace Universal

variable (V : Universal hμ)

noncomputable def solve (X : Triple hμ Γ) :=
  V.gen.restrict X (V.classify X) (V.along X) V.chosen

theorem natural (w : X.Along Y σ) :
    (X.restrict Y σ w (V.solve X)).term = (V.solve Y).term := by
  have u := V.gen.comp X (V.classify X) Y σ (V.along X) w
  refine (V.gen.restrict_comp X (V.classify X) Y σ (V.along X) w u V.chosen).trans ?_
  have eq : ∀ (f : Δ ⟶ V.G) (e : V.gen.Along Y f), f = V.classify Y →
      (V.gen.restrict Y f e V.chosen).term = (V.solve Y).term := by
    rintro _ _ rfl
    rfl
  exact eq _ u (V.unique _ _ u)

noncomputable def eliminator (V : Universal hμ) :
    BasedElimination (ordinalIdentityTypes hμ) where
  extend {_ A} a B d := (V.solve ⟨⟨⟨A, a⟩, B⟩, d⟩).term
  extend_refl {_ A} a B d := (V.solve ⟨⟨⟨A, a⟩, B⟩, d⟩).beta
  extension_reindex {Γ Δ} σ {A} a B d := by
    let X : Triple hμ Γ := ⟨⟨⟨A, a⟩, B⟩, d⟩
    let D := ordinalIdentityTypes hμ
    let d' := ((ordinalComprehension μ).reindex σ d).transport
      (Comprehension.typeAlongSquare (D.reflexiveTuple_reindex σ a) B)
    let Y : Triple hμ Δ := ⟨X.m.pull σ, d'⟩
    have v : X.Along Y σ := ⟨X.m.along_pull σ, rfl⟩
    exact V.natural X Y σ v

end Universal

noncomputable def pull : Triple hμ Δ :=
  ⟨X.m.pull σ, ((ordinalComprehension μ).reindex σ X.d).transport
    (X.m.atRefl_along (X.m.pull σ) σ (X.m.along_pull σ))⟩

theorem along_pull : X.Along (X.pull σ) σ :=
  ⟨X.m.along_pull σ, rfl⟩

theorem eq_pull (w : X.Along Y σ) : X.pull σ = Y := by
  rcases Y with ⟨⟨y, B⟩, d⟩
  obtain ⟨p, hp⟩ := w
  obtain ⟨e, he⟩ := p
  change X.m.x.pull σ = y at e
  subst y
  change X.m.B.reindex (X.m.x.map hμ σ rfl) = B at he
  subst B
  exact congrArg (Triple.mk (X.m.pull σ)) hp

theorem pull_comp (τ : Θ ⟶ Δ) :
    X.pull (τ ≫ σ) = (X.pull σ).pull τ :=
  X.eq_pull _ _ (X.comp _ _ _ _ (X.along_pull σ) ((X.pull σ).along_pull τ))

theorem pull_id : X.pull (𝟙 Γ) = X := by
  have w : X.m.Along X.m (𝟙 Γ) := by
    refine ⟨X.m.x.pull_id, ?_⟩
    rw [X.m.x.map_id, RealizedTable.reindex_id]
  exact X.eq_pull _ _ ⟨w, (ordinalComprehension μ).reindex_id X.d⟩

/-- In particular, the cells at any representable classify exactly
the triples there. Restriction is precomposition of classifying maps. -/
noncomputable def Universal.equiv (V : Universal hμ) :
    (Γ ⟶ V.G) ≃ Triple hμ Γ where
  toFun := V.gen.pull
  invFun := V.classify
  left_inv f := (V.unique _ f (V.gen.along_pull f)).symm
  right_inv Y := V.gen.eq_pull Y _ (V.along Y)

theorem Universal.natural_equiv (V : Universal hμ) (f : Γ ⟶ V.G) :
    V.equiv (σ ≫ f) = (V.equiv f).pull σ :=
  V.gen.pull_comp f σ

theorem solution_of_lifting (h : HasLiftingProperty (X.m.x.r hμ) X.m.B.display.proj) :
    Nonempty X.Solution := by
  let r := X.m.x.r hμ
  let u := (ordinalComprehension μ).pair r X.m.B X.d
  have sq : CommSq u.val r X.m.B.display.proj (𝟙 _) :=
    ⟨u.property.trans (Category.comp_id _).symm⟩
  have : sq.HasLift := h.sq_hasLift sq
  let s : Section (ordinalSplit μ) X.m.B := ⟨sq.lift, sq.fac_right⟩
  have e : (ordinalComprehension μ).pair r X.m.B ((ordinalComprehension μ).reindex r s) = u :=
    Subtype.ext (((ordinalComprehension μ).pair_reindex r s).trans sq.fac_left)
  refine ⟨s, ?_⟩
  exact ((ordinalComprehension μ).unpair_pair r X.m.B _).symm.trans
    ((congrArg ((ordinalComprehension μ).unpair r X.m.B) e).trans ((ordinalComprehension μ).unpair_pair r X.m.B X.d))

theorem existsUniversal (hμ : μ.IsInaccessible) (lift :
    ∀ {Γ : BisimplicialSet.{u}} (X : Triple hμ Γ),
      HasLiftingProperty (X.m.x.r hμ) X.m.B.display.proj) : Nonempty (Universal hμ) := by
  obtain ⟨G, gen, hs⟩ := classifier hμ
  obtain ⟨s⟩ := gen.solution_of_lifting (lift gen)
  exact ⟨G, gen, fun Y => (hs Y).exists.choose, fun Y => (hs Y).exists.choose_spec,
    fun Y _ v => (hs Y).unique v (hs Y).exists.choose_spec, s⟩

end Triple
end RzkBridge.BasedJ
