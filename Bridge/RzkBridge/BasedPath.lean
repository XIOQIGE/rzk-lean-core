import RzkBridge.OrdinalIdentity
import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting

/-!
# The one-ended vertical path context

A generalized path tuple consists of its base point and a cylinder
starting at the given section. Its second endpoint recovers the
variable in the path binder. Reindexing preserves this description
and reflexivity gives the constant cylinder.

Precomposition with the minimum on the vertical interval contracts
this space relative to the constant paths. This gives the lifting
argument of directed-type-theory language.md §§3–4 at d36f28c4.
-/

section

open CategoryTheory Limits MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.SmallReedyDisplay

namespace RzkBridge.BasedPath

universe u

variable {μ : Cardinal.{u}} (hμ : μ.IsInaccessible) {Γ T U : BisimplicialSet.{u}}
  {A : RealizedTable μ μ Γ} (a : Section (ordinalSplit μ) A)

noncomputable abbrev space := (ordinalIdentityTypes hμ).PathContext a

private noncomputable abbrev binder := (ordinalIdentityTypes hμ).pathBinder a

noncomputable def base : space hμ a ⟶ Γ :=
  (binder hμ a).display.proj ≫ A.display.proj

noncomputable abbrev refl := (ordinalIdentityTypes hμ).pathTuple a a
  ((ordinalIdentityTypes hμ).refl a)

theorem refl_base : refl hμ a ≫ base hμ a = 𝟙 Γ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ A.display.proj) ((ordinalIdentityTypes hμ).pathTuple_endpoint a a _)).trans
      a.property)

private abbrev Body (τ : T ⟶ Γ) :=
  {f : T ⊗ verticalInterval ⟶ A.display.total //
    f ≫ A.display.proj = fst T verticalInterval ≫ τ ∧
    verticalEndpoint T 0 ≫ f = τ ≫ a.val}

private noncomputable abbrev pullStart := (ordinalComprehension μ).reindex A.display.proj a

private noncomputable abbrev pullEnd (A : RealizedTable μ μ Γ) :=
  (ordinalComprehension μ).generic A

private theorem start_map : (pullStart a).val ≫ A.property.regular.reindexMap A.display.proj = A.display.proj ≫ a.val :=
  (ordinalComprehension μ).pair_reindex A.display.proj a

private theorem end_map : (pullEnd A).val ≫ A.property.regular.reindexMap A.display.proj = 𝟙 A.display.total :=
  (ordinalComprehension μ).pair_generic A

private noncomputable def liftBody (τ : T ⟶ Γ) (e : Over A.display.proj τ) :
    VerticalPath.Body (A.reindex A.display.proj) (pullStart a) (pullEnd A) e.val ≃
      {f : Body a τ // verticalEndpoint T 1 ≫ f.val = e.val} := by
  let h := A.display_reindex A.display.proj
  refine ⟨fun f => ⟨⟨f.val ≫ A.property.regular.reindexMap A.display.proj, ?_, ?_⟩, ?_⟩,
    fun f => ⟨h.lift f.val.val (fst T verticalInterval ≫ e.val)
      (f.val.property.1.trans ((congrArg (fst T verticalInterval ≫ ·) e.property).symm.trans
        (Category.assoc _ _ _).symm)), ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨f, hf, u₀, u₁⟩ := f
    dsimp only
    erw [Category.assoc, h.w, ← Category.assoc, hf, Category.assoc, e.property]
  · obtain ⟨f, hf, u₀, u₁⟩ := f
    dsimp only
    erw [← Category.assoc, u₀, Category.assoc, start_map a, ← Category.assoc, e.property]
  · obtain ⟨f, hf, u₀, u₁⟩ := f
    dsimp only
    erw [← Category.assoc, u₁, Category.assoc, end_map, Category.comp_id]
  · exact h.lift_snd _ _ _
  · apply h.hom_ext
    · erw [Category.assoc, h.lift_fst, f.val.property.2, Category.assoc, start_map a,
        ← Category.assoc, e.property]
      rfl
    · erw [Category.assoc, h.lift_snd, ← Category.assoc, verticalEndpoint_fst,
        Category.id_comp, Category.assoc, show (pullStart a).val ≫
          (A.reindex A.display.proj).display.proj = 𝟙 A.display.total from (pullStart a).property,
        Category.comp_id]
  · apply h.hom_ext
    · erw [Category.assoc, h.lift_fst, f.property, Category.assoc, end_map, Category.comp_id]
    · erw [Category.assoc, h.lift_snd, ← Category.assoc, verticalEndpoint_fst,
        Category.id_comp, Category.assoc, show (pullEnd A).val ≫
          (A.reindex A.display.proj).display.proj = 𝟙 A.display.total from (pullEnd A).property,
        Category.comp_id]
  · intro f
    exact Subtype.ext (h.hom_ext (h.lift_fst _ _ _) ((h.lift_snd _ _ _).trans f.property.1.symm))
  · intro f
    exact Subtype.ext (Subtype.ext (h.lift_fst _ _ _))

private noncomputable def forgetEnd (τ : T ⟶ Γ) :
    (Σ e : Over A.display.proj τ, {f : Body a τ // verticalEndpoint T 1 ≫ f.val = e.val}) ≃ Body a τ :=
  ⟨fun z => z.2.val, fun f => ⟨⟨verticalEndpoint T 1 ≫ f.val, by
    rw [Category.assoc, f.property.1, ← Category.assoc, verticalEndpoint_fst,
      Category.id_comp]⟩, ⟨f, rfl⟩⟩,
    by
      rintro ⟨⟨e, he⟩, ⟨f, hf⟩⟩
      change verticalEndpoint T 1 ≫ f.val = e at hf
      subst e
      rfl,
    fun _ => rfl⟩

/-- A tuple in the based path context is a cylinder with its starting point prescribed. -/
noncomputable def pathEquiv (τ : T ⟶ Γ) : Over (base hμ a) τ ≃ Body a τ :=
  (sigmaSections A.display.proj (binder hμ a).display.proj τ).trans
    ((Equiv.sigmaCongrRight fun e =>
      (VerticalPath.pathsOver (A.reindex A.display.proj) (pullStart a) (pullEnd A) hμ e.val).trans
        (liftBody a τ e)).trans (forgetEnd a τ))

theorem pathEquiv_precompose (τ : T ⟶ Γ) (s : Over (base hμ a) τ) (g : U ⟶ T) :
    (pathEquiv hμ a (g ≫ τ) (precompose s g)).val =
      (g ▷ verticalInterval) ≫ (pathEquiv hμ a τ s).val := by
  change (VerticalPath.pathsOver (A.reindex A.display.proj) (pullStart a) (pullEnd A) hμ
      ((sigmaSections A.display.proj (binder hμ a).display.proj (g ≫ τ)) (precompose s g)).1.val
      ((sigmaSections A.display.proj (binder hμ a).display.proj (g ≫ τ)) (precompose s g)).2).val ≫
      A.property.regular.reindexMap A.display.proj =
    (g ▷ verticalInterval) ≫ (VerticalPath.pathsOver (A.reindex A.display.proj) (pullStart a) (pullEnd A) hμ
      ((sigmaSections A.display.proj (binder hμ a).display.proj τ) s).1.val
      ((sigmaSections A.display.proj (binder hμ a).display.proj τ) s).2).val ≫ A.property.regular.reindexMap A.display.proj
  erw [projections_precompose, VerticalPath.pathsOver_precompose, Category.assoc]

private theorem pathEquiv_val (τ : T ⟶ Γ) (s : Over (base hμ a) τ) :
    (pathEquiv hμ a τ s).val =
      (VerticalPath.pathsOver (A.reindex A.display.proj) (pullStart a) (pullEnd A) hμ
        (s.val ≫ (binder hμ a).display.proj) ⟨s.val, rfl⟩).val ≫
          A.property.regular.reindexMap A.display.proj := rfl

private theorem pathsOver_val_congr (X : RealizedTable μ μ Γ)
    (x y : Section (ordinalSplit μ) X) {τ ρ : T ⟶ Γ}
    {s : Over (VerticalPath.form X x y hμ).display.proj τ}
    {t : Over (VerticalPath.form X x y hμ).display.proj ρ} (e : s.val = t.val) :
    (VerticalPath.pathsOver X x y hμ τ s).val =
      (VerticalPath.pathsOver X x y hμ ρ t).val := by
  have eq := s.property.symm.trans
    ((congrArg (· ≫ (VerticalPath.form X x y hμ).display.proj) e).trans t.property)
  subst ρ
  exact congrArg (fun z => (VerticalPath.pathsOver X x y hμ τ z).val) (Subtype.ext e)

private theorem section_transport_comp {X Y : RealizedTable μ μ Γ} (e : X = Y)
    (w : Section (ordinalSplit μ) X) (k : X.display.total ⟶ T) :
    (w.transport e).val ≫ changeSource (M := ordinalSplit μ) e k = w.val ≫ k := by
  cases e
  rfl

private theorem present_reindex (X : RealizedTable μ μ Γ) (x y : Section (ordinalSplit μ) X)
    (σ : T ⟶ Γ) (v : Over (VerticalPath.projection (X.reindex σ)
      ((ordinalComprehension μ).reindex σ x) ((ordinalComprehension μ).reindex σ y)) (𝟙 T)) :
    let P := ordinalComprehension μ
    let F := VerticalPath.form X x y hμ
    let e := VerticalPath.form_reindex X x y σ hμ
    (VerticalPath.present X x y hμ (𝟙 T ≫ σ)
      (VerticalPath.compareEquiv X x y σ (𝟙 T) v)).val =
        (VerticalPath.present (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ (𝟙 T) v).val ≫
          changeSource (M := ordinalSplit μ) e (F.property.regular.reindexMap σ) := by
  let P := ordinalComprehension μ
  let F := VerticalPath.form X x y hμ
  let F' := VerticalPath.form (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ
  let e := VerticalPath.form_reindex X x y σ hμ
  let c : _ ⟶ F.display.total := VerticalPath.comparison X x y hμ
  let c' : _ ⟶ F'.display.total :=
    VerticalPath.comparison (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ
  let k : F'.display.total ⟶ F.display.total :=
    changeSource (M := ordinalSplit μ) e (F.property.regular.reindexMap σ)
  let r := VerticalPath.pullMap X x y σ
  have hk : c' ≫ k = r ≫ c := VerticalPath.comparison_reindex X x y σ hμ
  change (VerticalPath.compareEquiv X x y σ (𝟙 T) v).val ≫ c = (v.val ≫ c') ≫ k
  exact (congrArg (· ≫ c) (VerticalPath.compare_val X x y σ (𝟙 T) v)).trans
    ((Category.assoc _ _ _).trans ((congrArg (v.val ≫ ·) hk.symm).trans
      (Category.assoc _ _ _).symm))

private theorem pathsOver_project (X : RealizedTable μ μ Γ) (x y : Section (ordinalSplit μ) X)
    (σ : T ⟶ Γ)
    (w' : Section (ordinalSplit μ) (VerticalPath.form (X.reindex σ)
      ((ordinalComprehension μ).reindex σ x) ((ordinalComprehension μ).reindex σ y) hμ))
    (z : Over (VerticalPath.form X x y hμ).display.proj σ)
    (hw : w'.val ≫ changeSource (M := ordinalSplit μ) (VerticalPath.form_reindex X x y σ hμ)
      ((VerticalPath.form X x y hμ).property.regular.reindexMap σ) = z.val) :
    let P := ordinalComprehension μ
    (VerticalPath.pathsOver X x y hμ σ z).val =
      (VerticalPath.sections (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ w').val ≫
        X.property.regular.reindexMap σ := by
  let P := ordinalComprehension μ
  let F := VerticalPath.form X x y hμ
  let F' := VerticalPath.form (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ
  let e := VerticalPath.form_reindex X x y σ hμ
  let k : F'.display.total ⟶ F.display.total :=
    changeSource (M := ordinalSplit μ) e (F.property.regular.reindexMap σ)
  let b' := VerticalPath.present (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ (𝟙 T)
  let b := VerticalPath.present X x y hμ (𝟙 T ≫ σ)
  let v := b'.symm w'
  let f := VerticalPath.compareEquiv X x y σ (𝟙 T) v
  have h₀ : (b f).val = (b' v).val ≫ k :=
    present_reindex hμ X x y σ v
  have h₁ : (b' v).val = w'.val :=
    congrArg Subtype.val (b'.apply_symm_apply w')
  have hf : (b f).val = z.val :=
    h₀.trans ((congrArg (· ≫ k) h₁).trans hw)
  have hp : (VerticalPath.pathsOver X x y hμ (𝟙 T ≫ σ) (b f)).val =
      (VerticalPath.realize X x y (𝟙 T ≫ σ) f).val :=
    congrArg (fun q => (VerticalPath.realize X x y (𝟙 T ≫ σ) q).val) (b.symm_apply_apply f)
  exact (pathsOver_val_congr hμ X x y (s := z) (t := b f) hf.symm).trans
    (hp.trans (VerticalPath.realize_compare X x y σ (𝟙 T) v))

private theorem pathsOver_pair (X : RealizedTable μ μ Γ) (x y : Section (ordinalSplit μ) X)
    (σ : T ⟶ Γ) (w : Section (ordinalSplit μ) ((VerticalPath.form X x y hμ).reindex σ)) :
    let P := ordinalComprehension μ
    let w' := w.transport (VerticalPath.form_reindex X x y σ hμ)
    let z := P.pair σ (VerticalPath.form X x y hμ) w
    (VerticalPath.pathsOver X x y hμ σ z).val =
      (VerticalPath.sections (X.reindex σ) (P.reindex σ x) (P.reindex σ y) hμ w').val ≫
        X.property.regular.reindexMap σ :=
  pathsOver_project hμ X x y σ (w.transport (VerticalPath.form_reindex X x y σ hμ))
    ((ordinalComprehension μ).pair σ (VerticalPath.form X x y hμ) w)
    (section_transport_comp (VerticalPath.form_reindex X x y σ hμ) w
      ((VerticalPath.form X x y hμ).property.regular.reindexMap σ))

private theorem sections_transport_refl {X Y : RealizedTable μ μ Γ}
    (e : X = Y) (x y : Section (ordinalSplit μ) X) (z : Section (ordinalSplit μ) Y)
    (hx : x.transport e = z) (hy : y.transport e = z)
    (f : VerticalPath.form X x y hμ = VerticalPath.form Y z z hμ) :
    (VerticalPath.sections X x y hμ ((VerticalPath.refl Y z hμ).transport f.symm)).val =
      fst Γ verticalInterval ≫ x.val := by
  cases e
  change x = z at hx
  change y = z at hy
  subst x
  subst y
  exact VerticalPath.sections_refl X z hμ

private theorem pathsOver_specialize_refl {Δ : BisimplicialSet.{u}}
    (X : RealizedTable μ μ Δ) (x y : Section (ordinalSplit μ) X)
    (p : Γ ⟶ Δ) (Y : RealizedTable μ μ Γ) (z : Section (ordinalSplit μ) Y)
    (e : X.reindex p = Y)
    (hx : ((ordinalComprehension μ).reindex p x).transport e = z)
    (hy : ((ordinalComprehension μ).reindex p y).transport e = z)
    (eF : (VerticalPath.form X x y hμ).reindex p = VerticalPath.form Y z z hμ) :
    let P := ordinalComprehension μ
    let F := VerticalPath.form X x y hμ
    let w := (VerticalPath.refl Y z hμ).transport eF.symm
    (VerticalPath.pathsOver X x y hμ p (P.pair p F w)).val =
      fst Γ verticalInterval ≫ (p ≫ x.val) := by
  let P := ordinalComprehension μ
  let F := VerticalPath.form X x y hμ
  let w := (VerticalPath.refl Y z hμ).transport eF.symm
  let nat := VerticalPath.form_reindex X x y p hμ
  let w' := w.transport nat
  let n : (X.reindex p).display.total ⟶ X.display.total := X.property.regular.reindexMap p
  have hpair : (VerticalPath.pathsOver X x y hμ p (P.pair p F w)).val =
      (VerticalPath.sections (X.reindex p) (P.reindex p x) (P.reindex p y) hμ w').val ≫ n :=
    pathsOver_pair hμ X x y p w
  have hw : w' = (VerticalPath.refl Y z hμ).transport (nat.symm.trans eF).symm :=
    Section.transport_trans eF.symm nat (VerticalPath.refl Y z hμ)
  have hs := sections_transport_refl hμ e (P.reindex p x) (P.reindex p y) z hx hy
    (nat.symm.trans eF)
  have hs' : (VerticalPath.sections (X.reindex p) (P.reindex p x) (P.reindex p y) hμ w').val =
      fst Γ verticalInterval ≫ (P.reindex p x).val :=
    (congrArg (fun t => (VerticalPath.sections (X.reindex p) (P.reindex p x)
      (P.reindex p y) hμ t).val) hw).trans hs
  have hmap : (P.reindex p x).val ≫ n = p ≫ x.val := P.pair_reindex p x
  exact hpair.trans ((congrArg (· ≫ n) hs').trans ((Category.assoc _ _ _).trans
    (congrArg (fst Γ verticalInterval ≫ ·) hmap)))

private theorem pathEquiv_over (τ : T ⟶ Γ) (s : Over (base hμ a) τ)
    (p : T ⟶ A.display.total) (z : Over (binder hμ a).display.proj p)
    (hs : s.val = z.val) :
    (pathEquiv hμ a τ s).val =
      (VerticalPath.pathsOver (A.reindex A.display.proj) (pullStart a) (pullEnd A) hμ p z).val ≫
        A.property.regular.reindexMap A.display.proj :=
  (pathEquiv_val hμ a τ s).trans
    (congrArg (· ≫ A.property.regular.reindexMap A.display.proj)
      (pathsOver_val_congr hμ (A.reindex A.display.proj) (pullStart a) (pullEnd A)
        (s := ⟨s.val, rfl⟩) (t := z) hs))

private theorem pathEquiv_refl_pair :
    let X := A.reindex A.display.proj
    let x := pullStart a
    let y := pullEnd A
    let F := binder hμ a
    let P := ordinalComprehension μ
    let w := ((ordinalIdentityTypes hμ).refl a).transport
      ((ordinalIdentityTypes hμ).pathBinder_at a a).symm
    let z := P.pair a.val F w
    (pathEquiv hμ a (𝟙 Γ) ⟨refl hμ a, refl_base hμ a⟩).val =
      (VerticalPath.pathsOver X x y hμ a.val z).val ≫ A.property.regular.reindexMap A.display.proj :=
  pathEquiv_over hμ a (𝟙 Γ) ⟨refl hμ a, refl_base hμ a⟩ a.val
    ((ordinalComprehension μ).pair a.val (binder hμ a)
      (((ordinalIdentityTypes hμ).refl a).transport
        ((ordinalIdentityTypes hμ).pathBinder_at a a).symm)) rfl

theorem pathEquiv_refl :
    (pathEquiv hμ a (𝟙 Γ) ⟨refl hμ a, refl_base hμ a⟩).val =
      fst Γ verticalInterval ≫ a.val := by
  let X := A.reindex A.display.proj
  let p : Γ ⟶ A.display.total := a.val
  let m : X.display.total ⟶ A.display.total := A.property.regular.reindexMap A.display.proj
  have hp : (fst Γ verticalInterval ≫ (p ≫ (pullStart a).val)) ≫ m =
      fst Γ verticalInterval ≫ a.val :=
    (Category.assoc _ _ _).trans (congrArg (fst Γ verticalInterval ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (start_map a)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ a.val) a.property).trans (Category.id_comp _))))))
  let P := ordinalComprehension μ
  let D := ordinalIdentityTypes hμ
  let eF := D.pathBinder_at a a
  have hs := pathsOver_specialize_refl hμ X (pullStart a) (pullEnd A) p A a
    (Comprehension.sectionProjectionType a) (P.reindex_projection_section a a)
    (P.reindex_generic_section a) eF
  exact (pathEquiv_refl_pair hμ a).trans ((congrArg (· ≫ m) hs).trans hp)

end RzkBridge.BasedPath

end

section

open CategoryTheory MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.BasedPath

universe u

noncomputable section

private def intervalMin {n : Degree} (s t : (Δ[1] : SSet.{u}).obj n) :
    (Δ[1] : SSet.{u}).obj n :=
  SSet.stdSimplex.objMk
    ⟨fun i => min (SSet.stdSimplex.asOrderHom s i) (SSet.stdSimplex.asOrderHom t i),
      fun _ _ h => min_le_min ((SSet.stdSimplex.asOrderHom s).monotone h)
        ((SSet.stdSimplex.asOrderHom t).monotone h)⟩

private def truncate (T : BisimplicialSet.{u}) :
    (T ⊗ verticalInterval) ⊗ verticalInterval ⟶ T ⊗ verticalInterval where
  app m :=
    { app n := ↾fun x => (x.1.1, intervalMin x.1.2 x.2)
      naturality := by
        intro n n' g
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨x, t⟩, s⟩
        rfl }
  naturality := by
    intro m m' g
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, t⟩, s⟩
    rfl

private theorem truncate_fst (T : BisimplicialSet.{u}) :
    truncate T ≫ fst T verticalInterval =
      fst (T ⊗ verticalInterval) verticalInterval ≫ fst T verticalInterval := rfl

private theorem truncate_natural {T U : BisimplicialSet.{u}} (g : U ⟶ T) :
    ((g ▷ verticalInterval) ▷ verticalInterval) ≫ truncate T =
      truncate U ≫ (g ▷ verticalInterval) := rfl

private theorem truncate_path_zero (T : BisimplicialSet.{u}) :
    verticalEndpoint (T ⊗ verticalInterval) 0 ≫ truncate T =
      fst T verticalInterval ≫ verticalEndpoint T 0 := by
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  change (x, intervalMin t (SSet.stdSimplex.const 1 0 n)) = (x, SSet.stdSimplex.const 1 0 n)
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  change min (SSet.stdSimplex.asOrderHom t j) 0 = (0 : Fin 2)
  exact min_eq_right (Fin.zero_le _)

private theorem truncate_time_zero (T : BisimplicialSet.{u}) :
    (verticalEndpoint T 0 ▷ verticalInterval) ≫ truncate T =
      fst T verticalInterval ≫ verticalEndpoint T 0 := by
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  change (x, intervalMin (SSet.stdSimplex.const 1 0 n) t) = (x, SSet.stdSimplex.const 1 0 n)
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  change min 0 (SSet.stdSimplex.asOrderHom t j) = (0 : Fin 2)
  exact min_eq_left (Fin.zero_le _)

private theorem truncate_time_one (T : BisimplicialSet.{u}) :
    (verticalEndpoint T 1 ▷ verticalInterval) ≫ truncate T =
      𝟙 (T ⊗ verticalInterval) := by
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  change (x, intervalMin (SSet.stdSimplex.const 1 1 n) t) = (x, t)
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro j
  change min 1 (SSet.stdSimplex.asOrderHom t j) = _
  exact min_eq_right (Fin.le_last _)

open SmallReedyDisplay (Over precompose)

variable {K Γ : BisimplicialSet.{u}} (q : K ⟶ Γ) (r : Γ ⟶ K) (hr : r ≫ q = 𝟙 Γ)
variable {μ : Cardinal.{u}} {A : RealizedTable μ μ Γ} (a : Section (ordinalSplit μ) A)
variable (pathEquiv : ∀ {T : BisimplicialSet.{u}} (τ : T ⟶ Γ), Over q τ ≃
    {f : T ⊗ verticalInterval ⟶ A.display.total //
      f ≫ A.display.proj = fst T verticalInterval ≫ τ ∧
      verticalEndpoint T 0 ≫ f = τ ≫ a.val})
variable (pathEquiv_precompose : ∀ {T U : BisimplicialSet.{u}} (τ : T ⟶ Γ)
    (s : Over q τ) (g : U ⟶ T), (pathEquiv (g ≫ τ) (precompose s g)).val =
      (g ▷ verticalInterval) ≫ (pathEquiv τ s).val)
variable (pathEquiv_refl : (pathEquiv (𝟙 Γ) ⟨r, hr⟩).val = fst Γ verticalInterval ≫ a.val)

private theorem hom_ext {T : BisimplicialSet.{u}} {τ τ' : T ⟶ Γ} (e : τ = τ')
    (s : Over q τ) (s' : Over q τ')
    (h : (pathEquiv τ s).val = (pathEquiv τ' s').val) : s.val = s'.val := by
  subst τ'
  exact congrArg Subtype.val ((pathEquiv τ).injective (Subtype.ext h))

/-- The section of initial evaluation is a monomorphism. -/
theorem mono_refl (hr : r ≫ q = 𝟙 Γ) : Mono r := mono_of_mono_fac hr

private theorem paths_congr {T : BisimplicialSet.{u}} {τ τ' : T ⟶ Γ} (e : τ = τ')
    (s : Over q τ) (s' : Over q τ')
    (h : s.val = s'.val) : (pathEquiv τ s).val = (pathEquiv τ' s').val := by
  subst τ'
  exact congrArg (fun t => (pathEquiv τ t).val) (Subtype.ext h)

include pathEquiv_precompose pathEquiv_refl in
private theorem relativeContraction :
    ∃ h : K ⊗ verticalInterval ⟶ K,
      verticalEndpoint K 0 ≫ h = q ≫ r ∧ verticalEndpoint K 1 ≫ h = 𝟙 K ∧
      h ≫ q = fst K verticalInterval ≫ q ∧
      (r ▷ verticalInterval) ≫ h = fst Γ verticalInterval ≫ r := by
  let v : Over q q := ⟨𝟙 K, Category.id_comp q⟩
  let f := pathEquiv q v
  let b := fst K verticalInterval ≫ q
  let F : {f : (K ⊗ verticalInterval) ⊗ verticalInterval ⟶ A.display.total //
      f ≫ A.display.proj = fst (K ⊗ verticalInterval) verticalInterval ≫ b ∧
      verticalEndpoint (K ⊗ verticalInterval) 0 ≫ f = b ≫ a.val} :=
    ⟨truncate K ≫ f.val,
      by rw [Category.assoc, f.property.1, ← Category.assoc, truncate_fst, Category.assoc],
      by rw [← Category.assoc, truncate_path_zero, Category.assoc, f.property.2, Category.assoc]⟩
  let h := (pathEquiv b).symm F
  have hh : (pathEquiv b h).val = F.val := congrArg Subtype.val ((pathEquiv b).apply_symm_apply F)
  refine ⟨h.val, ?_, ?_, h.property, ?_⟩
  · apply hom_ext q a pathEquiv
      (verticalEndpoint_fst_assoc K 0 q |>.trans (Category.id_comp q) |>.trans
        (Category.comp_id q).symm)
      (precompose h (verticalEndpoint K 0)) (precompose ⟨r, hr⟩ q)
    rw [pathEquiv_precompose, pathEquiv_precompose, hh, pathEquiv_refl]
    change _ ≫ truncate K ≫ f.val = _
    rw [← Category.assoc, truncate_time_zero, Category.assoc, f.property.2,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · apply hom_ext q a pathEquiv
      ((verticalEndpoint_fst_assoc K 1 q).trans (Category.id_comp q))
      (precompose h (verticalEndpoint K 1)) v
    rw [pathEquiv_precompose, hh]
    change _ ≫ truncate K ≫ f.val = f.val
    rw [← Category.assoc, truncate_time_one, Category.id_comp]
  · apply hom_ext q a pathEquiv
      (by simp only [b, CartesianMonoidalCategory.whiskerRight_fst_assoc, hr, Category.comp_id])
      (precompose h (r ▷ verticalInterval)) (precompose ⟨r, hr⟩ (fst Γ verticalInterval))
    have hf : (r ▷ verticalInterval) ≫ f.val = fst Γ verticalInterval ≫ a.val := by
      rw [← pathEquiv_precompose, ← pathEquiv_refl]
      exact paths_congr q a pathEquiv hr (precompose v r) ⟨r, hr⟩ (Category.comp_id r)
    rw [pathEquiv_precompose, pathEquiv_precompose, hh, pathEquiv_refl]
    change _ ≫ truncate K ≫ f.val = _
    rw [← Category.assoc, truncate_natural, Category.assoc, hf,
      ← Category.assoc, truncate_fst, Category.assoc,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]

include pathEquiv_precompose pathEquiv_refl in
/-- Reflexivity lifts against every Reedy fibration by the relative vertical contraction. -/
theorem hasLiftingProperty_refl {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (hp : IsReedyFibration p) : HasLiftingProperty r p := by
  obtain ⟨h, h₀, h₁, _, hrel⟩ :=
    relativeContraction q r hr a pathEquiv pathEquiv_precompose pathEquiv_refl
  let : Mono r := mono_refl q r hr
  constructor
  intro f g sq
  obtain ⟨k, _, hk, hkp⟩ := exists_relativeVerticalHomotopyLift r 0 hp (q ≫ f)
    (fst Γ verticalInterval ≫ f) (h ≫ g)
    (by rw [← Category.assoc, hr, Category.id_comp, verticalEndpoint_fst_assoc])
    (by rw [← Category.assoc (verticalEndpoint K 0), h₀, Category.assoc, Category.assoc, sq.w])
    (by rw [← Category.assoc, hrel, Category.assoc, sq.w, Category.assoc])
  refine CommSq.HasLift.mk' ⟨verticalEndpoint K 1 ≫ k, ?_, ?_⟩
  · rw [← verticalEndpoint_whiskerRight_assoc r, hk, verticalEndpoint_fst_assoc]
  · rw [Category.assoc, hkp, ← Category.assoc, h₁, Category.id_comp]

include pathEquiv_precompose in
/-- Initial evaluation of the one-ended path space is a Reedy trivial fibration. -/
theorem isReedyTrivialFibration_proj : IsReedyTrivialFibration q := by
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms _).2
  intro U T i hi
  let : Mono i := hi
  constructor
  intro f τ sq
  let s : Over q (i ≫ τ) := ⟨f, sq.w⟩
  let g := pathEquiv (i ≫ τ) s
  have ha : a.val ≫ A.display.proj = 𝟙 Γ := a.property
  obtain ⟨k, k₀, ki, kp⟩ := exists_relativeVerticalHomotopyLift i 0 A.display.reedy
    (τ ≫ a.val) g.val (fst T verticalInterval ≫ τ)
    (by rw [g.property.2, Category.assoc])
    (by simp only [Category.assoc, ha, Category.comp_id, verticalEndpoint_fst_assoc])
    (by rw [g.property.1, CartesianMonoidalCategory.whiskerRight_fst_assoc])
  let t := (pathEquiv τ).symm ⟨k, kp, k₀⟩
  refine CommSq.HasLift.mk' ⟨t.val, ?_, t.property⟩
  apply hom_ext q a pathEquiv rfl (precompose t i) s
  rw [pathEquiv_precompose, Equiv.apply_symm_apply]
  exact ki

end

end RzkBridge.BasedPath

end
