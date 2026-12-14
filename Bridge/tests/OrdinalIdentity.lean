import RzkBridge.OrdinalIdentity
import RzkBridge.SelectedBool
import RzkBridge.Endpoints
import RzkBridge.ReedyLifting

open CategoryTheory Limits Cardinal Semantics MonoidalCategory Opposite
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.VerticalControl

noncomputable section

private abbrev Pt := pointContext.{0}
private abbrev z := zeroDegree
private abbrev o : Degree := op ⦋1⦌

/-- A cell is an arbitrary Boolean coloring of its vertical edges. -/
private def colors : BisimplicialSet.{0} where
  obj m :=
    { obj n := (m ⟶ z) → (n ⟶ o) → Bool
      map β := ↾fun c i j => c i (β ≫ j)
      map_id := by intros; ext; simp
      map_comp := by intros; ext; simp }
  map α :=
    { app _ := ↾fun c i j => c (α ≫ i) j
      naturality := by intros; rfl }
  map_id := by intros; ext; simp
  map_comp := by intros; ext; simp

private def paint {X : BisimplicialSet.{0}} (χ : (X.obj z).obj o → Bool) : X ⟶ colors where
  app m :=
    { app _ := ↾fun x i j => χ ((X.obj z).map j ((X.map i).app _ x))
      naturality := by
        intro n n' β
        ext x
        funext i j
        change χ ((X.obj z).map j ((X.map i).app n' ((X.obj m).map β x))) =
          χ ((X.obj z).map (β ≫ j) ((X.map i).app n x))
        rw [Functor.map_comp, ← types_comp_apply ((X.obj m).map β), NatTrans.naturality]
        rfl }
  naturality := by
    intro m m' α
    ext n x
    funext i j
    change χ ((X.obj z).map j ((X.map i).app n ((X.map α).app n x))) =
      χ ((X.obj z).map j ((X.map (α ≫ i)).app n x))
    rw [Functor.map_comp]
    rfl

/-- Extend the coloring on vertical edges, then recover its values on cells by naturality. -/
private theorem colors_reedy : IsReedyFibrant colors := by
  apply (isReedyFibrant_iff_extends _).mpr
  intro X Y l hl f
  have : Mono l := mono_of_reedyGeneratingTrivialCofibrations hl
  let χ (x : (X.obj z).obj o) := (f.app z).app o x (𝟙 z) (𝟙 o)
  let c := Function.extend ((l.app z).app o) χ (fun _ => false)
  refine ⟨paint c, ?_⟩
  ext m n x
  funext i j
  change c ((Y.obj z).map j ((Y.map i).app n ((l.app m).app n x))) = (f.app m).app n x i j
  rw [← types_comp_apply ((l.app m).app n), ← NatTrans.comp_app, ← NatTrans.naturality,
    NatTrans.comp_app, types_comp_apply, ← types_comp_apply ((l.app z).app n),
    ← NatTrans.naturality, types_comp_apply]
  unfold c
  rw [(injective_of_mono ((l.app z).app o)).extend_apply χ (fun _ => false)]
  have h₁ := types_congr_hom ((f.app z).naturality j) ((X.map i).app n x)
  have h₂ := types_congr_hom (NatTrans.congr_app (f.naturality i) n) x
  change (f.app z).app o ((X.obj z).map j ((X.map i).app n x)) (𝟙 z) (𝟙 o) = _
  rw [← types_comp_apply, h₁, types_comp_apply]
  change (f.app z).app n ((X.map i).app n x) (𝟙 z) (j ≫ 𝟙 o) = _
  rw [← types_comp_apply, ← NatTrans.comp_app, h₂, NatTrans.comp_app, types_comp_apply]
  change (f.app m).app n x (i ≫ 𝟙 z) (j ≫ 𝟙 o) = _
  rw [Category.comp_id, Category.comp_id]

variable {μ : Cardinal.{0}}

private def display (hμ : μ.IsInaccessible) : SmallReedyDisplay Pt μ where
  total := colors
  proj := pointContextIsTerminal.from _
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp colors_reedy
  small := by
    intro m n x
    rw [Cardinal.lift_id, Cardinal.lift_id]
    have : Finite ((colors.obj m).obj n) := by
      change Finite ((m ⟶ z) → (n ⟶ o) → Bool)
      have finite (a b : Degree) : Finite (a ⟶ b) :=
        Finite.of_injective (fun k : a ⟶ b => k.unop) (fun _ _ h => congrArg Quiver.Hom.op h)
      have := finite m z
      have := finite n o
      infer_instance
    exact mk_lt_aleph0.trans hμ.aleph0_lt

private def testEdge : ((Pt ⊗ verticalInterval).obj z).obj o :=
  (PUnit.unit, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- Only the nondegenerate vertical edge receives the color true. -/
private def edge : Pt ⊗ verticalInterval ⟶ colors :=
  paint fun x =>
    let e := (SSet.stdSimplex.objEquiv x.2).toOrderHom
    decide (e 0 ≠ e 1)

private theorem same : verticalEndpoint Pt 1 ≫ edge = verticalEndpoint Pt 0 ≫ edge := by
  apply pointMap_injective
  funext i j
  exact Eq.trans (b := false) rfl rfl

private theorem distinct : edge ≠ fst Pt verticalInterval ≫ verticalEndpoint Pt 0 ≫ edge := by
  intro h
  exact Bool.false_ne_true (congrArg (fun f : Pt ⊗ verticalInterval ⟶ colors =>
    (f.app z).app o testEdge (𝟙 z) (𝟙 o)) h.symm)

/-- Lift a nonconstant vertical loop through the chosen ordinal charts. -/
theorem nonconstant_loop (hμ : μ.IsInaccessible) :
    ∃ (A : RealizedTable μ μ pointContext) (a : Section (ordinalSplit μ) A)
        (f : pointContext ⊗ verticalInterval ⟶ A.display.total),
      f ≠ fst _ verticalInterval ≫ a.val ∧ f ≫ A.display.proj = fst _ _ ∧
        verticalEndpoint _ 0 ≫ f = a.val ∧ verticalEndpoint _ 1 ≫ f = a.val := by
  let D := display hμ
  let F := OrdinalFamily.ofCharts D (D.ordinalCharts le_rfl)
  let h := F.cartesian Pt
  let f := h.lift edge (fst Pt verticalInterval) (pointContextIsTerminal.hom_ext _ _)
  have hf : f ≫ (F.U Pt).display.proj = fst _ _ := h.lift_snd _ _ _
  have hr : f ≫ F.map Pt = edge := h.lift_fst _ _ _
  let a : Section (ordinalSplit μ) (F.U Pt) :=
    ⟨verticalEndpoint Pt 0 ≫ f, by
      change (verticalEndpoint Pt 0 ≫ f) ≫ (F.U Pt).display.proj = 𝟙 _
      rw [Category.assoc, hf, verticalEndpoint_fst]⟩
  refine ⟨F.U Pt, a, f, ?_, hf, rfl, ?_⟩
  · intro he
    apply distinct
    rw [← hr]
    exact congrArg (· ≫ F.map Pt) he
  · change verticalEndpoint Pt 1 ≫ f = verticalEndpoint Pt 0 ≫ f
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, hr]
      exact same
    · exact pointContextIsTerminal.hom_ext _ _

open SelectedBool

/-- The two cofaces of the vertical edge have the same image in the discrete family. -/
theorem necessary (L : OrdinalHierarchy μ 3) (u v : Bool)
    (f : pointContext ⊗ verticalInterval ⟶ (decoded L 0 pointContext).display.total)
    (h₀ : verticalEndpoint _ 0 ≫ f = (value L 0 pointContext u).val)
    (h₁ : verticalEndpoint _ 1 ≫ f = (value L 0 pointContext v).val) : u = v := by
  let g := f ≫ read L 0 Pt
  let t := testEdge
  have left : ((Pt ⊗ verticalInterval).obj z).map (SimplexCategory.δ (1 : Fin 2)).op t =
      ((verticalEndpoint Pt 0).app z).app z PUnit.unit := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl
  have right : ((Pt ⊗ verticalInterval).obj z).map (SimplexCategory.δ (0 : Fin 2)).op t =
      ((verticalEndpoint Pt 1).app z).app z PUnit.unit := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl
  have natural (i : Fin 2) :
      (g.app z).app z (((Pt ⊗ verticalInterval).obj z).map (SimplexCategory.δ i).op t) =
        (g.app z).app (op ⦋1⦌) t :=
    types_congr_hom ((g.app z).naturality (SimplexCategory.δ i).op) t
  have h := (natural 1).trans (natural 0).symm
  rw [left, right] at h
  change ((verticalEndpoint Pt 0 ≫ g).app z).app z PUnit.unit =
    ((verticalEndpoint Pt 1 ≫ g).app z).app z PUnit.unit at h
  unfold g at h
  rw [← Category.assoc, h₀, value_read, ← Category.assoc, h₁, value_read] at h
  exact h

/-- The loop remains different from reflexivity after projection weakening. -/
theorem loop_test (hμ : μ.IsInaccessible) :
    let D := ordinalIdentityTypes hμ
    let P := ordinalComprehension μ
    let σ := fst Pt verticalInterval
    ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
        (p : Section (ordinalSplit μ) (D.form a a)),
      p ≠ D.refl a ∧
      (P.reindex σ p).transport (D.form_reindex σ a a) ≠ D.refl (P.reindex σ a) ∧
      (P.reindex σ (D.refl a)).transport (D.form_reindex σ a a) = D.refl (P.reindex σ a) := by
  intro D P σ
  obtain ⟨A, a, f, ne, base, h₀, h₁⟩ := nonconstant_loop hμ
  let g : VerticalPath.Body A a a (𝟙 Pt) :=
    ⟨f, base.trans (Category.comp_id _).symm, h₀.trans (Category.id_comp _).symm,
      h₁.trans (Category.id_comp _).symm⟩
  let p := (VerticalPath.sections A a a hμ).symm g
  have distinct : p ≠ D.refl a := by
    intro eq
    have he : (VerticalPath.sections A a a hμ p).val = f :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ g)
    apply ne
    exact he.symm.trans ((congrArg (fun q => (VerticalPath.sections A a a hμ q).val) eq).trans
      (VerticalPath.sections_refl A a hμ))
  refine ⟨A, a, p, distinct, ?_, D.refl_reindex σ a⟩
  intro eq
  have back (t : Section (ordinalSplit μ) (D.form a a)) :=
    RealizedTable.reindexMap_section (D.form a a) σ (D.form_reindex σ a a) t
  have same := eq.trans (D.refl_reindex σ a).symm
  have h := back p
  rw [same] at h
  have q := h.symm.trans (back (D.refl a))
  apply distinct
  apply Subtype.ext
  have e := congrArg (verticalEndpoint Pt 0 ≫ ·) q
  simp only [← Category.assoc, verticalEndpoint_fst, Category.id_comp, σ] at e
  exact e

theorem no_discrete_path (L : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible) :
    IsEmpty (Section (ordinalSplit μ) ((ordinalIdentityTypes hμ).form
      (value L 0 Pt false) (value L 0 Pt true))) := by
  refine ⟨fun p => ?_⟩
  let f := VerticalPath.sections (decoded L 0 Pt) (value L 0 Pt false)
    (value L 0 Pt true) hμ p
  exact Bool.false_ne_true (necessary L _ _ f.val
    (f.property.2.1.trans (Category.id_comp _)) (f.property.2.2.trans (Category.id_comp _)))

end

end RzkBridge.VerticalControl

open RzkBridge

example {Γ Δ : BisimplicialSet.{0}} (g : Δ ⟶ Γ) :
    let H := OrdinalHierarchy.standard.{0} 1
    H.subst g (H.unitName Γ) = H.unitName Δ :=
  (OrdinalHierarchy.standard 1).subst_unitName g

example {Γ Δ : BisimplicialSet.{0}} (g : Δ ⟶ Γ) :
    let U := ordinalUnitFamily (μ := 2) (by norm_num)
    ((ordinalComprehension 2).reindex g (U.element Γ)).transport (U.form_reindex g) =
      U.element Δ := by
  exact UnitFamily.element_reindex _ _ _

open SelectedBool

/-- A bottom-level name for the empty path type still decodes to that
type. This uses inaccessibility at that level explicitly. -/
example {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
    (h₀ : (L.size 0).IsInaccessible) :
    IsEmpty (Section (ordinalSplit μ) (L.decode 0 (L.idName 0 (decoded L 0 pointContext)
      (value L 0 pointContext false) (value L 0 pointContext true)
      hμ h₀ (decoded_small L 0 pointContext)))) := by
  rw [L.decode_idName]
  exact VerticalControl.no_discrete_path L hμ
