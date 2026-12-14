import RzkBridge.OrdinalIdentity
import RzkBridge.ReedyLifting

/-!
# A witness for vertical identity and based elimination

The identity and elimination controls both use the same display of
Boolean colorings of vertical edges. Coloring the identity edge alone
distinguishes the loop from the constant cylinder with those ends.
-/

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

/-- The displayed edge gives a section of the selected identity family
with both ends equal, distinct from the section for reflexivity. -/
theorem nonreflexive (hμ : μ.IsInaccessible) :
    let D := ordinalIdentityTypes hμ
    ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
        (p : Section (ordinalSplit μ) (D.form a a)), p ≠ D.refl a := by
  intro D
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
  exact ⟨A, a, p, distinct⟩

end

end RzkBridge.VerticalControl
