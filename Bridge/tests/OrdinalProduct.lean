import RzkBridge.OrdinalProduct
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

noncomputable section

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  SimplicialObject.const (Type 0) ⋙ SimplicialObject.const SSet.{0}

private def boolProjection : constantDiscrete Bool ⟶ pointContext.{0} :=
  pointContextIsTerminal.from _

private def boolFiber {m n : Degree} (x : (pointContext.{0}.obj m).obj n) :
    Fiber boolProjection x ≃ Bool where
  toFun := Subtype.val
  invFun b := ⟨b, Subsingleton.elim (_ : PUnit) x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

variable {μ : Cardinal.{0}} (h : μ.IsInaccessible)

private abbrev boolDisplay : SmallReedyDisplay pointContext.{0} μ where
  total := constantDiscrete Bool
  proj := boolProjection
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small x := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (boolFiber x), Cardinal.mk_bool]
    exact Cardinal.ofNat_lt_aleph0.trans h.aleph0_lt

private def boolOver (X : BisimplicialSet.{0}) :
    CartesianDisplay (boolDisplay h) (pointContextIsTerminal.from X) :=
  (boolDisplay h).baseChange
    (IsPullback.of_hasPullback (pointContextIsTerminal.from X) boolProjection).flip

private def boolCharts (X : BisimplicialSet.{0}) : OrdinalCharts μ μ (boolOver h X).display.proj :=
  (boolOver h X).display.ordinalCharts le_rfl

private abbrev boolTable (X : BisimplicialSet.{0}) : RealizedTable μ μ X :=
  RealizedTable.ofCharts (boolOver h X).display (boolCharts h X)

private def boolCoordinate (X : BisimplicialSet.{0}) :
    (boolTable h X).display.total ⟶ constantDiscrete Bool := by
  letI : IsIso (boolCharts h X).comparison := (boolCharts h X).comparison_isIso
  change (boolCharts h X).regular.totalSpace ⟶ constantDiscrete Bool
  exact inv (boolCharts h X).comparison ≫ (boolOver h X).original

private theorem boolCartesian (X : BisimplicialSet.{0}) :
    IsPullback (boolCoordinate h X) (boolTable h X).display.proj
      boolProjection (pointContextIsTerminal.from X) := by
  let : IsIso (boolCharts h X).comparison := (boolCharts h X).comparison_isIso
  have back : IsPullback (inv (boolCharts h X).comparison) (boolTable h X).display.proj
      (boolOver h X).display.proj (𝟙 X) := by
    apply IsPullback.of_horiz_isIso
    constructor
    change inv (boolCharts h X).comparison ≫ (boolOver h X).display.proj =
      (boolCharts h X).regular.proj ≫ 𝟙 X
    have comm := (boolCharts h X).comparison_isPullback.w
    rw [Category.comp_id] at comm ⊢
    exact (congrArg (inv (boolCharts h X).comparison ≫ ·) comm.symm).trans
      (IsIso.inv_hom_id_assoc _ _)
  have pasted := back.paste_horiz (boolOver h X).cartesian
  rw [Category.id_comp] at pasted
  exact pasted

private theorem boolTableSmallThree (X : BisimplicialSet.{0}) : (boolTable h X).Small 3 := by
  intro m n x
  rw [Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_congr ((fiberEquiv (boolCartesian h X) x).trans (boolFiber _)), Cardinal.mk_bool]
  exact Nat.cast_lt.2 (by decide : (2 : ℕ) < 3)

private abbrev base := bisimplex.{0} 1 0
private abbrev first := boolTable h base
private abbrev second := boolTable h (first h).display.total
private abbrev p := (first h).display.proj
private abbrev q := (second h).display.proj

private def face : bisimplex.{0} 0 0 ⟶ base :=
  bisimplexArrow (SimplexCategory.δ (0 : Fin 2)).op (𝟙 zeroDegree)

private abbrev vertex : ((base.obj zeroDegree).obj zeroDegree) :=
  (face.app zeroDegree).app zeroDegree (bisimplexId 0 0)

private abbrev test := bisimplexMap (m := 0) (n := 0) vertex

private def sectionLift (f : Bool → Bool) :
    SmallReedyDisplay.Over (q h) (pullback.snd test (p h)) := by
  let index := pullback.snd test (p h)
  let values := index ≫ boolCoordinate h base ≫ discrete.map (↾f)
  have agrees : values ≫ boolProjection = index ≫ pointContextIsTerminal.from _ :=
    pointContextIsTerminal.hom_ext _ _
  exact ⟨(boolCartesian h (first h).display.total).lift values index agrees,
    (boolCartesian h (first h).display.total).lift_snd values index agrees⟩

private def probe (b : Bool) : bisimplex.{0} 0 0 ⟶ pullback test (p h) := by
  let pick : bisimplex.{0} 0 0 ⟶ constantDiscrete Bool := bisimplexMap (m := 0) (n := 0) b
  let sq := boolCartesian h base
  have agrees : pick ≫ boolProjection = test ≫ pointContextIsTerminal.from _ :=
    pointContextIsTerminal.hom_ext _ _
  let index := sq.lift pick test agrees
  exact pullback.lift (𝟙 _) index (by rw [Category.id_comp, sq.lift_snd])

private def observe (t : SmallReedyDisplay.Over (q h) (pullback.snd test (p h))) (b : Bool) : Bool :=
  bisimplexEquiv 0 0 _ (probe h b ≫ t.val ≫ boolCoordinate h (first h).display.total)

private theorem observe_section (f : Bool → Bool) (b : Bool) :
    observe h (sectionLift h f) b = f b := by
  unfold observe
  change bisimplexEquiv 0 0 _ (probe h b ≫
    (boolCartesian h (first h).display.total).lift _ _ _ ≫ boolCoordinate h _) = _
  rw [(boolCartesian h (first h).display.total).lift_fst]
  rw [← Category.assoc, probe, pullback.lift_snd, ← Category.assoc,
    (boolCartesian h base).lift_fst]
  rw [bisimplexEquiv_apply, NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, bisimplexMap_id]
  rfl

private theorem sectionLift_injective : Function.Injective (sectionLift h) := by
  intro f g eq
  funext b
  simpa only [observe_section] using congrArg (fun t => observe h t b) eq

private abbrev product := (first h).pi (second h) h

-- The comparison goes from the actual section object to the selected display over the base.
example : IsIso ((first h).piComparison (second h) h) ∧
    (first h).piComparison (second h) h ≫ (product h).display.proj =
      DependentProduct.proj (p h) (q h) := by
  refine ⟨(first h).piComparison_isIso (second h) h, ?_⟩
  exact ((first h).piComparison_pullback (second h) h).w.trans (Category.comp_id _)

private def selectedSections : Fiber (product h).display.proj vertex ≃
    SmallReedyDisplay.Over (q h) (pullback.snd test (p h)) :=
  (fiberEquiv ((first h).piComparison_pullback (second h) h) vertex).symm.trans
    (DependentProduct.fiberEquiv (p h) (q h) vertex)

private def productFiberEmbedding : (Bool → Bool) ↪ Fiber (product h).display.proj vertex :=
  ⟨fun f => (selectedSections h).symm (sectionLift h f),
    (selectedSections h).symm.injective.comp (sectionLift_injective h)⟩

-- The identity and constant-false sections agree at false and differ at true.
example : ∃ a b : Fiber (product h).display.proj vertex, a ≠ b ∧
    observe h (selectedSections h a) false = observe h (selectedSections h b) false ∧
    observe h (selectedSections h a) true = true ∧ observe h (selectedSections h b) true = false := by
  refine ⟨productFiberEmbedding h id, productFiberEmbedding h (fun _ => false), ?_, ?_⟩
  · intro eq
    exact Bool.false_ne_true (congrFun ((productFiberEmbedding h).injective eq) true).symm
  · simp only [productFiberEmbedding, Function.Embedding.coeFn_mk, Equiv.apply_symm_apply,
      observe_section, id_eq, and_self]

-- Both stages are strictly below three, but all four Boolean functions survive selection.
example : (first h).Small 3 ∧ (second h).Small 3 ∧ ¬ (product h).Small 3 := by
  refine ⟨boolTableSmallThree h _, boolTableSmallThree h _, ?_⟩
  intro small
  have cardinality : Cardinal.mk (Bool → Bool) = 4 := by
    rw [Cardinal.mk_congr (Equiv.boolArrowEquivProd Bool), Cardinal.mk_prod, Cardinal.mk_bool]
    norm_num
  have lower : (4 : Cardinal.{0}) ≤ Cardinal.mk (Fiber (product h).display.proj vertex) := by
    rw [← cardinality]
    exact Cardinal.mk_le_of_injective (productFiberEmbedding h).injective
  have upper : Cardinal.mk (Fiber (product h).display.proj vertex) < 3 := by
    simpa only [Cardinal.lift_id] using small vertex
  exact (by norm_num : ¬ (4 : Cardinal.{0}) < 3) (lower.trans_lt upper)

example {κ : Cardinal.{0}} (hκ : κ.IsInaccessible) : (product h).Small κ := by
  have bound : (3 : Cardinal.{0}) ≤ κ := Cardinal.ofNat_lt_aleph0.le.trans hκ.aleph0_lt.le
  have small (X : BisimplicialSet.{0}) : (boolTable h X).Small κ :=
    fun x => (boolTableSmallThree h X x).trans_le (Cardinal.lift_le.mpr bound)
  intro m n x
  exact (first h).pi_small (second h) h hκ (small _) (small _) x

-- A horizontal face substitutes in the entire table, including both action graphs.
example : (product h).reindex face = ((first h).reindex face).pi
    ((second h).reindex ((first h).property.regular.reindexMap face)) h :=
  (first h).pi_reindex (second h) h face

private def otherFace : bisimplex.{0} 0 0 ⟶ base :=
  bisimplexArrow (SimplexCategory.δ (1 : Fin 2)).op (𝟙 zeroDegree)

private theorem faces_ne : face ≠ otherFace := by
  intro eq
  have cells := congrArg (bisimplexEquiv 0 0 base) eq
  rw [bisimplexEquiv_apply, bisimplexEquiv_apply, face, otherFace, bisimplexArrow,
    bisimplexArrow, bisimplexMap_id, bisimplexMap_id] at cells
  have horizontal := congrArg (fun z => SSet.stdSimplex.objEquiv z.1) cells
  change SimplexCategory.δ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) at horizontal
  exact (by decide : SimplexCategory.δ (0 : Fin 2) ≠ SimplexCategory.δ (1 : Fin 2)) horizontal

private def twoVertices : (bisimplex.{0} 0 0 ⨿ bisimplex 0 0) ⟶ base :=
  coprod.desc face otherFace

example : (coprod.inl ≫ twoVertices : bisimplex 0 0 ⟶ base) ≠ coprod.inr ≫ twoVertices := by
  simpa only [twoVertices, coprod.inl_desc, coprod.inr_desc] using faces_ne

-- The same equality holds for the discrete pair of opposite vertices.
example : (product h).reindex twoVertices = ((first h).reindex twoVertices).pi
    ((second h).reindex ((first h).property.regular.reindexMap twoVertices)) h :=
  (first h).pi_reindex (second h) h twoVertices

#print axioms RealizedTable.pi
#print axioms RealizedTable.piComparison_isIso
#print axioms RealizedTable.piComparison_pullback
#print axioms RealizedTable.pi_small
#print axioms RealizedTable.pi_reindex
