import RzkBridge.DependentProduct
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Limits Cardinal
open LeanFormalizations.CompleteSegalSpaces RzkBridge

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  SimplicialObject.const (Type 0) ⋙ SimplicialObject.const SSet.{0}

private def p : constantDiscrete Bool ⟶ pointContext.{0} := pointContextIsTerminal.from _
private def q : constantDiscrete (Bool × Bool) ⟶ constantDiscrete Bool :=
  discrete.map (↾Prod.fst)

example : ¬ Mono p := by
  intro hp
  have rowMono := (NatTrans.mono_iff_mono_app p).mp hp zeroDegree
  have cellMono := (NatTrans.mono_iff_mono_app (p.app zeroDegree)).mp rowMono zeroDegree
  have same : (p.app zeroDegree).app zeroDegree false = (p.app zeroDegree).app zeroDegree true :=
    show (_ : PUnit) = _ from Subsingleton.elim _ _
  exact Bool.false_ne_true ((mono_iff_injective _).mp cellMono same)

private abbrev point : (pointContext.{0}.obj zeroDegree).obj zeroDegree := PUnit.unit
private abbrev base := bisimplexMap (m := 0) (n := 0) point
private noncomputable abbrev display := pullback.snd base p

private def graph (f : Bool → Bool) : constantDiscrete Bool ⟶ constantDiscrete (Bool × Bool) :=
  discrete.map (↾fun b => (b, f b))

private noncomputable def sectionLift (f : Bool → Bool) : SmallReedyDisplay.Over q display :=
  ⟨display ≫ graph f, by
    have h : graph f ≫ q = 𝟙 _ := by
      ext i j b
      rfl
    rw [Category.assoc, h, Category.comp_id]⟩

private noncomputable def probe (b : Bool) : bisimplex.{0} 0 0 ⟶ pullback base p :=
  pullback.lift (𝟙 _) (bisimplexMap (B := constantDiscrete Bool) (m := 0) (n := 0) b)
    (pointContextIsTerminal.hom_ext _ _)

private theorem lift_injective : Function.Injective sectionLift := by
  intro f g h
  funext b
  have observed := congrArg
    (fun t => ((bisimplexEquiv 0 0 (constantDiscrete (Bool × Bool))) (probe b ≫ t.val)).2) h
  have evaluate (k : Bool → Bool) :
      (bisimplexEquiv 0 0 (constantDiscrete (Bool × Bool)) (probe b ≫ (sectionLift k).val)).2 = k b := by
    change (bisimplexEquiv 0 0 (constantDiscrete (Bool × Bool))
      (probe b ≫ display ≫ graph k)).2 = k b
    rw [← Category.assoc, probe, pullback.lift_snd, bisimplexEquiv_apply, NatTrans.comp_app,
      NatTrans.comp_app, types_comp_apply, bisimplexMap_id]
    rfl
  rw [evaluate, evaluate] at observed
  exact observed

private noncomputable abbrev comparison := DependentProduct.fiberEquiv p q point

private noncomputable def productFiberEmbedding : (Bool → Bool) ↪ Fiber (DependentProduct.proj p q) point :=
  ⟨fun f => comparison.symm (sectionLift f), comparison.symm.injective.comp lift_injective⟩

-- The zero-bisimplex fiber recovers both constant choices for the second coordinate.
example : ∃ a b : Fiber (DependentProduct.proj p q) point,
    a ≠ b ∧ comparison a = sectionLift (fun _ => false) ∧
      comparison b = sectionLift (fun _ => true) := by
  refine ⟨productFiberEmbedding (fun _ => false), productFiberEmbedding (fun _ => true),
    ?_, comparison.apply_symm_apply _, comparison.apply_symm_apply _⟩
  intro h
  exact Bool.false_ne_true (congrFun (productFiberEmbedding.injective h) false)

private def pFiber {i j : Degree} (b : (pointContext.{0}.obj i).obj j) :
    Fiber p b ≃ Bool where
  toFun a := a.val
  invFun a := ⟨a, Subsingleton.elim (_ : PUnit) b⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

private def qFiber {i j : Degree} (b : ((constantDiscrete Bool).obj i).obj j) :
    Fiber q b ≃ Bool where
  toFun a := a.val.2
  invFun a := ⟨(b, a), rfl⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext a.property.symm rfl
  right_inv _ := rfl

-- Both input fibers have size two. The product fiber already has four choices.
example : HasSmallFibers p (3 : Cardinal.{0}) ∧ HasSmallFibers q (3 : Cardinal.{0}) ∧
    ¬ HasSmallFibers (DependentProduct.proj p q) (3 : Cardinal.{0}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j b
    rw [lift_id, lift_id, mk_congr (pFiber b), mk_bool]
    norm_num
  · intro i j b
    rw [lift_id, lift_id, mk_congr (qFiber b), mk_bool]
    norm_num
  · intro h
    have cardinality : Cardinal.mk (Bool → Bool) = 4 := by
      rw [mk_congr (Equiv.boolArrowEquivProd Bool), mk_prod, mk_bool]
      norm_num
    have lower : (4 : Cardinal.{0}) ≤ Cardinal.mk (Fiber (DependentProduct.proj p q) point) := by
      rw [← cardinality]
      exact Cardinal.mk_le_of_injective productFiberEmbedding.injective
    have upper : Cardinal.mk (Fiber (DependentProduct.proj p q) point) < 3 := by
      simpa only [lift_id] using h point
    exact (by norm_num : ¬ (4 : Cardinal.{0}) < 3) (lower.trans_lt upper)

private theorem fibers_lt_univ {E B : BisimplicialSet.{0}} (f : E ⟶ B) :
    HasSmallFibers f Cardinal.univ.{0,0} := by
  intro i j b
  simpa only [lift_uzero] using Cardinal.lift_lt_univ'.{0,0} (Cardinal.mk (Fiber f b))

-- The same product satisfies the theorem at a concrete inaccessible bound.
example : HasSmallFibers (DependentProduct.proj p q) Cardinal.univ.{0,0} :=
  DependentProduct.small p q Cardinal.IsInaccessible.univ (fibers_lt_univ p) (fibers_lt_univ q)

#print axioms DependentProduct.fiberEquiv
#print axioms DependentProduct.small
