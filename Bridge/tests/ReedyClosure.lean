import RzkBridge.ReedyClosure
import RzkBridge.ReedyClassifiers
import RzkBridge.ReedyLifting
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private def boolProjection : constantDiscrete Bool ⟶ pointContext.{0} :=
  pointContextIsTerminal.from _

private def boolFiber {m n : Degree} (x : (pointContext.{0}.obj m).obj n) :
    Fiber boolProjection x ≃ Bool := by
  have : Subsingleton ((pointContext.{0}.obj m).obj n) := by
    change Subsingleton PUnit
    infer_instance
  exact ⟨Subtype.val, fun b => ⟨b, Subsingleton.elim _ _⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩

private abbrev boolDisplay : SmallReedyDisplay pointContext.{0} ℵ₀ where
  total := constantDiscrete Bool
  proj := boolProjection
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small x := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (boolFiber x), Cardinal.mk_bool]
    exact Cardinal.ofNat_lt_aleph0

private def pullbackDisplay {Γ X : BisimplicialSet.{0}}
    (A : SmallReedyDisplay Γ ℵ₀) (σ : X ⟶ Γ) : CartesianDisplay A σ :=
  A.baseChange (IsPullback.of_hasPullback σ A.proj).flip

private abbrev boolOver (X : BisimplicialSet.{0}) :=
  pullbackDisplay boolDisplay (pointContextIsTerminal.from X)

private def boolOverFiber {X : BisimplicialSet.{0}} {m n : Degree} (x : (X.obj m).obj n) :
    Fiber (boolOver X).display.proj x ≃ Bool :=
  (fiberEquiv (boolOver X).cartesian x).trans (boolFiber _)

private abbrev boolOverBool := (boolOver boolDisplay.total).display
private abbrev boolPair := boolDisplay.sigma boolOverBool isRegular_aleph0

private theorem boolPairCard {Γ : BisimplicialSet.{0}}
    (A : SmallReedyDisplay Γ ℵ₀) {m n : Degree} (b : (Γ.obj m).obj n)
    (first : Fiber A.proj b ≃ Bool) :
    Cardinal.mk (Fiber (A.sigma (boolOver A.total).display isRegular_aleph0).proj b) = 4 := by
  change Cardinal.mk (Fiber ((boolOver A.total).display.proj ≫ A.proj) b) = 4
  let e := (SmallReedyDisplay.sigmaFiber A.proj (boolOver A.total).display.proj b).trans
    ((Equiv.sigmaEquivProdOfEquiv (fun a => boolOverFiber a.val)).trans
      (Equiv.prodCongr first (Equiv.refl Bool)))
  rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_bool]
  rfl

-- Each stage has two points. The actual composite has four in every bidegree.
example {m n : Degree} (x : (pointContext.{0}.obj m).obj n) :
    Cardinal.mk (Fiber boolPair.proj x) = 4 :=
  boolPairCard boolDisplay x (boolFiber x)

example {m n : Degree} (x : (pointContext.{0}.obj m).obj n) :
    Cardinal.mk (Fiber boolPair.proj x) < ℵ₀ := by
  simpa only [Cardinal.lift_id] using boolPair.small x

-- The stricter bound holds for both stages and fails for their composite.
example {m n : Degree} (x : (pointContext.{0}.obj m).obj n) (b : Bool) :
    Cardinal.mk (Fiber boolDisplay.proj x) < 3 ∧
      Cardinal.mk (Fiber boolOverBool.proj (m := m) (n := n) b) < 3 := by
  rw [Cardinal.mk_congr (boolFiber x),
    Cardinal.mk_congr (boolOverFiber (X := boolDisplay.total) (m := m) (n := n) b), Cardinal.mk_bool]
  have bound : (2 : Cardinal.{0}) < 3 := Nat.cast_lt.2 (by decide : (2 : ℕ) < 3)
  exact ⟨bound, bound⟩

example : ¬ Cardinal.mk (Fiber boolPair.proj (m := zeroDegree) (n := zeroDegree) PUnit.unit) < 3 := by
  rw [boolPairCard boolDisplay PUnit.unit (boolFiber PUnit.unit)]
  exact not_lt_of_ge (Nat.cast_le.2 (by decide : (3 : ℕ) ≤ 4))

private def truePoint : pointContext.{0} ⟶ constantDiscrete Bool :=
  (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0}).map
    ((Functor.const Degree : Type ⥤ SSet.{0}).map (↾fun (_ : PUnit) => true))

-- This context change misses the false vertex.
example : ¬ Function.Surjective (fun x : PUnit => (truePoint.app zeroDegree).app zeroDegree x) := by
  intro onto
  obtain ⟨x, hx⟩ := onto false
  change true = false at hx
  contradiction

private abbrev boolOverPair := (boolOver boolOverBool.total).display
private abbrev firstChange := pullbackDisplay boolOverBool truePoint
private abbrev secondChange := pullbackDisplay boolOverPair firstChange.original
private abbrev pairChange :=
  boolOverBool.sigmaBaseChange boolOverPair isRegular_aleph0 firstChange secondChange

-- Pull back a two-stage Boolean display over Bool along the true vertex.
example : IsPullback secondChange.original (secondChange.display.proj ≫ firstChange.display.proj)
    (boolOverPair.proj ≫ boolOverBool.proj) truePoint :=
  pairChange.cartesian

example : Cardinal.mk
    (Fiber pairChange.display.proj (m := zeroDegree) (n := zeroDegree) PUnit.unit) = 4 := by
  rw [Cardinal.mk_congr (fiberEquiv pairChange.cartesian PUnit.unit)]
  exact boolPairCard boolOverBool (m := zeroDegree) (n := zeroDegree) true
    (boolOverFiber (X := boolDisplay.total) true)

#print axioms SmallReedyDisplay.sigmaFiber
#print axioms SmallReedyDisplay.sigmaFiber_natural
#print axioms SmallReedyDisplay.sigma_small
#print axioms SmallReedyDisplay.sigma
#print axioms SmallReedyDisplay.sigmaBaseChange

namespace PairTerms

open RzkBridge.SmallReedyDisplay

-- Over the Boolean context take the variable and its diagonal section.
private def firstTerm : Over boolProjection boolProjection := ⟨𝟙 _, Category.id_comp _⟩

private def secondTerm : Over boolOverBool.proj firstTerm.val :=
  ⟨pullback.lift (𝟙 _) (𝟙 _) (by rfl), pullback.lift_fst _ _ _⟩

private def diagonal : Over boolPair.proj boolProjection := pair firstTerm secondTerm

example : sigmaSections boolProjection boolOverBool.proj boolProjection diagonal =
    ⟨firstTerm, secondTerm⟩ :=
  projections_pair firstTerm secondTerm

example : precompose diagonal truePoint =
    pair (precompose firstTerm truePoint) (precompose secondTerm truePoint) :=
  pair_precompose firstTerm secondTerm truePoint

-- The reindexed second component must lie over the chosen first point.
example : (precompose secondTerm truePoint).val ≫ boolOverBool.proj = truePoint := by
  rw [(precompose secondTerm truePoint).property]
  exact Category.comp_id _

example : (precompose secondTerm truePoint).val ≫ boolOverBool.proj ≠
    (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0}).map
      ((Functor.const Degree : Type ⥤ SSet.{0}).map (↾fun (_ : PUnit) => false)) := by
  rw [(precompose secondTerm truePoint).property]
  change truePoint ≫ 𝟙 _ ≠ _
  rw [Category.comp_id]
  intro h
  have bad := congrArg (fun f : pointContext.{0} ⟶ constantDiscrete Bool =>
    (f.app zeroDegree).app zeroDegree PUnit.unit) h
  change true = false at bad
  contradiction

end PairTerms
