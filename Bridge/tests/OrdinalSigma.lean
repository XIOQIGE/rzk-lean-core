import RzkBridge.OrdinalSigma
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

private def boolOver (X : BisimplicialSet.{0}) :
    CartesianDisplay boolDisplay (pointContextIsTerminal.from X) :=
  boolDisplay.baseChange (IsPullback.of_hasPullback (pointContextIsTerminal.from X) boolProjection).flip

private def boolCharts (X : BisimplicialSet.{0}) : OrdinalCharts ℵ₀ ℵ₀ (boolOver X).display.proj :=
  (boolOver X).display.ordinalCharts le_rfl

private def boolTable (X : BisimplicialSet.{0}) : RealizedTable ℵ₀ ℵ₀ X :=
  RealizedTable.ofCharts (boolOver X).display (boolCharts X)

private def boolTableFiber (X : BisimplicialSet.{0}) {m n : Degree} (x : (X.obj m).obj n) :
    Fiber (boolTable X).display.proj x ≃ Bool :=
  (fiberEquiv (boolCharts X).comparison_isPullback x).symm.trans
    ((fiberEquiv (boolOver X).cartesian x).trans (boolFiber _))

private abbrev first := boolTable (constantDiscrete Bool)
private abbrev second := boolTable first.display.total
private abbrev pair := first.sigma second isRegular_aleph0

private theorem boolTableSmallThree (X : BisimplicialSet.{0}) : (boolTable X).Small 3 := by
  intro m n x
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (boolTableFiber X x), Cardinal.mk_bool]
  exact Nat.cast_lt.2 (by decide : (2 : ℕ) < 3)

-- Both selected stages have two labels in every fiber over a bisimplex.
example : first.Small 3 ∧ second.Small 3 :=
  ⟨boolTableSmallThree _, boolTableSmallThree _⟩

private theorem pairSmall : pair.Small ℵ₀ :=
  first.sigma_small second isRegular_aleph0 isRegular_aleph0 first.display.small second.display.small

-- The actual selected display has four labels, as witnessed by its cartesian comparison.
private theorem pairFiberCard {m n : Degree} (b : ((constantDiscrete Bool).obj m).obj n) :
    Cardinal.mk (Fiber pair.display.proj b) = 4 := by
  let e : Fiber pair.display.proj b ≃ Bool × Bool :=
    (fiberEquiv (first.sigmaComparison_pullback second isRegular_aleph0) b).symm.trans
      ((SmallReedyDisplay.sigmaFiber first.display.proj second.display.proj b).trans
        ((Equiv.sigmaEquivProdOfEquiv (fun a => boolTableFiber first.display.total a.val)).trans
          (Equiv.prodCongr (boolTableFiber (constantDiscrete Bool) b) (Equiv.refl Bool))))
  rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_prod, Fintype.card_bool]
  rfl

example : ¬ pair.Small 3 := by
  intro h
  have h' := h (m := zeroDegree) (n := zeroDegree) true
  rw [Cardinal.lift_id, Cardinal.lift_id, pairFiberCard] at h'
  exact not_lt_of_ge (Nat.cast_le.2 (by decide : (3 : ℕ) ≤ 4)) h'

private def truePoint : pointContext.{0} ⟶ constantDiscrete Bool :=
  (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0}).map
    ((Functor.const Degree : Type ⥤ SSet.{0}).map (↾fun (_ : PUnit) => true))

example : ¬ Function.Surjective (fun x : PUnit => (truePoint.app zeroDegree).app zeroDegree x) := by
  intro onto
  obtain ⟨x, hx⟩ := onto false
  change true = false at hx
  contradiction

-- Substitution along the true vertex gives equality of the full selected tables.
example : pair.reindex truePoint = (first.reindex truePoint).sigma
    (second.reindex (first.property.regular.reindexMap truePoint)) isRegular_aleph0 :=
  first.sigma_reindex second isRegular_aleph0 truePoint

example : Cardinal.mk
    (Fiber (pair.reindex truePoint).display.proj (m := zeroDegree) (n := zeroDegree) PUnit.unit) = 4 := by
  calc
    _ = Cardinal.mk (Fiber pair.display.proj (m := zeroDegree) (n := zeroDegree) true) :=
      Cardinal.mk_congr (fiberEquiv (pair.display_reindex truePoint) PUnit.unit)
    _ = 4 := pairFiberCard true

-- Its level code decodes to the selected sum, including the action graphs.
example : ordinalDecode le_rfl (ordinalClassify pair pairSmall) = pair :=
  ordinalDecode_classify le_rfl pair pairSmall

#print axioms RealizedTable.sigma
#print axioms RealizedTable.sigmaComparison_pullback
#print axioms RealizedTable.sigma_small
#print axioms RealizedTable.sigma_reindex

-- The finite standard hierarchy also supplies a section, at a level
-- strictly below the ambient bound. Compare the names before decoding.
private abbrev tower := OrdinalHierarchy.standard.{0} 1
private abbrev atLevel (X : BisimplicialSet.{0}) :=
  RealizedTable.ofCharts (boolOver X).display
    ((boolOver X).display.ordinalCharts (tower.le 0))
private abbrev largeFirst := (atLevel (constantDiscrete Bool)).raiseBound (tower.le 0)
private abbrev largeSecond := (atLevel largeFirst.display.total).raiseBound (tower.le 0)
private theorem firstSmall : largeFirst.Small (tower.size 0) :=
  (atLevel (constantDiscrete Bool)).display.small
private theorem secondSmall : largeSecond.Small (tower.size 0) :=
  (atLevel largeFirst.display.total).display.small
private abbrev outerReg := OrdinalHierarchy.bound_regular.{0} 1
private abbrev innerReg := OrdinalHierarchy.bound_regular.{0} 0
private abbrev named := tower.sigmaName 0 largeFirst largeSecond outerReg innerReg firstSmall secondSmall

example : tower.decode 0 named = largeFirst.sigma largeSecond outerReg :=
  tower.decode_sigmaName 0 outerReg innerReg largeFirst largeSecond firstSmall secondSmall

example : tower.subst truePoint named =
    tower.sigmaName 0 (largeFirst.reindex truePoint)
      (largeSecond.reindex (largeFirst.property.regular.reindexMap truePoint))
      outerReg innerReg (firstSmall.reindex _) (secondSmall.reindex _) :=
  tower.subst_sigmaName 0 outerReg innerReg largeFirst largeSecond firstSmall secondSmall truePoint
