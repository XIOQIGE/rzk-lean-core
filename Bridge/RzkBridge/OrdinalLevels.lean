import RzkBridge.OrdinalHierarchy
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

/-!
# Separating the universe levels over a nonempty base

All initial segments below a level give distinct codes on each test.
Their cardinality separates the level from every lower classifier.
-/

open CategoryTheory Limits Cardinal
open LeanFormalizations.CompleteSegalSpaces
open scoped Ordinal

namespace RzkBridge.OrdinalHierarchy

universe u

noncomputable section

private def pointFiber {X : BisimplicialSet.{u}} {m n : Degree}
    (x : (pointContext.{u}.obj m).obj n) :
    Fiber (pointContextIsTerminal.from X) x ≃ (X.obj m).obj n := by
  have : Subsingleton ((pointContext.{u}.obj m).obj n) := by
    change Subsingleton PUnit
    infer_instance
  exact ⟨Subtype.val, fun y => ⟨y, Subsingleton.elim _ _⟩,
    fun _ => Subtype.ext rfl, fun _ => rfl⟩

private def cutDisplay {κ μ : Cardinal.{u}} (cut : μ.ord.ToType)
    (small : Ordinal.typein (α := μ.ord.ToType) (· < ·) cut < κ.ord) :
    SmallReedyDisplay pointContext.{u} κ where
  total := constantDiscrete (Set.Iio cut)
  proj := pointContextIsTerminal.from _
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete (Set.Iio cut)).1.1
  small x := by
    rw [Cardinal.lift_id, Cardinal.lift_id, mk_congr (pointFiber x)]
    change #(Set.Iio cut) < κ
    exact Cardinal.lt_ord.mp small

private def cutCharts {κ μ : Cardinal.{u}} (cut : μ.ord.ToType)
    (small : Ordinal.typein (α := μ.ord.ToType) (· < ·) cut < κ.ord) :
    OrdinalCharts κ μ (cutDisplay cut small).proj where
  chart x :=
    ({ cut := cut
       small := small
       label := ⟨Subtype.val, Subtype.val_injective⟩
       range_eq := Subtype.range_coe } : OrdinalChart κ μ (Set.Iio cut)).comap (pointFiber x)

private def ambientCut {κ μ : Cardinal.{u}} (le : κ ≤ μ) (a : κ.ord.ToType) : μ.ord.ToType :=
  Ordinal.enum (α := μ.ord.ToType) (· < ·)
    ⟨Ordinal.typein (α := κ.ord.ToType) (· < ·) a, by
      rw [Ordinal.type_toType]
      exact (Ordinal.typein_lt_self a).trans_le (Cardinal.ord_le_ord.mpr le)⟩

private theorem ambientCut_small {κ μ : Cardinal.{u}} (le : κ ≤ μ) (a : κ.ord.ToType) :
    Ordinal.typein (α := μ.ord.ToType) (· < ·) (ambientCut le a) < κ.ord := by
  have h := Ordinal.typein_enum (α := μ.ord.ToType) (· < ·)
    (o := Ordinal.typein (α := κ.ord.ToType) (· < ·) a)
    (by
      rw [Ordinal.type_toType]
      exact (Ordinal.typein_lt_self a).trans_le (Cardinal.ord_le_ord.mpr le))
  exact h.trans_lt (Ordinal.typein_lt_self a)

private theorem ambientCut_injective {κ μ : Cardinal.{u}} (le : κ ≤ μ) :
    Function.Injective (ambientCut le) := by
  intro a b h
  apply Ordinal.typein_injective (α := κ.ord.ToType) (· < ·)
  exact congrArg Subtype.val ((Ordinal.enum (α := μ.ord.ToType) (· < ·)).injective h)

private def cutCode {κ μ : Cardinal.{u}} (le : κ ≤ μ) (m n : Degree) (a : κ.ord.ToType) :
    ((ordinalCodes κ μ).obj m).obj n :=
  let cut := ambientCut le a
  let small := ambientCut_small le a
  (RealizedTable.ofCharts (cutDisplay cut small) (cutCharts cut small)).reindex
    (pointContextIsTerminal.from (bisimplex m.unop.len n.unop.len))

private theorem le_mk_ordinalCodes {κ μ : Cardinal.{u}} (le : κ ≤ μ) (m n : Degree) :
    κ ≤ #(((ordinalCodes κ μ).obj m).obj n) := by
  calc
    κ = #κ.ord.ToType := by rw [Cardinal.mk_toType, Cardinal.card_ord]
    _ ≤ _ := mk_le_of_injective fun {a b} (h : cutCode le m n a = cutCode le m n b) =>
      ambientCut_injective le (congrArg
        (fun T : RealizedTable κ μ (bisimplex m.unop.len n.unop.len) =>
          T.val.cut (bisimplexId m.unop.len n.unop.len)) h)

variable {μ : Cardinal.{u}} {height : ℕ} (H : OrdinalHierarchy μ height)
  {B : BisimplicialSet.{u}} {i j : Fin height}

private theorem mk_familyFiber {m n : Degree} (x : (B.obj m).obj n) (i : Fin height) :
    #(Fiber ((H.family i).U B).display.proj x) = #(((ordinalCodes (H.size i) μ).obj m).obj n) :=
  mk_congr ((fiberEquiv ((H.family i).cartesian B) x).trans (pointFiber _))

private theorem level_not_lt {m n : Degree} (x : (B.obj m).obj n)
    (e : (H.family i).U B = (H.family j).U B) : ¬ i < j := by
  intro lt
  have eqCard : #(((ordinalCodes (H.size i) μ).obj m).obj n) =
      #(((ordinalCodes (H.size j) μ).obj m).obj n) := by
    rw [← H.mk_familyFiber x i, ← H.mk_familyFiber x j, e]
  have bound := (H.gap lt).trans_le (le_mk_ordinalCodes (H.le j) m n)
  rw [← eqCard] at bound
  exact bound.not_ge (mk_ordinalCodes_le (H.infinite i) m n)

/-- A bisimplex of the context distinguishes the selected universe levels. -/
theorem level_eq {m n : Degree} (x : (B.obj m).obj n)
    (e : (H.family i).U B = (H.family j).U B) : i = j :=
  le_antisymm (le_of_not_gt (H.level_not_lt x e.symm)) (le_of_not_gt (H.level_not_lt x e))

end

end RzkBridge.OrdinalHierarchy
