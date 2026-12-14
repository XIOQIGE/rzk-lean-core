import RzkBridge.BoundaryCover
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

/-!
# The horizontal edge and its endpoints

The two vertices form a disjoint union of point contexts. Naturality at
both faces of the identity edge forces any Boolean coloring of the edge
to have the same value at the two vertices.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge.HorizontalEnds

abbrev H : BisimplicialSet.{0} := verticallyDiscrete.obj (Δ[1] : SSet.{0})
abbrev Bit : BisimplicialSet.{0} := constantDiscrete Bool
abbrev Pt : BisimplicialSet.{0} := pointContext.{0}
abbrev EmptyContext : BisimplicialSet.{0} := constantDiscrete Empty

private abbrev constantSets : Type ⥤ SSet.{0} := Functor.const Degree
private abbrev discrete : Type ⥤ BisimplicialSet.{0} := constantSets ⋙ Functor.const Degree

/-- Include the constant simplex at each of the two horizontal vertices. -/
def inclusion : constantSets.obj Bool ⟶ (Δ[1] : SSet.{0}) where
  app m := ↾fun (b : Bool) => SSet.stdSimplex.const 1 (if b then 1 else 0) m
  naturality := by intros; rfl

/-- The inclusion of the horizontal endpoints as a bisimplicial map. -/
def ends : Bit ⟶ H := verticallyDiscrete.map inclusion

@[simp]
theorem ends_apply (m n : Degree) (b : Bool) :
    (ends.app m).app n b = SSet.stdSimplex.const 1 (if b then 1 else 0) m := rfl

instance instMonoInclusion : Mono inclusion := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m => (mono_iff_injective _).2 ?_
  intro a b h
  change Bool at a b
  have e : (if a then 1 else 0 : Fin 2) = (if b then 1 else 0) :=
    congrArg (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom 0) h
  cases a <;> cases b
  · rfl
  · exact ((by decide : (0 : Fin 2) ≠ 1) e).elim
  · exact ((by decide : (1 : Fin 2) ≠ 0) e).elim
  · rfl

instance instMonoEnds : Mono ends := preserves_mono_of_preservesLimit verticallyDiscrete inclusion

theorem reflectsVertical : ReflectsVertical ends := ReflectsVertical.of_verticallyDiscrete inclusion

/-- Present the endpoint inclusion as a horizontal pullback over the identity. -/
theorem horizontalSquare : IsPullback (𝟙 Bit) ends (verticallyDiscrete.map inclusion) (𝟙 H) :=
  IsPullback.of_horiz_isIso ⟨by simp [ends]⟩

private def leftPoint : PUnit ⟶ Bool := ↾fun _ => false
private def rightPoint : PUnit ⟶ Bool := ↾fun _ => true
private def emptyPoint : Empty ⟶ PUnit := ↾Empty.elim

/-- Pick the vertex zero of the horizontal edge. -/
def left : Pt ⟶ Bit := discrete.map leftPoint

/-- Pick the vertex one of the horizontal edge. -/
def right : Pt ⟶ Bit := discrete.map rightPoint

/-- The two endpoint pieces have empty intersection. -/
def overlap : EmptyContext ⟶ Pt := discrete.map emptyPoint

@[simp]
theorem left_apply (m n : Degree) (x : PUnit) : (left.app m).app n x = false := rfl

@[simp]
theorem right_apply (m n : Degree) (x : PUnit) : (right.app m).app n x = true := rfl

private instance : Mono leftPoint := (mono_iff_injective _).2 fun _ _ _ => Subsingleton.elim _ _
private instance : Mono rightPoint := (mono_iff_injective _).2 fun _ _ _ => Subsingleton.elim _ _

instance instMonoLeft : Mono left := by unfold left; infer_instance
instance instMonoRight : Mono right := by unfold right; infer_instance

/-- The empty intersection is the actual pullback of the endpoint inclusions. -/
theorem meet : IsPullback overlap overlap left right := by
  have square : IsPullback emptyPoint emptyPoint leftPoint rightPoint := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    exact ⟨by ext x; exact x.elim, fun a _ _ => a.elim,
      fun _ _ h => (Bool.false_ne_true h).elim⟩
  exact square.map discrete

/-- Every Boolean cell is on one of the two endpoint pieces. -/
theorem cover : Covers left right := by
  intro m n x
  change Bool at x
  cases x
  · exact Or.inl ⟨⟨PUnit.unit, rfl⟩⟩
  · exact Or.inr ⟨⟨PUnit.unit, rfl⟩⟩

theorem left_ne_right : left ≠ right := by
  intro eq
  exact Bool.false_ne_true (congrArg (fun f : Pt ⟶ Bit => (f.app zeroDegree).app zeroDegree PUnit.unit) eq)

theorem vertices_ne : left ≫ ends ≠ right ≫ ends := by
  intro eq
  exact left_ne_right ((cancel_mono ends).1 eq)

private abbrev oneDegree : Degree := op ⦋1⦌
private def edge : (H.obj oneDegree).obj zeroDegree := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private theorem restrict_edge_left :
    (H.map (SimplexCategory.δ (1 : Fin 2)).op).app zeroDegree edge =
      (ends.app zeroDegree).app zeroDegree false := by
  change ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op) edge =
    SSet.stdSimplex.const 1 0 zeroDegree
  apply SSet.stdSimplex.obj₀Equiv.injective
  rfl

private theorem restrict_edge_right :
    (H.map (SimplexCategory.δ (0 : Fin 2)).op).app zeroDegree edge =
      (ends.app zeroDegree).app zeroDegree true := by
  change ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op) edge =
    SSet.stdSimplex.const 1 1 zeroDegree
  apply SSet.stdSimplex.obj₀Equiv.injective
  rfl

private theorem point_value (f : Pt ⟶ Bit) (m n : Degree) :
    (f.app m).app n PUnit.unit = (f.app zeroDegree).app zeroDegree PUnit.unit := by
  have horizontal := types_congr_hom
    (NatTrans.congr_app (f.naturality (SimplexCategory.isTerminalZero.from m.unop).op) n) PUnit.unit
  have vertical := types_congr_hom
    ((f.app zeroDegree).naturality (SimplexCategory.isTerminalZero.from n.unop).op) PUnit.unit
  exact horizontal.trans vertical

/-- A Boolean coloring of the edge has equal values at its two endpoints. -/
theorem endpoints (f : H ⟶ Bit) : (left ≫ ends) ≫ f = (right ≫ ends) ≫ f := by
  have natural (i : Fin 2) :
      (f.app zeroDegree).app zeroDegree ((H.map (SimplexCategory.δ i).op).app zeroDegree edge) =
        (f.app oneDegree).app zeroDegree edge :=
    types_congr_hom (NatTrans.congr_app (f.naturality (SimplexCategory.δ i).op) zeroDegree) edge
  have a := natural 1
  have b := natural 0
  rw [restrict_edge_left] at a
  rw [restrict_edge_right] at b
  have vertices : (((left ≫ ends) ≫ f).app zeroDegree).app zeroDegree PUnit.unit =
      (((right ≫ ends) ≫ f).app zeroDegree).app zeroDegree PUnit.unit := a.trans b.symm
  ext m n x
  change PUnit at x
  cases x
  exact (point_value ((left ≫ ends) ≫ f) m n).trans (vertices.trans
    (point_value ((right ≫ ends) ≫ f) m n).symm)

end RzkBridge.HorizontalEnds
