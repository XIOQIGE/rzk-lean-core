import RzkBridge.C1MarkedTest
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

/-!
Regression for the free componentwise marks in Phase III, split-guards §4.
The parameter is a vertically discrete horizontal interval over a point.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open RzkBridge.C1MarkedTest
open scoped Simplicial

noncomputable section

private abbrev T := pointContext.{0}
private abbrev interval := (Δ[1] : SSet.{0})
private abbrev N := verticallyDiscrete.obj interval
private abbrev zero := op ⦋0⦌
private abbrev one := op ⦋1⦌
private abbrev edge : (N.obj one).obj zero := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private abbrev f : N ⟶ T := pointContextIsTerminal.from N
private theorem target : IsPullback f (𝟙 N) (𝟙 T) f := IsPullback.of_id_snd

-- A vertical path in this column leaves its horizontal simplex unchanged.
private def readComponent : SSet.π₀ (N.obj one) → interval.obj one :=
  SSet.π₀.lift id (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)

private theorem edge_not_identity (v : (N.obj zero).obj zero) :
    ((N.map (SimplexCategory.σ (0 : Fin 1)).op).app zero) v ≠ edge := by
  intro h
  change interval.obj zero at v
  have h₀ := congrArg (fun a : interval.obj one => a (0 : Fin 2)) h
  have h₁ := congrArg (fun a : interval.obj one => a (1 : Fin 2)) h
  change v (0 : Fin 1) = (0 : Fin 2) at h₀
  change v (0 : Fin 1) = (1 : Fin 2) at h₁
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

private theorem unmarkedEdge : SSet.π₀.mk (X := N.obj one) edge ∉
    Set.range (SSet.mapπ₀ (N.map (SimplexCategory.σ (0 : Fin 1)).op)) := by
  rintro ⟨c, hc⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact edge_not_identity v (congrArg readComponent hc)

private abbrev endpoint : T ⟶ N where
  app m := { app _ := ↾fun _ => SSet.stdSimplex.const 1 (0 : Fin 2) m }
  naturality := by
    intro a b g
    ext d x
    rfl

private theorem constantValue (e : (N.obj one).obj zero) :
    ((f ≫ endpoint).app one).app zero e =
      (N.map (SimplexCategory.σ (0 : Fin 1)).op).app zero
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  rfl

private abbrev mx := Marks.identities T
private abbrev my := Marks.identities N

private def movingTest : TestDomain .moving (𝟙 T) f mx where
  parameter := edge
  domain := PUnit.unit
  marked := ⟨SSet.π₀.mk (X := T.obj zero) PUnit.unit, rfl⟩
  compatible := rfl

-- The image of the genuine edge is also the image of the initial identity.
private theorem edge_collapses_to_identity : (edgeMap f).app zero edge =
    (edgeMap f).app zero ((degeneracy N).app zero (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := rfl

private theorem fixedPasses : Passes .fixed mx target my (𝟙 N) := by
  intro v
  simp only [edgeMap, NatTrans.id_app, SSet.mapπ₀_id_apply]
  have he : v.edge target = (degeneracy N).app zero v.parameter := v.edge_snd target
  rw [he]
  exact ⟨SSet.π₀.mk v.parameter, SSet.mapπ₀_mk _ _⟩

private theorem movingFails : ¬ Passes .moving mx target my (𝟙 N) := by
  intro h
  have hm := h movingTest
  simp only [edgeMap, NatTrans.id_app, SSet.mapπ₀_id_apply] at hm
  have he : movingTest.edge target = edge := movingTest.edge_snd target
  rw [he] at hm
  exact unmarkedEdge hm

private theorem fullPasses : Passes .moving mx target (Marks.full N) (𝟙 N) :=
  passes_full .moving mx target (𝟙 N)

private theorem constantPasses (mode : Mode) : Passes mode mx target my (f ≫ endpoint) := by
  intro v
  rw [SSet.mapπ₀_mk, constantValue]
  exact ⟨SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)), SSet.mapπ₀_mk _ _⟩

private theorem endpointSquare : IsPullback (𝟙 T) endpoint endpoint (𝟙 N) := IsPullback.of_id_fst

-- The old parameter is the initial vertex. Its moving tests only see
-- horizontal identities of the new parameter, even after inclusion.
private theorem oldComponentIsIdentity (mode : Mode)
    {c : SSet.π₀ (N.obj one)} (hc : c ∈ oldComponents (mode := mode) (MX := mx) target endpointSquare) :
    c ∈ identityComponents N := by
  obtain ⟨v, rfl⟩ := hc
  let v₀ : (N.obj zero).obj zero := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  refine ⟨SSet.π₀.mk v₀, ?_⟩
  change SSet.mapπ₀ (degeneracy N) (SSet.π₀.mk v₀) =
    SSet.mapπ₀ (edgeMap endpoint) (SSet.π₀.mk (v.edge (endpointSquare.flip.paste_horiz target)))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  rfl

private theorem fixedCovered : Covered target endpointSquare .fixed mx := by
  apply (passes_least_iff target endpointSquare).1
  exact fun v => Or.inl (fixedPasses v)

private theorem movingUncovered : ¬ Covered target endpointSquare .moving mx := by
  intro h
  apply movingFails
  intro v
  have hm := (passes_least_iff target endpointSquare).2 h v
  simp only [edgeMap, NatTrans.id_app, SSet.mapπ₀_id_apply] at hm ⊢
  exact hm.elim id (oldComponentIsIdentity .moving)
