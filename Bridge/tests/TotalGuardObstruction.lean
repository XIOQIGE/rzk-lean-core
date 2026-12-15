import RzkBridge.TotalGuardObstruction
import RzkBridge.LocalInterpretation

open CategoryTheory RzkCore RzkBridge Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.IntervalObstruction (L Γ A x y)
open RzkBridge.IntervalTelescope RzkBridge.TotalGuardObstruction

noncomputable section

private abbrev K := OrdinalHierarchy.standard.{0} 3
private abbrev P := ordinalComprehension (OrdinalHierarchy.bound.{0} 3)
private abbrev sx := older K
private abbrev sy := newest K

example : Derivable Verify.limits (.hasType Γ x (.restrict A .top x)) :=
  TotalGuardObstruction.first

example : Derivable Verify.limits (.hasType Γ y (.restrict A .top y)) :=
  TotalGuardObstruction.second

example :
    Nonempty (Section (ordinalSplit _) (restriction sx)) ∧
      Nonempty (Section (ordinalSplit _) (restriction sy)) :=
  ⟨⟨TotalGuardObstruction.introduced sx⟩, ⟨TotalGuardObstruction.introduced sy⟩⟩

example : restriction sx = restriction sy := restriction_eq sx sy

private def forgotten {s : Section (ordinalSplit _) (lookupTy K)}
    (z : Section (ordinalSplit _) (restriction s)) : Section (ordinalSplit _) (lookupTy K) :=
  P.mapSection ((lookupTy K).restrictionForget (prescription s) (prescription_reedy s)) z

private def atVertex (u v : Bool) (z : Section (ordinalSplit _) (lookupTy K)) : Bool :=
  let value := (P.reindex (assign K u v) z).transport (lookupTy_assign K u v)
  let color := value.val ≫ SelectedBool.read K 0 HorizontalEnds.H
  let vertex := (HorizontalEnds.ends.app zeroDegree).app zeroDegree false
  (color.app zeroDegree).app zeroDegree vertex

/-- A single section of the common selected table forgets to two different values. -/
example :
    let z := TotalGuardObstruction.introduced sx
    (atVertex false true (forgotten z),
      atVertex false true (forgotten (z.transport (restriction_eq sx sy)))) = (false, true) := by
  dsimp only
  simp only [forgotten, forget_section]
  simp only [atVertex, older_assign, newest_assign, SelectedBool.value_read]
  rfl

/-- With a common prescription, both forgetting maps recover the same ambient value. -/
example (u v : Bool) :
    let z := TotalGuardObstruction.introduced sx
    (atVertex u v (forgotten z),
      atVertex u v (forgotten (z.transport (restriction_eq sx sx)))) = (u, u) := by
  dsimp only
  simp only [forgotten, forget_section]
  simp only [atVertex, older_assign, SelectedBool.value_read]
  rfl

example (I : PartialInterpretation (Direct.ordinary _) L)
    (cmp : I.comprehension = P)
    (hc : I.interpCtx Γ = some (selectedContext K))
    (hx : I.interpType Γ (selectedContext K) Tx = some (restriction sx))
    (hy : I.interpType Γ (selectedContext K) Ty = some (restriction sy)) :
    ¬ (I.Valid (.hasType Γ x Tx) ∧ I.Valid (.hasType Γ y Ty)) :=
  incompatible K I cmp hc hx hy

private def localOps : Direct.LocalOps (selectedContext K) where
  ty
    | .restrict (.var 2) .top (.var 1) => some (restriction sx)
    | .restrict (.var 2) .top (.var 0) => some (restriction sy)
    | _ => none
  term _ _ := none
  hom _ _ _ := none

private def program : Direct.Program (OrdinalHierarchy.bound.{0} 3) := by
  classical
  exact fun ctx => if ctx = Γ then some ⟨selectedContext K, localOps⟩ else none

private abbrev interpretation := Direct.interpret L K program

/-- The obstruction applies to a concrete interpreter with both selected type reads. -/
private theorem concrete_obstruction :
    interpretation.comprehension = P ∧
    interpretation.interpCtx Γ = some (selectedContext K) ∧
    interpretation.interpType Γ (selectedContext K) Tx = some (restriction sx) ∧
    interpretation.interpType Γ (selectedContext K) Ty = some (restriction sy) ∧
    ¬ (interpretation.Valid (.hasType Γ x Tx) ∧ interpretation.Valid (.hasType Γ y Ty)) := by
  have selected : Direct.Selected L program Γ localOps :=
    ⟨by simp [program], IntervalObstruction.ctx, IntervalObstruction.depth K⟩
  have hc := (selected.ready (H := K)).1
  have hx := (selected.type (H := K) Tx).trans (show localOps.ty Tx = _ from rfl)
  have hy := (selected.type (H := K) Ty).trans (show localOps.ty Ty = _ from rfl)
  exact ⟨rfl, hc, hx, hy, incompatible K interpretation rfl hc hx hy⟩

#print axioms TotalGuardObstruction.first
#print axioms TotalGuardObstruction.second
#print axioms TotalGuardObstruction.prescription_reedy
#print axioms TotalGuardObstruction.restriction_eq
#print axioms TotalGuardObstruction.introduced
#print axioms TotalGuardObstruction.forget_section
#print axioms TotalGuardObstruction.section_unique
#print axioms TotalGuardObstruction.older_ne_newest
#print axioms TotalGuardObstruction.incompatible
#print axioms concrete_obstruction
