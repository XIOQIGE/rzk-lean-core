import RzkBridge.C1ReedyLift
import RzkBridge.ReedyLifting
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

noncomputable section

private abbrev vertical : SSet.{0} ⥤ BisimplicialSet.{0} := Functor.const SimplexCategoryᵒᵖ
private abbrev hornMap := vertical.map (SSet.horn.{0} 1 0).ι
private abbrev colors := constantDiscrete Bool
private abbrev collapse := terminal.from colors

-- The vertical horn omits a vertex, and the display forgets a choice of color.
example : ¬ IsIso hornMap := by
  intro h
  let d := op ⦋0⦌
  let x := SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ (0 : Fin 2))
  have missing : x ∉ (SSet.horn.{0} 1 0).obj d :=
    (SSet.objEquiv_symm_δ_notMem_horn_iff 0 0).2 rfl
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective ((hornMap.app d).app d)).mp inferInstance).2 x
  exact missing (hy ▸ y.property)

example : ¬ Mono collapse := by
  intro h
  let color (b : Bool) : constantDiscrete PUnit ⟶ colors :=
    vertical.map (SSet.const b)
  have e : color false = color true := (cancel_mono collapse).mp (terminalIsTerminal.hom_ext _ _)
  exact Bool.false_ne_true (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit) e)

example : ∃ l : vertical.obj (Δ[1] : SSet.{0}) ⟶ colors,
    hornMap ≫ l = vertical.map (SSet.const true) ∧ l ≫ collapse = terminal.from _ := by
  have hi : RzkBridge.C1Guard.ColumnAnodyne hornMap := fun _ => SSet.anodyneExtensions.horn_ι 0
  have hq : IsReedyFibration collapse :=
    (RzkBridge.isReedyFibrant_iff_of_isTerminal collapse terminalIsTerminal).mp
      (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  let sq : CommSq (vertical.map (SSet.const true)) hornMap collapse (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨lift⟩ := ((RzkBridge.C1ReedyLift.lifting hi hq).sq_hasLift sq).exists_lift
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

#print axioms RzkBridge.C1ReedyLift.lifting
