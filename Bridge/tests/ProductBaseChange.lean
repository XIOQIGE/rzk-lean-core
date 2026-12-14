import RzkBridge.ProductBaseChange
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open RzkBridge.SmallReedyDisplay
open scoped Simplicial

noncomputable section

namespace HorizontalFace

open DependentProduct

private abbrev K : SSet.{0} := Δ[1]
private abbrev U : SSet.{0} := Δ[0]
private abbrev Γ : BisimplicialSet.{0} := verticallyDiscrete.obj K
private abbrev S : BisimplicialSet.{0} := verticallyDiscrete.obj U
private abbrev B := constantDiscrete Bool

private abbrev face : U ⟶ K := SSet.stdSimplex.δ (0 : Fin 2)
private abbrev σ : S ⟶ Γ := verticallyDiscrete.map face

private abbrev E := Γ ⨯ B
private abbrev E' := S ⨯ B
private abbrev F := E ⨯ B
private abbrev F' := E' ⨯ B

private abbrev p : E ⟶ Γ := prod.fst
private abbrev p' : E' ⟶ S := prod.fst
private abbrev q : F ⟶ E := prod.fst
private abbrev q' : F' ⟶ E' := prod.fst
private abbrev e : E' ⟶ E := prod.map σ (𝟙 B)
private abbrev f : F' ⟶ F := prod.map e (𝟙 B)

private theorem hp : IsPullback e p' p σ := (IsPullback.of_prod_fst_with_id σ B).flip
private theorem hq : IsPullback f q' q e := (IsPullback.of_prod_fst_with_id e B).flip

private def label (b : Bool) : S ⟶ B := homOfMapCell (fun _ => b) (fun _ _ _ => rfl)

private theorem labelsDiffer : label false ≠ label true := by
  intro h
  let z := SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 1)
  have eq := congrArg (fun (m : S ⟶ B) => (m.app (op ⦋0⦌)).app (op ⦋0⦌) z) h
  exact Bool.false_ne_true eq

private def selected (b : Bool) : S ⟶ E' := prod.lift (𝟙 S) (label b)

private theorem pNotMono : ¬ Mono p := by
  intro h
  have eq : (selected false ≫ e) ≫ p = (selected true ≫ e) ≫ p := by
    simp [selected, p]
  have h' := (cancel_mono p).mp eq
  apply labelsDiffer
  simpa [selected] using congrArg (· ≫ (prod.snd : E ⟶ B)) h'

private def newGraph (b : Bool) : S ⟶ pullback (𝟙 S) p' :=
  pullback.lift (𝟙 S) (selected b) (by simp [selected, p'])

private def oldGraph (b : Bool) : S ⟶ pullback (𝟙 S ≫ σ) p :=
  pullback.lift (𝟙 S) (selected b ≫ e) (by simp [selected, p])

-- The chosen value in the dependent family is the label of its index.
private def overFace : Over q' (pullback.snd (𝟙 S) p') :=
  ⟨prod.lift (pullback.snd (𝟙 S) p') (pullback.snd (𝟙 S) p' ≫ prod.snd), by simp⟩

private def term : Over (DependentProduct.proj p' q') (𝟙 S) :=
  DependentProduct.abstractLift p' q' (𝟙 S) overFace

private theorem graphLabel (b : Bool) : newGraph b ≫ overFace.val ≫ prod.snd = label b := by
  simp [newGraph, overFace, selected]

private theorem graphChange (b : Bool) :
    newGraph b ≫ (indexSquare hp (𝟙 S)).isoPullback.hom = oldGraph b := by
  apply pullback.hom_ext
  · rw [Category.assoc, (indexSquare hp (𝟙 S)).isoPullback_hom_fst]
    simp [newGraph, oldGraph]
  · rw [Category.assoc, (indexSquare hp (𝟙 S)).isoPullback_hom_snd]
    simp [newGraph, oldGraph]

private theorem comparedLabel (b : Bool) :
    oldGraph b ≫
      (applyLift p q (𝟙 S ≫ σ) (compareTerm hp hq (𝟙 S) term)).val ≫ prod.snd =
      label b := by
  rw [apply_compare]
  unfold term
  rw [apply_abstract]
  change oldGraph b ≫ ((indexSquare hp (𝟙 S)).isoPullback.inv ≫ overFace.val ≫ f) ≫
    prod.snd = label b
  rw [← graphChange, Category.assoc, ← Category.assoc (indexSquare hp (𝟙 S)).isoPullback.hom,
    Iso.hom_inv_id_assoc]
  simpa only [Category.assoc, prod.map_snd, Category.comp_id] using graphLabel b

-- The comparison over a vertex of Δ[1] retains the value at each of the two indices.
example : ¬ Mono p ∧ Mono σ ∧
    IsPullback (pullMap hp hq) (proj p' q') (proj p q) σ ∧
    ∀ b, oldGraph b ≫
      (applyLift p q (𝟙 S ≫ σ) (compareTerm hp hq (𝟙 S) term)).val ≫ prod.snd =
      label b :=
  ⟨pNotMono, preserves_mono_of_preservesLimit verticallyDiscrete face,
    pull_cartesian hp hq, comparedLabel⟩

end HorizontalFace

namespace CommutativeFamily

open DependentProduct

private abbrev One := constantDiscrete PUnit
private abbrev Zero := constantDiscrete Empty

private def empty : Zero ⟶ One :=
  homOfMapCell (fun z => z.elim) (fun _ _ z => z.elim)

private abbrev idx : One ⟶ One := 𝟙 One
private abbrev unitFamily : One ⟶ One := 𝟙 One

private theorem indexCart : IsPullback (𝟙 One) idx idx (𝟙 One) :=
  IsPullback.id_horiz idx

private theorem familyComm : CommSq empty empty unitFamily (𝟙 One) := ⟨by simp⟩

private theorem noMapToEmpty (g : One ⟶ Zero) : False :=
  ((g.app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit : Empty).elim

private theorem familyNotCart : ¬ IsPullback empty empty unitFamily (𝟙 One) := by
  intro h
  exact noMapToEmpty (h.lift (𝟙 One) (𝟙 One) (by simp))

private theorem noEmptyProductSection (t : Over (proj idx empty) (𝟙 One)) : False := by
  let s := applyLift idx empty (𝟙 One) t
  exact noMapToEmpty (pullback.lift (𝟙 One) (𝟙 One) (by rfl) ≫ s.val)

private def unitSection {T : BisimplicialSet.{0}} (τ : T ⟶ One) :
    Over (proj idx unitFamily) τ :=
  abstractLift idx unitFamily τ ⟨pullback.snd τ idx, by simp [unitFamily]⟩

private theorem noCartesianComparison (d : total idx empty ⟶ total idx unitFamily) :
    ¬ IsPullback d (proj idx empty) (proj idx unitFamily) (𝟙 One) := by
  intro h
  let t := unitSection (𝟙 One)
  exact noEmptyProductSection
    ⟨h.lift t.val (𝟙 One) t.property, h.lift_snd _ _ _⟩

-- The comparison exists over the identity index square but cannot be cartesian.
example : IsPullback (𝟙 One) idx idx (𝟙 One) ∧
    CommSq empty empty unitFamily (𝟙 One) ∧
    ¬ IsPullback empty empty unitFamily (𝟙 One) ∧
    ∃ d : total idx empty ⟶ total idx unitFamily,
      CommSq d (proj idx empty) (proj idx unitFamily) (𝟙 One) ∧
      ¬ IsPullback d (proj idx empty) (proj idx unitFamily) (𝟙 One) := by
  let t := unitSection (proj idx empty)
  exact ⟨indexCart, familyComm, familyNotCart,
    t.val, ⟨t.property.trans (Category.comp_id _).symm⟩, noCartesianComparison t.val⟩

end CommutativeFamily
