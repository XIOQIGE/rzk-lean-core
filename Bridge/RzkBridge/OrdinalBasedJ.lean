import RzkBridge.BasedClassifier
import RzkBridge.BasedPath

/-!
# Strictly stable based identity elimination

For the based form of the generic triple construction in §§3–4 of
directed-type-theory language.md (d36f28c4), the generic method extends
because the reflexive tuple lifts against every relative Reedy fibration.
Choose this extension once. All instances use its reindexings.
-/

open CategoryTheory LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge

universe u

variable {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    {Γ : BisimplicialSet.{u}} {A : RealizedTable μ μ Γ}
    (a : Section (ordinalSplit μ) A)

namespace BasedPath

theorem reflexive_mono : Mono (refl hμ a) :=
  mono_refl (base hμ a) (refl hμ a) (refl_base hμ a)

theorem base_trivial : IsReedyTrivialFibration (base hμ a) :=
  isReedyTrivialFibration_proj (base hμ a) a (pathEquiv hμ a) (pathEquiv_precompose hμ a)

/-- In particular the generic reflexive tuple is an acyclic monomorphism,
exhibited here by its left lifting property against all Reedy fibrations. -/
theorem reflexive_lifts {E X : BisimplicialSet.{u}} {p : E ⟶ X} (hp : IsReedyFibration p) :
    HasLiftingProperty (refl hμ a) p :=
  hasLiftingProperty_refl (base hμ a) (refl hμ a) (refl_base hμ a) a
    (pathEquiv hμ a) (pathEquiv_precompose hμ a) (pathEquiv_refl hμ a) hp

end BasedPath

/-- The external classifying presheaf with a single chosen generic solution. -/
noncomputable def ordinalGenericTriple : BasedJ.Triple.Universal hμ :=
  Classical.choice (BasedJ.Triple.existsUniversal hμ fun X =>
    BasedPath.reflexive_lifts hμ X.m.x.term X.m.B.display.reedy)

/-- Reindexing the chosen solution commutes with arbitrary base change. -/
noncomputable def ordinalBasedElimination : BasedElimination (ordinalIdentityTypes hμ) :=
  (ordinalGenericTriple hμ).eliminator

end RzkBridge
