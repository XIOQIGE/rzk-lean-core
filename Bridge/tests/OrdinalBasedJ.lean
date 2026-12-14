import RzkBridge.OrdinalBasedJ
import RzkBridge.VerticalEdgeColors

open CategoryTheory MonoidalCategory Semantics
open CartesianMonoidalCategory (fst)
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.BasedJTests

noncomputable section

variable {μ : Cardinal.{0}} (hμ : μ.IsInaccessible)

private abbrev Pt := pointContext.{0}
private abbrev weaken := fst Pt verticalInterval
private abbrev D := ordinalIdentityTypes hμ
private abbrev P (μ : Cardinal.{0}) := ordinalComprehension μ

/-- For every motive and supplied method, check both reflexivity and
substitution of elimination on the same nonconstant loop. -/
theorem loop_elimination :
    ∃ (A : RealizedTable μ μ Pt) (a : Section (ordinalSplit μ) A)
        (p : Section (ordinalSplit μ) ((D hμ).form a a)),
      p ≠ (D hμ).refl a ∧
      Nonempty (Section (ordinalSplit μ)
        (((D hμ).pathBinder a).reindex ((D hμ).pathBinder a).display.proj |>.reindex
          ((D hμ).pathTuple a a ((D hμ).refl a)))) ∧
      ∀ (B : RealizedTable μ μ ((D hμ).PathContext a))
        (d : Section (ordinalSplit μ) (B.reindex ((D hμ).pathTuple a a ((D hμ).refl a)))),
      (ordinalBasedElimination hμ).apply a B d a ((D hμ).refl a) = d ∧
      ((P μ).reindex weaken ((ordinalBasedElimination hμ).apply a B d a p)).transport
        (Comprehension.typeAlongSquare ((D hμ).tuple_reindex weaken a a p) B) =
      (ordinalBasedElimination hμ).apply ((P μ).reindex weaken a) (B.reindex ((D hμ).pathMap weaken a))
        (((P μ).reindex weaken d).transport
          (Comprehension.typeAlongSquare ((D hμ).reflexiveTuple_reindex weaken a) B))
        ((P μ).reindex weaken a)
        (((P μ).reindex weaken p).transport ((D hμ).form_reindex weaken a a)) := by
  obtain ⟨A, a, p, ne⟩ := VerticalControl.nonreflexive hμ
  refine ⟨A, a, p, ne, ?_, fun B d =>
    ⟨(ordinalBasedElimination hμ).beta a B d,
      (ordinalBasedElimination hμ).apply_reindex weaken a B d a p⟩⟩
  exact ⟨(P μ).reindex ((D hμ).pathTuple a a ((D hμ).refl a))
    ((P μ).generic ((D hμ).pathBinder a))⟩

/-- The first endpoint of the ordinary rule is the generic variable
in the extended context. Pull it and the whole method back along the
lift of an arbitrary substitution. -/
example {Γ Δ : BisimplicialSet.{0}} (σ : Δ ⟶ Γ) (A : RealizedTable μ μ Γ)
    (B : RealizedTable μ μ ((D hμ).PathContext ((P μ).generic A)))
    (d : Section (ordinalSplit μ) (B.reindex ((D hμ).pathTuple
      ((P μ).generic A) ((P μ).generic A) ((D hμ).refl ((P μ).generic A))))) :
    let a := (P μ).generic A
    let s := (P μ).square σ A
    let J := ordinalBasedElimination hμ
    ((P μ).reindex s.map a).transport (Comprehension.typeAlongSquare s.commutes A) =
      (P μ).generic (A.reindex σ) ∧
    (P μ).reindex ((D hμ).pathMap s.map a) (J.extend a B d) =
      J.extend ((P μ).reindex s.map a) (B.reindex ((D hμ).pathMap s.map a))
        (((P μ).reindex s.map d).transport
          (Comprehension.typeAlongSquare ((D hμ).reflexiveTuple_reindex s.map a) B)) :=
  ⟨(P μ).generic_square σ A, (ordinalBasedElimination hμ).extension_reindex _ _ _ _⟩

/-- Restriction of a classifying map retains all three pieces of data. -/
example {Γ Δ : BisimplicialSet.{0}} (σ : Δ ⟶ Γ) (X : BasedJ.Triple hμ Γ) :
    (ordinalGenericTriple hμ).classify (X.pull σ) =
      σ ≫ (ordinalGenericTriple hμ).classify X := by
  let V := ordinalGenericTriple hμ
  exact (V.unique _ _ (V.gen.comp X _ _ σ (V.along X) (X.along_pull σ))).symm

end
end RzkBridge.BasedJTests
