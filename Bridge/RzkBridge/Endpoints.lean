module

public import RzkBridge.BisimplicialPullback
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The vertical simplicial interval

The cylinder of a simplicial space is obtained by multiplying every
horizontal degree by the simplicial interval. Endpoints are indexed by
their vertices, so the coface omitting `0` gives the endpoint `1`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RzkBridge

universe u

/-- The simplicial interval, constant in the horizontal direction. -/
abbrev verticalInterval : BisimplicialSet.{u} :=
  (Functor.const Degree).obj (Δ[1] : SSet.{u})

/-- Inclusion at vertex `e` of the vertical interval. -/
noncomputable def verticalEndpoint (A : BisimplicialSet.{u}) (e : Fin 2) :
    A ⟶ A ⊗ verticalInterval :=
  { app m := lift (𝟙 (A.obj m)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e))
    naturality := by intros; rfl }

@[simp]
theorem verticalEndpoint_zero_app (A : BisimplicialSet.{u}) (m : Degree) :
    (verticalEndpoint A 0).app m = SSet.ι₀ := rfl

@[simp]
theorem verticalEndpoint_one_app (A : BisimplicialSet.{u}) (m : Degree) :
    (verticalEndpoint A 1).app m = SSet.ι₁ := rfl

@[reassoc (attr := simp)]
theorem verticalEndpoint_fst (A : BisimplicialSet.{u}) (e : Fin 2) :
    verticalEndpoint A e ≫ fst A verticalInterval = 𝟙 A := rfl

@[reassoc (attr := simp)]
theorem verticalEndpoint_whiskerRight {A B : BisimplicialSet.{u}} (f : A ⟶ B) (e : Fin 2) :
    verticalEndpoint A e ≫ (f ▷ verticalInterval) = f ≫ verticalEndpoint B e := rfl

end RzkBridge
