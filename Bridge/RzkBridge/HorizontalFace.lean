module

public import RzkBridge.BisimplicialPullback
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction

/-!
# Horizontal subobjects and vertical restrictions

In a pullback of a vertically discrete map, a lift of a vertical restriction
implies the existence of a lift of the original bisimplex.
-/

@[expose] public section

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

/-- Nonempty fibers over vertical restrictions imply nonempty fibers over the
original bisimplices. -/
def ReflectsVertical {S Γ : BisimplicialSet.{u}} (j : S ⟶ Γ) : Prop :=
  ∀ ⦃m n k : Degree⦄ (β : n ⟶ k) (y : (Γ.obj m).obj n),
    Nonempty (Fiber j ((Γ.obj m).map β y)) → Nonempty (Fiber j y)

/-- Vertical restriction acts as the identity on vertically discrete objects. -/
theorem ReflectsVertical.of_verticallyDiscrete {U K : SSet.{u}} (i : U ⟶ K) :
    ReflectsVertical (verticallyDiscrete.map i) := by
  intro m n k β y hy
  exact hy

/-- Reflection of vertical restrictions is preserved by pullback. -/
theorem ReflectsVertical.of_isPullback {S Γ T B : BisimplicialSet.{u}}
    {a : S ⟶ T} {j : S ⟶ Γ} {f : T ⟶ B} {b : Γ ⟶ B}
    (hf : ReflectsVertical f) (h : IsPullback a j f b) : ReflectsVertical j := by
  intro m n k β y hy
  have hnatural : (b.app m).app k ((Γ.obj m).map β y) =
      (B.obj m).map β ((b.app m).app n y) :=
    types_congr_hom ((b.app m).naturality β) y
  have hy' := hy.map (fiberEquiv h ((Γ.obj m).map β y))
  rw [hnatural] at hy'
  exact (hf β ((b.app m).app n y) hy').map (fiberEquiv h y).symm

/-- A pullback of a vertically discrete map reflects vertical restrictions. -/
theorem ReflectsVertical.horizontal {S Γ : BisimplicialSet.{u}} {U K : SSet.{u}}
    {j : S ⟶ Γ} {i : U ⟶ K} {a : S ⟶ verticallyDiscrete.obj U}
    {b : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback a j (verticallyDiscrete.map i) b) : ReflectsVertical j :=
  (ReflectsVertical.of_verticallyDiscrete i).of_isPullback h

/-- A pullback of a vertically discrete monomorphism is a monomorphism. -/
theorem mono_horizontal {S Γ : BisimplicialSet.{u}} {U K : SSet.{u}}
    {j : S ⟶ Γ} {i : U ⟶ K} [Mono i] {a : S ⟶ verticallyDiscrete.obj U}
    {b : Γ ⟶ verticallyDiscrete.obj K}
    (h : IsPullback a j (verticallyDiscrete.map i) b) : Mono j :=
  h.mono_snd_of_mono (preserves_mono_of_preservesLimit verticallyDiscrete i)

end RzkBridge
