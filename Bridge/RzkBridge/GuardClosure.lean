import RzkBridge.BoundaryBaseChange
import RzkBridge.BoundaryCover

/-!
# Closure of vertical-reflecting guards

Vertical reflection is preserved by composition of subobjects, covered
unions and pullback intersections. It gives a sufficient Reedy formation
rule for prescribed values on such a union in every pullback context.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge

universe u

variable {W A B U Γ Δ E E' U' : BisimplicialSet.{u}}

namespace ReflectsVertical

/-- A lift to the intermediate subobject is unique, so reflection in each
stage produces a lift to the composite. -/
theorem comp {f : A ⟶ B} {g : B ⟶ Γ} [Mono g]
    (hf : ReflectsVertical f) (hg : ReflectsVertical g) : ReflectsVertical (f ≫ g) := by
  intro m n k β y h
  obtain ⟨⟨x, hx⟩⟩ := h
  have hx' : (g.app m).app k ((f.app m).app k x) = (Γ.obj m).map β y := hx
  obtain ⟨⟨z, hz⟩⟩ := hg β y ⟨⟨(f.app m).app k x, hx'⟩⟩
  have natural : (g.app m).app k ((B.obj m).map β z) =
      (Γ.obj m).map β ((g.app m).app n z) :=
    types_congr_hom ((g.app m).naturality β) z
  have hmatch : (f.app m).app k x = (B.obj m).map β z := by
    apply injective_of_mono ((g.app m).app k)
    rw [hx', natural, hz]
  obtain ⟨⟨w, hw⟩⟩ := hf β z ⟨⟨x, hmatch⟩⟩
  exact ⟨⟨w, (congrArg ((g.app m).app n) hw).trans hz⟩⟩

/-- The piece containing the restricted cell supplies a lift of the
original cell to the union. -/
theorem coveredUnion {l : A ⟶ U} {r : B ⟶ U} {j : U ⟶ Γ} (cover : Covers l r)
    (hl : ReflectsVertical (l ≫ j)) (hr : ReflectsVertical (r ≫ j)) : ReflectsVertical j := by
  intro m n k β y h
  obtain ⟨⟨x, hx⟩⟩ := h
  rcases cover x with ⟨⟨a, ha⟩⟩ | ⟨⟨b, hb⟩⟩
  · obtain ⟨⟨a', ha'⟩⟩ := hl β y ⟨⟨a, (congrArg ((j.app m).app k) ha).trans hx⟩⟩
    exact ⟨⟨(l.app m).app n a', ha'⟩⟩
  · obtain ⟨⟨b', hb'⟩⟩ := hr β y ⟨⟨b, (congrArg ((j.app m).app k) hb).trans hx⟩⟩
    exact ⟨⟨(r.app m).app n b', hb'⟩⟩

/-- The union's reflection property holds in any cartesian change of context. -/
theorem coveredUnion_pull {l : A ⟶ U} {r : B ⟶ U} {j : U ⟶ Γ} (cover : Covers l r)
    (hl : ReflectsVertical (l ≫ j)) (hr : ReflectsVertical (r ≫ j))
    {σ : Δ ⟶ Γ} {k : U' ⟶ U} {j' : U' ⟶ Δ} (face : IsPullback k j' j σ) :
    ReflectsVertical j' :=
  (coveredUnion cover hl hr).of_isPullback face

/-- On any pullback intersection, the leg to the first subobject reflects
by base change, and its composite reflects by composition. -/
theorem intersection {f : W ⟶ A} {g : W ⟶ B} {l : A ⟶ Γ} {r : B ⟶ Γ} [Mono l]
    (hl : ReflectsVertical l) (hr : ReflectsVertical r) (meet : IsPullback f g l r) :
    ReflectsVertical (f ≫ l) :=
  (hr.of_isPullback meet.flip).comp hl

end ReflectsVertical

namespace TypedBoundary

variable {l : A ⟶ U} {r : B ⟶ U} {j : U ⟶ Γ} {q : E ⟶ Γ} [Mono j]

/-- Any typed prescription on the covered union gives a Reedy fibration
when the value display is Reedy fibrant. -/
theorem covered_reedy (a : TypedBoundary j q) (cover : Covers l r)
    (hl : ReflectsVertical (l ≫ j)) (hr : ReflectsVertical (r ≫ j)) (hq : IsReedyFibration q) :
    IsReedyFibration a.proj :=
  a.reedy (ReflectsVertical.coveredUnion cover hl hr) hq

/-- The prescribed restriction is Reedy fibrant after arbitrary cartesian
change of the context, face and value display. -/
theorem covered_pull_reedy (a : TypedBoundary j q) (cover : Covers l r)
    (hl : ReflectsVertical (l ≫ j)) (hr : ReflectsVertical (r ≫ j)) (hq : IsReedyFibration q)
    {σ : Δ ⟶ Γ} {k : U' ⟶ U} {j' : U' ⟶ Δ} {e : E' ⟶ E} {q' : E' ⟶ Δ}
    (face : IsPullback k j' j σ) (ambient : IsPullback e q' q σ) :
    IsReedyFibration (a.pull face ambient).proj :=
  isReedyFibration_of_isPullback (a.pull_cartesian face ambient) (a.covered_reedy cover hl hr hq)

end TypedBoundary

end RzkBridge
