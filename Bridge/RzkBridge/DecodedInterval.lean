import RzkBridge.HorizontalEnds
import RzkBridge.SelectedBool

/-!
# Sections of a decoded two-point restriction

Both endpoint values are restrictions of sections of the same selected type.
Gluing them on the union is unconditional. Extending them across the horizontal
edge is equivalent to equality of the colors.
-/

open CategoryTheory Limits Cardinal Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.SelectedBool

namespace RzkBridge.DecodedInterval

noncomputable section

variable {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3) (u v : Bool)

abbrev ambient := decoded L 0 H

def piece (k : Pt ⟶ Bit) (b : Bool) : TypedBoundary (k ≫ ends) (ambient L).display.proj where
  val := (k ≫ ends) ≫ (value L 0 H b).val
  over := by
    have h : (value L 0 H b).val ≫ (ambient L).display.proj = 𝟙 H := (value L 0 H b).property
    rw [Category.assoc, h, Category.comp_id]

theorem agree : overlap ≫ (piece L left u).val = overlap ≫ (piece L right v).val := by
  ext m n x
  change Empty at x
  cases x

def boundary : TypedBoundary ends (ambient L).display.proj :=
  TypedBoundary.glue meet cover _ _ (agree L u v)

theorem boundary_left :
    left ≫ (boundary L u v).val = (left ≫ ends) ≫ (value L 0 H u).val :=
  TypedBoundary.glue_left meet cover _ _ (agree L u v)

theorem boundary_right :
    right ≫ (boundary L u v).val = (right ≫ ends) ≫ (value L 0 H v).val :=
  TypedBoundary.glue_right meet cover _ _ (agree L u v)

theorem boundaryReedy : IsReedyFibration (boundary L u v).proj :=
  (boundary L u v).reedy reflectsVertical (ambient L).display.reedy

def restrictedCode : L.Code H 0 :=
  L.restrictionName 0 (ambient L) (boundary L u v) (boundaryReedy L u v) (decoded_small L 0 H)

abbrev restricted := L.decode 0 (restrictedCode L u v)

theorem decode_restricted : restricted L u v =
    (ambient L).restriction (boundary L u v) (boundaryReedy L u v) :=
  L.decode_restrictionName 0 _ _ _ (decoded_small L 0 H)

abbrev Extension := Section (ordinalSplit μ) (restricted L u v)

def underlying (z : Extension L u v) : Section (ordinalSplit μ) (ambient L) :=
  ((ambient L).restrictionSections (boundary L u v) (boundaryReedy L u v)
    (z.transport (decode_restricted L u v))).val

theorem underlying_forget (z : Extension L u v) :
    underlying L u v z = (ordinalComprehension μ).mapSection
      ((ambient L).restrictionForget (boundary L u v) (boundaryReedy L u v))
      (z.transport (decode_restricted L u v)) := rfl

theorem underlying_boundary (z : Extension L u v) :
    ends ≫ (underlying L u v z).val = (boundary L u v).val :=
  ((ambient L).restrictionSections (boundary L u v) (boundaryReedy L u v)
    (z.transport (decode_restricted L u v))).property

theorem necessary (s : Section (ordinalSplit μ) (ambient L))
    (hs : ends ≫ s.val = (boundary L u v).val) : u = v := by
  have eq := endpoints (s.val ≫ read L 0 H)
  rw [Category.assoc, Category.assoc right, ← Category.assoc ends, hs,
    ← Category.assoc left, ← Category.assoc right, boundary_left, boundary_right,
    Category.assoc, Category.assoc (right ≫ ends), value_read, value_read,
    color_comp, color_comp] at eq
  exact congrArg (fun f : Pt ⟶ Bit => (f.app zeroDegree).app zeroDegree PUnit.unit) eq

def constant : Extension L u u := by
  have e : ends ≫ (value L 0 H u).val = (boundary L u u).val := by
    apply (cover.isPushout meet).hom_ext
    · rw [← Category.assoc, boundary_left]
    · rw [← Category.assoc, boundary_right]
  exact (((ambient L).restrictionSections (boundary L u u) (boundaryReedy L u u)).symm
    ⟨value L 0 H u, e⟩).transport (decode_restricted L u u).symm

theorem section_iff : Nonempty (Extension L u v) ↔ u = v := by
  constructor
  · rintro ⟨z⟩
    exact necessary L u v _ (underlying_boundary L u v z)
  · rintro rfl
    exact ⟨constant L u⟩

/-- To use the obstruction it suffices to compare sections in this direction.
The substitution into the interpreted telescope and this comparison are inputs. -/
theorem after_substitution {Γ : BisimplicialSet.{0}} (σ : H ⟶ Γ) (T : RealizedTable μ μ Γ)
    (compare : Section (ordinalSplit μ) (T.reindex σ) →
      {s : Section (ordinalSplit μ) (ambient L) // ends ≫ s.val = (boundary L u v).val})
    (z : Section (ordinalSplit μ) (T.reindex σ)) : u = v :=
  necessary L u v _ (compare z).property

/-- A sufficient comparison at the level of codes. Transport through decoding
before applying the actual forgetful map. -/
def compare_of_subst {Γ : BisimplicialSet.{0}} (σ : H ⟶ Γ) (a : L.Code Γ 0)
    (e : L.subst σ a = restrictedCode L u v)
    (z : Section (ordinalSplit μ) ((L.decode 0 a).reindex σ)) :
    {s : Section (ordinalSplit μ) (ambient L) // ends ≫ s.val = (boundary L u v).val} :=
  let h : (L.decode 0 a).reindex σ = restricted L u v :=
    (L.decode_subst σ a).symm.trans (congrArg (L.decode 0) e)
  ⟨underlying L u v (z.transport h), underlying_boundary L u v (z.transport h)⟩

end

end RzkBridge.DecodedInterval
