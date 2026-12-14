import RzkBridge.IntervalBoundary

/-!
# Substitution of the selected interval restriction

Changing the ambient table by the lookup equality changes both the target
of the boundary and the source of its cartesian comparison. Eliminate this
equality before using the reindexing laws for the selected restriction.
-/

open CategoryTheory Limits Cardinal Semantics
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.HorizontalEnds RzkBridge.DecodedInterval RzkBridge.IntervalTelescope
open RzkBridge.IntervalBoundary

namespace RzkBridge.IntervalRestriction

noncomputable section

variable {μ : Cardinal.{0}} (L : OrdinalHierarchy μ 3)

section

variable {Γ Δ S D : BisimplicialSet.{0}} {j : S ⟶ Γ} [Mono j]
    {i : D ⟶ Δ} {k : D ⟶ S} {σ : Δ ⟶ Γ}
    (A : RealizedTable μ μ Γ) (a : TypedBoundary j A.display.proj)
    (ha : IsReedyFibration a.proj) (B : RealizedTable μ μ Δ)
    (b : TypedBoundary i B.display.proj) (hb : IsReedyFibration b.proj)
    (square : IsPullback k i j σ) (e : A.reindex σ = B)
    (p : IsPullback (displayMap σ A e) B.display.proj A.display.proj σ)
    (h : a.pull square p = b)

include square p h in
private theorem restriction_eq : (A.restriction a ha).reindex σ = B.restriction b hb := by
  subst B
  subst b
  exact A.restriction_reindex a ha square hb

include square p h in
private theorem forget_eq (d : (A.restriction a ha).reindex σ = B.restriction b hb) :
    (B.restrictionForget b hb).val ≫ displayMap σ A e =
      displayMap σ (A.restriction a ha) d ≫ (A.restrictionForget a ha).val := by
  subst B
  subst b
  exact A.restrictionForget_reindex a ha square hb

end

theorem lookup_small : (lookupTy L).Small (L.size 0) := by
  rw [← decode_lookup]
  exact ordinalDecode_small (L.le 0) ((L.family 0).sections _ (lookupCode L))

def name : L.Code (context L) 0 :=
  L.restrictionName 0 (lookupTy L) (recOr L) (reedy L) (lookup_small L)

abbrev table := (lookupTy L).restriction (recOr L) (reedy L)
abbrev interpreted := L.decode 0 (name L)

theorem decode_name : interpreted L = table L :=
  L.decode_restrictionName 0 _ _ _ (lookup_small L)

variable (u v : Bool)

abbrev target := (ambient L).restriction (boundary L u v) (boundaryReedy L u v)

theorem table_assign : (table L).reindex (assign L u v) = target L u v :=
  restriction_eq (lookupTy L) (recOr L) (reedy L) (ambient L)
    (boundary L u v) (boundaryReedy L u v) (face_assign L u v)
    (lookupTy_assign L u v) (ambientSquare L u v) (recOr_assign L u v)

theorem forget_assign :
    ((ambient L).restrictionForget (boundary L u v) (boundaryReedy L u v)).val ≫
      ambientMap L u v =
    displayMap (assign L u v) (table L) (table_assign L u v) ≫
      ((lookupTy L).restrictionForget (recOr L) (reedy L)).val :=
  forget_eq (lookupTy L) (recOr L) (reedy L) (ambient L)
    (boundary L u v) (boundaryReedy L u v) (face_assign L u v)
    (lookupTy_assign L u v) (ambientSquare L u v) (recOr_assign L u v) (table_assign L u v)

theorem interpreted_assign : (interpreted L).reindex (assign L u v) = restricted L u v := by
  rw [decode_name, table_assign, decode_restricted]

theorem name_assign : L.subst (assign L u v) (name L) = restrictedCode L u v := by
  apply L.decode_injective
  rw [L.decode_subst]
  exact interpreted_assign L u v

abbrev Assigned := Section (ordinalSplit μ) ((interpreted L).reindex (assign L u v))

def compare (z : Assigned L u v) :
    {s : Section (ordinalSplit μ) (ambient L) // ends ≫ s.val = (boundary L u v).val} :=
  compare_of_subst L u v (assign L u v) (name L) (name_assign L u v) z

/-- Compute forgetting for an arbitrary term over the assignment.
It need not be the pullback of a global section. -/
theorem compare_forget (z : Assigned L u v) :
    (compare L u v z).val.val ≫ ambientMap L u v =
      (z.transport ((interpreted_assign L u v).trans (decode_restricted L u v))).val ≫
        displayMap (assign L u v) (table L) (table_assign L u v) ≫
          ((lookupTy L).restrictionForget (recOr L) (reedy L)).val := by
  let w : Extension L u v := z.transport (interpreted_assign L u v)
  change (underlying L u v w).val ≫ ambientMap L u v = _
  rw [underlying_forget]
  change ((w.transport (decode_restricted L u v)).val ≫
      ((ambient L).restrictionForget (boundary L u v) (boundaryReedy L u v)).val) ≫
        ambientMap L u v = _
  unfold w
  rw [Section.transport_trans, Category.assoc, forget_assign]

def diagonal : Assigned L u u := (constant L u).transport (interpreted_assign L u u).symm

theorem diagonal_value : (compare L u u (diagonal L u)).val = SelectedBool.value L 0 H u := by
  change underlying L u u ((diagonal L u).transport (interpreted_assign L u u)) = _
  unfold diagonal
  rw [Section.transport_trans]
  change underlying L u u (constant L u) = _
  unfold underlying constant
  rw [Section.transport_trans]
  exact congrArg Subtype.val
    (((ambient L).restrictionSections (boundary L u u) (boundaryReedy L u u)).apply_symm_apply _)

theorem assigned_iff : Nonempty (Assigned L u v) ↔ u = v := by
  constructor
  · rintro ⟨z⟩
    exact after_substitution L u v (assign L u v) (interpreted L) (compare L u v) z
  · rintro rfl
    exact ⟨diagonal L u⟩

/-- Any global section would specialize to the opposed colors. -/
theorem no_section : IsEmpty (Section (ordinalSplit μ) (interpreted L)) :=
  ⟨fun z => Bool.false_ne_true ((assigned_iff L false true).mp
    ⟨(ordinalComprehension μ).reindex (assign L false true) z⟩)⟩

end

end RzkBridge.IntervalRestriction
