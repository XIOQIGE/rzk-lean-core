import RzkBridge.IntervalCoercion

/-!
# Strict pullback of ordinal type morphisms and application to restriction forgetting
-/
open CategoryTheory Limits Semantics LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.RealizedTable

universe u

variable {μ : Cardinal.{u}} {Γ Δ Θ : BisimplicialSet.{u}}
  {A B C : RealizedTable μ μ Γ}

namespace Hom

/-- Pull a type morphism back in the chosen comprehension square of its codomain. -/
noncomputable def reindex (f : Hom A B) (σ : Δ ⟶ Γ) : Hom (A.reindex σ) (B.reindex σ) := by
  let s := (ordinalComprehension μ).square σ B
  have h : (A.property.regular.reindexMap σ ≫ f.val) ≫ B.display.proj =
      (A.reindex σ).display.proj ≫ σ := by
    erw [Category.assoc, f.property, (A.display_reindex σ).w]
  let g := s.lift (A.reindex σ).display.proj (A.property.regular.reindexMap σ ≫ f.val) h
  exact ⟨g.val, g.property.1⟩

/-- The base-change map of a type morphism commutes with the comprehension maps. -/
theorem reindex_comm (f : Hom A B) (σ : Δ ⟶ Γ) :
    (f.reindex σ).val ≫ B.property.regular.reindexMap σ =
      A.property.regular.reindexMap σ ≫ f.val := by
  unfold reindex
  exact ((ordinalComprehension μ).square σ B).lift _ _ _ |>.property.2

/-- The pullback is the unique type morphism with the comparison equation. -/
theorem reindex_unique (f : Hom A B) (σ : Δ ⟶ Γ)
    (g : Hom (A.reindex σ) (B.reindex σ))
    (h : g.val ≫ B.property.regular.reindexMap σ =
      A.property.regular.reindexMap σ ≫ f.val) : g = f.reindex σ := by
  apply Subtype.ext
  exact (B.display_reindex σ).hom_ext (h.trans (f.reindex_comm σ).symm)
    (g.property.trans (f.reindex σ).property.symm)

@[simp] theorem reindex_id (f : Hom A B) : f.reindex (𝟙 Γ) = f := by
  symm
  refine reindex_unique f (𝟙 Γ) f ?_
  change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val
  exact (Category.comp_id _).trans (Category.id_comp _).symm

@[simp] theorem reindex_comp (f : Hom A B) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    f.reindex (τ ≫ σ) = (f.reindex σ).reindex τ := by
  symm
  refine reindex_unique f (τ ≫ σ) ((f.reindex σ).reindex τ) ?_
  change ((f.reindex σ).reindex τ).val ≫
      ((B.reindex σ).property.regular.reindexMap τ ≫ B.property.regular.reindexMap σ) =
    ((A.reindex σ).property.regular.reindexMap τ ≫ A.property.regular.reindexMap σ) ≫
      f.val
  erw [← Category.assoc, (f.reindex σ).reindex_comm τ, Category.assoc, f.reindex_comm σ,
    Category.assoc]
  rfl

@[simp] theorem reindex_idTyHom (A : RealizedTable μ μ Γ) (σ : Δ ⟶ Γ) :
    reindex ((ordinalSplit μ).idTyHom A) σ = (ordinalSplit μ).idTyHom (A.reindex σ) := by
  symm
  apply reindex_unique
  change 𝟙 _ ≫ A.property.regular.reindexMap σ = A.property.regular.reindexMap σ ≫ 𝟙 _
  exact (Category.id_comp _).trans (Category.comp_id _).symm

@[simp] theorem reindex_compTyHom (f : Hom A B) (g : Hom B C) (σ : Δ ⟶ Γ) :
    reindex ((ordinalSplit μ).compTyHom g f) σ =
      (ordinalSplit μ).compTyHom (g.reindex σ) (f.reindex σ) := by
  symm
  apply reindex_unique
  change ((f.reindex σ).val ≫ (g.reindex σ).val) ≫ C.property.regular.reindexMap σ =
    A.property.regular.reindexMap σ ≫ (f.val ≫ g.val)
  erw [Category.assoc, g.reindex_comm σ, ← Category.assoc, f.reindex_comm σ, Category.assoc]

/-- Pairing a section after applying a pulled-back type morphism computes over the original base. -/
theorem pair_mapSection_reindex (f : Hom A B) (σ : Δ ⟶ Γ)
    (a : Section (ordinalSplit μ) (A.reindex σ)) :
    ((ordinalComprehension μ).pair σ B
      ((ordinalComprehension μ).mapSection (f.reindex σ) a)).val =
    ((ordinalComprehension μ).pair σ A a).val ≫ f.val := by
  change (a.val ≫ (f.reindex σ).val) ≫ B.property.regular.reindexMap σ =
    (a.val ≫ A.property.regular.reindexMap σ) ≫ f.val
  erw [Category.assoc, f.reindex_comm σ, Category.assoc]
  rfl

/-- Application of a type morphism commutes with substitution of the argument. -/
theorem mapSection_reindex (f : Hom A B) (σ : Δ ⟶ Γ) (a : Section (ordinalSplit μ) A) :
    (ordinalComprehension μ).reindex σ ((ordinalComprehension μ).mapSection f a) =
    (ordinalComprehension μ).mapSection (f.reindex σ) ((ordinalComprehension μ).reindex σ a) := by
  let P := ordinalComprehension μ
  have h : P.pair σ B (P.reindex σ (P.mapSection f a)) =
      P.pair σ B (P.mapSection (f.reindex σ) (P.reindex σ a)) := by
    apply Subtype.ext
    rw [f.pair_mapSection_reindex, P.pair_reindex, P.pair_reindex]
    exact (Category.assoc _ _ _).symm
  simpa only [P.unpair_pair] using congrArg (P.unpair σ B) h

end Hom

end RzkBridge.RealizedTable

namespace RzkBridge.RealizedTable

variable {μ : Cardinal.{u}} {Γ Δ S S' : BisimplicialSet.{u}}
  {j : S ⟶ Γ} {j' : S' ⟶ Δ} {k : S' ⟶ S} {σ : Δ ⟶ Γ}

namespace Hom

/-- Transport a type morphism along equalities of its domain and codomain. -/
def transport {A B C D : RealizedTable μ μ Γ} (e : A = C) (d : B = D)
    (f : Hom A B) : Hom C D := e ▸ d ▸ f

/-- A presentation equality can be transported before or after base change. -/
theorem reindex_transport {A B C D : RealizedTable μ μ Γ} (f : Hom A B)
    (e : A = C) (d : B = D) (σ : Δ ⟶ Γ) :
    (f.transport e d).reindex σ =
      (f.reindex σ).transport (congrArg (·.reindex σ) e) (congrArg (·.reindex σ) d) := by
  cases e
  cases d
  rfl

/-- Applying a type morphism respects changes of presentation on both types. -/
theorem mapSection_transport {A B C D : RealizedTable μ μ Γ} (f : Hom A B)
    (e : A = C) (d : B = D) (a : Section (ordinalSplit μ) A) :
    (ordinalComprehension μ).mapSection (f.transport e d) (a.transport e) =
      ((ordinalComprehension μ).mapSection f a).transport d := by
  cases e
  cases d
  rfl

theorem reindex_unique_transport_source {A B : RealizedTable μ μ Γ} (f : Hom A B)
    (σ : Δ ⟶ Γ) {C : RealizedTable μ μ Δ} (e : A.reindex σ = C)
    (g : Hom C (B.reindex σ))
    (h : g.val ≫ B.property.regular.reindexMap σ =
      changeSource (M := ordinalSplit μ) e (A.property.regular.reindexMap σ) ≫ f.val) :
    g = (f.reindex σ).transport e rfl := by
  cases e
  exact f.reindex_unique σ g h

end Hom

/-- The `restrictForget` type morphism itself commutes with arbitrary base change,
using the table equality for the reindexed restriction. -/
theorem restrictionForget_reindex_hom [Mono j] (A : RealizedTable μ μ Γ)
    (a : TypedBoundary j A.display.proj) (ha : IsReedyFibration a.proj)
    (face : IsPullback k j' j σ)
    (hb : IsReedyFibration (a.pull face (A.display_reindex σ)).proj) :
    ((A.restrictionForget a ha).reindex σ).transport
      (A.restriction_reindex a ha face hb) rfl =
      (A.reindex σ).restrictionForget (a.pull face (A.display_reindex σ)) hb := by
  symm
  exact (A.restrictionForget a ha).reindex_unique_transport_source σ
    (A.restriction_reindex a ha face hb) _ (A.restrictionForget_reindex a ha face hb)

end RzkBridge.RealizedTable

namespace RzkBridge.IntervalCoercion

open RzkBridge.IntervalTelescope

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

/-- The semantic `restrictForget` map over the context extended by its source type. -/
def weakenedForget : RealizedTable.Hom ((table K).reindex (drop K))
    ((lookupTy K).reindex (drop K)) :=
  ((lookupTy K).restrictionForget (IntervalBoundary.recOr K)
    (EvaluateRestriction.reedy_at K _)).reindex (drop K)

/-- Applying the semantic `restrictForget` map to the newest variable recovers
its previously computed interval interpretation. -/
theorem mapSection_weakenedForget :
    (ordinalComprehension μ).mapSection (weakenedForget K)
      ((ordinalComprehension μ).generic (table K)) = weakenedSection K := by
  let P := ordinalComprehension μ
  let a := IntervalBoundary.recOr K
  let d := (lookupTy K).restrictionForget a (EvaluateRestriction.reedy_at K a)
  have h : P.pair (drop K) (lookupTy K)
      (P.mapSection (weakenedForget K) (P.generic (table K))) =
      EvaluateRestriction.forgetTerm K a (drop K) (EvaluateRestriction.generic K a) := by
    apply Subtype.ext
    change (P.pair (drop K) (lookupTy K) (P.mapSection (d.reindex (drop K))
      (P.generic (table K)))).val = _
    rw [d.pair_mapSection_reindex, P.pair_generic, EvaluateRestriction.generic_forget]
    exact Category.id_comp _
  change P.mapSection (weakenedForget K) (P.generic (table K)) = P.unpair (drop K) (lookupTy K) _
  simpa only [P.unpair_pair] using congrArg (P.unpair (drop K) (lookupTy K)) h

/-- At an arbitrary test of the extended context, coercion applies the twice-reindexed
forgetful map to the tested generic variable. -/
theorem mapSection_weakenedForget_test {D : BisimplicialSet.{0}}
    (f : D ⟶ extended K) :
    (ordinalComprehension μ).mapSection ((weakenedForget K).reindex f)
      ((ordinalComprehension μ).reindex f ((ordinalComprehension μ).generic (table K))) =
    (ordinalComprehension μ).reindex f (weakenedSection K) := by
  rw [← RealizedTable.Hom.mapSection_reindex, mapSection_weakenedForget]

end

end RzkBridge.IntervalCoercion
