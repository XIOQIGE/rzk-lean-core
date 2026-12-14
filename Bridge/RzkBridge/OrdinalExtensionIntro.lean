import RzkBridge.OrdinalShapeProduct

/-!
# Introduction for guarded horizontal extensions

A body section and its typed boundary equation determine an extension section.
Substitution pulls back that same body and its boundary equation. This is the
fixed horizontal guard of `OrdinalShapeProduct.lean` (Hub #1559), corresponding
to the fixed-shape rule in §2 of `language.md` in directed-type-theory at
`d36f28c4e744366afa0c44ad5587cbf463645d75`.
-/

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces Semantics

namespace RzkBridge.HorizontalShape

universe u

variable {μ : Cardinal.{u}} {Γ Δ E E' T : BisimplicialSet.{u}} {K U : SSet.{u}}
    {p : E ⟶ Γ} {p' : E' ⟶ Δ} {σ : Δ ⟶ Γ} {e : E' ⟶ E}
    {m : U ⟶ K} [Mono m] {S S' : BisimplicialSet.{u}}
    {j : S ⟶ E} {j' : S' ⟶ E'} {k : S' ⟶ S} {s : S ⟶ verticallyDiscrete.obj U}
    (P : HorizontalShape μ K p) (B : RealizedTable μ μ E) (hμ : μ.IsInaccessible)
    (w : IsPullback s j (verticallyDiscrete.map m) P.coord)
    (a : TypedBoundary j B.display.proj)

/-- Introduce an extension from a section satisfying the typed boundary. -/
noncomputable def extensionIntro
    (b : {b : Section (ordinalSplit μ) B // j ≫ b.val = a.val}) :
    Section (ordinalSplit μ) (P.extension B hμ w a) :=
  (P.extensionSections B hμ w a).symm b

/-- Evaluating an introduced extension recovers its compatible body. -/
theorem extensionIntro_beta
    (b : {b : Section (ordinalSplit μ) B // j ≫ b.val = a.val}) :
    P.extensionSections B hμ w a (P.extensionIntro B hμ w a b) = b :=
  (P.extensionSections B hμ w a).apply_symm_apply b

/-- At every cell on the guard, evaluation returns the prescribed value. -/
theorem extensionIntro_boundary
    (b : {b : Section (ordinalSplit μ) B // j ≫ b.val = a.val}) (x : T ⟶ S) :
    (x ≫ j) ≫ (P.extensionSections B hμ w a (P.extensionIntro B hμ w a b)).val.val =
      x ≫ a.val :=
  P.extension_boundary B hμ w a (P.extensionIntro B hμ w a b) x

/-- Introducing a compatible body commutes with substitution along a base
change and the induced pullback of the guard. -/
theorem extensionIntro_reindex (hp : IsPullback e p' p σ) (face : IsPullback k j' j e)
    (b : {b : Section (ordinalSplit μ) B // j ≫ b.val = a.val}) :
    ((ordinalComprehension μ).reindex σ (P.extensionIntro B hμ w a b)).transport
      (P.extension_reindex B hμ w a hp face) =
    (P.pull hp).extensionIntro (B.reindex e) hμ (face.paste_horiz w)
      (a.pull face (B.display_reindex e))
      ⟨(ordinalComprehension μ).reindex e b.val, B.restriction_agrees_reindex a face b⟩ := by
  apply ((P.pull hp).extensionSections (B.reindex e) hμ (face.paste_horiz w)
    (a.pull face (B.display_reindex e))).injective
  refine Eq.trans ?_ ((P.pull hp).extensionIntro_beta (B.reindex e) hμ
    (face.paste_horiz w) (a.pull face (B.display_reindex e)) _).symm
  apply Subtype.ext
  exact (P.extensionSections_reindex B hμ w a hp face (P.extensionIntro B hμ w a b)).trans
    (congrArg (fun z : {b : Section (ordinalSplit μ) B // j ≫ b.val = a.val} =>
      (ordinalComprehension μ).reindex e z.val) (P.extensionIntro_beta B hμ w a b))

end RzkBridge.HorizontalShape
