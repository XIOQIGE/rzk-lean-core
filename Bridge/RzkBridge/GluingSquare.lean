module

public import RzkBridge.GluingUniversal

/-!
# Extension across a pullback square in display gluing

The universal property applies to any chosen pullback square over the old base.
-/

public section

open CategoryTheory Limits
open LeanFormalizations.CompleteSegalSpaces

namespace RzkBridge.DisplayGluing

universe u

variable {X Y E F D U : BisimplicialSet.{u}}

/-- Compatible maps on a test and its given pullback over the old base
extend uniquely to a map into the glued display. -/
theorem existsUnique_map (j : X ⟶ Y) (p : E ⟶ X) (q : F ⟶ Y) (c : E ⟶ F)
    (w : c ≫ q = p ≫ j) [Mono j] {i : D ⟶ U} {x : D ⟶ X} {y : U ⟶ Y}
    (h : IsPullback i x y j) (s : U ⟶ F) (b : D ⟶ E)
    (hs : s ≫ q = y) (hb : b ≫ p = x) (hc : b ≫ c = i ≫ s) :
    ∃! z : U ⟶ total j p q c, z ≫ forget j p q c = s ∧
      i ≫ z = b ≫ includeOld j p q c w := by
  subst y
  let t : Pair j p q c U :=
    { a := s
      b := h.isoPullback.inv ≫ b
      base := by rw [Category.assoc, hb, h.isoPullback_inv_snd]
      compat := by rw [Category.assoc, hc, h.isoPullback_inv_fst_assoc] }
  refine ⟨pairEquiv j p q c w U t, ⟨pairEquiv_forget j p q c w t, ?_⟩, ?_⟩
  · rw [← h.isoPullback_hom_fst, Category.assoc, pairEquiv_old j p q c w t]
    change h.isoPullback.hom ≫ (h.isoPullback.inv ≫ b) ≫ includeOld j p q c w = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · rintro z ⟨hz, hzi⟩
    refine pairEquiv_unique j p q c w t z hz ?_
    change pullback.fst (s ≫ q) j ≫ z =
      (h.isoPullback.inv ≫ b) ≫ includeOld j p q c w
    rw [← h.isoPullback_inv_fst, Category.assoc, hzi, Category.assoc]

end RzkBridge.DisplayGluing
