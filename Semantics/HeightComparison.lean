import Semantics.Validity
import RzkCore.Height

/-!
# Restricting one finite interpretation to a shorter stack

A prefix retains the actual codes, chosen lower-universe names, semantic
telescope and interpretation functions. The comparison requires a short
derivation. In particular a type that is small at a higher index need
not have that index in the shorter stack.
-/

namespace Semantics

open RzkCore

variable {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat}
  {k n : Nat} {Γ Δ : M.Ctx}

namespace DecodedUniverses

variable (U : DecodedUniverses M P k) (h : n ≤ k)

/-- Restrict every field along the same inclusion, including the choices of
codes for lower universes at each pair of indices. -/
def «prefix» (U : DecodedUniverses M P k) (h : n ≤ k) : DecodedUniverses M P n where
  universes := {
    stack := {
      univCode := fun i => U.universes.stack.univCode (i.castLE h)
      liftCode := fun {_ i j} e =>
        U.universes.stack.liftCode (i := i.castLE h) (j := j.castLE h) e }
    reindexType := fun σ i => U.universes.reindexType σ (i.castLE h) }
  Small i := U.Small (i.castLE h)
  decode i := U.decode (i.castLE h)
  decodeSmall i := U.decodeSmall (i.castLE h)
  classify i := U.classify (i.castLE h)
  decode_classify i := U.decode_classify (i.castLE h)
  lowerCode i j := U.lowerCode (i.castLE h) (j.castLE h)
  decode_lowerCode i j := U.decode_lowerCode (i.castLE h) (j.castLE h)
  reindex_lowerCode σ i j := U.reindex_lowerCode σ (i.castLE h) (j.castLE h)
  lift_id i := U.lift_id (i.castLE h)
  lift_comp {Γ i j l} := U.lift_comp (Γ := Γ) (i := i.castLE h) (j := j.castLE h) (k := l.castLE h)
  decode_lift {Γ i j} := U.decode_lift (Γ := Γ) (i := i.castLE h) (j := j.castLE h)
  decode_reindex σ i := U.decode_reindex σ (i.castLE h)
  reindex_lift {_ _} σ {i j} := U.reindex_lift σ (i := i.castLE h) (j := j.castLE h)

/-- Including the indices into the taller stack commutes with the
actual lift and substitution on sections, before decoding. -/
theorem prefix_reindex_lift (σ : M.Subst Γ Δ) {i j : Fin n} (e : i.val ≤ j.val)
    (a : (U.prefix h).universes.Code Δ i) :
    (U.prefix h).universes.reindexCode P σ ((U.prefix h).universes.liftCode P e a) =
      U.universes.liftCode P (i := i.castLE h) (j := j.castLE h) e
        (U.universes.reindexCode P σ (i := i.castLE h) a) :=
  (U.prefix h).reindex_lift σ e a

theorem prefix_decode (i : Fin n) (a : (U.prefix h).universes.Code Γ i) :
    (U.prefix h).decode i a = U.decode (i.castLE h) a := rfl

theorem prefix_lowerCode (i j : Fin n) (e : i.val < j.val) :
    (U.prefix h).lowerCode (Γ := Γ) i j e =
      U.lowerCode (Γ := Γ) (i.castLE h) (j.castLE h) e := rfl

end DecodedUniverses

namespace PartialInterpretation

variable {L : UniverseLimits} (I : PartialInterpretation M L) (h : n ≤ L.height)

/-- Only the stack and its bound change. -/
def «prefix» (I : PartialInterpretation M L) (h : n ≤ L.height) :
    PartialInterpretation M {L with height := n} where
  comprehension := I.comprehension
  universes := I.universes.prefix h
  values := I.values
  interpCtx := I.interpCtx
  interpType := I.interpType
  interpOtherTerm := I.interpOtherTerm
  interpCoercion := I.interpCoercion

private theorem prefix_small {index : Nat} (bound : index < n) (T : M.Ty Γ) :
    (∃ i : Fin n, i.val = index ∧ (I.prefix h).universes.Small i T) ↔
    (∃ i : Fin L.height, i.val = index ∧ I.universes.Small i T) := by
  constructor
  · rintro ⟨i, e, small⟩
    exact ⟨i.castLE h, e, small⟩
  · rintro ⟨i, e, small⟩
    exact ⟨⟨i.val, e.symm ▸ bound⟩, e, small⟩

private theorem prefix_denotes (ctx : Context) (G : InterpretedContext M.toSplitComprehensionCat)
    (A : M.Ty G.1) (t : Expr) (a : Section M.toSplitComprehensionCat A) :
    (I.prefix h).TermDenotes ctx G A t a ↔ I.TermDenotes ctx G A t a := by
  cases t <;> rfl

/-- A short derivation supplies a checked telescope at both heights and
bounds the classifier needed for reflection. No soundness premise is used. -/
theorem valid_prefix_iff {j : Judgment} (d : Derivable {L with height := n} j) :
    (I.prefix h).Valid j ↔ I.Valid j := by
  have short : CheckedContext {L with height := n} j.context := d.checkedContext
  have tall : CheckedContext L j.context := (d.raiseHeight (k := L.height) h).checkedContext
  have ready (G : InterpretedContext M.toSplitComprehensionCat) :
      (I.prefix h).ContextReady j.context G ↔ I.ContextReady j.context G :=
    ⟨fun r => ⟨r.1, tall, r.2.2⟩, fun r => ⟨r.1, short, r.2.2⟩⟩
  cases j <;> simp only [Judgment.context] at ready
  case isType ctx A l =>
    simp only [Valid, ready, I.prefix_small h d.formationAllows.2] <;> rfl
  case typeEq ctx A B l =>
    simp only [Valid, ready, I.prefix_small h d.typeEqAllows.2] <;> rfl
  all_goals simp only [Valid, ready, prefix_denotes] <;> rfl

end PartialInterpretation
end Semantics
