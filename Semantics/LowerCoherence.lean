import Semantics.HeightComparison

/-!
# Comparing names for lower universes

The laws for decoding and lifting do not prescribe which section names a
lower universe. A presentation free to choose the names above the immediate
successor can make all paths agree. For a presentation already in use we
characterize exactly when the new choice leaves its sections unchanged.
-/

namespace Semantics.DecodedUniverses

variable {M : CCTTWithShapes} {P : Comprehension M.toSplitComprehensionCat}
  {height : Nat} (U : DecodedUniverses M P height) {Γ : M.Ctx}
  {i j k : Fin height}

/-- Lifting an existing lower-universe section gives the direct section. -/
def CoherentLower : Prop :=
  ∀ {Γ : M.Ctx} {i j k : Fin height} (h : i.val < j.val) (e : j.val ≤ k.val),
    U.universes.liftCode P e (U.lowerCode (Γ := Γ) i j h) =
      U.lowerCode i k (Nat.lt_of_lt_of_le h e)

private abbrev nextIndex (h : i.val < j.val) : Fin height :=
  ⟨i.val + 1, Nat.lt_of_le_of_lt h j.isLt⟩

/-- Use the chosen name one step up, followed by the specified lift. -/
def viaSuccessor (i j : Fin height) (h : i.val < j.val) : U.universes.Code Γ j :=
  U.universes.liftCode P (i := nextIndex h) (show (nextIndex h).val ≤ j.val from h)
    (U.lowerCode i (nextIndex h) (Nat.lt_succ_self i.val))

theorem viaSuccessor_immediate (h : i.val < j.val) (e : j.val = i.val + 1) :
    U.viaSuccessor (Γ := Γ) i j h = U.lowerCode i j h := by
  obtain ⟨v, hv⟩ := j
  change v = i.val + 1 at e
  subst v
  exact U.lift_id ⟨i.val + 1, hv⟩ (U.lowerCode i _ h)

theorem decode_viaSuccessor (h : i.val < j.val) :
    U.decode j (U.viaSuccessor (Γ := Γ) i j h) = U.universes.stack.univCode i := by
  unfold viaSuccessor
  rw [U.decode_lift, U.decode_lowerCode]

theorem reindex_viaSuccessor {Δ : M.Ctx} (σ : M.Subst Γ Δ) (h : i.val < j.val) :
    U.universes.reindexCode P σ (U.viaSuccessor i j h) = U.viaSuccessor i j h := by
  unfold viaSuccessor
  rw [U.reindex_lift, U.reindex_lowerCode]

theorem lift_viaSuccessor (h : i.val < j.val) (e : j.val ≤ k.val) :
    U.universes.liftCode P e (U.viaSuccessor (Γ := Γ) i j h) =
      U.viaSuccessor i k (Nat.lt_of_lt_of_le h e) := by
  unfold viaSuccessor
  rw [U.lift_comp]

/-- Change only the chosen lower names and the laws mentioning them.
Existing interpreters are not automatically transported to this choice. -/
def normalizeLower : DecodedUniverses M P height := { U with
  lowerCode := U.viaSuccessor
  decode_lowerCode _ _ := U.decode_viaSuccessor
  reindex_lowerCode σ _ _ := U.reindex_viaSuccessor σ }

theorem normalizeLower_coherent : U.normalizeLower.CoherentLower :=
  fun h e => U.lift_viaSuccessor h e

/-- Normalizing changes none of the original sections exactly when the
triangle already holds at all levels. -/
theorem coherentLower_iff :
    U.CoherentLower ↔ ∀ {Γ : M.Ctx} {i j : Fin height} (h : i.val < j.val),
      U.normalizeLower.lowerCode (Γ := Γ) i j h = U.lowerCode i j h := by
  constructor
  · intro ok Γ i j h
    exact ok (i := i) (j := nextIndex h) (k := j) (Nat.lt_succ_self _) h
  · intro eq Γ i j k h e
    rw [← eq h, ← eq (Nat.lt_of_lt_of_le h e)]
    exact U.normalizeLower_coherent h e

/-- Restriction preserves a triangle already satisfied by the given names. -/
theorem CoherentLower.prefix {U : DecodedUniverses M P height} (ok : U.CoherentLower)
    {n : Nat} (b : n ≤ height) : (U.prefix b).CoherentLower := by
  intro Γ i j k h e
  exact ok (i := i.castLE b) (j := j.castLE b) (k := k.castLE b) h e

/-- A literal prefix inherits precisely the same normalized sections. -/
theorem normalizeLower_prefix {n : Nat} (b : n ≤ height) :
    (U.prefix b).normalizeLower = U.normalizeLower.prefix b := rfl

/-- Equality of the sections permits substitution into *any* family
depending on a code, even one that does not factor through decoding. -/
theorem CoherentLower.subst {U : DecodedUniverses M P height} (ok : U.CoherentLower)
    (h : i.val < j.val) (e : j.val ≤ k.val)
    (A : M.Ty (M.ext Γ (U.universes.stack.univCode k))) :
    M.reindexTy (U.universes.liftCode P e (U.lowerCode i j h)).val A =
      M.reindexTy (U.lowerCode i k (Nat.lt_of_lt_of_le h e)).val A := by
  rw [ok h e]

end Semantics.DecodedUniverses
