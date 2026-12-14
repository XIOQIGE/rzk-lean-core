import RzkBridge.DirectInterval

open CategoryTheory Semantics RzkCore RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.IntervalObstruction RzkBridge.IntervalCoercion
open RzkBridge.Direct RzkBridge.Direct.Interval

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)

local notation "Interp" => interpret L K (program K)

example : (Interp).Valid (.isType Γz Az .zero) :=
  (full K).ambient_formation (select_full K)

example : (Interp).Valid (.isType Γz Tz .zero) :=
  (full K).restricted_formation (select_full K)

example : Derivable L (.subType Γz Tz Az (.lam Tz (.var 0))) ∧
    (Interp).Valid (.subType Γz Tz Az (.lam Tz (.var 0))) :=
  ⟨.restrictForget (.restrictForm formz bzd), (full K).subtype (select_full K)⟩

example : (Interp).Valid (.hasType Γz z Tz) :=
  (full K).variable_valid (select_full K)

example : (Interp).Valid (.hasType Γz cz Az) := (pair_valid K).1.2

example : (Interp).Valid (.convTerm onFace cz bz Az) := (pair_valid K).2.2

example : (Interp).Valid (.hasType onFace bz Az) := prescribed K

example : ¬ (Interp).Valid (.hasType Γz bz Az) := no_ambient_recOr K

example : IsEmpty (Section (ordinalSplit μ) (IntervalRestriction.interpreted K)) :=
  IntervalRestriction.no_section K

-- An actual hierarchy at the replay height, no additional size premise.
example : (interpret L (OrdinalHierarchy.standard.{0} 3)
    (program (OrdinalHierarchy.standard.{0} 3))).Valid (.convTerm onFace cz bz Az) :=
  Direct.Interval.boundary (OrdinalHierarchy.standard.{0} 3)

open RzkBridge.IntervalCoercionFace

private def run {D : BisimplicialSet.{0}} (e : Expr) (g : D ⟶ context K) :
    Option (D ⟶ (IntervalTelescope.lookupTy K).display.total) :=
  ((Interp).interpOtherTerm onFace (ends K).G (ends K).ambient e).map fun a =>
    g ≫ ((ordinalComprehension μ).pair (toTerms K) (IntervalTelescope.lookupTy K) a).val

private theorem run_cz {D : BisimplicialSet.{0}} (g : D ⟶ context K) :
    run K cz g = test K cz (g ≫ forget K) := by
  have read : (Interp).interpOtherTerm onFace (ends K).G (ends K).ambient cz = some (coerced K) :=
    ((select_face K).term (L := L) (G := (ends K).G) (H := K) (ends K).ambient cz).trans
      (((ends K).ops_term (ends K).ambient _).trans (ends K).term_cz_pull)
  refine Eq.trans ?_ (test_coerced K g).symm
  unfold run
  exact congrArg (Option.map (fun a => g ≫ ((ordinalComprehension μ).pair
    (toTerms K) (IntervalTelescope.lookupTy K) a).val)) read

private theorem run_bz {D : BisimplicialSet.{0}} (g : D ⟶ context K) :
    run K bz g = run K cz g := by
  have read : (Interp).interpOtherTerm onFace (ends K).G (ends K).ambient bz = some (glued K) :=
    ((select_face K).term (L := L) (G := (ends K).G) (H := K) (ends K).ambient bz).trans
      (((ends K).ops_term (ends K).ambient _).trans (glue_bz K))
  rw [run_cz, test_coerced, coercion_boundary, run, read]
  rfl

-- Probe the actual program with both colors in one generalized element.
example :
    run K bz (assigned K false true (𝟙 HorizontalEnds.Bit)) =
      some ((DecodedInterval.boundary K false true).val ≫ IntervalBoundary.ambientMap K false true) := by
  rw [run_bz, run_cz, assigned_test, Category.id_comp]

example {D E : BisimplicialSet.{0}} (f : D ⟶ context K) (g : E ⟶ D) :
    run K cz (g ≫ f) = (run K bz f).map (g ≫ ·) := by
  rw [run_bz, run_cz, run_cz, Category.assoc, natural]

-- Keeping the output and argument but replacing the restriction
-- annotation by its ambient type does not produce a forgetful map.
private def wrong : Expr := .coerce (.lam Az (.var 0)) Az z

example : ¬ (Interp).Valid (.hasType Γz wrong Az) := by
  let F := full K
  have lo : lower Az = some A := by
    simp only [lower, show Az.renameTerm Nat.pred = A from rfl, weaken_A, ite_true]
  have miss : F.term F.ambient wrong = none := by
    unfold wrong z
    rw [Frame.term, Frame.apply, ite_eq_left rfl, F.lookup, Option.bind_some,
      Frame.hom, Frame.source, lo, Option.bind_some]
    rfl
  exact (select_full K).reject (L := L) (H := K) (G := F.G) (A := Az) (X := F.ambient)
    (t := wrong) ((F.ops_ty Az).trans F.ambient_type) trivial ((F.ops_term _ _).trans miss)

end
