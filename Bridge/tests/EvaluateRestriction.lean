import RzkBridge.EvaluateRestriction

open CategoryTheory RzkCore Semantics RzkBridge
open RzkBridge.HorizontalEnds RzkBridge.IntervalTelescope RzkBridge.IntervalBoundary
open RzkBridge.EvaluateRestriction

noncomputable section

private abbrev K := OrdinalHierarchy.standard.{0} 3

example (u v : Bool) : evaluate K (assign K u v) IntervalObstruction.T =
    some (DecodedInterval.restrictedCode K u v) := evaluate_assign K u v

example (b : Bool) : Nonempty (Element K (recOr K) (assign K b b)) :=
  (element_iff K b b).mpr rfl

example : IsEmpty (Element K (recOr K) (assign K true false)) :=
  ⟨fun z => Bool.false_ne_true ((element_iff K true false).mp ⟨z⟩).symm⟩

example : evaluate K (assign K false true)
    (.restrict (.var 1) IntervalObstruction.face IntervalObstruction.b) = none := by
  simp [evaluate, prescription, universeEntry]

example : evaluate K (assign K false true)
    (.restrict IntervalObstruction.A .top IntervalObstruction.b) = none := by
  simp [evaluate, prescription, IntervalObstruction.A, IntervalObstruction.face]

example : evaluate K (assign K false true)
    (.restrict IntervalObstruction.A IntervalObstruction.face .unit) = none := by
  rw [evaluate, prescription_restrict]
  rfl

-- Pull the actual generic element back to the face where forgetting computes.
private def onBoundary : face K ⟶ (table K (recOr K)).display.total :=
  (recOr K).boundary ≫ (lookupTy K).restrictionComparison (recOr K) (reedy_at K (recOr K))

private theorem overFace :
    onBoundary ≫ (table K (recOr K)).display.proj = 𝟙 (face K) ≫ inc K := by
  rw [onBoundary, Category.assoc]
  exact (congrArg ((recOr K).boundary ≫ ·)
    (((lookupTy K).restriction_pullback (recOr K) (reedy_at K (recOr K))).w.trans
      (Category.comp_id _))).trans (recOr K).cartesian.w

example : IntervalRecOr.test K IntervalObstruction.b (𝟙 (face K)) =
    some (onBoundary ≫ (forgetTerm K (recOr K) _ (generic K (recOr K))).val) :=
  original_boundary K _ onBoundary _ _ overFace

example : (forgetTerm K (recOr K) _
    (pullTerm K (recOr K) _ onBoundary (generic K (recOr K)))).val = (recOr K).val := by
  rw [forget_natural]
  change onBoundary ≫ (forgetTerm K (recOr K) _ (generic K (recOr K))).val = _
  rw [forget_boundary K _ _ _ _ _ overFace, Category.id_comp]
