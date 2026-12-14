import RzkBridge.IntervalCoercion

open CategoryTheory RzkCore Semantics RzkBridge
open RzkBridge.HorizontalEnds RzkBridge.IntervalTelescope RzkBridge.IntervalBoundary
open RzkBridge.IntervalCoercion

noncomputable section

private abbrev K := OrdinalHierarchy.standard.{0} 3

example : Derivable Verify.limits (.hasType Γz cz Az) := czd
example : Derivable Verify.limits (.convTerm (Γz.withFace IntervalObstruction.face) cz bz Az) := czbd

example : lower z = none := by simp [lower, z, Expr.renameTerm]
example : lower Tz = some IntervalObstruction.T := by
  simp only [lower, show Tz.renameTerm Nat.pred = IntervalObstruction.T from rfl,
    weaken_T, ↓reduceIte]

example : coercion K (.coerce (.lam Tz (.var 0)) Az (.var 1)) = none := by
  simp [coercion, newestElement]

-- The swapped recursor uses the same two old variables.
private def swapped : Expr := IntervalRecOr.branches 1 2

example : coercion K (.coerce (.lam (.restrict Az IntervalObstruction.face swapped)
    (.var 0)) Az z) = none := by
  rw [z, coercion, ite_eq_right (by decide)]

example : weakTest K swapped (onFace K false true) =
    IntervalRecOr.test K (IntervalRecOr.branches 0 1) (onFace K false true) := by
  have h : lower swapped = some (IntervalRecOr.branches 0 1) := by
    simp only [lower, show (swapped.renameTerm Nat.pred).renameTerm Nat.succ = swapped
      from rfl, ↓reduceIte]
    rfl
  rw [weakTest, h, Option.bind_some]

private def liftFace : face K ⟶ extended K :=
  (recOr K).boundary ≫ (lookupTy K).restrictionComparison (recOr K)
    (EvaluateRestriction.reedy_at K (recOr K))

private theorem overFace : liftFace ≫ drop K = inc K := by
  rw [liftFace, Category.assoc]
  exact (congrArg ((recOr K).boundary ≫ ·)
    (((lookupTy K).restriction_pullback (recOr K) (EvaluateRestriction.reedy_at K _)).w.trans
      (Category.comp_id _))).trans ((recOr K).cartesian.w.trans (Category.id_comp _))

-- A single nonempty test across both components, even for distinct endpoints.
example : test K cz (onFace K false true ≫ liftFace) =
    some (onFace K false true ≫ (recOr K).val) := by
  rw [boundary_test K _ (onFace K false true) (by rw [Category.assoc, overFace]),
    weak_bz, IntervalRecOr.test, IntervalRecOr.original, Option.map_some]

example : test K cz (left ≫ onFace K false true ≫ liftFace) =
    (test K cz (onFace K false true ≫ liftFace)).map (left ≫ ·) :=
  natural K _ _ _
