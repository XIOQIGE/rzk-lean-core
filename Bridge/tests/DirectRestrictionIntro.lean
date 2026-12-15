import RzkBridge.DirectRestrictionIntro
import RzkBridge.DirectSoundness
import RzkBridge.TotalGuardObstruction

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Terms RzkBridge.Direct.Restricted
open RzkBridge.IntervalObstruction (L Γ A x y)
open RzkBridge.IntervalTelescope

namespace DirectRestrictionIntroTest

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

private abbrev G : Tel μ := ⟨context K, IntervalObstruction.telescope K⟩
private abbrev X := lookupTy K
private abbrev sx := older K
private abbrev sy := newest K
private def base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
private def hints : Hints := fun _ _ => none

private def points (B : BisimplicialSet.{0}) : Horizontal.Points Γ B where
  row {m n} _ := ⟨fun
    | 0 => .point (horizontalInterval.zero m.unop.len n.unop.len)
    | _+1 => .star, by
      intro i
      cases i
      · exact .point _
      · exact .star⟩
  ok := by intro _ _ _ _ h; cases h

private def onTop (B : BisimplicialSet.{0}) : Horizontal.Points (Γ.withFace .top) B where
  row := (points B).row
  ok := by
    intro _ _ _ φ h
    change φ ∈ [Tope.top] at h
    simp at h
    subst φ
    trivial

private def atlas : Horizontal.Atlas μ where
  points δ F := if e : Γ = δ then some (e ▸ points F.1)
    else if f : Γ.withFace .top = δ then some (f ▸ onTop F.1) else none
  covers _ _ _ _ := none

private def whole (F : Tel μ) : Cut atlas Γ F .top where
  F := F
  i := 𝟙 _
  mono := inferInstance
  horizontal := by intro _ _ _ _ z _; exact ⟨⟨z, rfl⟩⟩
  slots := Renames.refl F
  points := points F.1
  source := by simp [atlas]
  names := by intro _ _ z; exact ⟨fun _ => trivial, fun _ => ⟨⟨z, rfl⟩⟩⟩
  target := ⟨onTop F.1, by simp [atlas, show Γ ≠ Γ.withFace .top by decide], by
    intro _ _ _; rfl⟩

private def faces : Faces (atlas (μ := μ)) := fun δ F φ =>
  if e : Γ = δ then
    if f : Tope.top = φ then some (e ▸ f ▸ whole F) else none
  else none

private abbrev c := whole (G K)

private theorem env :
    telescope (L := L) K hμ HorizontalEnds.H Γ.types = some (G K) :=
  Mounted.prefixEval (Mounted.replay K hμ HorizontalEnds.H)

private theorem typeRead :
    evaluate (L := L) K hμ Γ.types (G K) A = some (X K) :=
  Mounted.readOld (Mounted.replay K hμ HorizontalEnds.H)

private theorem runTop {j : Nat} {s : Section (ordinalSplit μ) (X K)}
    (lookup : slot (G K) j = some ⟨X K, s⟩) :
    run (L := L) K hμ hints Γ.types (c K).F (.var j) =
      some ⟨(X K).reindex (c K).i, (ordinalComprehension μ).reindex (c K).i s⟩ :=
  Cut.var_on_face (c := c K) lookup

private abbrev topRead (s : Section (ordinalSplit μ) (X K)) :=
  (ordinalComprehension μ).reindex (c K).i s

private theorem boundaryTop {j : Nat} {s : Section (ordinalSplit μ) (X K)}
    (lookup : slot (G K) j = some ⟨X K, s⟩) :
    boundary (L := L) K hμ hints atlas (Γ.withFace .top) (c K).F
      ((X K).reindex (c K).i) (.var j) = some (topRead K s) :=
  Horizontal.branch_ok (ctx := Γ.withFace .top) (runTop K hμ lookup)

private def first :
    Introduction (L := L) K hμ hints faces base (c K) A x 1 (X K) (topRead K (sx K)) (sx K) := by
  have look := IntervalObstruction.lookup_x K
  have onFace := IntervalObstruction.first.assumeFace (φ := .top) rfl
  exact introduce (.restrictForm IntervalObstruction.form onFace) IntervalObstruction.first
    (env K hμ) (by simp [faces]) (env K hμ) (typeRead K hμ) look
    ⟨.inl (.termRefl onFace), runTop K hμ look, boundaryTop K hμ look, rfl⟩

private def second :
    Introduction (L := L) K hμ hints faces base (c K) A y 0 (X K) (topRead K (sy K)) (sy K) := by
  have look := IntervalObstruction.lookup_y K
  have onFace := IntervalObstruction.second.assumeFace (φ := .top) rfl
  exact introduce (.restrictForm IntervalObstruction.form onFace) IntervalObstruction.second
    (env K hμ) (by simp [faces]) (env K hμ) (typeRead K hμ) look
    ⟨.inr onFace.termEqRefl, runTop K hμ look, boundaryTop K hμ look, rfl⟩

example : Derivable Verify.limits (.hasType Γ x (.restrict A .top x)) := (first K hμ).raw
example : Derivable Verify.limits (.hasType Γ y (.restrict A .top y)) := (second K hμ).raw

private theorem trace_eq (s : Section (ordinalSplit μ) (X K)) :
    (c K).trace (X K) (topRead K s) = TotalGuardObstruction.prescription s := by
  have h := ((ordinalComprehension μ).pair_reindex (c K).i s).trans
    (Category.id_comp _)
  suffices ∀ (a b : TypedBoundary (𝟙 (G K).1) (X K).display.proj), a.val = b.val → a = b
    from this _ _ h
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e
  cases e
  rfl

private theorem table_eq (s : Section (ordinalSplit μ) (X K)) :
    (c K).table (X K) (topRead K s) = TotalGuardObstruction.restriction s := by
  generalize (c K).reedy (X K) (topRead K s) = q
  change (X K).restriction ((c K).trace (X K) (topRead K s)) q = _
  obtain e := trace_eq K s
  revert q
  rw [e]
  intro
  rfl

example : ((c K).output (X K) (topRead K (sx K))).restricted =
    ((c K).output (X K) (topRead K (sy K))).restricted :=
  (table_eq K (sx K)).trans
    ((TotalGuardObstruction.restriction_eq (sx K) (sy K)).trans (table_eq K (sy K)).symm)

private abbrev target : Tel μ := ⟨HorizontalEnds.H, .base (M := ordinalSplit μ) HorizontalEnds.H⟩
private abbrev σ := assign K false true

private theorem square : IsPullback (σ K) (whole (target (μ := μ))).i (c K).i (σ K) :=
  by
    change IsPullback (σ K) (𝟙 _) (𝟙 _) (σ K)
    exact IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩

private def pulledValue (s : Section (ordinalSplit μ) ((X K).reindex (σ K))) : Bool :=
  let value := s.transport (lookupTy_assign K false true)
  let color := value.val ≫ SelectedBool.read K 0 HorizontalEnds.H
  let vertex := (HorizontalEnds.ends.app zeroDegree).app zeroDegree false
  (color.app zeroDegree).app zeroDegree vertex

/-- The same cartesian test distinguishes the two leaves by actual forgetting. -/
private theorem mixed :
    let face := square K
    let d := whole (target (μ := μ))
    let ox := d.output ((X K).reindex (σ K)) ((c K).value (v := topRead K (sx K)) face)
    let oy := d.output ((X K).reindex (σ K)) ((c K).value (v := topRead K (sy K)) face)
    let zx := (c K).reindexLeaf face (first K hμ).leaf
    let zy := (c K).reindexLeaf face (second K hμ).leaf
    (pulledValue K ((ordinalComprehension μ).mapSection ox.forget zx.val),
      pulledValue K ((ordinalComprehension μ).mapSection oy.forget zy.val)) =
      (false, true) := by
  refine (congrArg₂ (fun u v => (pulledValue K u, pulledValue K v))
    ((c K).reindexLeaf (square K) (first K hμ).leaf).property
    ((c K).reindexLeaf (square K) (second K hμ).leaf).property).trans ?_
  simp only [pulledValue, older_assign, newest_assign, SelectedBool.value_read]
  rfl

/-- The actual y output is built and inhabited, but has no lift of the actual x lookup. -/
private theorem wrongLeaf :
    let oy := (c K).output (X K) (topRead K (sy K))
    build (L := L) K hμ hints faces base Γ (G K) A .top y = some oy ∧
    slot (G K) 1 = some ⟨X K, sx K⟩ ∧
    Nonempty (Section (ordinalSplit μ) oy.restricted) ∧
    IsEmpty (oy.Leaf (sx K)) := by
  refine ⟨(second K hμ).buildRead, IntervalObstruction.lookup_x K, ⟨(second K hμ).leaf.val⟩, ⟨?_⟩⟩
  intro z
  have e := Cut.leaf_boundary z
  change (ordinalComprehension μ).reindex (𝟙 _) (sx K) =
    (ordinalComprehension μ).reindex (𝟙 _) (sy K) at e
  have hx : (ordinalComprehension μ).reindex (𝟙 _) (sx K) = sx K := (ordinalComprehension μ).reindex_id (sx K)
  have hy : (ordinalComprehension μ).reindex (𝟙 _) (sy K) = sy K := (ordinalComprehension μ).reindex_id (sy K)
  rw [hx, hy] at e
  have colors := congrArg (fun s => pulledValue K ((ordinalComprehension μ).reindex (σ K) s)) e
  simp only [pulledValue, older_assign, newest_assign, SelectedBool.value_read] at colors
  exact Bool.false_ne_true colors

private abbrev ox := (c K).output (X K) (topRead K (sx K))
private abbrev oy := (c K).output (X K) (topRead K (sy K))

/-- Replace the restricted binder with x, retaining y at the first predecessor.
Both reads compute at their declared tables over the mixed test. -/
private theorem singleMixed :
    CheckedTermSubst L (Γ.withTerm (.restrict A .top x)) Γ.types (.single x) ∧
    (slot (push (G K) (ox K).restricted) 0).map (pull (σ K ≫ (first K hμ).singleMap)) =
      some (pull (σ K) ⟨(ox K).restricted, (first K hμ).leaf.val⟩) ∧
    (slot (push (G K) (ox K).restricted) 1).map (pull (σ K ≫ (first K hμ).singleMap)) =
      some (pull (σ K) ⟨X K, sy K⟩) := by
  obtain ⟨checked, reads⟩ := (first K hμ).single rfl
  exact ⟨checked, reads (σ K) 0, (reads (σ K) 1).trans
    (congrArg (Option.map (pull (σ K))) (IntervalObstruction.lookup_y K))⟩

/-- The two checked single replacements preserve their different colors on forgetting. -/
private theorem singleColors :
    CheckedTermSubst L (Γ.withTerm (.restrict A .top y)) Γ.types (.single y) ∧
    (pulledValue K ((ordinalComprehension μ).mapSection ((ox K).forget.reindex (σ K))
      ((ordinalComprehension μ).reindex (σ K) (first K hμ).leaf.val)),
      pulledValue K ((ordinalComprehension μ).mapSection ((oy K).forget.reindex (σ K))
        ((ordinalComprehension μ).reindex (σ K) (second K hμ).leaf.val))) = (false, true) := by
  refine ⟨((second K hμ).single rfl).1, (congrArg₂
    (fun u v => (pulledValue K u, pulledValue K v))
    ((first K hμ).single_forget (σ K)) ((second K hμ).single_forget (σ K))).trans ?_⟩
  simp only [pulledValue, older_assign, newest_assign, SelectedBool.value_read]
  rfl

/-- Rebuilding the target leaf from its pulled boundary gives the same assignment. -/
private theorem singleChange :
    let d := whole (target (μ := μ))
    let v := (c K).value (v := topRead K (sx K)) (square K)
    let z := d.introduce (X := (X K).reindex (σ K)) (v := v)
      ((c K).reindexLeaf_boundary (square K) (first K hμ).leaf)
    let e := congrArg Output.restricted ((c K).output_reindex
      (d := d) (v := topRead K (sx K)) (square K))
    (z.val.transport e.symm).val ≫
      ((ordinalComprehension μ).square (σ K) (ox K).restricted).map =
      σ K ≫ (first K hμ).singleMap :=
  (first K hμ).singleMap_change (square K) _

private theorem ambientSlots (large : μ.IsInaccessible) : Slots L K Γ.types (G K) := by
  cases Mounted.oldForm K large HorizontalEnds.H with
  | form ready _ =>
    cases ready with
    | context t _ _ =>
      obtain ⟨G, read, _, slots, _⟩ := t.compute (hμ := large) HorizontalEnds.H
      exact Option.some.inj (read.symm.trans (env K large)) ▸ slots

/-- A whole-face restriction has a unique section, while the original slots have two colors. -/
private theorem separated (s : Section (ordinalSplit μ) (X K)) :
    X K ≠ (c K).table (X K) (topRead K s) := by
  intro e
  have h := e.trans (table_eq K s)
  apply TotalGuardObstruction.older_ne_newest K
  have same := TotalGuardObstruction.section_unique s ((sx K).transport h) ((sy K).transport h)
  exact (Section.transport_trans h h.symm (sx K)).symm.trans
    ((congrArg (Section.transport h.symm) same).trans (Section.transport_trans h h.symm (sy K)))

/-- The raw variable evaluator reads the ambient entry and cannot provide the
restricted image reads for the very same checked replacement and assignment. -/
private theorem singleControl :
    run (L := L) K hμ hints Γ.types (G K) x = some ⟨X K, sx K⟩ ∧
    ¬ Images (L := L) K hμ hints (push (G K) (ox K).restricted) (G K) Γ.types
      (.single x) (first K hμ).singleMap := by
  refine ⟨(first K hμ).lookup, ?_⟩
  intro images
  exact separated K (sx K) ((first K hμ).single_images_table (ambientSlots K hμ) images)

#print axioms Cut.var_on_face
#print axioms Cut.introduce
#print axioms Cut.leaf_unique
#print axioms Cut.leaf_boundary
#print axioms introduce
#print axioms Cut.reindexLeaf
#print axioms Cut.reindexLeaf_boundary
#print axioms Introduction.action
#print axioms Introduction.singleMap
#print axioms Introduction.singleMap_over
#print axioms Introduction.singleRead
#print axioms Introduction.single
#print axioms Introduction.single_forget
#print axioms Introduction.single_boundary
#print axioms Introduction.singleMap_change
#print axioms Introduction.single_images_table
#print axioms first
#print axioms second
#print axioms mixed
#print axioms wrongLeaf
#print axioms singleMixed
#print axioms singleColors
#print axioms singleChange
#print axioms ambientSlots
#print axioms separated
#print axioms singleControl

end

end DirectRestrictionIntroTest
