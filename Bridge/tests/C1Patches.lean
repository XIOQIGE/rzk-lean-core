import RzkBridge.C1Patches
import RzkBridge.ReedyClassifiers
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Limits LeanFormalizations.CompleteSegalSpaces
open RzkBridge RzkBridge.SmallReedyDisplay

namespace C1PatchesExample

noncomputable section

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev X := discrete.obj (Fin 5)
private abbrev U := discrete.obj (Fin 4)
private abbrev W := discrete.obj PUnit
private abbrev E := discrete.obj (Fin 5 × Bool)
private abbrev zero : Degree := Opposite.op (SimplexCategory.mk 0)

private def castPoint : Fin 4 ⟶ Fin 5 := ↾Fin.castSucc
private abbrev j : U ⟶ X := discrete.map castPoint
private abbrev q : E ⟶ X := discrete.map (↾Prod.fst)

private instance : Mono castPoint := (mono_iff_injective _).mpr (Fin.castSucc_injective 4)

-- The three ordered pieces have underlying points {0,1}, {1,2}, {2,3}.
private def point (i : Fin 3) : Bool ⟶ Fin 4 :=
  ↾fun b => if b then i.succ else i.castSucc

private instance (i : Fin 3) : Mono (point i) := (mono_iff_injective _).mpr (by
  intro a b
  fin_cases i <;> cases a <;> cases b <;> decide)

private def patches : OrderedPatchCover U 3 where
  Piece _ := discrete.obj Bool
  inc i := discrete.map (point i)
  mono i := inferInstanceAs (Mono (discrete.map (point i)))
  covers := by
    intro m n x
    change Fin 4 at x
    fin_cases x
    · exact ⟨0, ⟨⟨false, rfl⟩⟩⟩
    · exact ⟨0, ⟨⟨true, rfl⟩⟩⟩
    · exact ⟨1, ⟨⟨true, rfl⟩⟩⟩
    · exact ⟨2, ⟨⟨true, rfl⟩⟩⟩

private def label (outside : Bool) (x : Fin 5) : Bool :=
  if x = 4 then outside else x == 1

private def leaf (outside : Bool) : Over q (𝟙 X) :=
  ⟨discrete.map (↾fun x => (x, label outside x)), rfl⟩

private def a : patches.Values j q := fun i =>
  ⟨patches.inc i ≫ j ≫ (leaf false).val, by
    simp only [Category.assoc, (leaf false).property, Category.comp_id]⟩

private theorem matchA : patches.Matches a := by
  intro i h
  change pullback.fst _ _ ≫ patches.inc i ≫ j ≫ (leaf false).val =
    pullback.snd _ _ ≫ patches.inc h ≫ j ≫ (leaf false).val
  rw [← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc]

private theorem agreesLeaf (outside : Bool) (i : Fin 3) : (a i).Agrees (leaf outside) := by
  have eq : patches.inc i ≫ j ≫ (leaf outside).val = (a i).val := by
    ext m n x
    change (castPoint (point i x), label outside (castPoint (point i x))) =
      (castPoint (point i x), label false (castPoint (point i x)))
    have hx : castPoint (point i x) ≠ 4 := by
      intro h
      have e := congrArg Fin.val h
      change (point i x).val = 4 at e
      omega
    simp [label, hx]
  intro D s x h
  rw [Category.comp_id] at h
  rw [h]
  simp only [Category.assoc, eq]

private abbrev solution (outside : Bool) : Over (patches.glue a matchA).proj (𝟙 X) :=
  (patches.sections a matchA (𝟙 X)).symm ⟨leaf outside, agreesLeaf outside⟩

-- The last coordinate is outside the union. Forgetting retains the actual
-- ambient value of each solution there, even though their patches agree.
example (outside : Bool) :
    (((patches.eval a matchA (solution outside) (𝟙 X)).val.app zero).app zero (4 : Fin 5)).2 =
      outside := by
  rw [patches.eval_abstract]
  rfl

private def pointProjection (A : Type) : A ⟶ PUnit := ↾fun _ => PUnit.unit

private theorem qReedy : IsReedyFibration q := by
  have square : IsPullback (↾Prod.snd : Fin 5 × Bool ⟶ Bool) (↾Prod.fst)
      (pointProjection Bool) (pointProjection (Fin 5)) := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    exact ⟨rfl, fun _ _ h => Prod.ext h.2 h.1, fun b x _ => ⟨(x, b), rfl, rfl⟩⟩
  have h : discrete.map (pointProjection Bool) = pointContextIsTerminal.from _ :=
    pointContextIsTerminal.hom_ext _ _
  have colorReedy : IsReedyFibration (discrete.map (pointProjection Bool)) := by
    rw [h]
    exact (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
      (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  exact isReedyFibration_of_isPullback (square.map discrete) colorReedy

-- All pieces are constant in the vertical simplicial direction.
example : IsReedyFibration (patches.glue a matchA).proj := by
  apply patches.reedy a matchA _ qReedy
  intro i m n n' β y h
  exact h

private def slot (i : Fin 3) (b : Bool) : W ⟶ patches.Piece i :=
  discrete.map (↾fun _ => b)

private def atUnion : PUnit ⟶ Fin 4 := ↾fun _ => 1
private abbrev p : W ⟶ U := discrete.map atUnion
private abbrev σ : W ⟶ X := p ≫ j

-- The original first position contains 0 and the second one does not.
example : Nonempty (Fiber (patches.inc 0) (m := zero) (n := zero) (0 : Fin 4)) ∧
    ¬ Nonempty (Fiber (patches.inc 1) (m := zero) (n := zero) (0 : Fin 4)) := by
  refine ⟨⟨⟨false, rfl⟩⟩, ?_⟩
  rintro ⟨⟨b, hb⟩⟩
  change point 1 b = 0 at hb
  cases (b : Bool) <;> revert hb <;> decide

private theorem face : IsPullback p (𝟙 W) j σ := by
  have h : IsPullback atUnion (𝟙 PUnit) castPoint (atUnion ≫ castPoint) := by
    apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro x y w
    exact ⟨y, (Fin.castSucc_injective 4 w).symm, rfl⟩
  have square := h.map discrete
  rw [CategoryTheory.Functor.map_id discrete PUnit,
    CategoryTheory.Functor.map_comp discrete atUnion castPoint] at square
  exact square

private abbrev E' := pullback q σ
private abbrev q' : E' ⟶ W := pullback.snd q σ
private abbrev e : E' ⟶ E := pullback.fst q σ
private theorem ambient : IsPullback e q' q σ := IsPullback.of_hasPullback q σ

private abbrev new := patches.pull p
private abbrev a' := patches.pullValues a face ambient
private theorem matchA' : new.Matches a' := patches.pull_matches a matchA face ambient

private def newSlot (i : Fin 3) (b : Bool) (h : slot i b ≫ patches.inc i = p) :
    W ⟶ new.Piece i :=
  (patches.pieceSquare p i).lift (slot i b) (𝟙 W) (by rwa [Category.id_comp])

private theorem newSlot_inc (i : Fin 3) (b : Bool) (h : slot i b ≫ patches.inc i = p) :
    newSlot i b h ≫ new.inc i = 𝟙 W :=
  (patches.pieceSquare p i).lift_snd _ _ _

private abbrev newLeft := newSlot 0 true rfl
private abbrev newRight := newSlot 1 false rfl

private theorem newLeft_inc : newLeft ≫ new.inc 0 = 𝟙 W := newSlot_inc 0 true rfl

private theorem newRight_inc : newRight ≫ new.inc 1 = 𝟙 W := newSlot_inc 1 false rfl

-- At the substituted tuple both positions have the whole test domain as
-- their image. Their values agree on this actual overlap.
example : newLeft ≫ (a' 0).val = newRight ≫ (a' 1).val :=
  new.forced_choices a' matchA' newLeft newRight (by
    rw [← Category.assoc, ← Category.assoc, newLeft_inc, newRight_inc])

private abbrev b' := new.glue a' matchA'

-- Evaluate an arbitrary solution at that tuple after substitution. Both
-- choices give the prescribed true, and the transported solution reads it too.
example (z : Over b'.proj (𝟙 W)) :
    let value := (new.eval a' matchA' z (𝟙 W)).val
    value = newRight ≫ (a' 1).val ∧
      (((value ≫ e).app zero).app zero PUnit.unit).2 = true ∧
      ∃ (z₀ : Over (patches.glue a matchA).proj (𝟙 W ≫ σ)),
        value ≫ e = (patches.eval a matchA z₀ (𝟙 W)).val := by
  intro value
  have hr : value = newRight ≫ (a' 1).val :=
    new.eval_forced a' matchA' z (𝟙 W) 1 newRight (by
      rw [← Category.assoc, newRight_inc])
  refine ⟨hr, ?_, ?_⟩
  · have hval : (a' 1).val ≫ e = patches.pieceMap p 1 ≫ (a 1).val :=
      (a 1).pull_val ((patches.pieceSquare p 1).paste_vert face) ambient
    rw [hr, Category.assoc, hval, ← Category.assoc,
      show newRight ≫ patches.pieceMap p 1 = slot 1 false from
        (patches.pieceSquare p 1).lift_fst _ _ _]
    rfl
  · obtain ⟨d, square, forget⟩ := patches.pull_restriction a matchA face ambient
    exact ⟨sectionsOfPullback square (𝟙 W) z,
      patches.eval_pull a matchA face ambient (𝟙 W) square forget z⟩

-- There is an actual solution over the substituted point, obtained by
-- pulling back the specified ambient section.
example : Nonempty (Over b'.proj (𝟙 W)) := by
  obtain ⟨_, square, _⟩ := patches.pull_restriction a matchA face ambient
  let old := precompose (solution false) σ
  have oldTyped : Over (patches.glue a matchA).proj (𝟙 W ≫ σ) :=
    ⟨old.val, by rw [old.property, Category.comp_id, Category.id_comp]⟩
  exact ⟨(sectionsOfPullback square (𝟙 W)).symm oldTyped⟩

-- Changing just one of the values at the overlap rules out compatibility.
private def bad : patches.Values j q := fun i =>
  if i = 1 then
    ⟨discrete.map (↾fun x => (castPoint (point i x), false)), rfl⟩
  else a i

example : ¬ patches.Matches bad := by
  intro h
  have eq := h.on_overlap (slot 0 true) (slot 1 false) rfl
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app eq zero) zero) PUnit.unit
  have colors := congrArg Prod.snd e
  change (true : Bool) = false at colors
  exact Bool.noConfusion colors

#print axioms OrderedPatchCover.Matches.on_overlap
#print axioms OrderedPatchCover.glue
#print axioms OrderedPatchCover.glue_inc
#print axioms OrderedPatchCover.glue_unique
#print axioms OrderedPatchCover.glue_agrees_iff
#print axioms OrderedPatchCover.sections
#print axioms OrderedPatchCover.sections_val
#print axioms OrderedPatchCover.eval_forced
#print axioms OrderedPatchCover.eval_abstract
#print axioms OrderedPatchCover.forced_choices
#print axioms OrderedPatchCover.reedy
#print axioms OrderedPatchCover.pull_matches
#print axioms OrderedPatchCover.pull_glue
#print axioms OrderedPatchCover.pull_restriction
#print axioms OrderedPatchCover.eval_pull

end
end C1PatchesExample
