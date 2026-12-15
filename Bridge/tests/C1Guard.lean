import RzkBridge.C1Guard
import RzkBridge.HorizontalEnds

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.C1Guard
open RzkBridge.HorizontalEnds
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev vertical : SSet.{0} ⥤ BisimplicialSet.{0} := Functor.const Degree
private abbrev L := vertical.obj ((SSet.horn 1 0 : SSet.{0}))
private abbrev N := vertical.obj (Δ[1] : SSet.{0})
private abbrev h := vertical.map (SSet.horn.{0} 1 0).ι

private theorem testAnodyne : ColumnAnodyne h := fun _ => SSet.anodyneExtensions.horn_ι 0

namespace HorizontalGuard

private abbrev toPoint : H ⟶ Pt := pointContextIsTerminal.from H
private abbrev bitsToPoint : Bit ⟶ Pt := pointContextIsTerminal.from Bit
private abbrev q : pullback toPoint bitsToPoint ⟶ H := pullback.fst _ _

private theorem qReedy : IsReedyFibration q :=
  isReedyFibration_of_isPullback (IsPullback.of_hasPullback toPoint bitsToPoint).flip
    ((isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
      (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1)

/-- Prescribe the left color false and the right color true in the Boolean display. -/
private def prescription : TypedBoundary ends q :=
  ⟨pullback.lift ends (𝟙 Bit) (pointContextIsTerminal.hom_ext _ _), pullback.lift_fst _ _ _⟩

example : Good ends := good_horizontal (k := inclusion) horizontalSquare

-- The prescription has distinct typed values on its two endpoint pieces.
example : left ≫ prescription.val ≠ right ≫ prescription.val := by
  intro eq
  apply left_ne_right
  have read : prescription.val ≫ pullback.snd toPoint bitsToPoint = 𝟙 Bit :=
    pullback.lift_snd _ _ _
  simpa only [Category.assoc, read, Category.comp_id] using
    congrArg (· ≫ pullback.snd toPoint bitsToPoint) eq

-- The horizontal top edge lies outside the prescribed union.
example : ¬ Nonempty (Fiber ends (m := op ⦋1⦌) (n := op ⦋0⦌)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
  rintro ⟨⟨b, e⟩⟩
  change Bool at b
  have first := congrArg (fun s : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) => s 0) e
  have last := congrArg (fun s : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) => s 1) e
  change (if b then 1 else 0 : Fin 2) = 0 at first
  change (if b then 1 else 0 : Fin 2) = 1 at last
  exact (by decide : (0 : Fin 2) ≠ 1) (first.symm.trans last)

private abbrev σ : N ⟶ H := pointContextIsTerminal.from N ≫ left ≫ ends
private abbrev face := IsPullback.of_hasPullback ends σ
private abbrev display := IsPullback.of_hasPullback q σ

example : Good (pullback.snd ends σ) :=
  (good_horizontal (k := inclusion) horizontalSquare).of_isPullback face

example : ColumnAnodyne (relativeInclusion prescription h σ) :=
  relativeInclusion_anodyne prescription reflectsVertical testAnodyne σ

-- This is a nonidentity parameter test, with a vertical 1-simplex in the new base.
example : IsReedyFibration (prescription.pull face display).proj ∧
    ColumnAnodyne (relativeInclusion (prescription.pull face display) h (𝟙 N)) :=
  typed_pull prescription reflectsVertical qReedy face display testAnodyne (𝟙 N)

example : Arrow.mk (relativeInclusion (prescription.pull face display) h (𝟙 N)) ≅
    Arrow.mk (relativeInclusion prescription h ((𝟙 N) ≫ σ)) :=
  relativeInclusion_pull prescription face display h (𝟙 N)

example : (prescription.pull face display).val ≫ pullback.fst q σ =
    pullback.fst ends σ ≫ prescription.val :=
  prescription.pull_val face display

private def pickLeft (X : BisimplicialSet.{0}) : X ⟶ Bit :=
  pointContextIsTerminal.from X ≫ left

private theorem pickLeft_precomp {A B : BisimplicialSet.{0}} (u : A ⟶ B) :
    u ≫ pickLeft B = pickLeft A := by
  unfold pickLeft
  rw [← Category.assoc, pointContextIsTerminal.hom_ext (u ≫ pointContextIsTerminal.from B)
    (pointContextIsTerminal.from A)]

private def chosenSection : SmallReedyDisplay.Over prescription.proj (h ≫ σ) :=
  ⟨pickLeft L ≫ prescription.boundary, by
    rw [Category.assoc, prescription.cartesian.w, Category.id_comp]
    change pickLeft L ≫ ends = h ≫ pointContextIsTerminal.from N ≫ left ≫ ends
    rw [← Category.assoc (pointContextIsTerminal.from N), ← Category.assoc h]
    change pickLeft L ≫ ends = (h ≫ pickLeft N) ≫ ends
    rw [pickLeft_precomp]⟩

-- The prescribed relative square has a lift given by the selected branch.
private theorem chosen_branch_lift : (relativeTest prescription chosenSection).HasLift := by
  apply (relativeTest_hasLift_iff prescription chosenSection).2
  refine CommSq.HasLift.mk' ⟨pickLeft N ≫ prescription.boundary, ?_, ?_⟩
  · change h ≫ pickLeft N ≫ prescription.boundary = pickLeft L ≫ prescription.boundary
    rw [← Category.assoc, pickLeft_precomp]
  · rw [Category.assoc, prescription.cartesian.w, Category.id_comp]
    exact Category.assoc _ _ _

end HorizontalGuard

namespace VerticalGuard

private abbrev endpoint := vertical.map (SSet.stdSimplex.δ.{0} (0 : Fin 2))

-- An ordinary vertical vertex is mono, but it does not pass the goodness test.
example : Mono endpoint := inferInstance

private abbrev baseFace := IsPullback.of_hasPullback (𝟙 N) endpoint
private abbrev overlap := IsPullback.of_hasPullback h (pullback.fst (𝟙 N) endpoint)

private theorem disjoint (n : Degree)
    (x : ((pullback h (pullback.fst (𝟙 N) endpoint)).obj zeroDegree).obj n) : False := by
  obtain ⟨⟨n⟩⟩ := n
  let a := ((pullback.fst h (pullback.fst (𝟙 N) endpoint)).app zeroDegree).app (op ⦋n⦌) x
  let b := ((pullback.snd h (pullback.fst (𝟙 N) endpoint)).app zeroDegree).app (op ⦋n⦌) x
  let t := ((pullback.snd (𝟙 N) endpoint).app zeroDegree).app (op ⦋n⦌) b
  change (Δ[0] : SSet.{0}).obj (op ⦋n⦌) at t
  have eq : a.val = (SSet.stdSimplex.δ.{0} (0 : Fin 2)).app _ t :=
    (types_congr_hom (NatTrans.congr_app (NatTrans.congr_app overlap.w zeroDegree) _) x).trans
      (types_congr_hom (NatTrans.congr_app (NatTrans.congr_app baseFace.w zeroDegree) _) b)
  obtain ⟨i, hi, miss⟩ := (SSet.mem_horn_iff_notMem_range a.val (0 : Fin 2)).mp a.property
  have : i = 1 := by fin_cases i <;> simp_all
  subst i
  apply miss
  refine ⟨0, ?_⟩
  rw [eq]
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (t 0) = 1
  rw [Fin.eq_zero (t 0)]
  decide

private abbrev emptySSet : SSet.{0} := (Functor.const Degree).obj Empty
private abbrev pointSSet : SSet.{0} := (Functor.const Degree).obj PUnit
private abbrev emptyToPoint : emptySSet ⟶ pointSSet :=
  (Functor.const Degree).map (↾Empty.elim)

private theorem emptyFibration : SSet.modelCategoryQuillen.J.rlp emptyToPoint := by
  intro L M i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨v⟩⟩ := hi
  refine ⟨fun {f _} _ => ?_⟩
  obtain ⟨k, hk⟩ := exists_ne v
  let a : ((SSet.horn (n + 1) v : SSet.{0})).obj (op ⦋n⦌) :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k),
      (SSet.objEquiv_symm_δ_mem_horn_iff k v).mpr hk⟩
  exact Empty.elim (f.app _ a)

private theorem verticalEndpoint_not_good : ¬ Good endpoint := by
  intro good
  let i := pullback.snd h (pullback.fst (𝟙 N) endpoint)
  have bad := good baseFace overlap testAnodyne zeroDegree
  rw [SSet.anodyneExtensions_eq_llp_rlp] at bad
  let z : (pullback h (pullback.fst (𝟙 N) endpoint)).obj zeroDegree ⟶ emptySSet :=
    { app n := ↾fun x => (disjoint n x).elim
      naturality := by intros; ext x; exact (disjoint _ x).elim }
  let g : (pullback (𝟙 N) endpoint).obj zeroDegree ⟶ pointSSet :=
    { app _ := ↾fun _ => PUnit.unit
      naturality := by intros; rfl }
  let square : CommSq z (i.app zeroDegree) emptyToPoint g :=
    ⟨by ext n x; exact (disjoint n x).elim⟩
  let : square.HasLift := (bad _ emptyFibration).sq_hasLift square
  let t := pullback.lift endpoint (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  let v : (Δ[0] : SSet.{0}).obj (op ⦋0⦌) := SSet.stdSimplex.obj₀Equiv.symm 0
  exact Empty.elim (square.lift.app (op ⦋0⦌) ((t.app zeroDegree).app (op ⦋0⦌) v))

end VerticalGuard

#print axioms good_of_reflectsVertical
#print axioms good_horizontal
#print axioms Good.of_isPullback
#print axioms good_coveredUnion
#print axioms relativeTest
#print axioms relativeTest_hasLift_iff
#print axioms relativeInclusion_anodyne
#print axioms relativeInclusion_pull
#print axioms typed_pull
#print axioms HorizontalGuard.chosen_branch_lift
#print axioms VerticalGuard.verticalEndpoint_not_good
