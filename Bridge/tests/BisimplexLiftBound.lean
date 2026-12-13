import RzkBridge.BisimplexLiftBound
import RzkBridge.ReedyClassifiers

open CategoryTheory Limits Opposite Cardinal
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev square := bisimplex.{0} 1 1
private def projection : discrete.obj Bool ⟶ pointContext := pointContextIsTerminal.from _
private def base : square ⟶ pointContext := pointContextIsTerminal.from _

private theorem boolFibersSmall : HasSmallFibers projection Cardinal.aleph0.{1} := by
  intro m n b
  let : Finite (Fiber projection b) := by
    change Finite {e : Bool // (projection.app m).app n e = b}
    infer_instance
  simpa only [lift_aleph0, lift_lt_aleph0] using (lt_aleph0_of_finite (Fiber projection b))

private def boolLift (b : Bool) : {h : square ⟶ discrete.obj Bool // h ≫ projection = base} :=
  ⟨bisimplexMap (m := 1) (n := 1) b, pointContextIsTerminal.hom_ext _ _⟩

-- A positive-dimensional bisimplex admits two different lifts below the infinite bound.
example : Nontrivial {h : square ⟶ discrete.obj Bool // h ≫ projection = base} := by
  refine ⟨boolLift false, boolLift true, fun h => ?_⟩
  have equal := congrArg (fun l => bisimplexEquiv 1 1 (discrete.obj Bool) l.val) h
  have : false = true := by
    simpa only [boolLift, bisimplexMap, Equiv.apply_symm_apply] using equal
  contradiction

example : Cardinal.lift.{1} (Cardinal.mk {h : square ⟶ discrete.obj Bool // h ≫ projection = base}) <
    Cardinal.aleph0.{1} := by
  simpa only [lift_aleph0] using
    mk_lifts_lt_of_mono_bisimplex le_rfl (𝟙 square) projection boolFibersSmall base

private noncomputable abbrev generator := Functor.PushoutObjObj.ofHasPushout
  simplicialSpaceExternalProduct (SSet.boundary.{0} 1).ι (SSet.horn.{0} 1 0).ι

private theorem generator_mem : reedyGeneratingTrivialCofibrations generator.ι :=
  MorphismProperty.ofHoms.mk (⟨1, 0, 0⟩ : ℕ × (k : ℕ) × Fin (k + 2))

private noncomputable abbrev display := identityDisplay generator.pt one_lt_aleph0
private noncomputable abbrev y : square ⟶ square := 𝟙 square

-- The generator specialization gives the strict bound for an inhabited set of lifts.
example : Nonempty {h : pullback y generator.ι ⟶ display.total //
    h ≫ display.proj = pullback.snd y generator.ι} :=
  ⟨⟨pullback.snd y generator.ι, Category.comp_id _⟩⟩

example : Cardinal.mk {h : pullback y generator.ι ⟶ display.total //
    h ≫ display.proj = pullback.snd y generator.ι} < ℵ₀ := by
  simpa only [lift_id] using
    mk_lifts_lt_of_reedyGeneratingTrivialCofibrations le_rfl generator_mem display y

private abbrev emptySpace := discrete.obj PEmpty
private noncomputable def emptyIsInitial : IsInitial emptySpace :=
  Functor.isInitialConst _ (Functor.isInitialConst _ Types.isInitialPEmpty)
private noncomputable def emptyInclusion : emptySpace ⟶ square := emptyIsInitial.to _
private instance : Mono emptyInclusion := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun m =>
    (NatTrans.mono_iff_mono_app _).mpr fun n => (mono_iff_injective _).mpr ?_
  intro a _ _
  exact (a : PEmpty).elim
private def emptyProjection : emptySpace ⟶ pointContext := pointContextIsTerminal.from _

private theorem emptyFibersSmall : HasSmallFibers emptyProjection (1 : Cardinal.{0}) := by
  intro m n b
  let : IsEmpty (Fiber emptyProjection b) := ⟨fun e => (e.val : PEmpty).elim⟩
  simpa only [lift_id, mk_eq_zero] using (zero_lt_one : (0 : Cardinal.{0}) < 1)

private theorem emptyLiftCount :
    Cardinal.mk {h : emptySpace ⟶ emptySpace // h ≫ emptyProjection = emptyProjection} = 1 := by
  let : Subsingleton {h : emptySpace ⟶ emptySpace // h ≫ emptyProjection = emptyProjection} :=
    ⟨fun f g => Subtype.ext (emptyIsInitial.hom_ext f.val g.val)⟩
  let : Nonempty {h : emptySpace ⟶ emptySpace // h ≫ emptyProjection = emptyProjection} :=
    ⟨⟨𝟙 _, Category.id_comp _⟩⟩
  exact mk_eq_one _

-- All projection fibers are empty, but there is a unique lift from the empty subobject.
example : Mono emptyInclusion ∧ HasSmallFibers emptyProjection (1 : Cardinal.{0}) ∧
    ¬ Cardinal.mk {h : emptySpace ⟶ emptySpace // h ≫ emptyProjection = emptyProjection} < 1 :=
  ⟨inferInstance, emptyFibersSmall, by rw [emptyLiftCount]; exact lt_irrefl _⟩

#print axioms mk_lifts_lt_of_mono_bisimplex
#print axioms mk_lifts_lt_of_reedyGeneratingTrivialCofibrations
