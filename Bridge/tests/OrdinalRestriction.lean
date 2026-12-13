import RzkBridge.OrdinalRestrictionTerms
import RzkBridge.OrdinalSections
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private abbrev S := pointContext.{0}
private abbrev Γ := constantDiscrete Bool

private def vertex (b : Bool) :
    (Functor.const Degree : Type ⥤ SSet.{0}).obj PUnit ⟶
      (Functor.const Degree : Type ⥤ SSet.{0}).obj Bool :=
  (Functor.const Degree : Type ⥤ SSet.{0}).map (↾fun (_ : PUnit) => b)

private abbrev endpoint (b : Bool) : S ⟶ Γ := verticallyDiscrete.map (vertex b)
private abbrev j := endpoint true

private instance : IsSplitMono (vertex true) :=
  IsSplitMono.mk' ⟨(Functor.const Degree : Type ⥤ SSet.{0}).map (↾fun _ => PUnit.unit), rfl⟩

private theorem horizontalFace : IsPullback (𝟙 S) j (verticallyDiscrete.map (vertex true)) (𝟙 Γ) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

private instance : Mono j := mono_horizontal (i := vertex true) horizontalFace

example : ¬ Function.Surjective (fun x : PUnit => (j.app zeroDegree).app zeroDegree x) := by
  rintro onto
  obtain ⟨_, h⟩ := onto false
  exact Bool.noConfusion (show true = false from h)

private def boolProjection : Γ ⟶ S := pointContextIsTerminal.from Γ

private def boolFiber {m n : Degree} (x : (S.obj m).obj n) : Fiber boolProjection x ≃ Bool :=
  ⟨Subtype.val, fun b => ⟨b, Subsingleton.elim (α := PUnit) _ _⟩,
    fun _ => Subtype.ext rfl, fun _ => rfl⟩

private abbrev boolDisplay : SmallReedyDisplay S ℵ₀ where
  total := Γ
  proj := boolProjection
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small x := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (boolFiber x), Cardinal.mk_bool]
    exact Cardinal.ofNat_lt_aleph0

private def bools : OrdinalFamily ℵ₀ Γ :=
  OrdinalFamily.ofCharts boolDisplay (boolDisplay.ordinalCharts le_rfl)

private abbrev A := bools.U Γ

private def ambientFiber {m n : Degree} (x : (Γ.obj m).obj n) : Fiber A.display.proj x ≃ Bool :=
  (fiberEquiv (bools.cartesian Γ) x).trans (boolFiber _)

private theorem ambientSmall : A.Small 3 := by
  intro m n x
  rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr (ambientFiber x), Cardinal.mk_bool]
  exact Nat.cast_lt.2 (by decide : (2 : ℕ) < 3)

private def liftLabel (base label : Bool) : SmallReedyDisplay.Over A.display.proj (endpoint base) :=
  let square := bools.cartesian Γ
  ⟨square.lift (endpoint label) (endpoint base) (pointContextIsTerminal.hom_ext _ _),
    square.lift_snd _ _ _⟩

-- Prescribe the label false over the true vertex of the selected family.
private def a : TypedBoundary j A.display.proj :=
  ⟨(liftLabel true false).val, (liftLabel true false).property⟩

private theorem ha : IsReedyFibration a.proj :=
  a.horizontal_reedy (i := vertex true) horizontalFace A.display.reedy

-- Substituting along the inclusion makes the prescribed face the whole base.
private theorem face : IsPullback (𝟙 S) (𝟙 S) j j :=
  IsPullback.of_horiz_isIso_mono ⟨rfl⟩

private abbrev b := a.pull face (A.display_reindex j)

private theorem hb : IsReedyFibration b.proj :=
  isReedyFibration_of_isPullback (a.pull_cartesian face (A.display_reindex j)) ha

private abbrev restricted := A.restriction a ha
private abbrev substituted := (A.reindex j).restriction b hb

private theorem selectedTrueFiber :
    Cardinal.mk (Fiber restricted.display.proj (m := zeroDegree) (n := zeroDegree) true) = 1 := by
  let point : Fiber (𝟙 S) (m := zeroDegree) (n := zeroDegree) PUnit.unit ≃ PUnit :=
    ⟨Subtype.val, fun u => ⟨u, Subsingleton.elim (α := PUnit) _ _⟩,
      fun _ => Subtype.ext rfl, fun _ => rfl⟩
  let comparison := fiberEquiv (A.restriction_pullback a ha) (m := zeroDegree) (n := zeroDegree) true
  let faceFiber := fiberEquiv a.cartesian (m := zeroDegree) (n := zeroDegree) PUnit.unit
  exact (Cardinal.mk_congr (comparison.symm.trans (faceFiber.symm.trans point))).trans Cardinal.mk_punit

-- The prescription shrinks the actual selected fiber from two elements to one.
example : Cardinal.mk (Fiber A.display.proj (m := zeroDegree) (n := zeroDegree) true) = 2 ∧
    Cardinal.mk (Fiber restricted.display.proj (m := zeroDegree) (n := zeroDegree) true) = 1 :=
  ⟨(Cardinal.mk_congr (ambientFiber true)).trans Cardinal.mk_bool, selectedTrueFiber⟩

example : restricted.Small 3 := A.restriction_small a ha ambientSmall

example : ¬ restricted.Small 1 := by
  intro small
  have bound := small (m := zeroDegree) (n := zeroDegree) true
  rw [Cardinal.lift_id, Cardinal.lift_id, selectedTrueFiber] at bound
  exact (lt_irrefl _) bound

private theorem agreesAtFalse (label : Bool) : a.Agrees (liftLabel false label) := by
  intro D i x h
  ext m n t
  have eq := congrArg (fun f : D ⟶ Γ => (f.app m).app n t) h
  exact Bool.noConfusion (show false = true from eq)

private def liftOutside (label : Bool) : SmallReedyDisplay.Over a.proj (endpoint false) :=
  (a.sections _).symm ⟨liftLabel false label, agreesAtFalse label⟩

private theorem liftOutside_label (label : Bool) :
    (liftOutside label).val ≫ a.forget ≫ bools.map Γ = endpoint label := by
  have h : (liftOutside label).val ≫ a.forget = (liftLabel false label).val :=
    congrArg (fun z => z.val.val) ((a.sections _).apply_symm_apply ⟨_, agreesAtFalse label⟩)
  rw [← Category.assoc, h]
  exact (bools.cartesian Γ).lift_fst _ _ _

-- Both Boolean labels still occur in the selected fiber over the false vertex.
example : Cardinal.mk (Fiber restricted.display.proj (m := zeroDegree) (n := zeroDegree) false) = 2 := by
  let forget : Fiber a.proj (m := zeroDegree) (n := zeroDegree) false →
      Fiber A.display.proj (m := zeroDegree) (n := zeroDegree) false :=
    fun z => ⟨(a.forget.app zeroDegree).app zeroDegree z.val, z.property⟩
  let coord := ambientFiber (m := zeroDegree) (n := zeroDegree) false
  let comparison := fiberEquiv (A.restriction_pullback a ha) (m := zeroDegree) (n := zeroDegree) false
  have inj : Function.Injective forget := fun _ _ h => Subtype.ext
    (injective_of_mono ((a.forget.app zeroDegree).app zeroDegree) (congrArg Subtype.val h))
  have surj : Function.Surjective (coord ∘ forget) := by
    intro label
    let z := liftOutside label
    refine ⟨⟨(z.val.app zeroDegree).app zeroDegree PUnit.unit,
      congrArg (fun f : S ⟶ Γ => (f.app zeroDegree).app zeroDegree PUnit.unit) z.property⟩, ?_⟩
    exact congrArg (fun f : S ⟶ Γ => (f.app zeroDegree).app zeroDegree PUnit.unit)
      (liftOutside_label label)
  exact (Cardinal.mk_congr (comparison.symm.trans
    (Equiv.ofBijective _ ⟨coord.injective.comp inj, surj⟩))).trans Cardinal.mk_bool

private theorem selected_reindex : restricted.reindex j = substituted :=
  A.restriction_reindex a ha face hb

example : Cardinal.mk (Fiber substituted.display.proj (m := zeroDegree) (n := zeroDegree) PUnit.unit) = 1 := by
  rw [← selected_reindex]
  exact (Cardinal.mk_congr (fiberEquiv (restricted.display_reindex j) PUnit.unit)).trans selectedTrueFiber

open Semantics

private abbrev model := ordinalSplit Cardinal.aleph0.{0}
private abbrev comprehension := ordinalComprehension Cardinal.aleph0.{0}

private def constantSection (label : Bool) : Section model A :=
  (bools.sections Γ).symm (pointContextIsTerminal.from Γ ≫ endpoint label)

private theorem constantSection_label (label : Bool) :
    (constantSection label).val ≫ bools.map Γ = pointContextIsTerminal.from Γ ≫ endpoint label :=
  (bools.sections Γ).apply_symm_apply _

private theorem constantSection_at_face (label : Bool) :
    j ≫ (constantSection label).val = (liftLabel true label).val := by
  apply (bools.cartesian Γ).hom_ext
  · rw [Category.assoc, constantSection_label, ← Category.assoc,
      pointContextIsTerminal.comp_from, pointContextIsTerminal.from_self, Category.id_comp]
    exact ((bools.cartesian Γ).lift_fst _ _ _).symm
  · rw [Category.assoc, show (constantSection label).val ≫ A.display.proj = 𝟙 Γ from
      (constantSection label).property, Category.comp_id]
    exact (liftLabel true label).property.symm

private def compatible : {z : Section model A // j ≫ z.val = a.val} :=
  ⟨constantSection false, constantSection_at_face false⟩

private def introduced : Section model restricted :=
  (A.restrictionSections a ha).symm compatible

private theorem introduced_recovers :
    (A.restrictionSections a ha introduced).val = constantSection false :=
  congrArg Subtype.val ((A.restrictionSections a ha).apply_symm_apply compatible)

-- Introducing the matching section and forgetting gives back that section.
example : comprehension.mapSection (A.restrictionForget a ha) introduced = constantSection false :=
  (A.restrictionSections_apply a ha introduced).symm.trans introduced_recovers

example : comprehension.reindex j (comprehension.mapSection (A.restrictionForget a ha) introduced) =
    comprehension.unpair j A ⟨a.val, a.over⟩ :=
  (congrArg (comprehension.reindex j) (A.restrictionSections_apply a ha introduced).symm).trans
    (A.restriction_compute a ha introduced)

private def introducedSubst : Section model substituted :=
  (comprehension.reindex j introduced).transport selected_reindex

example : introducedSubst = ((A.reindex j).restrictionSections b hb).symm
    ⟨comprehension.reindex j compatible.val, A.restriction_agrees_reindex a face compatible⟩ :=
  A.restrictionIntro_reindex a ha face hb compatible

private theorem introducedSubst_forget :
    comprehension.mapSection ((A.reindex j).restrictionForget b hb) introducedSubst =
      comprehension.reindex j (constantSection false) :=
  ((A.reindex j).restrictionSections_apply b hb introducedSubst).symm.trans
    ((A.restrictionSections_reindex a ha face hb introduced).trans
      (congrArg (comprehension.reindex j) introduced_recovers))

-- After substitution along the true vertex, the recovered label is still false.
example : (comprehension.mapSection ((A.reindex j).restrictionForget b hb) introducedSubst).val ≫
    A.property.regular.reindexMap j ≫ bools.map Γ = endpoint false := by
  have mapped : (comprehension.reindex j (constantSection false)).val ≫
      A.property.regular.reindexMap j = j ≫ (constantSection false).val :=
    comprehension.pair_reindex j (constantSection false)
  calc
    _ = (comprehension.reindex j (constantSection false)).val ≫
        A.property.regular.reindexMap j ≫ bools.map Γ :=
      congrArg (fun z : Section model (A.reindex j) =>
        z.val ≫ A.property.regular.reindexMap j ≫ bools.map Γ) introducedSubst_forget
    _ = (liftLabel true false).val ≫ bools.map Γ :=
      (Category.assoc _ _ _).symm.trans (congrArg (fun f : S ⟶ A.display.total =>
        f ≫ bools.map Γ) (mapped.trans (constantSection_at_face false)))
    _ = endpoint false := (bools.cartesian Γ).lift_fst _ _ _

-- The ambient true section disagrees at the same face and has no restricted preimage.
example : ¬ ∃ z : Section model restricted,
    comprehension.mapSection (A.restrictionForget a ha) z = constantSection true := by
  rintro ⟨z, h⟩
  have recovered := (A.restrictionSections_apply a ha z).trans h
  have agrees : j ≫ (constantSection true).val = a.val :=
    (congrArg (fun w : Section model A => j ≫ w.val) recovered).symm.trans
      (A.restrictionSections a ha z).property
  have same : (liftLabel true true).val = (liftLabel true false).val :=
    (constantSection_at_face true).symm.trans agrees
  have label (t : Bool) : (liftLabel true t).val ≫ bools.map Γ = endpoint t :=
    (bools.cartesian Γ).lift_fst _ _ _
  have e := congrArg (fun f : S ⟶ A.display.total => f ≫ bools.map Γ) same
  rw [label true, label false] at e
  exact Bool.noConfusion (congrArg (fun f : S ⟶ Γ => (f.app zeroDegree).app zeroDegree PUnit.unit) e)
