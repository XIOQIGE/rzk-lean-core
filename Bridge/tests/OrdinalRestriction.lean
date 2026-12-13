import RzkBridge.OrdinalRestriction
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
