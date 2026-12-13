import RzkBridge.OrdinalPairs
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Cardinal Limits
open LeanFormalizations.CompleteSegalSpaces RzkBridge

noncomputable section

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ (Functor.const Degree : SSet.{0} ⥤ BisimplicialSet.{0})

private def endpoint (b : Bool) : pointContext.{0} ⟶ constantDiscrete Bool :=
  discrete.map (↾fun (_ : PUnit) => b)

private abbrev boolDisplay : SmallReedyDisplay pointContext.{0} Cardinal.aleph0.{0} where
  total := constantDiscrete Bool
  proj := pointContextIsTerminal.from _
  reedy := (isReedyFibrant_iff_of_isTerminal _ pointContextIsTerminal).mp
    (isCompleteSegalSpaceSpec_constantDiscrete Bool).1.1
  small := by
    intro m n x
    have : Finite (Fiber (pointContextIsTerminal.from (constantDiscrete Bool)) x) := by
      change Finite {b : Bool // _}
      infer_instance
    simpa only [Cardinal.lift_id] using
      (Cardinal.lt_aleph0_of_finite (Fiber (pointContextIsTerminal.from (constantDiscrete Bool)) x))

private def bools : OrdinalFamily ℵ₀ (constantDiscrete Bool) :=
  OrdinalFamily.ofCharts boolDisplay (boolDisplay.ordinalCharts le_rfl)

private abbrev M := ordinalSplit Cardinal.aleph0.{0}
private abbrev P := ordinalComprehension Cardinal.aleph0.{0}
private abbrev Γ := constantDiscrete Bool
private abbrev A := bools.U Γ
private abbrev B := bools.U A.display.total
private abbrev σ := endpoint true

-- The first component reads the base Boolean. The second has Boolean label false.
private def first : Semantics.Section M A := (bools.sections Γ).symm (𝟙 _)

private def secondOver : Semantics.ArrowOver M first.val B :=
  let h := bools.cartesian A.display.total
  ⟨h.lift (pointContextIsTerminal.from Γ ≫ endpoint false) first.val
    (pointContextIsTerminal.hom_ext _ _), h.lift_snd _ _ _⟩

private def inputs : Semantics.PairSections (M := M) A B :=
  ⟨first, P.unpair first.val B secondOver⟩

private abbrev A' := A.reindex σ
private abbrev B' := B.reindex (P.square σ A).map

private abbrev sums := ordinalDependentSums (μ := Cardinal.aleph0.{0}) isRegular_aleph0

private def paired : Semantics.Section M (sums.form A B) := sums.pair inputs

example : sums.form A B = A.sigma B isRegular_aleph0 := rfl

example : paired.val =
    (P.pair first.val B inputs.2).val ≫ A.sigmaComparison B isRegular_aleph0 := rfl

private def afterSubstitution : Semantics.Section M (sums.form A' B') :=
  (P.reindex σ paired).transport (sums.form_reindex σ A B)

example : afterSubstitution = sums.pair (inputs.reindex P σ) :=
  sums.pair_reindex σ inputs

example : sums.pair (sums.components afterSubstitution) = afterSubstitution :=
  sums.pair_components _

example :
    (sums.snd (sums.pair (inputs.reindex P σ))).transport
      (congrArg (fun a : Semantics.Section M A' => B'.reindex a.val)
        (sums.fst_beta (inputs.reindex P σ))) = (inputs.reindex P σ).2 :=
  sums.snd_beta _

private theorem afterSubstitution_components :
    sums.components afterSubstitution = inputs.reindex P σ :=
  (sums.components_reindex σ paired).trans
    (congrArg (Semantics.PairSections.reindex P σ) (sums.components_pair inputs))

private theorem recoveredFirst_comparison :
    (sums.fst afterSubstitution).val ≫ (P.square σ A).map = σ ≫ first.val :=
  (congrArg (fun a : Semantics.Section M A' => a.val ≫ (P.square σ A).map)
    ((sums.fst_reindex σ paired).trans (congrArg (P.reindex σ) (sums.fst_beta inputs)))).trans
      (P.pair_reindex σ first)

private def recoveredSecond :
    Semantics.ArrowOver M (sums.fst afterSubstitution).val B' :=
  P.pair (sums.fst afterSubstitution).val B' (sums.snd afterSubstitution)

private theorem recoveredSecond_comparison :
    recoveredSecond.val ≫ (P.square (P.square σ A).map B).map = σ ≫ secondOver.val := by
  have h := congrArg (fun z : Semantics.PairSections (M := M) A' B' =>
    (P.pair z.1.val B' z.2).val) afterSubstitution_components
  calc
    _ = (P.pair (inputs.reindex P σ).1.val B' (inputs.reindex P σ).2).val ≫
        (P.square (P.square σ A).map B).map :=
      congrArg (fun f : pointContext.{0} ⟶ B'.display.total =>
        f ≫ (P.square (P.square σ A).map B).map) h
    _ = σ ≫ (P.pair first.val B inputs.2).val := P.pairSections_map σ inputs
    _ = _ := congrArg (fun z : Semantics.ArrowOver M first.val B => σ ≫ z.val)
      (P.pair_unpair first.val B secondOver)

-- The recovered second component still has Boolean label false after substitution.
example : recoveredSecond.val ≫ (P.square (P.square σ A).map B).map ≫
    bools.map A.display.total = endpoint false := by
  rw [← Category.assoc, recoveredSecond_comparison, Category.assoc]
  rw [show secondOver.val ≫ bools.map A.display.total =
    pointContextIsTerminal.from Γ ≫ endpoint false from (bools.cartesian A.display.total).lift_fst _ _ _]
  rw [← Category.assoc, pointContextIsTerminal.comp_from, pointContextIsTerminal.from_self, Category.id_comp]

private def alternateFirst : Semantics.ArrowOver M σ A :=
  let h := bools.cartesian Γ
  ⟨h.lift (endpoint false) σ (pointContextIsTerminal.hom_ext _ _), h.lift_snd _ _ _⟩

-- Both first coordinates lie over the true vertex of the base. Only the chosen
-- first coordinate has the Boolean value required by the recovered second arrow.
example : let lifted := recoveredSecond.val ≫ (P.square (P.square σ A).map B).map
    lifted ≫ B.display.proj = (sums.fst afterSubstitution).val ≫ (P.square σ A).map ∧
      lifted ≫ B.display.proj ≠ alternateFirst.val := by
  dsimp only
  rw [recoveredSecond_comparison, recoveredFirst_comparison, Category.assoc]
  change (σ ≫ (secondOver.val ≫ B.display.proj) = σ ≫ first.val) ∧
    (σ ≫ (secondOver.val ≫ B.display.proj) ≠ alternateFirst.val)
  have proj : secondOver.val ≫ B.display.proj = first.val := secondOver.property
  rw [proj]
  refine ⟨rfl, fun h => ?_⟩
  have firstValue : first.val ≫ bools.map Γ = 𝟙 Γ := (bools.sections Γ).apply_symm_apply _
  have alternateValue : alternateFirst.val ≫ bools.map Γ = endpoint false :=
    (bools.cartesian Γ).lift_fst _ _ _
  have same := congrArg (fun f : pointContext.{0} ⟶ A.display.total => f ≫ bools.map Γ) h
  rw [Category.assoc, firstValue, Category.comp_id, alternateValue] at same
  exact Bool.noConfusion (congrArg
    (fun f : pointContext.{0} ⟶ Γ => (f.app zeroDegree).app zeroDegree PUnit.unit) same)
