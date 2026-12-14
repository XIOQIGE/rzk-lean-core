import RzkBridge.ReedyProduct
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample

open CategoryTheory Limits Opposite HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces RzkBridge
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev degreeZero : Degree := op ⦋0⦌

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  SimplicialObject.const (Type 0) ⋙ SimplicialObject.const SSet.{0}

private def p : constantDiscrete Bool ⟶ constantDiscrete Bool :=
  discrete.map (↾fun (_ : Bool) => false)

private def q : constantDiscrete (Option Bool) ⟶ constantDiscrete Bool :=
  discrete.map (↾Option.isSome)

private theorem discreteReedy {A B : Type} (f : A ⟶ B) :
    IsReedyFibration (discrete.map f) := by
  apply (isReedyFibration_iff_relativeHorizontalRestriction_boundary _).mpr
  intro n
  let C := SimplicialObject.const (Type 0)
  let i := (SSet.boundary.{0} n).ι
  let a := (horizontalWeightedLimitMap (discrete.map f) (SSet.boundary n)).app degreeZero
  let b := (horizontalRestriction (constantDiscrete B) i).app degreeZero
  let sq := (IsPullback.of_hasPullback a b).map C
  change IsPullback _ _ (horizontalWeightedLimitMap (discrete.map f) (SSet.boundary n))
    (horizontalRestriction (constantDiscrete B) i) at sq
  let e := sq.isoPullback
  rw [SSet.modelCategoryQuillen.fibration_iff, ← SSet.modelCategoryQuillen.J.rlp.cancel_right_of_respectsIso _ e.inv]
  apply (SSet.modelCategoryQuillen.fibration_iff _).mp
  let g := (relativeHorizontalRestriction (discrete.map f) i ≫ e.inv).app degreeZero
  have h : relativeHorizontalRestriction (discrete.map f) i ≫ e.inv = C.map g := by
    ext m z
    let v : m ⟶ degreeZero := (SimplexCategory.const ⦋0⦌ m.unop 0).op
    have hn := (relativeHorizontalRestriction (discrete.map f) i ≫ e.inv).naturality_apply v z
    exact hn.symm
  rw [h]
  exact SSet.fibration_of_const _

private theorem pReedy : IsReedyFibration p :=
  discreteReedy (↾fun (_ : Bool) => false)

private theorem qReedy : IsReedyFibration q := discreteReedy (↾Option.isSome)

private theorem pNotMono : ¬ Mono p := by
  intro hp
  have rowMono := (NatTrans.mono_iff_mono_app p).mp hp degreeZero
  have cellMono := (NatTrans.mono_iff_mono_app (p.app degreeZero)).mp rowMono degreeZero
  have same : (p.app degreeZero).app degreeZero false = (p.app degreeZero).app degreeZero true :=
    rfl
  exact Bool.false_ne_true ((mono_iff_injective _).mp cellMono same)

-- The two indexing points support different numbers of choices.
example :
    (∃! _ : Fiber q (m := degreeZero) (n := degreeZero) false, True) ∧
      ∃ x y : Fiber q (m := degreeZero) (n := degreeZero) true, x ≠ y := by
  refine ⟨?_, ⟨⟨some false, rfl⟩, ⟨some true, rfl⟩, ?_⟩⟩
  · refine ⟨⟨none, rfl⟩, trivial, ?_⟩
    rintro ⟨_ | b, h⟩ _
    · rfl
    · contradiction
  · intro e
    have h := congrArg Subtype.val e
    change some false = some true at h
    cases h

-- The indexing map identifies the two Boolean points over false.
example : ¬ Mono p ∧ IsReedyFibration (DependentProduct.proj p q) :=
  ⟨pNotMono, DependentProduct.reedy pReedy qReedy⟩

private abbrev boundaryHorn (m n : ℕ) (e : Fin (n + 2)) :=
  Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
    (SSet.boundary.{0} m).ι (SSet.horn.{0} (n + 1) e).ι

private abbrev j := (boundaryHorn 0 0 0).ι

private theorem jGenerator : reedyGeneratingTrivialCofibrations j :=
  MorphismProperty.ofHoms.mk (⟨0, 0, 0⟩ : ℕ × (n : ℕ) × Fin (n + 2))

-- Use the same generating horn over the false vertex, where both indexing points occur.
example :
    let y : bisimplex.{0} 0 1 ⟶ constantDiscrete Bool := bisimplexMap false
    HasLiftingProperty (pullback.map (j ≫ y) p y p j (𝟙 _) (𝟙 _) (by simp) (by simp)) q :=
  DependentProduct.generator_lifting pReedy qReedy jGenerator _

namespace MissingFibration

private abbrev missingVertex : (Δ[1] : SSet.{0}).obj degreeZero :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2))

private def endpoint : bisimplex.{0} 0 0 ⟶ bisimplex 0 1 :=
  bisimplexMap ((bisimplexId 0 0).1, missingVertex)

private theorem boundaryEmpty {i : Degree} (x : (SSet.boundary.{0} 0).obj i) : False := by
  rw [SSet.boundary_zero] at x
  exact x.property

private theorem jImage (z : ((boundaryHorn 0 0 0).pt.obj degreeZero).obj degreeZero) :
    ((j.app degreeZero).app degreeZero z).2 ∈ (SSet.horn.{0} 1 0).obj degreeZero := by
  let P := boundaryHorn 0 0 0
  let t := (P.isPushout.app degreeZero).app degreeZero
  rcases Types.jointly_surjective_of_isColimit t.isColimit z with ⟨_ | _ | _, x, hx⟩
  · exact (boundaryEmpty x.1).elim
  · have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app P.inl_ι degreeZero) degreeZero) x
    change (P.inl.app degreeZero).app degreeZero x = z at hx
    change (j.app degreeZero).app degreeZero ((P.inl.app degreeZero).app degreeZero x) =
      (x.1, x.2.val) at h
    rw [hx] at h
    rw [h]
    exact x.2.property
  · exact (boundaryEmpty x.1).elim

private theorem endpointImage (x : ((bisimplex.{0} 0 0).obj degreeZero).obj degreeZero) :
    ((endpoint.app degreeZero).app degreeZero x).2 = missingVertex := by
  have hx : x = bisimplexId 0 0 := by
    apply Prod.ext <;> exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  rw [hx, endpoint, bisimplexMap_id]

private abbrev upper := pullback (j ≫ 𝟙 _) endpoint
private abbrev lower := pullback (𝟙 _) endpoint
private def pulled := pullback.map (j ≫ 𝟙 _) endpoint (𝟙 _) endpoint j (𝟙 _) (𝟙 _)
  (by simp) (by simp)

private theorem upperEmpty {i k : Degree} (x : ((upper.obj i).obj k)) : False := by
  let u : i ⟶ degreeZero := (SimplexCategory.const ⦋0⦌ i.unop 0).op
  let v : k ⟶ degreeZero := (SimplexCategory.const ⦋0⦌ k.unop 0).op
  let z := mapCell upper u v x
  let a := ((pullback.fst (j ≫ 𝟙 _) endpoint).app degreeZero).app degreeZero z
  let b := ((pullback.snd (j ≫ 𝟙 _) endpoint).app degreeZero).app degreeZero z
  have h : (j.app degreeZero).app degreeZero a = (endpoint.app degreeZero).app degreeZero b := by
    have w := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (pullback.condition (f := j ≫ 𝟙 _) (g := endpoint)) degreeZero)
        degreeZero) z
    simpa only [Category.comp_id, NatTrans.comp_app, types_comp_apply] using w
  have hv := jImage a
  rw [h, endpointImage] at hv
  exact (SSet.objEquiv_symm_δ_notMem_horn_iff 0 0).mpr rfl hv

private def emptyTo (X : BisimplicialSet.{0}) : constantDiscrete Empty ⟶ X :=
  homOfMapCell (fun z => z.elim) (fun _ _ z => z.elim)

private theorem emptyReedy (X : BisimplicialSet.{0}) : IsReedyFibration (emptyTo X) := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mpr
  rintro L D k ⟨⟨m, n, e⟩⟩
  refine ⟨fun {t _} _ => ?_⟩
  let a : (Δ[m] : SSet.{0}).obj degreeZero := SSet.stdSimplex.obj₀Equiv.symm 0
  let b := SSet.horn.distinguishedVertex.{0} e
  let z := ((boundaryHorn m n e).inl.app degreeZero).app degreeZero (a, b)
  exact ((t.app degreeZero).app degreeZero z : Empty).elim

private def top : upper ⟶ constantDiscrete Empty :=
  homOfMapCell (fun z => (upperEmpty z).elim) (fun _ _ z => (upperEmpty z).elim)

private theorem noLiftSquare :
    CommSq top pulled (emptyTo (bisimplex 0 0)) (pullback.snd (𝟙 _) endpoint) :=
  ⟨by ext i k z; exact (upperEmpty z).elim⟩

private theorem lowerNoMap (f : lower ⟶ constantDiscrete Empty) : False := by
  let probe : bisimplex.{0} 0 0 ⟶ lower :=
    pullback.lift endpoint (𝟙 _) (by simp)
  let z := (probe.app degreeZero).app degreeZero (bisimplexId 0 0)
  exact ((f.app degreeZero).app degreeZero z : Empty).elim

private theorem noPulledLift : ¬ HasLiftingProperty pulled (emptyTo (bisimplex 0 0)) := by
  intro h
  let : noLiftSquare.HasLift := h.sq_hasLift noLiftSquare
  exact lowerNoMap noLiftSquare.lift

private theorem noProductFibration :
    ¬ IsReedyFibration (DependentProduct.proj endpoint (emptyTo (bisimplex 0 0))) := by
  intro h
  let t : SmallReedyDisplay.Over (emptyTo (bisimplex 0 0)) (pullback.snd (j ≫ 𝟙 _) endpoint) :=
    ⟨top, by ext i k z; exact (upperEmpty z).elim⟩
  let a := DependentProduct.abstractLift endpoint (emptyTo (bisimplex 0 0)) (j ≫ 𝟙 _) t
  let sq : CommSq a.val j (DependentProduct.proj endpoint (emptyTo (bisimplex 0 0))) (𝟙 _) :=
    ⟨a.property⟩
  have hj := (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).mp h j jGenerator
  let : sq.HasLift := hj.sq_hasLift sq
  let t' := DependentProduct.applyLift endpoint (emptyTo (bisimplex 0 0)) (𝟙 _)
    ⟨sq.lift, sq.fac_right⟩
  exact lowerNoMap t'.val

-- Pulling the generator back along its missing vertex gives an empty domain
-- and an inhabited codomain. The empty display is Reedy, but its product fails.
example :
    ¬ IsReedyFibration endpoint ∧ IsReedyFibration (emptyTo (bisimplex 0 0)) ∧
      ¬ HasLiftingProperty pulled (emptyTo (bisimplex 0 0)) ∧
      ¬ IsReedyFibration (DependentProduct.proj endpoint (emptyTo (bisimplex 0 0))) :=
  ⟨fun hp => noProductFibration (DependentProduct.reedy hp (emptyReedy _)),
    emptyReedy _, noPulledLift, noProductFibration⟩

#print axioms noPulledLift
#print axioms noProductFibration

end MissingFibration

#print axioms DependentProduct.reedy
#print axioms DependentProduct.generator_lifting
