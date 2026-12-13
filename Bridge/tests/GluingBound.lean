import RzkBridge

open CategoryTheory Limits Cardinal
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.DisplayGluing

private noncomputable abbrev generator := boundaryHornPushout.{0} 1 1 1

private noncomputable abbrev identity := identityDisplay generator.pt one_lt_aleph0

private noncomputable def A : SmallReedyDisplay generator.pt Cardinal.aleph0.{1} where
  total := identity.total
  proj := identity.proj
  reedy := identity.reedy
  small b := by
    simpa only [lift_aleph0, lift_lt_aleph0, lift_id] using
      identity.small b

-- The same glued generator projection has the comparison, recovery and the lifted strict bound.
example : ∃ (g : GeneratorHomotopy generator.ι) (t : GeneratorTransport g A.proj)
    (G : BisimplicialSet.{0}) (a : A.total ⟶ G) (d : G ⟶ pullback A.proj g.reset),
    a ≫ d = t.comparison ∧ IsPullback a A.proj (d ≫ pullback.snd A.proj g.reset) generator.ι ∧
      Cardinal.lift.{1} (Cardinal.mk
        (Fiber (d ≫ pullback.snd A.proj g.reset) (bisimplexId 1 2))) < Cardinal.aleph0.{1} := by
  have hj : reedyGeneratingTrivialCofibrations generator.ι :=
    MorphismProperty.ofHoms.mk (⟨1, 1, 1⟩ : ℕ × (k : ℕ) × Fin (k + 2))
  obtain ⟨g, t, G, a, d, factor, cartesian, small⟩ := A.exists_boundedGeneratorGluing hj le_rfl
  exact ⟨g, t, G, a, d, factor, cartesian,
    by simpa only [lift_aleph0] using small (bisimplexId 1 2)⟩

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev twoPoints := discrete.obj Bool
private def j : pointContext.{0} ⟶ twoPoints := discrete.map (↾fun _ => false)
private def p : twoPoints ⟶ pointContext.{0} := discrete.map (↾fun _ => PUnit.unit)
private abbrev q : twoPoints ⟶ twoPoints := 𝟙 _
private abbrev c : twoPoints ⟶ twoPoints := p ≫ j
private theorem square : c ≫ q = p ≫ j := Category.comp_id _
private instance : IsSplitMono j := IsSplitMono.mk' ⟨p, rfl⟩
private noncomputable abbrev glued := forget j p q c ≫ q

private theorem finiteFibersSmall {B : BisimplicialSet.{0}} (f : twoPoints ⟶ B) :
    HasSmallFibers f Cardinal.aleph0.{1} := by
  intro m n b
  let : Finite (Fiber f b) := by
    change Finite {e : Bool // (f.app m).app n e = b}
    infer_instance
  simpa only [lift_aleph0, lift_lt_aleph0] using lt_aleph0_of_finite (Fiber f b)

private noncomputable def retained :
    Bool ≃ Fiber glued (m := zeroDegree) (n := zeroDegree) false :=
  let oldLifts : Bool ≃ Fiber p (m := zeroDegree) (n := zeroDegree) PUnit.unit :=
    ⟨fun b => ⟨b, rfl⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  oldLifts.trans (fiberEquiv (isPullback j p q c square) PUnit.unit)

-- The two retained lifts share a comparison point and differ in the old-lift coordinate.
example :
    let embed := fiberEmbedding j p q c (m := zeroDegree) (n := zeroDegree) false
    (embed (retained false)).1 = (embed (retained true)).1 ∧
      (embed (retained false)).2 ≠ (embed (retained true)).2 := by
  let embed := fiberEmbedding j p q c (m := zeroDegree) (n := zeroDegree) false
  have atFalse (b : Bool) : (embed (retained b)).1.val = false :=
    (fiberEmbedding_fst_val j p q c false (retained b)).trans (retained b).property
  have samePoint : (embed (retained false)).1 = (embed (retained true)).1 :=
    Subtype.ext ((atFalse false).trans (atFalse true).symm)
  refine ⟨samePoint, fun h => ?_⟩
  exact Bool.false_ne_true (retained.injective (embed.injective (Prod.ext samePoint h)))

-- These two lifts reach the finite threshold in a real fiber of the glued projection.
example : ¬ HasSmallFibers glued (2 : Cardinal.{0}) := by
  intro h
  have size : Cardinal.mk (Fiber glued (m := zeroDegree) (n := zeroDegree) false) = 2 :=
    (Cardinal.mk_congr retained).symm.trans Cardinal.mk_bool
  exact (lt_irrefl (2 : Cardinal.{0})) (by
    simpa only [lift_id, size] using h (m := zeroDegree) (n := zeroDegree) false)

-- The same collapsing comparison satisfies the strict infinite bound.
example : HasSmallFibers glued Cardinal.aleph0.{1} :=
  DisplayGluing.hasSmallFibers j p q c le_rfl (finiteFibersSmall p) (finiteFibersSmall q)

#print axioms DisplayGluing.fiberEmbedding
#print axioms DisplayGluing.fiberEmbedding_fst_val
#print axioms DisplayGluing.hasSmallFibers
#print axioms GeneratorTransport.glued_small
#print axioms SmallReedyDisplay.exists_boundedGeneratorGluing
