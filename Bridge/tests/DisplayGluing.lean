import RzkBridge

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.DisplayGluing
open scoped Simplicial

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev zero : Degree := op ⦋0⦌

private abbrev X := discrete.obj PUnit
private abbrev Y := discrete.obj Bool
private abbrev E := discrete.obj Bool
private abbrev F := discrete.obj (Bool × Bool)

private def j : X ⟶ Y := discrete.map (↾fun _ => false)
private def p : E ⟶ X := discrete.map (↾fun _ => PUnit.unit)
private def q : F ⟶ Y := discrete.map (↾Prod.fst)
private def c : E ⟶ F := discrete.map (↾fun _ => (false, false))
private theorem square : c ≫ q = p ≫ j := rfl

private instance : IsSplitMono j := IsSplitMono.mk' ⟨p, rfl⟩

-- The two old lifts remain distinct even though the comparison collapses them.
example : ∃ g₀ g₁ : ((total j p q c).obj zero).obj zero,
    g₀ ≠ g₁ ∧
    ((forget j p q c).app zero).app zero g₀ = (false, false) ∧
    ((forget j p q c).app zero).app zero g₁ = (false, false) := by
  let inclusion := includeOld j p q c square
  have forget_inclusion (x : Bool) :
      ((forget j p q c).app zero).app zero ((inclusion.app zero).app zero x) = (false, false) :=
    congrArg (fun f : E ⟶ F => (f.app zero).app zero x) (includeOld_forget j p q c square)
  refine ⟨_, _, ?_, forget_inclusion false, forget_inclusion true⟩
  intro h
  let e := fiberEquiv (isPullback j p q c square) (m := zero) (n := zero) PUnit.unit
  let x₀ : Fiber p (m := zero) (n := zero) PUnit.unit := ⟨false, rfl⟩
  let x₁ : Fiber p (m := zero) (n := zero) PUnit.unit := ⟨true, rfl⟩
  have same : e x₀ = e x₁ := Subtype.ext h
  exact Bool.false_ne_true (congrArg Subtype.val (e.injective same))

private abbrev T := bisimplex.{0} 0 0

private def aBad : T ⟶ F := bisimplexMap (false, true)
private def aBase : T ⟶ X := bisimplexMap PUnit.unit

private theorem aBad_base : aBad ≫ q = aBase ≫ j := by
  exact ((bisimplexMap_natural q (i := zero) (j := zero) (false, true)).symm).trans
    (bisimplexMap_natural j (i := zero) (j := zero) PUnit.unit)

private noncomputable def testPoint : T ⟶ pullback (aBad ≫ q) j :=
  pullback.lift (𝟙 T) aBase (by rw [Category.id_comp, aBad_base])

private def back : X ⟶ E := discrete.map (↾fun _ => false)
private theorem back_proj : back ≫ p = 𝟙 X := rfl

-- The proposed lift satisfies the base equation.
example : ∃ b : pullback (aBad ≫ q) j ⟶ E, b ≫ p = pullback.snd _ _ := by
  exact ⟨pullback.snd _ _ ≫ back, by rw [Category.assoc, back_proj, Category.comp_id]⟩

-- Every proposed lift fails the comparison equation at a specific point.
private theorem aBad_incompatible (b : pullback (aBad ≫ q) j ⟶ E) :
    b ≫ c ≠ pullback.fst _ _ ≫ aBad := by
  intro h
  have eval := congrArg (fun k : T ⟶ F => (k.app zero).app zero (bisimplexId 0 0))
    (congrArg (testPoint ≫ ·) h)
  rw [← Category.assoc testPoint (pullback.fst _ _),
    testPoint, pullback.lift_fst, Category.id_comp] at eval
  have ha : (aBad.app zero).app zero (bisimplexId 0 0) = ((false, true) : Bool × Bool) :=
    bisimplexMap_id _
  rw [ha] at eval
  exact Bool.false_ne_true (congrArg Prod.snd eval)

-- Consequently no glued vertex projects to the proposed new point.
example (t : ((total j p q c).obj zero).obj zero) :
    ((forget j p q c).app zero).app zero t ≠ (false, true) := by
  intro h
  have ha : t.a = aBad :=
    (bisimplexMap_forget_apply j p q c t).symm.trans (congrArg bisimplexMap h)
  obtain ⟨a, b, _, compat⟩ := t
  change a = aBad at ha
  subst a
  exact aBad_incompatible b compat

private noncomputable abbrev generator := (boundaryHornPushout.{0} 1 1 1).ι

private noncomputable abbrev A :=
  identityDisplay (boundaryHornPushout.{0} 1 1 1).pt Cardinal.one_lt_aleph0

-- Use the boundary–horn generator with a nonempty horizontal boundary.
example :
    ∃ (g : GeneratorHomotopy generator) (t : GeneratorTransport g A.proj)
      (G : BisimplicialSet.{0}) (a : A.total ⟶ G) (d : G ⟶ pullback A.proj g.reset),
      a ≫ d ≫ pullback.fst A.proj g.reset = t.endpoint ∧
      IsPullback a A.proj (d ≫ pullback.snd A.proj g.reset) generator := by
  have hj : reedyGeneratingTrivialCofibrations generator :=
    MorphismProperty.ofHoms.mk (⟨1, 1, 1⟩ : ℕ × (k : ℕ) × Fin (k + 2))
  obtain ⟨g, t, G, a, d, factor, cartesian⟩ := A.exists_generatorGluing hj
  exact ⟨g, t, G, a, d, by rw [← Category.assoc, factor, t.comparison_fst], cartesian⟩

#print axioms Pair.restrict_id
#print axioms Pair.restrict_comp
#print axioms mapCell_total
#print axioms includeOld_forget
#print axioms isPullback
#print axioms SmallReedyDisplay.exists_generatorGluing
