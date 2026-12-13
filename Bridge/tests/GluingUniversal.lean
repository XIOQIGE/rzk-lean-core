import RzkBridge

open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces RzkBridge RzkBridge.DisplayGluing
open scoped Simplicial

private abbrev discrete : Type ⥤ BisimplicialSet.{0} :=
  (Functor.const Degree : Type ⥤ SSet.{0}) ⋙ Functor.const Degree

private abbrev zero : Degree := op ⦋0⦌
private abbrev Point := discrete.obj PUnit
private abbrev T := discrete.obj Bool

private def constant (A : Type) (b : Bool) : discrete.obj A ⟶ T :=
  discrete.map (↾fun _ => b)

-- A map from a bisimplex to the discrete two-point test is constant by Yoneda.
example (m n : ℕ) : IsEmpty (bisimplex.{0} m n ≅ T) := by
  refine ⟨fun e => ?_⟩
  let b : Bool := bisimplexEquiv m n T e.hom
  have h : e.hom = e.hom ≫ constant Bool b := by
    apply (bisimplexEquiv m n T).injective
    rw [bisimplexEquiv_apply, bisimplexEquiv_apply, NatTrans.comp_app, NatTrans.comp_app,
      types_comp_apply]
    rfl
  have h' : (𝟙 T : T ⟶ T) = constant Bool b := by
    simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp] using
      congrArg (e.inv ≫ ·) h
  have hb (x : Bool) : x = b :=
    congrArg (fun (k : T ⟶ T) => (k.app zero).app zero x) h'
  exact Bool.false_ne_true ((hb false).trans (hb true).symm)

private def j : Point ⟶ T := constant PUnit false
private def p : T ⟶ Point := discrete.map (↾fun _ => PUnit.unit)
private def q : T ⟶ T := 𝟙 _
private def c : T ⟶ T := p ≫ j
private theorem square : c ≫ q = p ≫ j := rfl
private instance : IsSplitMono j := IsSplitMono.mk' ⟨p, rfl⟩

private def oldLift (b : Bool) : Point ⟶ T := constant PUnit b
private theorem oldLift_p (b : Bool) : oldLift b ≫ p = 𝟙 _ := rfl

-- The new map meets both points. Over the old point either lift is compatible.
private noncomputable def testPair (b : Bool) : Pair j p q c T where
  a := 𝟙 T
  b := pullback.snd _ _ ≫ oldLift b
  base := by rw [Category.assoc, oldLift_p, Category.comp_id]
  compat := by
    rw [c, Category.assoc, ← Category.assoc (oldLift b), oldLift_p, Category.id_comp j]
    exact (pullback.condition (f := (𝟙 T : T ⟶ T) ≫ q) (g := j)).symm

private noncomputable def oldPoint : Point ⟶ pullback ((𝟙 T : T ⟶ T) ≫ q) j :=
  pullback.lift j (𝟙 _) rfl

private theorem oldPoint_fst : oldPoint ≫ pullback.fst _ _ = j :=
  pullback.lift_fst _ _ _

private theorem oldPoint_snd : oldPoint ≫ pullback.snd _ _ = 𝟙 _ :=
  pullback.lift_snd _ _ _

private theorem testPair_restrict (b : Bool) :
    (testPair b).restrict j = ofOld j p q c square (oldLift b) := by
  have h : (j ≫ 𝟙 T) ≫ q = 𝟙 Point ≫ (oldLift b ≫ c) ≫ q := rfl
  refine Pair.eq_of_comp _ _ (by rfl) ?_
  change Pair.comparePullbacks j q (j ≫ 𝟙 T) (oldLift b ≫ c) (𝟙 Point) h ≫
      pullback.fst _ _ ≫ oldLift b =
    Pair.pullbackMap j q (𝟙 T) j ≫ pullback.snd _ _ ≫ oldLift b
  rw [Pair.comparePullbacks_fst_assoc, Category.id_comp (oldLift b), Pair.pullbackMap_snd_assoc]
  have hb : pullback.fst ((j ≫ 𝟙 T) ≫ q) j = pullback.snd _ _ := by
    apply (cancel_mono j).mp
    simpa only [Category.assoc, q, Category.comp_id] using
      (pullback.condition (f := (j ≫ 𝟙 T) ≫ q) (g := j))
  rw [hb]

private noncomputable abbrev equivAt (S : BisimplicialSet.{0}) := pairEquiv j p q c square S

example (b : Bool) : equivAt T (testPair b) ≫ forget j p q c = 𝟙 T :=
  pairEquiv_forget j p q c square (testPair b)

private theorem imageAtOld (b : Bool) :
    j ≫ equivAt T (testPair b) = equivAt Point (ofOld j p q c square (oldLift b)) := by
  calc
    _ = equivAt Point ((testPair b).restrict j) :=
      (pairEquiv_natural j p q c square j (testPair b)).symm
    _ = _ := congrArg (equivAt Point) (testPair_restrict b)

private theorem imageAtOld_include (b : Bool) :
    j ≫ equivAt T (testPair b) = oldLift b ≫ includeOld j p q c square := by
  calc
    j ≫ equivAt T (testPair b) = oldPoint ≫ pullback.fst _ _ ≫ equivAt T (testPair b) :=
      (congrArg (· ≫ equivAt T (testPair b)) oldPoint_fst.symm).trans (Category.assoc _ _ _)
    _ = oldPoint ≫ (pullback.snd _ _ ≫ oldLift b) ≫ includeOld j p q c square :=
      congrArg (oldPoint ≫ ·) (pairEquiv_old j p q c square (testPair b))
    _ = oldLift b ≫ includeOld j p q c square := by
      rw [Category.assoc (pullback.snd _ _), ← Category.assoc oldPoint, oldPoint_snd,
        Category.id_comp]

private theorem wrongOld :
    j ≫ equivAt T (testPair false) ≠ equivAt Point (ofOld j p q c square (oldLift true)) := by
  rw [← imageAtOld true, imageAtOld_include false, imageAtOld_include true]
  let : Mono (includeOld j p q c square) := (isPullback j p q c square).mono_fst_of_mono
  intro h
  have h' : oldLift false = oldLift true := (cancel_mono (includeOld j p q c square)).mp h
  exact Bool.false_ne_true (congrArg (fun k : Point ⟶ T => (k.app zero).app zero PUnit.unit) h')

private theorem distinctImages : equivAt T (testPair false) ≠ equivAt T (testPair true) := by
  intro h
  apply wrongOld
  rw [h, imageAtOld]

example : (testPair false).a = (testPair true).a ∧
    testPair false ≠ testPair true ∧ equivAt T (testPair false) ≠ equivAt T (testPair true) :=
  ⟨rfl, fun h => distinctImages (congrArg (equivAt T) h), distinctImages⟩

-- The false lift has the right new map but cannot extend the prescribed true lift.
example : equivAt T (testPair false) ≫ forget j p q c = (testPair true).a ∧
    j ≫ equivAt T (testPair false) ≠ equivAt Point (ofOld j p q c square (oldLift true)) :=
  ⟨pairEquiv_forget j p q c square (testPair false), wrongOld⟩

#print axioms Pair.eq_of_comp
#print axioms pairEquiv
#print axioms pairEquiv_toFun
#print axioms pairEquiv_forget
#print axioms pairEquiv_old
#print axioms pairEquiv_natural
#print axioms pairEquiv_unique
