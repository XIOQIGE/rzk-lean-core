import RzkCore.C1.Judgment

namespace RzkCore.C1.Judgment.Tests

private def familyAt {k n : Nat} (r : IntervalExpr k) : TypeAt k n 0 :=
  .family (Tm.line (scope := root k n) r)

private theorem familyForm (Γ : Block k n) (r : IntervalExpr k) : Form Γ (familyAt r) :=
  .family (.line .marked)

private theorem familyEq (Γ : Block k n) {a b : IntervalExpr k}
    (h : ShapeEqual Γ.guard a b) : TypeEq Γ (familyAt a) (familyAt b) :=
  .family (familyForm Γ a) (familyForm Γ b) (.line (.line .marked) (.line .marked) h)

private def i : IntervalExpr 2 := .coord ⟨1, by decide⟩
private def face0 : Tope 2 := .le i .zero
private def face1 : Tope 2 := .le .one i

private def base : Block 1 0 := .empty .top
private def withZero : Block 1 1 := base.snoc (familyAt .zero)
private def endpoints : Block 1 2 := withZero.snoc (familyAt .one)

private theorem endpointsValid : Valid endpoints :=
  .snoc (.snoc .empty (familyForm base .zero)) (familyForm withZero .one)

private def domain : Block 2 2 := endpoints.domain 1 .top
private def fiber : TypeAt 2 2 0 := familyAt i
private def p₀ : Term 2 2 := .var ⟨0, by decide⟩
private def p₁ : Term 2 2 := .var ⟨1, by decide⟩
private def patches : PatchList 2 2 := .cons face0 p₀ (.cons face1 p₁ .nil)
private def observer : Term 2 3 := .line i
private def markedFamily : Label 1 2 1 0 := .mk 1 .top fiber patches (.moving observer)

private theorem leftFace : HasType (domain.restrict face0) p₀ fiber := by
  have h : Valid (domain.restrict face0) := (endpointsValid.domain (arity := 1) .top).restrict face0
  have hp : HasType (domain.restrict face0) p₀ (familyAt .zero) := by
    have hvar := h.variable (⟨0, by decide⟩ : Fin 2)
    exact hvar
  refine hp.convert (familyEq _ ⟨?_, ?_⟩) (familyForm _ i)
  all_goals exact (Tope.checkEntails_eq_true_iff _ _).mp (by decide)

private theorem rightFace : HasType (domain.restrict face1) p₁ fiber := by
  have h : Valid (domain.restrict face1) := (endpointsValid.domain (arity := 1) .top).restrict face1
  have hp : HasType (domain.restrict face1) p₁ (familyAt .one) := by
    have hvar := h.variable (⟨1, by decide⟩ : Fin 2)
    exact hvar
  refine hp.convert (familyEq _ ⟨?_, ?_⟩) (familyForm _ i)
  all_goals exact (Tope.checkEntails_eq_true_iff _ _).mp (by decide)

private theorem overlap : TermEq ((domain.restrict face0).restrict face1) p₀ p₁ fiber := by
  have hv : Valid ((domain.restrict face0).restrict face1) :=
    ((endpointsValid.domain (arity := 1) .top).restrict face0).restrict face1
  have hy : HasType ((domain.restrict face0).restrict face1) p₁ (familyAt .one) := by
    have hvar := hv.variable (⟨1, by decide⟩ : Fin 2)
    exact hvar
  refine .falseGuard (leftFace.restrict face1)
    (hy.convert (familyEq _ ⟨?_, ?_⟩) (familyForm _ i)) ?_
  all_goals exact (Tope.checkEntails_eq_true_iff _ _).mp (by decide)

private theorem familyExtForm : Form endpoints (.extension markedFamily) := by
  refine Form.extension (familyForm domain i) ?_ ?_ (.moving (familyForm domain i) (.line .marked))
  · intro j f v h
    cases h with
    | first => exact leftFace
    | next h =>
      cases h with
      | first => exact rightFace
      | next h => cases h
  · intro j k left right u v lt hj hk
    cases hj with
    | first =>
      cases hk with
      | first => exact (Nat.lt_irrefl _ lt).elim
      | next hk =>
        cases hk with
        | first => exact overlap
        | next hk => cases hk
    | next hj =>
      cases hj with
      | first =>
        cases hk with
        | first => exact (Nat.not_lt_zero _ lt).elim
        | next hk =>
          cases hk with
          | first => exact (Nat.lt_irrefl _ lt).elim
          | next hk => cases hk
      | next hj => cases hj

private def baseWithSection : Block 1 3 := endpoints.snoc (.extension markedFamily)

private theorem sectionContextValid : Valid baseWithSection :=
  endpointsValid.snoc familyExtForm

private def weakenEndpoints : RawMap 1 2 1 3 := Substitution.weakenTerm (root 1 2)
private def sectionLabel : Label 1 3 1 0 := markedFamily.subst weakenEndpoints
private def neutral : Term 1 3 := .var ⟨2, by decide⟩

private theorem neutralType : HasType baseWithSection neutral (.extension sectionLabel) := by
  have h := sectionContextValid.variable (Fin.last 2)
  rw [show baseWithSection = endpoints.snoc (.extension markedFamily) from rfl, Block.lookup_last] at h
  exact h

private def zeroTuple : ShapeTuple 1 1 := fun _ => .zero
private def oneTuple : ShapeTuple 1 1 := fun _ => .one

private theorem forcedZero :
    TermEq baseWithSection (.eval sectionLabel neutral zeroTuple) (.var ⟨0, by decide⟩)
      (familyAt .zero) :=
  TermEq.forcePatch (i := 0) neutralType sectionContextValid
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide)) .first
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))

private theorem forcedOne :
    TermEq baseWithSection (.eval sectionLabel neutral oneTuple) (.var ⟨1, by decide⟩) (familyAt .one) :=
  TermEq.forcePatch (i := 1) neutralType sectionContextValid
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide)) (.next .first)
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))

example : CheckedTyping baseWithSection (.eval sectionLabel neutral zeroTuple) (familyAt .zero) :=
  (CheckedTermEq.typings ⟨sectionContextValid, forcedZero⟩).1

example : CheckedTyping baseWithSection (.eval sectionLabel neutral oneTuple) (familyAt .one) :=
  (CheckedTermEq.typings ⟨sectionContextValid, forcedOne⟩).1

-- Even a change of type cannot bypass the domain of a neutral evaluation.
private def guardAt {k n} (Γ : Block k n) : Term k n → Prop
  | .eval (.mk _ ψ _ _ _) _ tuple => Γ.guard.Entails (ψ.subst (ShapeTuple.insert tuple))
  | _ => True

private theorem guardOfType {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    (h : HasType Γ t A) : guardAt Γ t := by
  apply HasType.rec (motive_1 := fun _ _ _ => True)
    (motive_2 := fun Γ t _ _ => guardAt Γ t)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ _ => True) (t := h)
  all_goals intros; first | exact True.intro | assumption

private def zeroLabel : Label 1 0 1 0 := .mk 1 face0 .marked .nil .plain
private def zeroBlock := base.snoc (.extension zeroLabel)
private theorem zeroValid : Valid zeroBlock := by
  refine Valid.snoc .empty (Form.extension .marked ?_ ?_ .plain)
  · intro _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ h _
    cases h

private def zeroSection : Label 1 1 1 0 := .mk 1 face0 .marked .nil .plain
private theorem zeroTyped : HasType zeroBlock (.var (Fin.last 0)) (.extension zeroSection) := by
  have h := zeroValid.variable (Fin.last 0)
  rw [show zeroBlock = base.snoc (.extension zeroLabel) from rfl, Block.lookup_last] at h
  exact h

example : CheckedTyping zeroBlock (.eval zeroSection (.var (Fin.last 0)) zeroTuple) .marked :=
  ⟨zeroValid, zeroTyped.evaluate zeroValid ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))⟩

example {level : Nat} (A : TypeAt 1 1 level) :
    ¬ HasType zeroBlock (.eval zeroSection (.var (Fin.last 0)) oneTuple) A := by
  intro h
  have hg : zeroBlock.guard.Entails (face0.subst oneTuple.insert) := guardOfType h
  exact Bool.noConfusion (show false = true from (Tope.checkEntails_eq_true_iff _ _).mpr hg)

-- The right endpoint cannot select the patch at the left position.
example : ¬ PatchAt patches 0 face1 p₁ := by
  intro h
  unfold patches face0 face1 at h
  cases h

-- A formerly unforced position becomes usable after a shape map.
private def genericTuple : ShapeTuple 1 1 := fun _ => .coord ⟨0, by decide⟩
private def collapse : ShapeTuple 0 1 := fun _ => .zero
private def afterCollapse := baseWithSection.onShapes collapse .top
private def collapseMap : RawMap 1 3 0 3 := shapeMap collapse 3
private theorem collapseTyped : TypedMap baseWithSection afterCollapse collapseMap :=
  .onShapes sectionContextValid collapse .top ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))

example : ¬ baseWithSection.guard.Entails (face0.subst genericTuple.insert) := by
  intro h
  have hh := (Tope.checkEntails_eq_true_iff _ _).mpr h
  exact Bool.noConfusion (show false = true from hh)

example :
    CheckedTyping afterCollapse ((Tm.eval sectionLabel neutral genericTuple).subst collapseMap)
      (familyAt .zero) :=
  CheckedTyping.subst
    ⟨sectionContextValid, neutralType.evaluate sectionContextValid
      ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))⟩
    collapseTyped

example :
    CheckedTermEq afterCollapse ((Tm.eval sectionLabel neutral zeroTuple).subst collapseMap)
      (.var ⟨0, by decide⟩) (familyAt .zero) :=
  CheckedTermEq.subst ⟨sectionContextValid, forcedZero⟩ collapseTyped

example :
    TermEq afterCollapse ((Tm.eval sectionLabel neutral genericTuple).subst collapseMap)
      (.var ⟨0, by decide⟩) (familyAt .zero) :=
  TermEq.forcePatch (i := 0) (neutralType.subst collapseTyped.openMap) collapseTyped.domainValid
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide)) .first
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))


-- An observer depending on the section's value gives safety for a neutral
-- moving evaluation. Replacing the neutral by an abstraction preserves it.
private def markedBase : Block 0 0 := .empty .top
private def movingDomain : Block 1 0 := markedBase.domain 1 .top
private def movingObserver : Term 1 1 := .var (Fin.last 0)
private def movingLabel : Label 0 0 1 0 :=
  .mk 1 .top .marked .nil (.moving movingObserver)

private theorem markedBaseValid : Valid markedBase := .empty

private theorem movingFormation : Form markedBase (.extension movingLabel) := by
  have hv : Valid (movingDomain.snoc (.marked : TypeAt 1 0 0)) :=
    (markedBaseValid.domain (arity := 1) .top).snoc .marked
  refine Form.extension .marked ?_ ?_ (.moving .marked ?_)
  · intro _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ h _
    cases h
  · have ho := hv.variable (Fin.last 0)
    rw [Block.lookup_last] at ho
    exact ho

private def movingBody : Term 1 0 := .line (.coord (Fin.last 0))
private def movingAbs : Term 0 0 := .abs movingLabel movingBody

private theorem movingAbsTyping : HasType markedBase movingAbs (.extension movingLabel) := by
  refine HasType.abs movingFormation (.line .marked) ?_ (.moving ?_)
  · intro _ _ _ h
    cases h
  · exact Safe.line (.line .marked)

private def withMoving : Block 0 1 := markedBase.snoc (.extension movingLabel)
private def weakenedMoving : Label 0 1 1 0 :=
  movingLabel.subst (Substitution.weakenTerm (root 0 0))
private def movingNeutral : Term 0 1 := .var (Fin.last 0)
private def atZero : ShapeTuple 0 1 := fun _ => .zero

private theorem withMovingValid : Valid withMoving := markedBaseValid.snoc movingFormation

private theorem movingNeutralTyping : HasType withMoving movingNeutral (.extension weakenedMoving) := by
  have hs := withMovingValid.variable (Fin.last 0)
  rw [show withMoving = markedBase.snoc (.extension movingLabel) from rfl, Block.lookup_last] at hs
  exact hs

private theorem movingSafety : CheckedSafe withMoving (.eval weakenedMoving movingNeutral atZero) :=
  ⟨withMovingValid, Safe.evaluateMoving (tuple := atZero) movingNeutralTyping withMovingValid
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))⟩

example : CheckedSafe markedBase (.eval movingLabel movingAbs atZero) :=
  movingSafety.subst (.single markedBaseValid movingAbsTyping)

example : TermEq markedBase (.eval movingLabel movingAbs atZero) (.line .zero) .marked :=
  TermEq.computeAbs movingAbsTyping (.line .marked) markedBaseValid
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))

-- A fixed section can use equality to a weakened base term as its
-- introduction certificate. Here the base term is a variable.
private def fixedBase : Block 0 1 := markedBase.snoc (.marked : TypeAt 0 0 0)
private theorem fixedBaseValid : Valid fixedBase := markedBaseValid.snoc .marked
private def fixedObserver : Term 1 2 := .var ⟨0, by decide⟩
private def fixedLabel : Label 0 1 1 0 := .mk 1 .top .marked .nil (.fixed fixedObserver)

example : HasType fixedBase (.abs fixedLabel (.line .one)) (.extension fixedLabel) := by
  have hd : HasType fixedBase (.var ⟨0, by decide⟩) .marked := by
    have hs := fixedBaseValid.variable (Fin.last 0)
    exact hs
  have hE : Form fixedBase (.extension fixedLabel) := by
    refine Form.extension .marked ?_ ?_ (.fixed .marked ?_)
    · intro _ _ _ h
      cases h
    · intro _ _ _ _ _ _ _ h _
      cases h
    · exact (hd.weakenShapes (arity := 1) .top).weakenTerm (.marked : TypeAt 1 1 0)
  refine .abs hE (.line .marked) ?_ (.fixedConstant hd (.refl (hd.weakenShapes .top)))
  intro _ _ _ h
  cases h

-- Falsity compares formed types at their common level, including level one.
private def falseBase : Block 0 0 := .empty .bot
private def higherExtension : TypeAt 0 0 1 :=
  .extension (.mk 1 .top (.universe 0) .nil .plain)

example : CheckedTypeEq falseBase (.universe 0) higherExtension := by
  refine ⟨.empty, .falseGuard .universe ?_ ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))⟩
  refine Form.extension .universe ?_ ?_ .plain
  · intro _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ h _
    cases h


-- Mixed substitution acts on the term component itself after shape change.
example : CheckedForm (base.onShapes collapse .top) (familyAt .zero) := by
  let declaration : TypeAt 1 0 0 := .marked
  let term : Term 1 0 := .line (.coord (Fin.last 0))
  let φ : TypeAt 1 1 0 := .family (.var (Fin.last 0))
  have typedTerm : HasType base term declaration := .line .marked
  have formation : CheckedForm (base.snoc declaration) φ := by
    have hv : Valid (base.snoc declaration) := .snoc .empty .marked
    exact ⟨hv, .family (hv.variable (Fin.last 0))⟩
  have shapeChange := TypedMap.onShapes (Γ := base) .empty collapse .top
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))
  exact formation.subst (shapeChange.comp (.single .empty typedTerm))

-- Coincident formulas retain both positions and their distinct raw values.
private def variedPatches : PatchList 1 0 :=
  .cons (.le (.coord (Fin.last 0)) .zero) (.line (.meet .zero .zero))
    (.cons (.le .zero .zero) (.line .zero) .nil)

example : PatchAt (variedPatches.subst (shapeMap collapse 0)) 0
    (.le .zero .zero) (.line (.meet .zero .zero)) :=
  .first

example : PatchAt (variedPatches.subst (shapeMap collapse 0)) 1 (.le .zero .zero) (.line .zero) :=
  .next .first


-- The left patch and the unrestricted right patch meet on a nonempty face.
-- On their intersection the line at the fresh coordinate equals the zero line.
private def consistentBase : Block 1 0 :=
  .empty (.le (.coord (Fin.last 0)) .zero)

private def consistentDomain : Block 2 0 := consistentBase.domain 1 .top

private def consistentPatches : PatchList 2 0 :=
  .cons face0 (.line i) (.cons .top (.line .zero) .nil)

private def consistentLabel : Label 1 0 1 0 :=
  .mk 1 .top .marked consistentPatches (.moving (.line i))

private theorem consistentOverlap :
    TermEq ((consistentDomain.restrict face0).restrict .top) (.line i) (.line .zero) .marked := by
  refine .line (.line .marked) (.line .marked) ⟨?_, ?_⟩
  all_goals exact (Tope.checkEntails_eq_true_iff _ _).mp (by decide)

example : ¬ ((consistentDomain.restrict face0).restrict .top).guard.Entails .bot := by
  intro h
  have hh := (Tope.checkEntails_eq_true_iff _ _).mpr h
  exact Bool.noConfusion (show false = true from hh)

private theorem consistentForm : Form consistentBase (.extension consistentLabel) := by
  refine Form.extension .marked ?_ ?_ (.moving .marked (.line .marked))
  · intro j f v h
    cases h with
    | first => exact .line .marked
    | next h =>
      cases h with
      | first => exact .line .marked
      | next h => cases h
  · intro j k left right u v lt hj hk
    cases hj with
    | first =>
      cases hk with
      | first => exact (Nat.lt_irrefl _ lt).elim
      | next hk =>
        cases hk with
        | first => exact consistentOverlap
        | next hk => cases hk
    | next hj =>
      cases hj with
      | first =>
        cases hk with
        | first => exact (Nat.not_lt_zero _ lt).elim
        | next hk =>
          cases hk with
          | first => exact (Nat.lt_irrefl _ lt).elim
          | next hk => cases hk
      | next hj => cases hj

private def withOverlapSection : Block 1 1 := consistentBase.snoc (.extension consistentLabel)
private def overlapSectionLabel : Label 1 1 1 0 :=
  consistentLabel.subst (Substitution.weakenTerm (root 1 0))
private def overlapNeutral : Term 1 1 := .var (Fin.last 0)

example : ¬ withOverlapSection.guard.Entails .bot := by
  intro h
  have hh := (Tope.checkEntails_eq_true_iff _ _).mpr h
  exact Bool.noConfusion (show false = true from hh)

example : CheckedTermEq withOverlapSection (.line (.coord (Fin.last 0))) (.line .zero) .marked := by
  have hv : Valid withOverlapSection := .snoc .empty consistentForm
  have ht : HasType withOverlapSection overlapNeutral (.extension overlapSectionLabel) := by
    have h := hv.variable (Fin.last 0)
    rw [show withOverlapSection = consistentBase.snoc (.extension consistentLabel) from rfl,
      Block.lookup_last] at h
    exact h
  have h0 := TermEq.forcePatch (i := 0) (tuple := genericTuple) ht hv
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide)) .first
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))
  have h1 := TermEq.forcePatch (i := 1) (tuple := genericTuple) ht hv
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide)) (.next .first)
    ((Tope.checkEntails_eq_true_iff _ _).mp (by decide))
  exact ⟨hv, .trans h0.typings.2 h1.typings.2 (.symm h0.typings.2 h0.typings.1 h0) h1⟩

end RzkCore.C1.Judgment.Tests
