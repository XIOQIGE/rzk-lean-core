import RzkCore.C1.LockedMap

namespace RzkCore.C1.LockedMap.Tests

private abbrev parentScope (n : Nat) : Scope .directed := .root (.directed 0) n
private abbrev childScope (parentTerms childTerms : Nat) : Scope .directed :=
  .locked (parentScope parentTerms) .R (.directed 1) childTerms

private abbrev first {n : Nat} : Fin (n + 1) := 0
private abbrev second {n : Nat} : Fin (n + 2) := 1
private abbrev third {n : Nat} : Fin (n + 3) := 2
private abbrev fourth {n : Nat} : Fin (n + 4) := 3

private def annotation (d : Fin n) : TypeAt ((parentScope n).freshChild .R) 0 :=
  .family (.openBox .R .marked (.var d))

private def parentPair : Telescope IntervalExpr Tope (parentScope 0) 2 :=
  (Telescope.nil.snoc (.modal .R .marked)).snoc (.modal .R (annotation (n := 1) 0))

private def twoParentPairs : Telescope IntervalExpr Tope (parentScope 0) 4 :=
  (parentPair.snoc (.modal .R .marked)).snoc (.modal .R (annotation (n := 3) 2))

private def Γ : Ctx (parentScope 2) := .root (.directed .top) parentPair
private def Δ : Ctx (parentScope 4) := .root (.directed .top) twoParentPairs

private theorem parentMarked (ctx : Ctx (parentScope n)) (d : Fin n)
    (hd : HasType ctx (.var d) (.modal .R .marked)) :
    Form (freshContext ctx .R) (annotation d) :=
  .family (.openBox .marked hd .marked)

private theorem ΓValid : Valid Γ :=
  ⟨⟨True.intro, .modal .marked⟩, .modal (parentMarked _ 0 (by apply HasType.var; exact .modal .marked))⟩

private theorem ΔValid : Valid Δ :=
  ⟨⟨ΓValid, .modal .marked⟩, .modal (parentMarked _ 2 (by apply HasType.var; exact .modal .marked))⟩

private theorem twoCases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  have h₂ : i.val = 0 ∨ i.val = 1 := by omega
  exact h₂.imp Fin.ext Fin.ext

private def selectPair (useSecond : Bool) (i : Fin 2) : Fin 4 :=
  if useSecond then ⟨i.val + 2, by omega⟩ else i.castLE (by decide)

private def parentMap : Map (parentScope 2) (parentScope 4) :=
  .root (ShapeTuple.id 0) (fun i => .var (selectPair true i))

private theorem parentTyped : TypedMap Γ Δ parentMap := by
  refine ⟨ΓValid, ΔValid, .root (fun _ _ _ => rfl) ?_⟩
  intro i
  rcases twoCases i with rfl | rfl
  · refine HasType.var (Γ := Δ) third ?_
    exact .modal .marked
  · refine HasType.var (Γ := Δ) fourth ?_
    exact .modal (parentMarked Δ 2 (by apply HasType.var; exact .modal .marked))

private def childPair (n : Nat) : Telescope IntervalExpr Tope (childScope n 0) 2 :=
  (Telescope.nil.snoc .marked).snoc (.family (.var first))

private def twoChildPairs : Telescope IntervalExpr Tope (childScope 4 0) 4 :=
  ((childPair 4).snoc .marked).snoc (.family (.var third))

private def ΓChild : Ctx (childScope 2 2) := .locked .R Γ (.directed .top) (childPair 2)
private def ΔChild : Ctx (childScope 4 4) := .locked .R Δ (.directed .top) twoChildPairs

private theorem ΓChildValid : Valid ΓChild :=
  ⟨ΓValid, ⟨⟨True.intro, .marked⟩, .family (by apply HasType.var; exact .marked)⟩⟩

private theorem ΔChildValid : Valid ΔChild :=
  ⟨ΔValid, ⟨⟨⟨⟨True.intro, .marked⟩, .family (by apply HasType.var; exact .marked)⟩, .marked⟩,
    .family (by apply HasType.var; exact .marked)⟩⟩

private def childMap (useSecond : Bool) : Map (childScope 2 2) (childScope 4 4) :=
  .locked parentMap (ShapeTuple.id 1) (fun i => .var (selectPair useSecond i))

private theorem childTyped (useSecond : Bool) : TypedMap ΓChild ΔChild (childMap useSecond) := by
  refine ⟨ΓChildValid, ΔChildValid, .locked parentTyped.openMap (fun _ _ _ => rfl) ?_⟩
  intro i
  cases useSecond <;> rcases twoCases i with rfl | rfl
  · refine HasType.var (Γ := ΔChild) first ?_
    exact .marked
  · refine HasType.var (Γ := ΔChild) second ?_
    exact .family (by apply HasType.var; exact .marked)
  · refine HasType.var (Γ := ΔChild) third ?_
    exact .marked
  · refine HasType.var (Γ := ΔChild) fourth ?_
    exact .family (by apply HasType.var; exact .marked)

private theorem opened : CheckedTyping ΓChild (.openBox .R (annotation 0) (.var second))
    (openResult (annotation 0) (.directed 1) 2) := by
  have hd : HasType Γ (.var first) (.modal .R .marked) := by
    apply HasType.var
    exact .modal .marked
  refine CheckedTyping.openBox ΓChildValid (parentMarked Γ 0 hd) ?_
  apply HasType.var
  exact .modal (parentMarked Γ 0 hd)

example :
    let earlier := Context.locked .R Γ (.directed .top) (Telescope.nil.snoc .marked :
      Telescope IntervalExpr Tope (childScope 2 0) 1)
    Valid earlier ∧ Form earlier (.family (.var first)) :=
  ΓChildValid.childDeclaration second

-- The child images differ, with the second image checked at the family on the first.
example : (childMap false).variables first = .var first ∧ (childMap true).variables first = .var third :=
  ⟨rfl, rfl⟩

example : HasType ΔChild ((childMap true).variables second) (.family (.var third)) :=
  (childTyped true).openMap.imagePrefix second

example (choice : Bool) : TypedMap Γ Δ (childMap choice).parent :=
  (childTyped choice).parent

example : TypedMap (freshContext Γ .R) (freshContext Δ .R) (parentMap.freshChild .R) :=
  parentTyped.freshChild .R

-- Both choices use the second parent pair, including the inner opening in the annotation.
example (choice : Bool) :
    CheckedTyping ΔChild (.openBox .R (annotation 2) (.var fourth))
      (openResult (annotation 2) (.directed 1) 4) :=
  opened.subst_openBox (childTyped choice)

private def emptyRoot (mode : Mode) : Ctx (.root (ShapeSize.empty mode) 0) :=
  .root (freshGuard mode) .nil

private theorem emptyRootIdentity (mode : Mode) :
    TypedMap (emptyRoot mode) (emptyRoot mode)
      (.root (BlockShapeMap.identity (ShapeSize.empty mode)) Fin.elim0) := by
  refine ⟨True.intro, True.intro, .root ?_ (fun i => i.elim0)⟩
  cases mode with
  | flat => trivial
  | directed => intro _ _ _; rfl

private abbrev emptyScope (mode : Mode) := Scope.root (ShapeSize.empty mode) 0

private theorem openAtLetter (letter : Lock source target) :
    CheckedTyping (freshContext (emptyRoot source) letter)
      (.openBox letter .unit (.box (scope := emptyScope source) letter .unit .star)) .unit := by
  have ht : CheckedTyping (freshContext (emptyRoot source) letter)
      (.openBox letter .unit (.box (scope := emptyScope source) letter .unit .star))
      (openResult .unit (ShapeSize.empty target) 0) :=
    ⟨(emptyRootIdentity source).domainValid.freshChild letter,
      .openBox .unit (.box .unit .star) .unit⟩
  exact ht.subst_openBox ((emptyRootIdentity source).freshChild letter)

example := openAtLetter .C
example := openAtLetter .H
example := openAtLetter .Q
example := openAtLetter .R

-- Changing the second image alone would give it the family on the wrong variable.
private def mismatchedChildMap : Map (childScope 2 2) (childScope 4 4) :=
  .locked parentMap (ShapeTuple.id 1) (fun i => .var (if i = 0 then third else second))

example : ¬ TypedMap ΓChild ΔChild mismatchedChildMap := by
  intro hs
  have h : HasType ΔChild (.var second) (.family (.var third)) := hs.openMap.imagePrefix second
  have lookup {p : Scope .directed} {ctx : Ctx p} {i : Fin p.terms}
      {level : Nat} {A : TypeAt p level} (h : HasType ctx (.var i) A) :
      (⟨level, A⟩ : Declaration IntervalExpr Tope p) = ctx.lookup i := by cases h; rfl
  let familyIndex (decl : Declaration IntervalExpr Tope (childScope 4 4)) : Nat :=
    match decl with
    | ⟨0, .family (.var i)⟩ => i.val
    | _ => 4
  have wrong := congrArg familyIndex (lookup h)
  change 2 = 0 at wrong
  omega

-- The directed-root adapter preserves a dependent telescope and its image types.
private def commonRoot : Judgment.Block 0 2 :=
  ((Judgment.Block.empty .top).snoc .marked).snoc (.family (.var first))

example : Judgment.TypedMap commonRoot commonRoot (Substitution.identity (Judgment.root 0 2)) := by
  have valid : Valid commonRoot.toContext :=
    ⟨⟨True.intro, .marked⟩, .family (by apply HasType.var; exact .marked)⟩
  have typed : TypedMap commonRoot.toContext commonRoot.toContext
      (Substitution.identity (Judgment.root 0 2)) := by
    refine ⟨valid, valid, .root (fun _ _ _ => rfl) ?_⟩
    intro i
    rcases twoCases i with rfl | rfl
    · apply HasType.var
      exact .marked
    · apply HasType.var
      exact .family (by apply HasType.var; exact .marked)
  refine typed.toDirectedRoot ⟨⟨True.intro, True.intro⟩, True.intro⟩
    ⟨⟨True.intro, True.intro⟩, True.intro⟩ ?_
  intro i
  rcases twoCases i with rfl | rfl <;> exact ⟨True.intro, True.intro⟩

#print axioms Valid.childDeclaration
#print axioms Valid.freshChild
#print axioms OpenMap.imagePrefix
#print axioms TypedMap.freshChild
#print axioms TypedMap.parent
#print axioms Form.subst
#print axioms HasType.subst
#print axioms Form.weakenFresh
#print axioms CheckedTyping.openBox
#print axioms CheckedTyping.subst_openBox
#print axioms TypedMap.toDirectedRoot

end RzkCore.C1.LockedMap.Tests
