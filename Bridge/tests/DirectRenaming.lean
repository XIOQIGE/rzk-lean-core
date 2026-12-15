import RzkBridge.DirectRenaming

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces

open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.IntervalObstruction

noncomputable section
variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
private def hints : Terms.Hints := fun _ _ => none

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil
    (.basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)))
    (.basic ((PrincipalLevel.var (i := 0) (l := .zero) rfl).universeType zero)))
    (.basic ((PrincipalLevel.var (i := 1) (l := .zero) rfl).universeType zero))

private theorem formA : Form (L := L) K Γ.types A .zero :=
  .basic ((PrincipalLevel.var (i := 2) (l := .zero) rfl).universeType zero)

private theorem rule :
    Restricted.Rule (L := L) K hμ hints (Shapes.faces (L := L) K hμ) Shapes.base Γ A face b .zero := by
  refine Shapes.restriction (L := L) (γ := Γ) (φ := face) (A := A) (x := b) (tel K) rfl rfl (formA K) ?_
  have r : Horizontal.Rule (L := L) K hints (Γ.withFace face) left right x y A .zero :=
    ⟨tel K, rfl, formA K, .var (A := .var 0) (i := 1) rfl,
      .var (A := .var 1) (i := 0) rfl, rfl, rfl, .assume (.head _)⟩
  refine Shapes.paste r (.inr ?_)
  exact verifyTopeCert_sound
    (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl

private def collapse : TermRenaming := fun i => if i = 1 then 0 else i
private def collapsed := Expr.restrict A face (.recOr left y right y)

private theorem checkCollapse : CheckedTermRenaming L Γ Γ.types collapse where
  target := ctx
  scopeProof := by
    intro i h
    change i < 3 at h
    change collapse i < 3
    unfold collapse
    split <;> omega
  lookup := by
    intro i C e
    match i with
    | 0 => cases e; exact ⟨.var 1, rfl, rfl⟩
    | 1 => cases e; exact ⟨.var 1, rfl, rfl⟩
    | 2 => cases e; exact ⟨U, rfl, rfl⟩
    | n + 3 => cases e

private def duplicate (w : Expr) := Expr.recOr .top w .top w

-- An actual equality, with different terms on the two sides.
private theorem comparison :
    let J := Shapes.combined (L := L) K hμ hints
    let e := Judgment.termEq Γ (duplicate x) x A
    let e' := Judgment.termEq Γ (duplicate y) y A
    Derivable L e ∧ J.Valid e ∧ Derivable L e' ∧ J.Valid e' := by
  obtain ⟨G, e, _, _, vars⟩ := (tel K).compute (hμ := hμ) (Shapes.base Γ.cubes Γ.topes)
  obtain ⟨_, ⟨X, u⟩, _, ev, i⟩ := vars (i := 1) (A := .var 0) rfl
  have pts := Shapes.selected (γ := Γ) (G := G) (Shapes.root e).1
  have ent : TopeEntails Γ.cubes Γ.topes (.disj .top .top) := .disjIntroL .topIntro
  obtain ⟨d, hit⟩ := Shapes.split (G := G) pts ent (𝟙 G.1)
  have w := first.assumeFace (φ := .top) rfl
  have j : LocalBranches.Rule G X _ L A (𝟙 G.1) Γ (duplicate x) :=
    .join form hit (.var (v := u) (i := 1) w i) (.var (v := u) (i := 1) w i)
      (.termRefl (w.assumeFace (φ := .top) rfl)) (.refl _) ent
  have t := j.sound.1
  have h := Shapes.renamedEquality hints (tel K) e (formA K) ev pts j
    (.var (v := u) (i := 1) first i) (.step t first (.left t w .topIntro)) (tel K) checkCollapse
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms comparison

private theorem contraction :
    let J := Shapes.combined (L := L) K hμ hints
    let j := Judgment.isType Γ collapsed .zero
    let k := Judgment.subType Γ collapsed A (.lam collapsed (.var 0))
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) := by
  have h := Shapes.renamedSound (rule K hμ) (tel K) checkCollapse ⟨trivial, trivial⟩
  exact ⟨h.1.2.2, h.2.2.2⟩

-- All indices remain in range, but the universe slot has become an element.
private def corrupt : TermRenaming := fun _ => 0

private theorem mismatch :
    (∀ i, i < Γ.types.length → corrupt i < Γ.types.length) ∧
      ¬ CheckedTermRenaming L Γ Γ.types corrupt := by
  refine ⟨fun _ _ => by change 0 < 3; decide, fun h => ?_⟩
  have m : Matches Γ.types Γ.types corrupt := h.lookup
  have e := m.codes (i := 2) (l := .zero) rfl
  contradiction

#print axioms contraction
#print axioms mismatch
end
