import RzkBridge.DirectFaces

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

private theorem interval :
    let J := Shapes.restricted (L := L) K hμ hints
    let t := Judgment.isType Γ T .zero
    let u := Judgment.subType Γ T A (.lam T (.var 0))
    (Derivable L t ∧ J.Valid t) ∧ (Derivable L u ∧ J.Valid u) :=
  (rule K hμ).sound

private def bad := Expr.recOr left (.var 3) right y

-- The same cover is still selected. Reading slot three fails on the actual face.
private theorem wrongSlot {G : Tel μ}
    (e : Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types = some G) :
    let cuts := Shapes.faces (L := L) K hμ
    ∃ (c : Restricted.Cut (Shapes.atlas μ) Γ G face) (C : Horizontal.Cover c.F.1),
      cuts Γ G face = some c ∧
      Horizontal.select (Shapes.atlas μ) (Γ.withFace face) c.F left right = some C ∧
      (Restricted.build (L := L) K hμ hints cuts Shapes.base Γ G A face b).isSome = true ∧
      Restricted.build (L := L) K hμ hints cuts Shapes.base Γ G A face bad = none := by
  obtain ⟨_, c, X, _, _, hit, ty, _, good, f, _⟩ := (rule K hμ).compute e
  obtain ⟨p, s, _⟩ := c.target
  obtain ⟨C, sel, _⟩ := Shapes.selects (G := c.F) (γ := Γ.withFace face)
    (φ := left) (ψ := right) s (.assume (.head _))
  refine ⟨c, C, hit, sel, by rw [good]; rfl, ?_⟩
  obtain ⟨F, k, dep, _⟩ := (tel K).compute (hμ := hμ) (Shapes.base Γ.cubes (face :: Γ.topes))
  have same := Option.some.inj (k.symm.trans f)
  subst F
  have miss : slot c.F 3 = none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro a ha
    have k : (slot c.F 3).isSome = true := Option.isSome_iff_exists.mpr ⟨a, ha⟩
    rw [LocalBranches.slot_isSome, dep] at k
    contradiction
  have branch : Horizontal.branch (L := L) K hμ hints (Γ.withFace face).types c.F (X.reindex c.i)
      (.var 3) = none := by
    simp only [Horizontal.branch, Terms.run, miss, Option.bind_none]
  have fail : Restricted.boundary (L := L) K hμ hints (Shapes.atlas μ) (Γ.withFace face)
      c.F (X.reindex c.i) bad = none := by
    change Horizontal.evaluateOr (L := L) K hμ hints (Shapes.atlas μ) (Γ.withFace face)
      c.F _ left (.var 3) right y = none
    simp only [Horizontal.evaluateOr, sel, branch, Option.bind_eq_bind, Option.bind_none]
  simp only [Restricted.build, hit, Option.bind_eq_bind, Option.bind_some,
    Projected.keep ty, f, ite_true, fail, Option.bind_none]

#print axioms wrongSlot

-- The same model retains arbitrary local judgments, including the typed
-- branch comparison, and implements formation and explicit forgetting.
private theorem together :
    let J := Shapes.combined (L := L) K hμ hints
    (∀ j, (Shapes.interpretation (L := L) K hμ).Valid j → J.Valid j) ∧
      J.Valid (.isType Γ T .zero) ∧ J.Valid (.subType Γ T A (.lam T (.var 0))) := by
  have ok := interval K hμ
  exact ⟨fun _ h => Shapes.fromLocal h, Shapes.fromRestricted ok.1.2,
    Shapes.fromRestricted ok.2.2⟩

#print axioms together

#print axioms interval
end
