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

private def Δ := (Γ.withTerm A).types
private def shift : TermSubst := fun i => .var (i+1)
private def shifted := Expr.restrict (.var 3) face (.recOr left (.var 2) right (.var 1))

private theorem typedShift : CheckedTermSubst L Γ Δ shift where
  target := .extendContext ctx form rfl
  scopeProof := by
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | n + 3 => omega
  imageTyping := by
    intro i B h
    have v : CheckedContext L (Γ.withTerm A) := .extendContext ctx form rfl
    match i with
    | 0 => cases h; exact .var (A := .var 1) (i := 1) v rfl
    | 1 => cases h; exact .var (A := .var 0) (i := 2) v rfl
    | 2 => cases h; exact .var (A := U) (i := 3) v rfl
    | n + 3 => cases h

private theorem weakened :
    let J := Shapes.combined (L := L) K hμ hints
    let j := Judgment.isType (Γ.withTerm A) shifted .zero
    let k := Judgment.subType (Γ.withTerm A) shifted (.var 3) (.lam shifted (.var 0))
    (Derivable L j ∧ J.Valid j) ∧ (Derivable L k ∧ J.Valid k) := by
  obtain ⟨G, e, _, s, _⟩ := (tel K).compute (hμ := hμ) (Shapes.base Γ.cubes Γ.topes)
  obtain ⟨_, Z, a, _⟩ := (formA K).compute (hμ := hμ) s
  have f : Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Δ = some (push G Z) := by
    change (Formation.telescope (L := L) K hμ (Shapes.base Γ.cubes Γ.topes) Γ.types).bind
      (fun B => (evaluate (L := L) K hμ Γ.types B A).map (push B)) = _
    rw [e, Option.bind_some, a, Option.map_some]
  have r := Renames.drop G Z
  have m := Moves.renaming r s (extend_slots s a) (by intro _ _ h; exact h)
  have ok := Shapes.actionSound (rule K hμ) (.extend (tel K) (formA K)) e f
    (by unfold Shapes.dropTo; rw [← Category.assoc]; rfl) m
    (Terms.Images.renaming r) ⟨trivial, trivial⟩ typedShift
  exact ⟨ok.1.2.2, ok.2.2.2⟩

#print axioms weakened

-- This checked substitution has the same target and preserves the universe slot.
-- Its older element is now a join. The ordinary branch reader cannot read it.
private def copy := Expr.recOr .top (.var 2) .top (.var 2)
private def nest : TermSubst := fun i => if i = 1 then copy else shift i
private def nested := Expr.recOr left copy right (.var 1)

private theorem typedNest : CheckedTermSubst L Γ Δ nest where
  target := typedShift.target
  scopeProof := by
    intro i h
    change i < 3 at h
    match i with
    | 0 | 1 | 2 => rfl
    | n + 3 => omega
  imageTyping := by
    intro i B h
    have v : CheckedContext L (Γ.withTerm A) := typedShift.target
    match i with
    | 0 => cases h; exact .var (A := .var 1) (i := 1) v rfl
    | 1 =>
      cases h
      have a : Derivable L (.isType (Γ.withTerm A) (.var 3) .zero) :=
        .typeOfMember (.var (A := U) (i := 3) v rfl) zero
      have z := (Derivable.var (A := .var 0) (i := 2) v rfl).assumeFace (φ := .top) rfl
      exact .recOr a z z (.termRefl (z.assumeFace (φ := .top) rfl)) (.disjIntroL .topIntro)
    | 2 => cases h; exact .var (A := U) (i := 3) v rfl
    | n + 3 => cases h

private theorem nestedFailure (G : Tel μ) :
    Derivable L (.isType (Γ.withTerm A) (.restrict (.var 3) face nested) .zero) ∧
    Restricted.build (L := L) K hμ hints (Shapes.faces (L := L) K hμ) Shapes.base
      (Γ.withTerm A) G (.var 3) face nested = none := by
  refine ⟨formed.substTerm typedNest, ?_⟩
  have fail (F : Tel μ) (Y : RealizedTable μ μ F.1) :
      Restricted.boundary (L := L) K hμ hints (Shapes.atlas μ) ((Γ.withTerm A).withFace face)
        F Y nested = none := by
    change Horizontal.evaluateOr (L := L) K hμ hints (Shapes.atlas μ) ((Γ.withTerm A).withFace face)
      F Y left copy right (.var 1) = none
    unfold Horizontal.evaluateOr
    split <;> rfl
  unfold Restricted.build
  split
  · rfl
  · simp only [Option.bind_eq_bind, fail, Option.bind_none]
    split <;> simp

#print axioms nestedFailure
end
