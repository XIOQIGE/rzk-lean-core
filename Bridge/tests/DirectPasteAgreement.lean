import RzkBridge.DirectPasteAgreement
import RzkBridge.DirectFaces
import RzkBridge.DirectSoundness

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Restricted
open RzkBridge.IntervalObstruction (L Γ A U x y b left right)

namespace DirectPasteAgreementTest

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (large : μ.IsInaccessible)

private abbrev P := ordinalComprehension μ
private def hints : Terms.Hints := fun _ _ => none

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil
    (.basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)))
    (.basic ((PrincipalLevel.var (i := 0) (l := .zero) rfl).universeType
      IntervalObstruction.zero)))
    (.basic ((PrincipalLevel.var (i := 1) (l := .zero) rfl).universeType
      IntervalObstruction.zero))

private theorem formA : Form (L := L) K Γ.types A .zero :=
  .basic ((PrincipalLevel.var (i := 2) (l := .zero) rfl).universeType IntervalObstruction.zero)

private def guard (upper : Bool) : Tope := if upper then right else left

private theorem pasteRule (upper : Bool) :
    Horizontal.Rule (L := L) K hints (Γ.withFace (guard upper)) left right x y A .zero :=
  ⟨tel K, by cases upper <;> rfl, formA K,
    .var (A := .var 0) (i := 1) rfl, .var (A := .var 1) (i := 0) rfl,
    rfl, rfl, by
      cases upper
      · exact .disjIntroL (.assume (.head _))
      · exact .disjIntroR (.assume (.head _))⟩

private theorem pastePlaced (upper : Bool) :
    Horizontal.Placed (L := L) K large hints (Shapes.atlas μ)
      (Shapes.base Γ.cubes [guard upper]) (Γ.withFace (guard upper)) left right x y A := by
  have empty : TopeEntails Γ.cubes [right, left, guard upper] .bot := by
    cases upper <;>
      exact verifyTopeCert_sound
        (c := .zeroNeOne (.eqTrans (.var 0) (.eqSymm (.assume 1)) (.assume 0))) rfl
  cases Shapes.paste (large := large) (pasteRule K upper) (.inr empty) with
  | term h => cases h
  | paste _ placed => exact placed

private def endpointRow (upper : Bool) {p q : Nat} :
    ShapeContexts.Points (horizontalInterval.diagram.obj p q) Γ.cubes :=
  ⟨fun
    | 0 => .point (if upper then horizontalInterval.one p q else horizontalInterval.zero p q)
    | _+1 => .star, by intro i; cases i <;> constructor⟩

private def endpointCell (upper : Bool) {p q : Nat} :
    (Shapes.domain Γ.cubes [guard upper]).obj p q :=
  ⟨endpointRow upper, by
    intro ψ h
    have eq : ψ = guard upper := List.mem_singleton.mp h
    subst ψ
    cases upper <;> rfl⟩

/-- A constant endpoint map into the named shape context in every bidegree. -/
private def endpoint (upper : Bool) : HorizontalEnds.H ⟶
    Shapes.base Γ.cubes [guard upper] where
  app m :=
    { app := fun n => ↾fun _ => (Shapes.rows Γ.cubes [guard upper] m n).symm (endpointCell upper)
      naturality := by
        intros
        apply ConcreteCategory.hom_ext
        intro _
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        funext i
        cases upper <;> cases i <;> rfl }
  naturality := by
    intros
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro _
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases upper <;> cases i <;> rfl

private theorem mixedTest (upper : Bool) {F : Tel μ} {Y : RealizedTable μ μ F.1}
    {vx vy : Section (ordinalSplit μ) Y}
    (env : telescope (L := L) K large (Shapes.base Γ.cubes [guard upper]) Γ.types = some F)
    (rx : slot F 1 = some ⟨Y, vx⟩) (ry : slot F 0 = some ⟨Y, vy⟩) :
    ∃ g : HorizontalEnds.H ⟶ F.1,
      pull g ⟨Y, vx⟩ =
        ⟨DecodedInterval.ambient K, SelectedBool.value K 0 HorizontalEnds.H false⟩ ∧
      pull g ⟨Y, vy⟩ =
        ⟨DecodedInterval.ambient K, SelectedBool.value K 0 HorizontalEnds.H true⟩ := by
  obtain ⟨F', W, f, _, _, env', w, _, _, _, renames, _⟩ :=
    (tel K).cartesian (hμ := large) (endpoint upper)
  have eq := Option.some.inj (env'.symm.trans env)
  subst F'
  have interval : telescope (L := L) K large HorizontalEnds.H Γ.types =
      some (⟨IntervalTelescope.context K, IntervalObstruction.telescope K⟩ : Tel μ) :=
    Mounted.prefixEval (Mounted.replay K large HorizontalEnds.H)
  have eq := Option.some.inj (w.symm.trans interval)
  subst W
  have hx := Option.some.inj ((renames rx).symm.trans (IntervalObstruction.lookup_x K))
  have hy := Option.some.inj ((renames ry).symm.trans (IntervalObstruction.lookup_y K))
  refine ⟨IntervalTelescope.assign K false true ≫ f, ?_, ?_⟩
  · rw [pull_comp, hx]
    exact pack (IntervalTelescope.lookupTy_assign K false true)
      (IntervalTelescope.older_assign K false true)
  · rw [pull_comp, hy]
    exact pack (IntervalTelescope.lookupTy_assign K false true)
      (IntervalTelescope.newest_assign K false true)

private structure Ambient where
  G : Tel μ
  table : RealizedTable μ μ G.1
  sx : Section (ordinalSplit μ) table
  sy : Section (ordinalSplit μ) table
  env : telescope (L := L) K large (Shapes.base Γ.cubes Γ.topes) Γ.types = some G
  typeRead : evaluate (L := L) K large Γ.types G A = some table
  readX : slot G 1 = some ⟨table, sx⟩
  readY : slot G 0 = some ⟨table, sy⟩

private theorem ambient : Nonempty (Ambient K large) := by
  obtain ⟨G, env, _, _, _⟩ := (tel K).compute (hμ := large) (Shapes.base Γ.cubes Γ.topes)
  obtain ⟨Y, sx, sy, ty, rx, ry⟩ := (pasteRule K false).branches env
  exact ⟨G, Y, sx, sy, env, ty, rx, ry⟩

private abbrev colorEntry (color : Bool) : Entry μ HorizontalEnds.H :=
  ⟨DecodedInterval.ambient K, SelectedBool.value K 0 HorizontalEnds.H color⟩

private theorem colors_ne : colorEntry K false ≠ colorEntry K true := by
  intro eq
  have sections : SelectedBool.value K 0 HorizontalEnds.H false =
      SelectedBool.value K 0 HorizontalEnds.H true := by injection eq
  have read := congrArg (fun s => s.val ≫ SelectedBool.read K 0 HorizontalEnds.H) sections
  rw [SelectedBool.value_read, SelectedBool.value_read] at read
  let vertex := (HorizontalEnds.ends.app zeroDegree).app zeroDegree false
  exact Bool.false_ne_true
    (congrArg (fun f : HorizontalEnds.H ⟶ HorizontalEnds.Bit =>
      (f.app zeroDegree).app zeroDegree vertex) read)

/-- Each endpoint accepts its own branch and rejects the other actual
ambient variable on a mixed assignment. The build succeeds in both cases. -/
private theorem selectedColors (a : Ambient K large) (upper : Bool) :
    ∃ (c : Cut (Shapes.atlas μ) Γ a.G (guard upper))
      (g : HorizontalEnds.H ⟶ c.F.1),
      let s := if upper then a.sy else a.sx
      let other := if upper then a.sx else a.sy
      let o := c.output a.table (P.reindex c.i s)
      build (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base Γ a.G A
        (guard upper) b = some o ∧
      Derivable L (.hasType Γ (if upper then y else x) (.restrict A (guard upper) b)) ∧
      (∃ z : o.Leaf s,
        pull (g ≫ c.i) ⟨a.table, P.mapSection o.forget z.val⟩ = colorEntry K upper) ∧
      pull (g ≫ c.i) ⟨a.table, other⟩ = colorEntry K (!upper) ∧
      IsEmpty (o.Leaf other) := by
  let rule := pasteRule K upper
  let place := pastePlaced K large upper
  have restriction : Restricted.Rule (L := L) K large hints (Shapes.faces (L := L) K large)
      Shapes.base Γ A (guard upper) b .zero :=
    Shapes.restriction (tel K) rfl (by cases upper <;> rfl) (formA K) (.paste rule place)
  obtain ⟨c, hit, face⟩ := Shapes.placed (φ := guard upper) (tel K) a.env
  have rx := Cut.var_on_face (c := c) a.readX
  have ry := Cut.var_on_face (c := c) a.readY
  obtain ⟨Y, wx, _, ev, branch, _⟩ := rule.branches face.1
  have eq : Y = a.table.reindex c.i :=
    congrArg Sigma.fst (Option.some.inj (branch.symm.trans rx))
  subst Y
  obtain ⟨g, hx, hy⟩ := mixedTest K large upper face.1 rx ry
  have formed := (restriction.compute a.env).1
  have make :
      Introduction (L := L) K large hints (Shapes.faces (L := L) K large) Shapes.base c A b
        (if upper then 0 else 1) a.table
        (P.reindex c.i (if upper then a.sy else a.sx)) (if upper then a.sy else a.sx) := by
    cases upper
    · exact introduce formed IntervalObstruction.first a.env hit face.1 a.typeRead a.readX
        (FaceAgreement.pasteLeft rule place (.assume (.head _)) face.1 ev a.readX)
    · exact introduce formed IntervalObstruction.second a.env hit face.1 a.typeRead a.readY
        (FaceAgreement.pasteRight rule place (.assume (.head _)) face.1 ev a.readY)
  have yes : pull (g ≫ c.i) ⟨a.table, if upper then a.sy else a.sx⟩ = colorEntry K upper := by
    rw [pull_comp]
    cases upper
    · exact hx
    · exact hy
  have no : pull (g ≫ c.i) ⟨a.table, if upper then a.sx else a.sy⟩ =
      colorEntry K (!upper) := by
    rw [pull_comp]
    cases upper
    · exact hy
    · exact hx
  refine ⟨c, g, make.buildRead, ?_,
    ⟨make.leaf, (congrArg (fun z => pull (g ≫ c.i) ⟨a.table, z⟩) make.leaf.property).trans yes⟩,
    no, ⟨?_⟩⟩
  · cases upper <;> exact make.raw
  · intro z
    have eq := congrArg (fun w => pull g ⟨a.table.reindex c.i, w⟩) (Cut.leaf_boundary z)
    cases upper
    · exact colors_ne K (hx.symm.trans (eq.symm.trans hy))
    · exact colors_ne K (hx.symm.trans (eq.trans hy))

example : ∃ a : Ambient K large, ∀ upper : Bool, ∃ c : Cut (Shapes.atlas μ) Γ a.G (guard upper),
    Derivable L (.hasType Γ (if upper then y else x) (.restrict A (guard upper) b)) ∧
    let s := if upper then a.sy else a.sx
    let other := if upper then a.sx else a.sy
    IsEmpty ((c.output a.table (P.reindex c.i s)).Leaf other) := by
  obtain ⟨a⟩ := ambient K large
  refine ⟨a, fun upper => ?_⟩
  obtain ⟨c, _, _, typed, _, _, empty⟩ := selectedColors K large a upper
  exact ⟨c, typed, empty⟩

#print axioms pasteReadLeft
#print axioms pasteReadRight
#print axioms FaceAgreement.pasteLeft
#print axioms FaceAgreement.pasteRight
#print axioms ambient
#print axioms mixedTest
#print axioms selectedColors

end
end DirectPasteAgreementTest
