import RzkBridge.DirectFormation
import RzkBridge.DirectApplication

open RzkBridge RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.PointedSyntax (L U A z empty one level zero allowed)
open CategoryTheory Cardinal RzkCore Semantics
open LeanFormalizations.CompleteSegalSpaces

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
private abbrev base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => pointContext

private theorem universe_form (Γ : TyCtx) : Form (L := L) K Γ U one :=
  .basic ((PrincipalLevel.univ .zero).universeType allowed)

private theorem generic_form (Γ : TyCtx) : Form (L := L) K ((.id, U) :: Γ) z .zero :=
  .basic ((PrincipalLevel.var (i := 0) rfl).universeType zero)

private theorem sum_form (reg : (K.size 1).IsRegular) (Γ : TyCtx) : Form (L := L) K Γ A level :=
  .sigma (universe_form K Γ) (generic_form K Γ) ⟨⟨trivial, trivial⟩, by decide⟩ reg

example (reg : (K.size 1).IsRegular) :
    (model (L := L) K hμ base).Valid (.isType empty A level) :=
  ((sum_form K reg []).sound (ctx := empty) (base := base) (hμ := hμ) .nil rfl).1.2

-- The raw dependent sum is the domain of the nonconstant application.
example :
    let G : Tel μ := ⟨pointContext, .base (M := ordinalSplit μ) pointContext⟩
    evaluate (L := L) K hμ [] G A = some (PointedDomain.X K hμ pointContext) := by
  intro G
  let T := PointedDomain.U K pointContext
  have u : evaluate (L := L) K hμ [] G U = some T := eval_univ zero
  let v : Slot L K (push G T) 0 .zero :=
    ⟨zero, PointedDomain.genericCode K pointContext, congrArg some (pack _ rfl)⟩
  have e : evaluate (L := L) K hμ [(.id, U)] (push G T) z = some (PointedDomain.E K pointContext) :=
    (basic_eval ((PrincipalLevel.var (i := 0) rfl).universeType zero)).trans (v.eval rfl)
  change evaluate (L := L) K hμ [] G (.sigma U z) = _
  change (evaluate (L := L) K hμ [] G U).bind (fun X =>
    (evaluate (L := L) K hμ [(.id, U)] (push G X) z).map (fun Y => X.sigma Y hμ.isRegular)) = _
  rw [u, Option.bind_some, e, Option.map_some]
  rfl

private def nested := Expr.pi U (.sigma (.var 0) (.var 1))
private abbrev lvl : Level := .max one (.max .zero .zero)

private theorem nested_form (reg : (K.size 0).IsRegular) (hi : (K.size 1).IsInaccessible) :
    Form (L := L) K [] nested lvl :=
  .pi (universe_form K [])
    (.sigma (generic_form K [])
      (.basic ((PrincipalLevel.var (i := 1) rfl).universeType zero))
      ⟨⟨trivial, trivial⟩, by decide⟩ reg)
    ⟨⟨trivial, trivial, trivial⟩, by decide⟩ hi

example (reg : (K.size 0).IsRegular) (hi : (K.size 1).IsInaccessible) :
    Derivable L (.hasType empty nested (.univ lvl)) ∧
      (model (L := L) K hμ base).Valid (.hasType empty nested (.univ lvl)) :=
  ((nested_form K reg hi).sound (ctx := empty) (base := base) (hμ := hμ) .nil rfl).2

-- Weakening a dependent function crosses both inner binders.
example (reg : (K.size 0).IsRegular) (hi : (K.size 1).IsInaccessible) :
    let c := empty.withTerm nested
    Derivable L (.hasType c (.var 0) (annotation nested 0)) ∧
      (model (L := L) K hμ base).Valid (.hasType c (.var 0) (annotation nested 0)) :=
  Telescope.variable_valid (ctx := empty.withTerm nested)
    (.extend .nil (nested_form K reg hi)) rfl rfl

-- In the same nested type, index 2 would reach past both binders.
private def missing := Expr.pi U (.sigma (.var 0) (.var 2))

example : ¬ Form (L := L) K [] missing lvl := by
  intro d
  have h := d.scope []
  exact Bool.noConfusion (show false = true from h)

-- Substitute U₀ for T : U₁ on both sides of a product binder.
private def γ := empty.withTerm (.univ one)
private def replace : TermSubst := .single U
private def arrow := Expr.pi (.var 0) (.var 1)

private theorem fitted : Fits L γ.types (γ.retype []) replace := by
  intro i B e
  cases i with
  | zero =>
    change some (Modality.id, Expr.univ one) = some (.id, B) at e
    cases e
    exact .lower allowed allowed (by decide)
  | succ => cases e

example (hi : (K.size 1).IsInaccessible) :
    ∃ (s : Assignment L K base γ [] replace) (X : RealizedTable μ μ s.source.1),
      evaluate (L := L) K hμ γ.types s.source arrow = some X ∧
      evaluate (L := L) K hμ [] s.target (.pi U U) = some (X.reindex s.map) := by
  have a : Form (L := L) K γ.types arrow (.max one one) :=
    .pi (.basic ((PrincipalLevel.var (i := 0) rfl).universeType allowed))
      (.basic ((PrincipalLevel.var (i := 1) rfl).universeType allowed))
      ⟨⟨trivial, trivial⟩, by decide⟩ hi
  have checked : CheckedTelescope L γ.types :=
    .cons .nil ((PrincipalLevel.univ one).universeType ⟨trivial, by decide⟩)
  obtain ⟨s, _, _, X, e, eq⟩ :=
    a.fitted (base := base) (hμ := hμ) fitted rfl checked .nil
  exact ⟨s, X, e, eq⟩

-- The first two levels need only be regular and inaccessible respectively
-- for the nested example. Construct the three-level stack from those bounds.
private def stack {ν : Cardinal.{0}} (hν : ν.IsInaccessible) (lt : ν < μ)
    (hμ : μ.IsInaccessible) : OrdinalHierarchy μ 3 := by
  let top : Cardinal.{0} := Order.succ ((2 : Cardinal.{0}) ^ ν)
  let size (i : Fin 3) : Cardinal.{0} :=
    if i.val = 0 then ℵ₀ else if i.val = 1 then ν else top
  have a : 2 ^ ℵ₀ < ν := hν.isStrongPrelimit hν.aleph0_lt
  have b : 2 ^ ν < top := Order.lt_succ _
  have c : ν < top := (cantor _).trans b
  have d : top < μ := hμ.isSuccLimit.succ_lt (hμ.isStrongPrelimit lt)
  refine OrdinalHierarchy.ofBounds size ?_ ?_ ?_
  · intro i
    unfold size
    split
    · exact le_rfl
    split
    · exact hν.aleph0_lt.le
    · exact (hν.aleph0_lt.trans c).le
  · intro i j e
    change i.val < j.val at e
    unfold size
    split_ifs <;> first | exact a | exact b | exact a.trans c | omega
  · intro i
    apply hμ.isStrongPrelimit
    unfold size
    split_ifs <;> first | exact lt | exact d | exact hν.aleph0_lt.trans lt

example {ν : Cardinal.{0}} (hν : ν.IsInaccessible) (lt : ν < μ) :
    (model (L := L) (stack hν lt hμ) hμ base).Valid (.isType empty nested lvl) :=
  ((nested_form (stack hν lt hμ) isRegular_aleph0 hν).sound (ctx := empty)
    (hμ := hμ) (base := base) .nil rfl).1.2

end
