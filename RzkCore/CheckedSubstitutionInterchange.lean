import RzkCore.DependentPi

/-!
# Interchange of ordinary and cube substitutions

Cube substitution acts on the source and target telescopes of a checked
ordinary substitution and on every one of its images. The resulting
ordinary substitution gives the other path around the square on judgments.
-/

namespace RzkCore

/-- Cube substitution preserves the checks on a full ordinary substitution. -/
theorem CheckedTermSubst.substCube {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {τ : TermSubst} (s : CheckedTermSubst limits Γ Δ τ)
    {Ξ' : CubeCtx} (σ : CubeSubst Ξ' Γ.cubes) :
    CheckedTermSubst limits (Γ.substCube σ) ((Γ.retype Δ).substCube σ).types
      (τ.reindexCube σ) where
  target := s.target.substCube σ
  scopeProof := by
    simpa only [Context.substCube, Context.retype, List.length_map] using
      s.scopeProof.reindexCube σ
  imageTyping := by
    intro i B hget
    simp only [Context.substCube, List.getElem?_map, Option.map_eq_some_iff] at hget
    obtain ⟨⟨m, A⟩, hA, hB⟩ := hget
    cases hB
    change Derivable limits (.hasType ((Γ.retype Δ).substCube σ) ((τ i).substCube σ)
      (((A.substCube σ).renameTerm (fun j => j + (i + 1))).substTerm Ξ'
        (τ.reindexCube σ)))
    have annotation := Expr.substTerm_substCube (A.renameTerm (fun j => j + (i + 1))) τ σ
    rw [Expr.renameTerm_substCube] at annotation
    exact annotation ▸ (s.imageTyping i A hA).substCube σ

private theorem Judgment.context_substTerm (j : Judgment) (Δ : TyCtx) (τ : TermSubst) :
    (j.substTerm Δ τ).context = j.context.retype Δ := by
  cases j <;> rfl

private theorem Judgment.context_reindexCube (j : Judgment) {Γ' : Context}
    (f : ShapeContextMap Γ' j.context) :
    (j.reindexCube f).context = Γ' := by
  cases j <;> rfl

/-- The same cube substitution acts on the judgment after changing its
ordinary telescope. -/
def Judgment.cubeMapAfterTerm (j : Judgment) (Δ : TyCtx) (τ : TermSubst)
    {Ξ' : CubeCtx} (σ : CubeSubst Ξ' j.context.cubes)
    (hs : j.context.topes.all (Tope.checkScope j.context.cubes) = true) :
    ShapeContextMap ((j.context.retype Δ).substCube σ) (j.substTerm Δ τ).context :=
  Eq.mp (congrArg (ShapeContextMap ((j.context.retype Δ).substCube σ))
    (j.context_substTerm Δ τ).symm)
    (ShapeContextMap.substitution (Γ := j.context.retype Δ) σ hs)

/-- The two substitution orders give the same raw judgment with the same
tope context and telescope. Only the original topes must be scoped to form
the two cube context maps. -/
theorem Judgment.substTerm_substCube (j : Judgment) (Δ : TyCtx) (τ : TermSubst)
    {Ξ' : CubeCtx} (σ : CubeSubst Ξ' j.context.cubes)
    (hs : j.context.topes.all (Tope.checkScope j.context.cubes) = true) :
    (j.substTerm Δ τ).reindexCube
      (j.cubeMapAfterTerm Δ τ σ hs) =
      (j.reindexCube (ShapeContextMap.substitution σ hs)).substTerm
        ((j.context.retype Δ).substCube σ).types (τ.reindexCube σ) := by
  cases j <;>
    simp only [Judgment.cubeMapAfterTerm, Judgment.substTerm, Judgment.reindexCube,
      Judgment.context, ShapeContextMap.substitution, Context.retype, Context.substCube,
      Expr.substTerm_substCube] <;> rfl

/-- Both paths around the interchange square are admissible for any
derivable judgment and checked ordinary substitution. -/
theorem Derivable.substTerm_substCube {limits : UniverseLimits} {j : Judgment}
    (h : Derivable limits j) {Δ : TyCtx} {τ : TermSubst}
    (s : CheckedTermSubst limits j.context Δ τ) {Ξ' : CubeCtx}
    (σ : CubeSubst Ξ' j.context.cubes) :
    Derivable limits ((j.substTerm Δ τ).reindexCube
      (j.cubeMapAfterTerm Δ τ σ h.checkedContext.topeScope)) ∧
    Derivable limits ((j.reindexCube
      (ShapeContextMap.substitution σ h.checkedContext.topeScope)).substTerm
      ((j.context.retype Δ).substCube σ).types (τ.reindexCube σ)) := by
  have hc := h.substCube σ
  have sc : CheckedTermSubst limits
      (j.reindexCube (ShapeContextMap.substitution σ h.checkedContext.topeScope)).context
      ((j.context.retype Δ).substCube σ).types (τ.reindexCube σ) := by
    rw [Judgment.context_reindexCube]
    exact s.substCube σ
  exact ⟨(h.substTerm s).reindexCube _, hc.substTerm sc⟩

/-- Lifting an ordinary substitution under a term binder commutes with
reindexing each of its images along a cube substitution. -/
theorem TermSubst.lift_reindexCube {Ξ' Ξ : CubeCtx} (τ : TermSubst) (σ : CubeSubst Ξ' Ξ) :
    τ.lift.reindexCube σ = (τ.reindexCube σ).lift := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact Expr.renameTerm_substCube (τ i) Nat.succ σ

/-- The checked substitution under a dependent binder can be obtained by
lifting first and then substituting cubes. Its target annotation and images
are the ones obtained by substituting cubes first and then lifting. -/
theorem CheckedTermSubst.liftTerm_substCube {limits : UniverseLimits} {Γ : Context}
    {Δ : TyCtx} {τ : TermSubst} (s : CheckedTermSubst limits Γ Δ τ)
    {A : Expr} {l : Level} (hA : Derivable limits (.isType (Γ.retype Δ) (A.substTerm Γ.cubes τ) l))
    (hs : A.checkScope Γ.cubes Γ.types.length = true) {Ξ' : CubeCtx} (σ : CubeSubst Ξ' Γ.cubes) :
    CheckedTermSubst limits ((Γ.substCube σ).withTerm (A.substCube σ))
      ((.id, (A.substCube σ).substTerm Ξ' (τ.reindexCube σ)) :: ((Γ.retype Δ).substCube σ).types)
      (τ.reindexCube σ).lift := by
  have lifted := (s.liftTerm hA hs).substCube σ
  change CheckedTermSubst limits ((Γ.substCube σ).withTerm (A.substCube σ))
    ((.id, (A.substTerm Γ.cubes τ).substCube σ) :: ((Γ.retype Δ).substCube σ).types)
    (τ.lift.reindexCube σ) at lifted
  erw [Expr.substTerm_substCube, TermSubst.lift_reindexCube] at lifted
  exact lifted

namespace CheckedSubstitutionInterchangeTests

private def limits : UniverseLimits := ⟨0, fun _ => 0, 2⟩
private def face : Tope := .eq (.var 0) .one
private def guard : Tope := .eq (.var 0) (.var 1)
private def base : Context := ⟨[.interval], [face], [(.id, .var 0), (.id, .univ .zero)]⟩
private def source : Context := base.withTerm (.var 1)
private def argument : Expr := .shapeApp (.shapeLam .interval guard (.var 0)) (.var 0)
private def binder : Expr := .restrict (.var 2) face (.var 0)
private def under : Context := source.withTerm binder
private def atOne : CubeSubst [] base.cubes := .single (Ξ := []) .one

private theorem baseTelescope : CheckedTelescope limits base.types := by
  refine .cons (l := .zero) (.cons .nil ((PrincipalLevel.univ .zero).universeType ?_)) ?_
  · exact ⟨trivial, by decide⟩
  · exact (PrincipalLevel.var rfl).universeType ⟨trivial, by decide⟩

private theorem baseChecked : CheckedContext limits base := .boundedContext rfl baseTelescope

private theorem argumentTyping : Derivable limits (.hasType base argument (.var 1)) := by
  let guarded := base.withCubeGuard .interval guard
  have checked : CheckedContext limits guarded := .boundedContext rfl baseTelescope
  have carrier : Derivable limits (.isType guarded (.var 1) .zero) :=
    .typeForm checked ((PrincipalLevel.var rfl).universeType ⟨trivial, by decide⟩)
  have body : Derivable limits (.hasType guarded (.var 0) (.var 1)) :=
    .var (A := .var 0) checked rfl
  exact .shapeApp (.var rfl) (.shapeLam baseChecked carrier body) .eqRefl

private theorem checkedSingle :
    CheckedTermSubst limits source base.types (TermSubst.single argument) :=
  .single argumentTyping rfl

private theorem sourceChecked : CheckedContext limits source := by
  have hType : Derivable limits (.isType base (.var 1) .zero) :=
    .typeForm baseChecked ((PrincipalLevel.var rfl).universeType ⟨trivial, by decide⟩)
  exact .extendContext baseChecked hType rfl

private theorem binderTyping : Derivable limits (.isType source binder .zero) := by
  have carrier : Derivable limits (.isType source (.var 2) .zero) :=
    .typeForm sourceChecked ((PrincipalLevel.var rfl).universeType ⟨trivial, by decide⟩)
  have boundary : Derivable limits (.hasType source (.var 0) (.var 2)) :=
    .var (A := .var 1) sourceChecked rfl
  exact .restrictForm carrier (boundary.assumeFace (φ := face) rfl)

private theorem underBinderBoundary :
    Derivable limits (.convTerm under
      (.coerce (.lam (.restrict (.var 3) face (.var 1)) (.var 0)) (.var 3) (.var 0))
      (.var 1) (.var 3)) := by
  have checked : CheckedContext limits under := .extendContext sourceChecked binderTyping rfl
  have carrier : Derivable limits (.isType under (.var 3) .zero) :=
    .typeForm checked ((PrincipalLevel.var rfl).universeType ⟨trivial, by decide⟩)
  have boundary : Derivable limits (.hasType under (.var 1) (.var 3)) :=
    .var (A := .var 1) checked rfl
  have restricted : Derivable limits (.hasType under (.var 0) (.restrict (.var 3) face (.var 1))) :=
    .var (A := binder) checked rfl
  exact .restrictBoundary carrier (boundary.assumeFace rfl) restricted (.assume (by
    change face ∈ [face]
    simp))

private def endpointFace : Tope := .eq .one .one
private def endpointGuard : Tope := .eq (.var 0) .one
private def endpointArgument : Expr := .shapeApp (.shapeLam .interval endpointGuard (.var 0)) .one
private def endpointContext : Context :=
  (base.substCube atOne).withTerm (.restrict (.var 1) endpointFace endpointArgument)
private def endpointJudgment : Judgment :=
  let boundary := endpointArgument.renameTerm Nat.succ
  .convTerm endpointContext
    (.coerce (.lam (.restrict (.var 2) endpointFace boundary) (.var 0)) (.var 2) (.var 0))
    boundary (.var 2)

-- Both the face and the boundary in the binder annotation change. The
-- bound variable stays at index zero, and the old image weakens under it.
example : CheckedTermSubst limits
    ((source.substCube atOne).withTerm (.restrict (.var 2) endpointFace (.var 0)))
    endpointContext.types ((TermSubst.single argument).reindexCube atOne).lift :=
  checkedSingle.liftTerm_substCube (binderTyping.substTerm checkedSingle) rfl atOne

-- Ordinary substitution followed by cube substitution.
example : Derivable limits endpointJudgment := by
  have lifted := checkedSingle.liftTerm (binderTyping.substTerm checkedSingle) (by rfl)
  exact (underBinderBoundary.substTerm_substCube lifted atOne).1

-- Cube substitution followed by ordinary substitution.
example : Derivable limits endpointJudgment := by
  have lifted := checkedSingle.liftTerm (binderTyping.substTerm checkedSingle) (by rfl)
  exact (underBinderBoundary.substTerm_substCube lifted atOne).2

end CheckedSubstitutionInterchangeTests

end RzkCore
