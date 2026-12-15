import RzkCore.DiagramCalculus.DependentFrame
import RzkCore.DiagramCalculus.Sharpen

namespace RzkCore.DiagramCalculus.DependentFrame.Tests

open C1 Judgment Verify

-- F is declared over d : D. G is declared over d : D, p : F(d).
private def signature : Signature 2 :=
  .snoc (.snoc .nil (.snoc .nil .marked))
    (.snoc (.snoc .nil .marked) (.pull 0 [.var 0]))

private def point : IntervalExpr 1 := .coord 0

-- Both fibers are available, at the varying point and at zero respectively.
private def parameters : Telescope 2 1 2 :=
  .snoc (.snoc .nil (.pull 0 [.line point])) (.pull 0 [.line .zero])

private def before : Option (CompiledBlock 1 4) := signature.probe .top parameters

private def binary : Pull 2 1 2 := ⟨1, [.line point, .var 0]⟩

private def accepts (probe : Option (CompiledBlock k (symbols + n)))
    (pull : Pull symbols k n) : Bool :=
  (probe.map fun Γ => match pull.certificate Γ with
    | none => false
    | some request => request.verify.isSome).getD false

private def generates (probe : Option (CompiledBlock k (symbols + n)))
    (pull : Pull symbols k n) : Bool :=
  (probe.map fun Γ => (pull.certificate Γ).isSome).getD false

#guard accepts before binary

-- The second ordinary argument is genuinely dependent on the first.
-- These two lists are in scope and have the claimed arity.
#guard before.isSome
#guard !generates before (⟨1, [.var 0, .line point]⟩ : Pull 2 1 2)
#guard !generates before (⟨1, [.line point, .var 1]⟩ : Pull 2 1 2)
#guard accepts before (⟨1, [.line .zero, .var 1]⟩ : Pull 2 1 2)

-- The terminal U₀ must be reached at exactly the end of the written list.
#guard !generates before (⟨1, [.line point]⟩ : Pull 2 1 2)
#guard !generates before (⟨1, [.line point, .var 0, .star]⟩ : Pull 2 1 2)

-- An ill-typed earlier-symbol pull cannot enter a later frame declaration.
#guard (Signature.compile (.top : Tope 0)
  (Signature.snoc (.snoc .nil (.snoc .nil .marked)) (.snoc .nil (.pull 0 [.star])))).isNone

private def writtenArguments : Term k n → Option (IntervalExpr k × IntervalExpr k × Fin n)
  | .app (.mk (.el 0 (.app _ (.var _) (.line fiberPoint))) (.universe 0))
      (.app _ (.var _) (.line first)) (.var second) => some (first, fiberPoint, second)
  | _ => none

private def observedArguments (probe : Option (CompiledBlock k (2 + n)))
    (pull : Pull 2 k n) : Option (IntervalExpr k × IntervalExpr k × Fin (2 + n)) := do
  let Γ ← probe
  let certificate ← pull.certificate Γ
  writtenArguments certificate.code

#guard observedArguments before binary == some (point, point, 2)

private def collapsed : ArgumentMap 1 2 0 1 :=
  ⟨fun _ => .zero, fun _ => .var 0⟩

private def after : Option (CompiledBlock 0 3) :=
  signature.probe .top (.snoc .nil (.pull 0 [.line .zero]))

#guard accepts after (binary.reindex collapsed)
#guard observedArguments after (binary.reindex collapsed) == some (.zero, .zero, 2)

private def unaryLabel (k n : Nat) : Binder IntervalExpr Tope (root k n) 0 1 :=
  .mk .marked (.universe 0)

private def fiber (i : Fin n) (d : Term k n) : TypeAt k n 0 :=
  .el 0 (.app (unaryLabel k n) (.var i) d)

private def expectedFrame (k : Nat) : Block k 2 :=
  let base := (Block.empty (.top : Tope k)).snoc (.pi (unaryLabel k 0))
  base.snoc (.pi (.mk .marked (.pi (.mk (fiber (0 : Fin 2) (Tm.var (scope := root k 2) (1 : Fin 2))) (.universe 0)))))

private def expectedBefore : Block 1 4 :=
  ((expectedFrame 1).snoc (fiber (0 : Fin 2) (.line point))).snoc (fiber (0 : Fin 3) (.line .zero))

private def expectedAfter : Block 0 3 :=
  (expectedFrame 0).snoc (fiber (0 : Fin 2) (.line .zero))

private theorem collapseFrame : collapsed.PreservesFrame expectedBefore expectedAfter := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun i => i.elim0) i
    rfl

example : (binary.reindex collapsed).sharpen expectedAfter =
    (binary.sharpen expectedBefore).map (fun A => A.subst (collapsed.sharpen 2)) :=
  binary.sharpen_reindex collapsed collapseFrame

private theorem typedCollapse (source : Valid expectedBefore) (target : Valid expectedAfter) :
    TypedMap expectedBefore expectedAfter (collapsed.sharpen 2) := by
  have images : ∀ i : Fin 4, HasType expectedAfter ((collapsed.sharpen 2).variables i)
      ((expectedBefore.lookup i).type.subst (collapsed.sharpen 2)) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact target.variable (2 : Fin 3)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact target.variable (2 : Fin 3)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact target.variable (1 : Fin 3)
    refine Fin.lastCases ?_ (fun i => i.elim0) i
    exact target.variable (0 : Fin 3)
  exact ⟨source, target, ⟨by intro _ chain truth; exact truth,
    fun i => (images i).formation, images⟩⟩

-- Compare the actual compiler outputs with the written contexts before
-- transporting the replayed source certificate along the typed list.
private def sourceProbe : CompiledBlock 1 4 := before.get (by decide +kernel)
private def targetProbe : CompiledBlock 0 3 := after.get (by decide +kernel)

private theorem source_same : sourceProbe.block = expectedBefore :=
  ((sourceProbe.matches expectedBefore).get (by decide +kernel)).down
private theorem target_same : targetProbe.block = expectedAfter :=
  ((targetProbe.matches expectedAfter).get (by decide +kernel)).down

private def sourcePull : PullCertificate sourceProbe.block binary :=
  (binary.certificate sourceProbe).get (by decide +kernel)

private theorem transported : CheckedForm targetProbe.block
    ((Ty.el 0 sourcePull.code).subst (collapsed.sharpen 2)) := by
  have sourceTyped : Valid sourceProbe.block := (sourcePull.verify_sound (by decide +kernel)).2.valid
  have targetTyped : Valid targetProbe.block := targetProbe.valid_of_replay (by decide +kernel)
  have fixed : collapsed.PreservesFrame sourceProbe.block targetProbe.block := by
    rw [source_same, target_same]
    exact collapseFrame
  have map : TypedMap sourceProbe.block targetProbe.block (collapsed.sharpen 2) := by
    rw [source_same, target_same]
    rw [source_same] at sourceTyped
    rw [target_same] at targetTyped
    exact typedCollapse sourceTyped targetTyped
  exact (sourcePull.reindex_sound (by decide +kernel) collapsed fixed map).2

-- A nullary code remains a variable; this is the same syntax as #1675.
private def nullarySignature : Signature 1 := .snoc .nil .nil
private def nullaryProbe : CompiledBlock 0 1 :=
  (nullarySignature.compile .top).get (by decide)
private def nullary : Pull 1 0 0 := ⟨0, []⟩
private def legacy : DiagramCalculus.Signature := ⟨0⟩

example : nullaryProbe.block = legacy.frame := rfl
example : accepts (some nullaryProbe) nullary = true := by decide
example : nullary.sharpen nullaryProbe.block =
    some ((DiagramCalculus.Display.atom 0 : DiagramCalculus.Display legacy 0).sharpen 0) := rfl

private def legacyProbe : DiagramCalculus.Probe legacy 1 0 := ⟨.top, .nil⟩
private def legacyProjection :=
  DiagramCalculus.Proof.projection legacyProbe (.atom 0)

example : CheckedTyping (legacyProbe.snoc (.atom 0)).sharpen (Tm.var (scope := root 1 2) (1 : Fin 2))
    ((DiagramCalculus.Display.atom 0 : DiagramCalculus.Display legacy 1).sharpen 1) :=
  (DiagramCalculus.Proof.sharpen_sound (proof := legacyProjection) (by decide)).2.2

example : TypedMap
    (legacyProbe.snoc (.atom 0)).sharpen
    ((legacyProbe.snoc (.atom 0)).onShapes (fun _ => (.zero : IntervalExpr 0)) .top).sharpen
    ((legacyProbe.snoc (.atom 0)).shapeSubstitution (fun _ => .zero)) :=
  legacyProjection.reindex_map (fun _ => .zero) .top (by decide)

#print axioms Verify.Rule.sound
#print axioms Signature.compile
#print axioms PullCertificate.verify_sound
#print axioms Pull.sharpen_reindex
#print axioms PullCertificate.reindex_sound
#print axioms CompiledBlock.matches
#print axioms transported

end RzkCore.DiagramCalculus.DependentFrame.Tests
