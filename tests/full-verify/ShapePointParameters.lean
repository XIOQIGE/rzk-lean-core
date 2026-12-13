import RzkCore.ShapePointReplay

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.ShapePoints

namespace ShapePointParameterTests

-- Even an unused universe parameter belongs to the identity of a reference.
private def i := CubeTerm.var 0
private def j := CubeTerm.var 1
private def F := Expr.shapePi .interval .top .unitType
private def Γ : Context := ⟨[.interval, .interval], [.eq i j], [(.id, F)]⟩
private def parameter : ExternalAssumption :=
  ⟨.sectionParameter, ⟨⟨⟨"local", "parameter", "point", [], "section-f"⟩, [1], 2, []⟩,
    .hasType Γ (.var 0) F⟩⟩
private def c : Comparison :=
  { ctx := Γ, cube := .interval, guard := .top, fiber := .unitType
    fn := .var 0, proof := .ref (.external parameter), left := i, right := j
    onLeft := .topIntro, onRight := .topIntro, equal := .assume 0, result := .unitType }
private def L := atKey parameter.use.key
private def empty : DeclarationDependencies := ⟨[], []⟩
private def used : DeclarationDependencies := ⟨[], [parameter]⟩

-- Supply the actual derivation to discharge the parameter in the positive case.
private def base := Proof.node (.core .base)
private def context := Proof.node (.core (.extend F .zero))
  [base, .node (.core (.shapePi .interval .top .unitType .zero)) [base, .node .unitType [base]]]
private theorem typed : Derivable L parameter.use.expected :=
  (checker L).sound (c := .node (.core (.var 0 F)) [context]) rfl

#guard !c.verify L

private def formation : ExternalAssumption :=
  ⟨.sectionParameter, ⟨{parameter.use.key with source := {parameter.use.key.source with name := "unit"}},
    .isType Γ .unitType .zero⟩⟩
private def converted : Comparison :=
  { c with
    proof := .node (.core (.conversion (.transport (.var 0) F F .zero)))
      [c.proof, .node (.core (.conversion (.typeRefl F .zero)))
        [.node (.core (.shapePi .interval .top .unitType .zero)) [context, .node .unitType [context]]]]
    conversion := some (.zero, .node (.core (.conversion (.typeRefl .unitType .zero)))
      [.ref (.external formation)]) }

private theorem formed : Derivable L formation.use.expected :=
  (checker L).sound (c := .node .unitType [context]) rfl

private def accepts (q : ShapePointReplay.Request) (allowed : List ExternalAssumption)
    (values := [1]) (height := 2) :=
  (ShapePointReplay.run values height [] allowed q).isSome

private def direct : ShapePointReplay.Request := ⟨c, ⟨used, empty⟩, [], []⟩

#guard accepts direct [parameter]
#guard !accepts direct []
#guard !accepts direct [parameter] [0]
#guard !accepts direct [parameter] [1] 3
#guard !accepts {direct with footprint := ⟨empty, used⟩} [parameter]

-- Conversion of the function contributes first, then conversion of the fiber.
private def both (deps : List ExternalAssumption) : ShapePointReplay.Request :=
  ⟨converted, ⟨empty, ⟨[], deps⟩⟩, [], []⟩

#guard accepts (both [parameter, formation]) [parameter, formation]
#guard !accepts (both [parameter, formation]) [parameter]
#guard !accepts (both [formation, parameter]) [parameter, formation]
#guard !accepts (both [formation]) [parameter, formation]
#guard !accepts (both [parameter]) [parameter, formation]

private theorem valid : Comparison.Valid L converted := by
  obtain ⟨out, ok⟩ := Option.isSome_iff_exists.mp
    (show (ShapePointReplay.run [1] 2 [] [parameter, formation]
      (both [parameter, formation])).isSome = true from rfl)
  apply ShapePointReplay.run_sound ok .empty
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact typed
  · exact formed

example : Derivable L converted.termEqJudgment := valid.termEq

#print axioms valid

end ShapePointParameterTests
