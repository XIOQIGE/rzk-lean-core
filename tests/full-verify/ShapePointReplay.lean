import RzkCore.ShapePointReplay

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.ShapePoints

namespace ShapePointReplayTests

open ShapePointReplay

private def L := limits [] 2
private def core (rule : Verify.Rule) (children : List Proof := []) := Proof.node (.core rule) children
private def conversion (rule : ConversionRule) (children : List Proof) :=
  core (.conversion rule) children
private def base := core .base
private def unitType (context : Proof) := Proof.node .unitType [context]
private def unit (context : Proof) := Proof.node .unit [context]

private def i := CubeTerm.var 0
private def j := CubeTerm.var 1
private def diagonal := Tope.eq i j
private def moving := Tope.eq (.var 0) (.var 1)
private def face (point : CubeTerm) := Tope.eq point .zero
private def fiber (point : CubeTerm) := Expr.restrict .unitType (face point) .unit
private def product := Expr.shapePi .interval moving (fiber (.var 0))
private def Γ : Context := ⟨[.interval, .interval], [diagonal], [(.id, product)]⟩

private def formFiber (point : CubeTerm) (context : Proof) :=
  core (.restrict .unitType (face point) .unit .zero) [unitType context, unit context]

private def context := core (.extend product .zero)
  [base, core (.shapePi .interval moving (fiber (.var 0)) .zero) [base, formFiber (.var 0) base]]
private def functionProof := core (.var 0 product) [context]
private def forward := TopeCert.eqTrans j (.assume 1) (.assume 0)
private def backward := TopeCert.eqTrans i (.eqSymm (.assume 1)) (.assume 0)

private def fiberProof (overlapTyping : Proof) :=
  conversion (.restrictCongr .unitType .unitType .unit .unit (face j) (face i) .zero forward backward)
    [formFiber j context, formFiber i context, conversion (.typeRefl .unitType .zero) [unitType context],
     conversion (.termRefl .unit .unitType) [overlapTyping]]

private def declaration (name : String) (judgment : Judgment) : DeclarationInstance :=
  ⟨⟨"local", "test", "tests/full-verify/ShapePointReplay.lean", [], name⟩, [],
   ⟨0, [], [], []⟩, ⟨[], 2, [], judgment⟩⟩
private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (proof : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨proof, []⟩⟩

private def function := declaration "guarded-function" (.hasType Γ (.var 0) product)
private def overlap := declaration "overlap-typing"
  (.hasType ((Γ.withFace (face j)).withFace (face i)) .unit .unitType)
private def functionOnly := [submit function functionProof]
private def inputs := functionOnly ++ [submit overlap (unit context)]

-- Reduce this guard through Bool.rec so decide_cbv can check the concrete run.
@[local cbv_eval] private theorem optionGuard (p : Prop) [Decidable p] :
    (guard p : Option Unit) = Bool.rec none (some ()) (decide p) := by
  by_cases h : p <;> simp [guard, h] <;> rfl

private theorem inputsAccepted : (FullVerify.run [] inputs).isSome := by decide_cbv
private def prior := (FullVerify.run [] inputs).get inputsAccepted
private def beforeOverlap := (FullVerify.run [] functionOnly).getD []

private theorem checked : FullVerify.run [] inputs = some prior :=
  Option.eq_some_of_isSome inputsAccepted

private def comparison : Comparison :=
  { ctx := Γ, cube := .interval, guard := moving, fiber := fiber (.var 0),
    fn := .var 0, proof := ref function, left := i, right := j, result := fiber i,
    onLeft := .eqRefl, onRight := .eqSymm (.assume 0), equal := .assume 0,
    conversion := some (.zero, fiberProof (ref overlap)) }

private def fiberGoal := Judgment.typeEq Γ (fiber j) (fiber i) .zero
private def request : Request :=
  { comparison, footprint := ⟨⟨[useOf function], []⟩, ⟨[useOf overlap], []⟩⟩,
    proofSlots := [1], conversionSlots := [0] }
private def check (history : List CheckedDeclaration) (q : Request) :=
  ShapePointReplay.run [] 2 history [] q
private def ledgers (fp : DeclarationFootprint) :=
  (fp.proofDeps.declarations, fp.proofDeps.assumptions,
   fp.conversionDeps.declarations, fp.conversionDeps.assumptions)

#guard prior.map CheckedDeclaration.key = [overlap.key, function.key]
#guard beforeOverlap.map CheckedDeclaration.key = [function.key]

-- The overlap typing is a grandchild of the restriction conversion.
#guard (check prior request).map (fun out => ledgers out.footprint) =
  some ([useOf function], [], [useOf overlap], [])

private theorem valid : comparison.Valid L := by
  have accepted : (check prior request).isSome := by decide_cbv
  obtain ⟨out, ok⟩ := Option.isSome_iff_exists.mp accepted
  exact ShapePointReplay.run_sound ok (FullVerify.run_sound checked).1 (by simp)

example : fiber j ≠ fiber i := by decide
example : i ≠ j := by decide

example : Derivable L (.hasType Γ (.shapeApp (.var 0) j) (fiber i)) := valid.typed.2

-- Both the function and the conversion draw on the checked prefix above.
example : Derivable L (.termEq Γ (.shapeApp (.var 0) i) (.shapeApp (.var 0) j) (fiber i)) := by
  have accepted : (check prior request).isSome := by decide_cbv
  obtain ⟨out, ok⟩ := Option.isSome_iff_exists.mp accepted
  exact ShapePointReplay.run_termEq ok (FullVerify.run_sound checked).1 (by simp)

-- The proof still names the guarded function when its slot points to the overlap.
private def firstFunctionSlot := {request with proofSlots := [0]}
#guard checkSlots prior request.footprint.proofDeps.declarations request.proofSlots
#guard !checkSlots prior firstFunctionSlot.footprint.proofDeps.declarations firstFunctionSlot.proofSlots
#guard (check prior firstFunctionSlot).isNone

-- Before the overlap declaration, the function replay succeeds at its earlier slot.
#guard checkSlots beforeOverlap firstFunctionSlot.footprint.proofDeps.declarations
  firstFunctionSlot.proofSlots
#guard (FullVerify.replay L beforeOverlap false function.instanceData.judgment comparison.proof).isSome
#guard (FullVerify.replay L beforeOverlap false fiberGoal (fiberProof (ref overlap))).isNone
#guard (check beforeOverlap firstFunctionSlot).isNone

private def withoutClaimedConversion (q : Request) : Request :=
  { q with footprint := {q.footprint with conversionDeps := ⟨[], []⟩}, conversionSlots := [] }

-- Both local checking and the early prefix can prove the fiber with an inline typing.
private def inline := {comparison with conversion := some (.zero, fiberProof (unit context))}
#guard (check beforeOverlap
  (withoutClaimedConversion {firstFunctionSlot with comparison := inline})).isSome

-- With the full prefix the nested certificate checks and reports the overlap.
-- Dropping its ledger entry and slot leaves the same certificate and points.
private def omitted := withoutClaimedConversion request
#guard checkSlots prior omitted.footprint.conversionDeps.declarations omitted.conversionSlots
#guard (FullVerify.replay L prior false fiberGoal (fiberProof (ref overlap))).map
  (fun out => ledgers out.footprint) = some ([], [], [useOf overlap], [])
#guard (check prior omitted).isNone

#guard (check prior {omitted with comparison := {comparison with conversion := none}}).isNone
#guard (check prior {request with comparison := {comparison with onRight := .eqRefl}}).isNone
#guard (check prior {request with comparison := {comparison with equal := .eqRefl}}).isNone
#guard (check prior {request with comparison := {comparison with result := fiber j}}).isNone

private def reverseFiber :=
  conversion (.typeSymm (fiber j) (fiber i) .zero) [fiberProof (ref overlap)]
#guard (FullVerify.replay L prior false (.typeEq Γ (fiber i) (fiber j) .zero) reverseFiber).isSome
#guard (check prior
  {request with comparison := {comparison with conversion := some (.zero, reverseFiber)}}).isNone

private def closed := {inline with proof := functionProof}
private def emptyRequest (c : Comparison) : Request := ⟨c, ⟨⟨[], []⟩, ⟨[], []⟩⟩, [], []⟩
private def constant : Comparison :=
  { closed with
    ctx := ⟨Γ.cubes, Γ.topes, []⟩, fiber := .unitType, fn := .shapeLam .interval moving .unit,
    proof := core (.shapeLam .interval moving .unitType .unit .zero) [base, unitType base, unit base],
    result := .unitType, conversion := none }

#guard closed.verify L
#guard (check [] (emptyRequest closed)).isSome
#guard constant.verify L
#guard (check [] (emptyRequest constant)).isSome
#guard !comparison.verify L
#guard (check [] (emptyRequest comparison)).isNone

example (c : Comparison) : (check [] (emptyRequest c)).isSome = true ↔ c.verify L = true :=
  ShapePointReplay.run_closed_iff [] 2 c

#print axioms ShapePointReplay.run_sound
#print axioms ShapePointReplay.run_termEq
#print axioms ShapePointReplay.run_exact
#print axioms ShapePointReplay.run_supported
#print axioms ShapePointReplay.run_closed_iff
#print axioms valid

end ShapePointReplayTests
