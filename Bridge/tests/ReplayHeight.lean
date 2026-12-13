import RzkBridge.ReplayHeight

open RzkCore RzkCore.FullVerify RzkBridge.ReplayHeight

namespace ReplayHeightTests

private def Γ : Context := ⟨[], [], []⟩
private def lowerLevel : Level := .var 0

private def subtype (l : Level) : Judgment :=
  let U := Expr.univ l
  .subType Γ U U (.lam U (.var 0))

private def formationProof (l : Level) : Proof :=
  .node (.subRefl (.univ l) (.succ l))
    [.node (.core (.universe l)) [.node (.core .base) []]]

private def declaration (name : String) (j : Judgment) (height value : Nat) :
    DeclarationInstance :=
  ⟨⟨"local", "ordinal-replay", "Bridge/tests/ReplayHeight.lean", [], name⟩, [],
    ⟨1, [.le (.succ .zero) lowerLevel], [], []⟩, ⟨[value], height, [], j⟩⟩

private def imported (height : Nat) := declaration "imported" (subtype lowerLevel) height 1
private def unrelated := declaration "unrelated" (subtype lowerLevel) 6 4
private def unitParameter (height : Nat) :=
  declaration "unit-parameter" (.hasType Γ .unit .unitType) height 1

private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩

private def support (height : Nat) : ExternalAssumption :=
  ⟨.sectionParameter, useOf (unitParameter height)⟩

private def client (height : Nat) : DeclarationInstance :=
  let d := declaration "client" (subtype lowerLevel) height 1
  { d with
    schemaBindings := [⟨(unitParameter height).source, .term⟩]
    signature := { d.signature with parameterKinds := [.term] }
    instanceData := { d.instanceData with args := [.decl 0] } }

private def inputs (height : Nat) : List (DeclarationSubmission Certificate) :=
  [⟨imported height, some ⟨formationProof lowerLevel, []⟩⟩,
    ⟨unrelated, some ⟨formationProof lowerLevel, []⟩⟩,
    ⟨client height, some ⟨.ref (.earlier (useOf (imported height))), [.external (support height)]⟩⟩]

private theorem externalEvidence :
    ∀ a ∈ [support 4], Derivable (atKey a.use.key) a.use.expected := by
  intro a ha
  rcases List.mem_singleton.mp ha with rfl
  exact .unitIntro (.boundedContext rfl .nil) ⟨True.intro, by decide⟩

private structure Witness where
  fixture : Closure
  importedRow : ClosureInventory.Row
  importedMem : importedRow ∈ fixture.selectedRows
  importedSuccessor : Level.succ lowerLevel ∈ importedRow.levels
  measured_eq : fixture.measured = 3
  recorded_eq : fixture.recorded = 4
  externalEvidence : ∀ a ∈ fixture.allowed, Derivable (atKey a.use.key) a.use.expected

private def witness : Option Witness :=
  match success : ClosureInventory.audit [support 4] (inputs 4) with
  | some (root :: rest) => do
    let fixture : Closure :=
      ⟨[support 4], inputs 4, root :: rest, root, success, List.mem_cons_self⟩
    if hr : 1 < fixture.selectedRows.length then
      let importedRow := fixture.selectedRows[1]
      if h : Level.succ lowerLevel ∈ importedRow.levels ∧
          fixture.measured = 3 ∧ fixture.recorded = 4 then
        return ⟨fixture, importedRow, List.getElem_mem hr, h.1, h.2.1, h.2.2, externalEvidence⟩
      else none
    else none
  | _ => none

#guard witness.isSome

-- The root only refers to the subtyping judgment. Its certificate never
-- forms the universe, so only the imported row visits the successor.
#guard witness.any fun w =>
  !(w.fixture.root.levels.contains (.succ lowerLevel)) && w.importedRow.report.visits.any (fun visit =>
    decide (visit.goal = .isType Γ (.univ lowerLevel) (.succ lowerLevel)))
#guard witness.map (fun w => w.fixture.selectedRows.map (·.entry.key)) =
  some [(client 4).key, (imported 4).key]
#guard witness.map (fun w => w.fixture.rows.map (fun row =>
    requiredUniverseHeight row.entry.declaration.instanceData.limits.valuation row.levels)) =
  some [2, 6, 3]

-- Height two fits the root's tests. It is one short of the formation's
-- successor, even when the whole batch uses keys recorded at two.
#guard (ClosureInventory.audit [support 2] (inputs 2)).isNone
#guard (ClosureInventory.audit [support 3] (inputs 3)).isSome
private theorem insufficient (w : Witness) : ¬ w.fixture.measured ≤ 2 := by
  rw [w.measured_eq]
  decide

-- At the successful recorded height the same input fails without its
-- authorized section parameter.
#guard (ClosureInventory.audit [] (inputs 4)).isNone


open RzkBridge CategoryTheory LeanFormalizations.CompleteSegalSpaces

namespace Witness

variable (w : Witness)

abbrev hi := w.fixture.index w.importedMem w.importedSuccessor
abbrev lo := w.fixture.predecessor w.importedMem w.importedSuccessor

noncomputable section

-- The last index of the shorter stack still has a fibrant generic
-- classifier. Use the same ambient cardinal for both sizes.
private abbrev tall := Closure.standard.{0} w.fixture
private abbrev short := w.fixture.stack w.tall le_rfl
private abbrev target : Fin w.fixture.recorded := ⟨3, by rw [w.recorded_eq]; decide⟩
private theorem up : w.hi.castLE w.fixture.measured_le ≤ w.target := by
  change w.hi.val ≤ 3
  exact Nat.le_trans (Nat.le_of_lt w.hi.isLt) w.measured_eq.le

example : IsReedyFibrant (ordinalCodes (w.short.size w.hi)
    (OrdinalHierarchy.bound w.fixture.recorded)) :=
  (w.fixture.classifier w.tall le_rfl w.importedMem w.importedSuccessor).1

variable {B D : BisimplicialSet.{0}}

example (g : D ⟶ B) :
    w.tall.decode w.target (w.tall.lift w.up
      (w.short.subst (i := w.hi) g
        (w.short.lower (w.fixture.predecessor_lt w.importedMem w.importedSuccessor) B))) =
      (w.tall.family (w.lo.castLE w.fixture.measured_le)).U D :=
  w.fixture.decode_subst_lower w.tall le_rfl w.importedMem w.importedSuccessor w.up g

end
end Witness

#guard witness.map (fun w => (w.lo.val, w.hi.val)) = some (1, 2)

-- The semantic comparison needs a compatible interpretation and the
-- external derivation. Use a taller interpretation at height five.
example (w : Witness)
    (M : Semantics.CCTTWithShapes.{1,0,0})
    (e : M.toSplitComprehensionCat = ordinalSplit (OrdinalHierarchy.bound 5))
    (I : Semantics.PartialInterpretation M
      {w.fixture.root.entry.declaration.instanceData.limits with height := 5})
    (compat : Closure.Compatible M e I (OrdinalHierarchy.standard 5)) :
    let h : w.fixture.recorded ≤ 5 := by rw [w.recorded_eq]; decide
    (I.prefix h).Valid w.importedRow.entry.declaration.instanceData.judgment ↔
      I.Valid w.importedRow.entry.declaration.instanceData.judgment := by
  intro h
  exact (w.fixture.comparison (OrdinalHierarchy.standard 5) h M e I compat
    w.externalEvidence).2 w.importedRow w.importedMem

end ReplayHeightTests
