import RzkCore.LevelTrace

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.LevelTrace

namespace LevelTraceTests

private def Γ : Context := ⟨[], [], []⟩
private def limits (height : Nat) : UniverseLimits := ⟨1, fun _ => 0, height⟩
private def one := Level.succ .zero
private def higher := Level.succ (.succ (.var 0))
private def U₀ := Expr.univ .zero
private def coercion := Expr.lam U₀ (.var 0)
private def castGoal := Judgment.hasType Γ (.coerce coercion U₀ .unitType) U₀
private def subGoal := Judgment.subType Γ U₀ U₀ coercion
private def formGoal := Judgment.isType Γ U₀ one
private def argGoal := Judgment.hasType Γ .unitType U₀
private def comparisonGoal (l : Level) := Judgment.typeEq Γ U₀ U₀ l
private def castRule := Rule.coerce U₀ U₀ coercion .unitType one

private def core (r : Verify.Rule) (ps : List Proof := []) := Proof.node (.core r) ps
private def base := core .base
private def form := core (.universe .zero) [base]
private def argumentProof := core (.encode .unitType .zero) [.node .unitType [base]]
private def reflType (formation : Proof) := core (.conversion (.typeRefl U₀ one)) [formation]
private def subtype (l : Level) (comparison : Proof) :=
  Proof.node (.subConv U₀ U₀ l) [comparison]
private def inlineSubtype (l : Level) :=
  subtype l (core (.conversion (.typeLift U₀ U₀ one l)) [reflType form])

private def decl (name : String) (height : Nat) (j : Judgment)
    (levels : List Level := []) : DeclarationInstance :=
  ⟨⟨"local", "level-trace", "tests/full-verify/LevelTrace.lean", [], name⟩, [],
    ⟨1, [], levels, []⟩, ⟨[0], height, [], j⟩⟩

private def useOf (d : DeclarationInstance) : DeclarationUse := ⟨d.key, d.instanceData.judgment⟩
private def ref (d : DeclarationInstance) := Proof.ref (.earlier (useOf d))
private def submit (d : DeclarationInstance) (p : Proof) : DeclarationSubmission Certificate :=
  ⟨d, some ⟨p, []⟩⟩

private def argument (height : Nat) := decl "argument" height argGoal
private def formation := decl "formation" 2 formGoal
private def prior (height : Nat) := run [] [submit (argument height) argumentProof]
private def inlineAudit (height : Nat) (l : Level) : Option Report := do
  let ds ← prior height
  audit (limits height) ds false castGoal
    (.node castRule [inlineSubtype l, form, ref (argument height)])

private def inlineReport (height : Nat) (l : Level) : Report :=
  ⟨⟨⟨[useOf (argument height)], []⟩, ⟨[], []⟩⟩,
    [⟨castGoal, false⟩, ⟨subGoal, false⟩, ⟨comparisonGoal l, true⟩,
      ⟨comparisonGoal one, true⟩, ⟨formGoal, true⟩, ⟨.isContext Γ, true⟩,
      ⟨formGoal, false⟩, ⟨.isContext Γ, false⟩, ⟨argGoal, false⟩]⟩

private def inlineLevels (l : Level) : List Level :=
  [.zero, .zero, .zero, .zero, .zero, .zero,
    .zero, .zero, l, .zero, .zero, one, one, .zero, one, .zero, .zero]

-- The #1284 declaration inventories give height two. The inlined comparison
-- exposes the higher classifier at its own judgment boundary in the trace.
private def client := decl "client" 3 castGoal [one]
#guard requiredUniverseHeight (limits 3).valuation
    (client.instanceData.usedLevels client.signature ++ argGoal.levels) = 2
#guard inlineAudit 3 higher = some (inlineReport 3 higher)
#guard (inlineAudit 3 higher).map Report.levels = some (inlineLevels higher)
#guard (inlineAudit 3 higher).map (fun r => r.height (limits 3).valuation) = some 3
#guard (inlineAudit 2 higher).isNone
#guard inlineAudit 2 one = some (inlineReport 2 one)
#guard (inlineAudit 2 one).map Report.levels = some (inlineLevels one)
#guard (inlineAudit 2 one).map (fun r => r.height (limits 2).valuation) = some 2

private def checkCast (children : List Proof) : Option Report := do
  let ds ← prior 2
  audit (limits 2) ds false castGoal (.node castRule children)

-- Swapping leaves, omitting the last premise, or appending a duplicate fails.
#guard (checkCast [inlineSubtype one, ref (argument 2), form]).isNone
#guard (checkCast [inlineSubtype one, form]).isNone
#guard (checkCast [inlineSubtype one, form, ref (argument 2), ref (argument 2)]).isNone
#guard (audit (limits 2) [] false castGoal (.node castRule
    [inlineSubtype one, form, ref (argument 2)])).isNone

-- A reference may occur in both ledgers and multiple times in a single ledger.
-- The ordinary premises of sndConvert inherit conversion from the rule.
private def repeatedAudit : Option Report := do
  let ds ← run [] [submit (argument 2) argumentProof, submit formation form]
  let formed := ref formation
  let moved := Proof.node (.sndConvert U₀ .unit .unitType one)
    [ref (argument 2), formed, .node (.convType U₀ one) [formed]]
  audit (limits 2) ds false castGoal
    (.node castRule [subtype one (reflType formed), formed, moved])

#guard repeatedAudit = some
  ⟨⟨⟨[useOf formation], []⟩,
    ⟨[useOf formation, useOf (argument 2), useOf formation, useOf formation], []⟩⟩,
    [⟨castGoal, false⟩, ⟨subGoal, false⟩, ⟨comparisonGoal one, true⟩, ⟨formGoal, true⟩,
      ⟨formGoal, false⟩, ⟨argGoal, false⟩, ⟨argGoal, true⟩, ⟨formGoal, true⟩,
      ⟨.convType Γ U₀ U₀, true⟩, ⟨formGoal, true⟩]⟩
#guard repeatedAudit.map Report.levels = some
  [.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, one,
    one, .zero, one, .zero, .zero, .zero, one, .zero, .zero, .zero, one, .zero]

-- A successful raw audit of an external reference still requires support.
private def hyp : ExternalAssumption := ⟨.sectionParameter, useOf (argument 2)⟩
private def hypRef := Proof.ref (.external hyp)
private def clientOfHyp := submit (decl "client-of-hyp" 2 argGoal) hypRef
#guard audit (limits 2) [] false argGoal hypRef = some
  ⟨⟨⟨[], [hyp]⟩, ⟨[], []⟩⟩, [⟨argGoal, false⟩]⟩
#guard audit (limits 2) [] true argGoal hypRef = some
  ⟨⟨⟨[], []⟩, ⟨[], [hyp]⟩⟩, [⟨argGoal, true⟩]⟩
private def hypComparison := Judgment.convTerm Γ .unitType .unitType U₀
#guard audit (limits 2) [] false hypComparison (.node (.convTerm .unitType U₀) [hypRef]) = some
  ⟨⟨⟨[], []⟩, ⟨[], [hyp]⟩⟩, [⟨hypComparison, true⟩, ⟨argGoal, true⟩]⟩
#guard (run [] [clientOfHyp]).isNone
#guard (run [hyp] [clientOfHyp]).isSome

-- Unit introduction checks level zero locally. Neither visited judgment
-- writes any level, so the trace height is zero although replay needs one.
private def unitGoal := Judgment.hasType Γ .unit .unitType
private def unitIntro := Proof.node .unit [base]
private def unitAudit := audit (limits 1) [] false unitGoal unitIntro
#guard unitAudit = some
  ⟨⟨⟨[], []⟩, ⟨[], []⟩⟩, [⟨unitGoal, false⟩, ⟨.isContext Γ, false⟩]⟩
#guard unitAudit.map Report.levels = some []
#guard unitAudit.map (fun r => r.height (limits 1).valuation) = some 0
#guard (audit (limits 0) [] false unitGoal unitIntro).isNone

end LevelTraceTests
