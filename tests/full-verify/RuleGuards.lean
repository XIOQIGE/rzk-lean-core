import RzkCore.RuleGuards

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.LevelTrace

namespace RuleGuardsTests

private def Γ : Context := ⟨[], [], []⟩
private def limits (height : Nat) : UniverseLimits := ⟨0, fun _ => 0, height⟩
private def core (r : Verify.Rule) (ps : List Proof := []) := Proof.node (.core r) ps
private def base := core .base
private def unitGoal := Judgment.hasType Γ .unit .unitType
private def unitIntro := Proof.node .unit [base]
private def unitForm := Proof.node .unitType [base]
private def unitReport : Report :=
  ⟨⟨⟨[], []⟩, ⟨[], []⟩⟩, [⟨unitGoal, false⟩, ⟨.isContext Γ, false⟩]⟩

-- The visited judgments write no level. Unit introduction still requires zero.
#guard unitReport.levels = []
#guard inspect (limits 1) [] false unitGoal unitIntro = some (unitReport, [.zero])
#guard (inspect (limits 0) [] false unitGoal unitIntro).isNone
#guard (inspect (limits 1) [] false unitGoal (.node .unit)).isNone
#guard (inspect (limits 1) [] false (.isType Γ .unitType .zero) unitForm).map Prod.snd =
  some [.zero, .zero]

private def etaGoal := Judgment.termEq Γ .unit .unit .unitType
private def eta (p : Proof) := core (.conversion (.unitEta .unit)) [p]
private def etaReport : Report :=
  ⟨unitReport.footprint, [⟨etaGoal, true⟩, ⟨unitGoal, true⟩, ⟨.isContext Γ, true⟩]⟩

-- Both η and its introduction premise contribute a guard.
#guard etaReport.levels = []
#guard inspect (limits 1) [] false etaGoal (eta unitIntro) = some (etaReport, [.zero, .zero])
#guard (inspect (limits 0) [] false etaGoal (eta unitIntro)).isNone

private def namedUnit (height : Nat) : DeclarationInstance :=
  ⟨⟨"local", "rule-guards", "tests/full-verify/RuleGuards.lean", [], "unit"⟩, [],
    ⟨0, [], [], []⟩, ⟨[], height, [], unitGoal⟩⟩
private def unitUse (height : Nat) : DeclarationUse := ⟨(namedUnit height).key, unitGoal⟩
private def cited (height : Nat) := Proof.ref (.earlier (unitUse height))
private def withPrior (height keyHeight : Nat) : Option (Report × List Level) := do
  let ds ← run [] [⟨namedUnit keyHeight, some ⟨unitIntro, []⟩⟩]
  inspect (limits height) ds false etaGoal (eta (cited keyHeight))

private def citedReport (height : Nat) : Report :=
  ⟨⟨⟨[], []⟩, ⟨[unitUse height], []⟩⟩, [⟨etaGoal, true⟩, ⟨unitGoal, true⟩]⟩

-- Replay retains the conversion reference and its exact instance bounds.
-- Only the inline η node contributes a guard.
#guard withPrior 1 1 = some (citedReport 1, [.zero])
#guard (withPrior 2 1).isNone
#guard withPrior 2 2 = some (citedReport 2, [.zero])

private def symbolic (height : Nat) : UniverseLimits :=
  ⟨2, fun i => if i = 0 then 1 else 3, height⟩
private def a := Level.var 0
private def b := Level.var 1
private def l := Level.succ a
private def k := Level.succ b
private def result := Level.succ k
private def A := Expr.univ a
private def B := Expr.univ b
private def formA := core (.universe a) [base]
private def extend := core (.extend A l) [base, formA]
private def formB := core (.universe b) [extend]
private def inputs := [formA, formB]
private def piGoal (m : Level) := Judgment.isType Γ (.pi A B) m
private def sigmaGoal := Judgment.isType Γ (.sigma A B) result
private def piProof (m : Level) := core (.pi A B l k m) inputs
private def sigmaProof := core (.sigma A B l k result) inputs
private def symbolicGuards : List Level := [.max l k, result, l, k, l]
private def binaryLevels : List Level := [result, a, b, l, a, a, k, b, a, l, a]

-- The inventory keeps the symbolic max and successors in pre-order.
#guard guards (piProof result) = symbolicGuards
#guard guards sigmaProof = symbolicGuards
#guard (inspect (symbolic 6) [] false (piGoal result) (piProof result)).map Prod.snd =
  some (binaryLevels ++ symbolicGuards)
#guard (inspect (symbolic 6) [] false sigmaGoal sigmaProof).map Prod.snd =
  some (binaryLevels ++ symbolicGuards)
#guard (inspect (symbolic 5) [] false (piGoal result) (piProof result)).isNone
#guard (inspect {symbolic 6 with arity := 1} [] false sigmaGoal sigmaProof).isNone
#guard (inspect (symbolic 6) [] false (piGoal l) (piProof l)).isNone

private def T := Expr.unitType
private def encoded := core (.encode T .zero) [unitForm]
private def raisedMember := core (.raiseMember T .zero l) [encoded]
private def decoded := core (.decode T l) [raisedMember]
private def raisedType := core (.raiseType T l k) [decoded]
private def lifted := core (.conversion (.typeLift T T .zero k))
  [core (.conversion (.typeRefl T .zero)) [unitForm]]

#guard (inspect (symbolic 5) [] false (.isType Γ T k) raisedType).map Prod.snd =
  some [k, l, l, .zero, .zero, k, l, l, .zero]
#guard (inspect (symbolic 4) [] false (.isType Γ T k) raisedType).isNone
#guard (inspect (symbolic 5) [] false (.typeEq Γ T T k) lifted).map Prod.snd =
  some [k, .zero, .zero, k, .zero]
#guard (inspect (symbolic 4) [] false (.typeEq Γ T T k) lifted).isNone

end RuleGuardsTests
