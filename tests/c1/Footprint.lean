import RzkCore.C1.Footprint

namespace RzkCore.C1.Footprint.Tests

open Judgment Verify

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev empty : Block 0 0 := .empty .top
private abbrev base : Block 0 1 := empty.snoc (.universe 31)
private abbrev label (n : Nat) : Label 0 n 0 0 :=
  .mk 0 .top .marked (.cons .top (.line .zero) .nil) (.moving (.var (Fin.last n)))

private abbrev sectionBlock : Block 0 2 := base.snoc (.extension (label 1))
private abbrev tuple : ShapeTuple 0 0 := Fin.elim0

private def baseValid : Forest [.valid base] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def labelFormation : Forest [.form base (.extension (label 1))] :=
  let domain := base.domain 0 .top
  let patchScope := domain.restrict .top
  let validDomain : Forest [.valid domain] := .cons .domain baseValid .nil
  let validObserver : Forest [.valid (domain.snoc (.marked : TypeAt 0 1 0))] :=
    .cons .snoc (validDomain ::ᶠ leaf .marked) .nil
  let observer := .cons (.lookup 1) validObserver .nil
  let patch := .cons (.line (Γ := patchScope)) (leaf .marked) .nil
  let converted := .cons .convert
    (patch ::ᶠ .cons .reflType (leaf .marked) .nil ::ᶠ leaf .marked) .nil
  let coverage := .cons .typesCons (converted ::ᶠ leaf .typesNil) .nil
  let overlaps := .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil
  .cons .extension
    (leaf .marked ::ᶠ coverage ::ᶠ overlaps ::ᶠ
      .cons .moving (leaf .marked ::ᶠ observer) .nil) .nil

private def sectionValid : Forest [.valid sectionBlock] :=
  .cons .snoc (baseValid ::ᶠ labelFormation) .nil

private def forceArgs (first second : Forest [.valid sectionBlock])
    (result : LiteralTerm 0 2) :
    Forest [.forced sectionBlock (label 2) (.var (1 : Fin 2)) tuple 0 result .marked] :=
  .cons (.force 0)
    (first ::ᶠ .cons (.lookup 1) second .nil ::ᶠ leaf .entails ::ᶠ
      leaf .patchFirst ::ᶠ leaf .entails ::ᶠ leaf .index ::ᶠ
      leaf .termLiteral ::ᶠ leaf .typeLiteral) .nil

private def shared :=
  let valid := sectionValid
  forceArgs valid valid (.line .zero)

private def expanded :=
  forceArgs (.cons .snoc (baseValid ::ᶠ labelFormation) .nil)
    (.cons .snoc (baseValid ::ᶠ labelFormation) .nil) (.line .zero)

example : shared = expanded := rfl
#guard (audit shared).isSome
#guard (audit (forceArgs sectionValid sectionValid (.line .one))).isNone

private def nodeAt (path : Address) : Option Occurrence := occurrenceAt [] 0 shared path
private def report := inspect shared

example : (report.nodes.map Occurrence.address).Nodup := occurrences_nodup shared [] 0

-- The same validity object is replayed in two written slots. The report
-- preserves both addresses and ends with the parent after its eighth premise.
#guard (nodeAt [0, 0]).isSome && (nodeAt [0, 1, 0]).isSome
#guard ((inspect expanded).nodes.map Occurrence.address) == report.nodes.map Occurrence.address
#guard (report.nodes.map Occurrence.address).take 4 ==
  [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0], [0, 0, 1, 0]]
#guard ((report.nodes.map Occurrence.address).reverse.take 5) ==
  [[0], [0, 7], [0, 6], [0, 5], [0, 4]]

private def isConversion (node : Occurrence) : Bool :=
  match node.premises, node.goal, node.rule with
  | _, _, .convert => true
  | _, _, _ => false

private def isAnnotation (node : Occurrence) : Bool :=
  match node.premises, node.goal, node.rule with
  | _, _, .termLiteral | _, _, .typeLiteral => true
  | _, _, _ => false

private def isGuardEvidence (node : Occurrence) : Bool :=
  match node.premises, node.goal, node.rule with
  | _, _, .entails => true
  | _, _, _ => false

#guard (report.nodes.filter isConversion).length == 2
#guard (report.openNodes.filter isConversion).isEmpty
#guard (report.openNodes.filter isAnnotation).length == 2
#guard (report.openNodes.filter isGuardEvidence).length == 2

-- The unused universe declaration belongs to standing validity and the
-- written root interface. Its formed level is 32, regardless of tree depth.
#guard report.targetLevel == 32 && report.proofLevel == 32 && report.reserve == 33
#guard report.treeHeight < report.targetLevel
#guard ((nodeAt [0]).toList.flatMap Occurrence.scopes |>.head? |>.map ScopedFields.support) ==
  some [1]
#guard report.openNodes.all (fun node => node.scopes.all (fun scope => !(scope.support.contains 0)))

-- The observer binder's numerical index is also 1. The mark's lexical use
-- denotes that binder, while the forcing root uses sectionBlock's declaration.
#guard match nodeAt [0, 0, 1, 3] with
  | some node =>
    match node.scopes with
    | [scope] => scope.terms == 1 && scope.fields.variables == [.binder [1]]
    | _ => false
  | none => false

#guard (nodeAt [0]).bind (fun node => report.declarationOrigin node 1) == some (.root [0] 1)
#guard (nodeAt [0, 0, 1, 3, 1]).bind (fun node => report.declarationOrigin node 1) ==
  some (.observer [0, 0, 1, 3])

#guard report.openSupport == [.root [0] 1, .root [0] 1]
#guard report.proofSupport.contains (.observer [0, 0, 1, 3])
#guard !(report.proofSupport.contains (.root [0] 0))

private abbrev dependencyBlock : Block 0 3 :=
  ((empty.snoc (.marked : TypeAt 0 0 0)).snoc (.unit : TypeAt 0 1 0)).snoc (.family (.var (0 : Fin 2)))

-- The final declaration's type is read in its earlier prefix. Closing from it
-- retains position 0 and skips unused position 1, despite their declaration order.
#guard closeSupport dependencyBlock.telescope [2] == [0, 2]

private abbrev cutBase : Block 0 2 :=
  (empty.snoc (.unit : TypeAt 0 0 0)).snoc (.unit : TypeAt 0 1 0)
private abbrev cutTarget : Block 0 3 := cutBase.snoc (.unit : TypeAt 0 2 0)
private abbrev kept : Term 0 2 := .var (0 : Fin 2)
private abbrev unusedImage : Term 0 2 := .var (1 : Fin 2)
private abbrev oldTerm : Term 0 3 := .var (0 : Fin 3)

private theorem cutValid : Valid cutBase := .snoc (.snoc .empty .unit) .unit

private theorem rawCut : oldTerm.subst (Substitution.single unusedImage) = kept := rfl

-- This is typed replacement by an actual complete list. Its last image has
-- a genuine lookup of position 1. The selected judgment uses position 0 only.
example : HasType cutBase (oldTerm.subst (Substitution.single unusedImage)) .unit := by
  have source : HasType cutTarget oldTerm .unit := (cutValid.snoc Form.unit).variable 0
  have image : HasType cutBase unusedImage .unit := cutValid.variable 1
  have cut := source.subst (TypedMap.single cutValid image).openMap
  rw [rawCut] at cut ⊢
  exact cut

private def decorateLeaf (rule : Rule [] goal) (side : rule.condition) : Decorated [goal] :=
  .cons rule side .nil .nil

private def decoratePrepend : Decorated [goal] → Decorated rest → Decorated (goal :: rest)
  | .cons rule side children .nil, rest => .cons rule side children rest

local infixr:65 " ::ᵈ " => decoratePrepend

private def cutBaseProof : Decorated [.valid cutBase] :=
  .cons .snoc True.intro
    (.cons .snoc True.intro
      (decorateLeaf .empty True.intro ::ᵈ decorateLeaf .unit True.intro) .nil ::ᵈ
      decorateLeaf .unit True.intro) .nil

private def cutTargetProof : Decorated [.valid cutTarget] :=
  .cons .snoc True.intro (cutBaseProof ::ᵈ decorateLeaf .unit True.intro) .nil

private def oldProof : Decorated [.typing cutTarget oldTerm .unit] :=
  .cons (.lookup 0) True.intro cutTargetProof .nil

private def imageProof : Decorated [.typing cutBase unusedImage .unit] :=
  .cons (.lookup 1) True.intro cutBaseProof .nil

private def newProof : Decorated [.typing cutBase
    (oldTerm.subst (Substitution.single unusedImage)) .unit] :=
  .cons (.lookup 0) True.intro cutBaseProof .nil

private def openUses (report : Report) : List (List Nat) :=
  report.openNodes.flatMap (fun node => node.scopes.map ScopedFields.support)

#guard openUses (inspect oldProof.erase) == [[0]]
#guard openUses (inspect imageProof.erase) == [[1]]
#guard openUses (inspect newProof.erase) == [[0]]

end RzkCore.C1.Footprint.Tests
