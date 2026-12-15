import RzkCore.C1.Verify

namespace RzkCore.C1.Judgment.DependentSumTests

open Verify

private def node (rule : Rule premises goal) (children : Forest premises) : Forest [goal] :=
  .cons rule children .nil

private def withRest (tree : Forest [goal]) (rest : Forest goals) : Forest (goal :: goals) :=
  match tree with
  | .cons rule children .nil => .cons rule children rest

private abbrev point : IntervalExpr 1 := .coord 0

private abbrev frame (r : IntervalExpr k) : Block k 1 :=
  (Block.empty .top).snoc (.family (.line r))

private abbrev binderAt (k n : Nat) : Binder IntervalExpr Tope (root k n) 0 0 :=
  .mk .marked (.family (.var (Fin.last n)))

private abbrev value : Term k 1 := .var (Fin.last 0)

private abbrev paired (r : IntervalExpr k) : Term k 1 :=
  .pair (binderAt k 1) (.line r) value

private abbrev first (r : IntervalExpr k) : Term k 1 := .fst (binderAt k 1) (paired r)
private abbrev second (r : IntervalExpr k) : Term k 1 := .snd (binderAt k 1) (paired r)

private def typedLine : Forest [.typing (Γ : Block k n) (.line r) .marked] :=
  node .line (node .marked .nil)

private def lineFiber (r : IntervalExpr k) : Forest [.form (Γ : Block k n) (.family (.line r))] :=
  node .family typedLine

private def frameValid (r : IntervalExpr k) : Forest [.valid (frame r)] :=
  node .snoc (withRest (node .empty .nil) (lineFiber r))

private def valueTyping (r : IntervalExpr k) :
    Forest [.typing (frame r) (value : Term k 1) (.family (.line r))] := by
  change Forest [.typing (frame r) (.var (Fin.last 0)) ((frame r).lookup (Fin.last 0)).type]
  exact node (.lookup (Fin.last 0)) (frameValid r)

private def boundFamily (r : IntervalExpr k) :
    Forest [.form ((frame r).snoc (.marked : TypeAt k 1 0))
      (.family (.var (Fin.last 1)))] := by
  refine node .family ?_
  change Forest [.typing ((frame r).snoc (.marked : TypeAt k 1 0)) (.var (Fin.last 1))
    (((frame r).snoc (.marked : TypeAt k 1 0)).lookup (Fin.last 1)).type]
  exact node (.lookup (Fin.last 1))
    (node .snoc (withRest (frameValid r) (node .marked .nil)))

private def sumForm (r : IntervalExpr k) :
    Forest [.form (frame r) (.sigma (binderAt k 1))] :=
  node .sigma (withRest (node .marked .nil) (boundFamily r))

private def pairInputs {r s : IntervalExpr k}
    (secondInput : Forest [.typing (frame r) (value : Term k 1) (.family (.line s))]) :
    Forest [.form (frame r) (.sigma (binderAt k 1)), .typing (frame r) (.line s) .marked,
      .typing (frame r) value (.family (.line s))] :=
  withRest (sumForm r) (withRest typedLine secondInput)

private def pairTyping (r : IntervalExpr k) :
    Forest [.typing (frame r) (paired r) (.sigma (binderAt k 1))] :=
  node .pair (pairInputs (valueTyping r))

-- Both projections replay at the exact result determined by the common annotation.
example : (verifyTyping (withRest (frameValid point)
    (node .fst (pairTyping point)))).isSome = true := by decide

example : (verifyTyping (t := second point) (A := .family (first point))
    (withRest (frameValid point)
      (node .snd (withRest (frameValid point) (pairTyping point))))).isSome = true := by decide

private def firstBeta (r : IntervalExpr k) :
    Forest [.valid (frame r), .termEq (frame r) (first r) (.line r) .marked] :=
  withRest (frameValid r) (node .fstBeta (pairInputs (valueTyping r)))

private def secondBeta (r : IntervalExpr k) :
    Forest [.valid (frame r), .termEq (frame r) (second r) value (.family (first r))] :=
  withRest (frameValid r)
    (node .sndBeta (withRest (frameValid r) (pairInputs (valueTyping r))))

example : (firstBeta point).replay.isSome = true := by decide
example : (secondBeta point).replay.isSome = true := by decide

-- Replay the explicit fixed-family comparison at the same two indices used in beta.
private def instanceEq :
    Forest [.valid (frame point),
      .typeEq (frame point) (.family (first point)) (.family (.line point))] := by
  let indexEq := node .fstBeta (pairInputs (valueTyping point))
  let firstFiber := node .family (node .fst (pairTyping point))
  exact withRest (frameValid point)
    (node .singleInsertion (withRest (node .marked .nil) (withRest (boundFamily point)
      (withRest indexEq (withRest firstFiber (lineFiber point))))))

example : (verifyTypeEq instanceEq).isSome = true := by decide

private abbrev zeroTuple : ShapeTuple 0 1 := fun _ => .zero

-- Specialize the coordinate to zero. The telescope, binder annotation and both
-- equations transport using the public typed action.
example : CheckedTermEq (frame (.zero : IntervalExpr 0)) (first .zero) (.line .zero) .marked := by
  have evidence := ((firstBeta point).replay.get (by decide)).down
  have checked : CheckedTermEq (frame point) (first point) (.line point) .marked :=
    ⟨evidence.1, evidence.2.1⟩
  exact checked.subst (TypedMap.onShapes evidence.1 zeroTuple .top (fun _ _ h => h))

example : CheckedTermEq (frame (.zero : IntervalExpr 0)) (second .zero) value
    (.family (first .zero)) := by
  have evidence := ((secondBeta point).replay.get (by decide)).down
  have checked : CheckedTermEq (frame point) (second point) value (.family (first point)) :=
    ⟨evidence.1, evidence.2.1⟩
  exact checked.subst (TypedMap.onShapes evidence.1 zeroTuple .top (fun _ _ h => h))

-- A certificate for a stale value must supply both directions of the line comparison.
-- This uses identical replay nodes for the control (zero) and the mutation (one).
private def replacementInput (s : IntervalExpr 0) :
    Forest [.typing (frame (.zero : IntervalExpr 0)) value (.family (.line s))] := by
  let Γ := frame (.zero : IntervalExpr 0)
  let indices : Forest [.termEq Γ (.line .zero) (.line s) .marked] :=
    node .lineEq (withRest typedLine (withRest typedLine
      (withRest (node .entails .nil) (node .entails .nil))))
  let fibers : Forest [.typeEq Γ (.family (.line .zero)) (.family (.line s))] :=
    node .familyEq (withRest (lineFiber .zero) (withRest (lineFiber s) indices))
  exact node .convert (withRest (valueTyping .zero) (withRest fibers (lineFiber s)))

private def replaceFirst (s : IntervalExpr 0) :
    Forest [.valid (frame (.zero : IntervalExpr 0)),
      .typing (frame (.zero : IntervalExpr 0)) (paired s) (.sigma (binderAt 0 1))] :=
  withRest (frameValid .zero) (node .pair (pairInputs (replacementInput s)))

example : (verifyTyping (replaceFirst .zero)).isSome = true := by decide
example : (verifyTyping (replaceFirst .one)).isSome = false := by decide
example : (verifyTyping (withRest (frameValid (.one : IntervalExpr 0))
    (pairTyping .one))).isSome = true := by decide

private def replaceFirstBeta (s : IntervalExpr 0) :
    Forest [.valid (frame (.zero : IntervalExpr 0)),
      .termEq (frame (.zero : IntervalExpr 0)) (second s) value (.family (first s))] :=
  withRest (frameValid .zero)
    (node .sndBeta (withRest (frameValid .zero) (pairInputs (replacementInput s))))

example : (replaceFirstBeta .zero).replay.isSome = true := by decide
example : (replaceFirstBeta .one).replay.isSome = false := by decide

-- The hypothesis missing from the mutated certificate fails on an actual chain.
example : (Tope.top : Tope 0).checkEntails (.le .one .zero) = false := by decide

example : Form (Block.empty (.top : Tope 0))
    (show TypeAt 0 0 3 from .sigma (.mk .unit (.universe 2))) :=
  .sigma .unit .universe

private abbrev codePair : Binder IntervalExpr Tope (root 0 0) 1 0 := .mk (.universe 0) .unit

example : HasType (Block.empty .top) (.fst codePair (.pair codePair (.quote .unit) .star))
    (show TypeAt 0 0 1 from .universe 0) :=
  (HasType.pair (.sigma .universe .unit) (.quote .unit .universe) (.star .unit)).projectFirst

example : HasType (Block.empty .top) (.snd codePair (.pair codePair (.quote .unit) .star))
    (show TypeAt 0 0 0 from .unit) :=
  (HasType.pair (.sigma .universe .unit) (.quote .unit .universe) (.star .unit)).projectSecond
    .empty

#print axioms TypeEq.instantiate
#print axioms TermEq.computeFst
#print axioms TermEq.computeSnd
#print axioms CheckedTermEq.subst
#print axioms Rule.sound
#print axioms Decorated.replays
#print axioms verifyTyping_sound
#print axioms verifyTypeEq_sound

end RzkCore.C1.Judgment.DependentSumTests
