import RzkCore.C1.CodeConversion
import RzkCore.C1.Footprint

namespace RzkCore.C1.CodeConversion.Tests

open Judgment Verify

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

-- The universe test of N §6. The two endpoints prescribe different codes.
private abbrev ends (k n : Nat) : PatchList (k + 1) n :=
  let j := IntervalExpr.coord (Fin.last k)
  .cons (.le j .zero) (.quote (.unit : TypeAt (k + 1) n 0))
    (.cons (.le .one j) (.quote (.marked : TypeAt (k + 1) n 0)) .nil)

private abbrev label (k n : Nat) : Label k n 1 1 :=
  .mk 1 .top (.universe 0) (ends k n) .plain

private abbrev ctx (k : Nat) : Block k 1 :=
  (Block.empty (.top : Tope k)).snoc (.extension (label k 0))

private def quoted {Γ : Block k n} {A : TypeAt k n 0} (h : Forest [.form Γ A]) :
    Forest [.typing Γ (.quote A) (.universe 0)] :=
  .cons .quote (h ::ᶠ leaf .universeForm) .nil

private def formed (Γ : Block k n) (ψ : Tope (k + 1) := .top) :
    Forest [.form Γ (.extension (.mk 1 ψ (.universe 0) (ends k n) .plain))] :=
  let types : Forest [.patchTypes (Γ.domain 1 ψ) (.universe 0) (ends k n)] :=
    .cons .typesCons (quoted (leaf .unit) ::ᶠ
      .cons .typesCons (quoted (leaf .marked) ::ᶠ leaf .typesNil) .nil) .nil
  let overlaps : Forest [.overlaps (Γ.domain 1 ψ) (.universe 0) (ends k n)] :=
    .cons .overlapsCons
      (.cons .rowCons
        (.cons .falseTermEq
          (quoted (leaf .unit) ::ᶠ quoted (leaf .marked) ::ᶠ leaf .entails) .nil ::ᶠ
          leaf .rowNil) .nil ::ᶠ
        .cons .overlapsCons (leaf .rowNil ::ᶠ leaf .overlapsNil) .nil) .nil
  .cons .extension (leaf .universeForm ::ᶠ types ::ᶠ overlaps ::ᶠ leaf .plain) .nil

private def valid (k : Nat) : Forest [.valid (ctx k)] :=
  .cons .snoc (leaf .empty ::ᶠ formed (Block.empty .top)) .nil

private def typed (k : Nat) :
    Forest [.typing (ctx k) (.var (Fin.last 0)) (.extension (label k 1))] :=
  .cons (.lookup (Fin.last 0)) (valid k) .nil

private abbrev r : IntervalExpr 2 := .meet (.coord 0) (.coord 1)
private abbrev left : ShapeTuple 1 2 := fun j => if j.val = 0 then .zero else .coord 0
private abbrev right : ShapeTuple 0 2 := fun _ => .one
private abbrev stillFree : ShapeTuple 1 2 := fun j => if j.val = 0 then .one else .coord 0

#guard (valid 2).replay.isSome
#guard (typed 2).replay.isSome
#guard !(ctx 2).guard.checkEntails .bot
#guard !(ctx 1).guard.checkEntails .bot
#guard !(ctx 0).guard.checkEntails .bot

-- The meet is uncovered at the identity. Setting only p to one leaves q free.
#guard !(ctx 2).guard.checkEntails (.le r .zero)
#guard !(ctx 2).guard.checkEntails (.le .one r)
#guard !(ctx 1).guard.checkEntails (.le (r.subst stillFree) .zero)
#guard !(ctx 1).guard.checkEntails (.le .one (r.subst stillFree))
#guard (ctx 1).guard.checkEntails (.le (r.subst left) .zero)
#guard (ctx 0).guard.checkEntails (.le .one (r.subst right))

private abbrev tuple (r : IntervalExpr k) : ShapeTuple k 1 := fun _ => r

-- Keep the candidate and the full proof fixed when mutating the requested fields.
private def selectZero {Γ : Block k 1} {ψ : Tope (k + 1)}
    (v : Forest [.valid Γ])
    (s : Forest [.typing Γ (.var (Fin.last 0))
      (.extension (.mk 1 ψ (.universe 0) (ends k 1) .plain))])
    (r : IntervalExpr k) (position fiberLevel : Nat) :
    Forest [.forcedCode Γ (.mk 1 ψ (.universe 0) (ends k 1) .plain)
      (.var (Fin.last 0)) (tuple r) position fiberLevel (.quote (.unit : TypeAt k 1 0))] :=
  .cons (.forceCode (face := .le (.coord (Fin.last k)) .zero)
    (value := .quote (.unit : TypeAt (k + 1) 1 0)) 0)
    (v ::ᶠ s ::ᶠ leaf .entails ::ᶠ leaf .patchFirst ::ᶠ leaf .entails ::ᶠ
      leaf .index ::ᶠ leaf .index) .nil

private def first (position fiberLevel : Nat) :=
  selectZero (valid 1) (typed 1) (r.subst left) position fiberLevel

#guard (verifyForcedCode (first 0 1)).isSome
#guard (verifyForcedCode (first 1 1)).isNone
#guard (verifyForcedCode (first 0 0)).isNone
#guard (verifyForcedCode (first 0 2)).isNone
#guard (verifyForcedCode (selectZero (valid 2) (typed 2) r 0 1)).isNone

example : CheckedTermEq (ctx 1)
    (.eval (label 1 1) (.var (Fin.last 0)) (tuple (r.subst left)))
    (.quote (.unit : TypeAt 1 1 0)) (.universe 0) :=
  (verifyForcedCode_sound (proof := first 0 1) rfl).equation

-- This label has a live domain at one. At zero only the patch guard passes.
private abbrev restrictedDomain : Tope 1 := .le .one (.coord 0)
private abbrev narrow : Block 0 1 :=
  (Block.empty (.top : Tope 0)).snoc
    (.extension (.mk 1 restrictedDomain (.universe 0) (ends 0 0) .plain))

private def narrowValid : Forest [.valid narrow] :=
  .cons .snoc (leaf .empty ::ᶠ formed (Block.empty .top) restrictedDomain) .nil

private def narrowTyped : Forest [.typing narrow (.var (Fin.last 0))
    (.extension (.mk 1 restrictedDomain (.universe 0) (ends 0 1) .plain))] :=
  .cons (.lookup (Fin.last 0)) narrowValid .nil

#guard narrowTyped.replay.isSome
#guard narrow.guard.checkEntails (restrictedDomain.subst (tuple .one).insert)
#guard !narrow.guard.checkEntails (restrictedDomain.subst (tuple .zero).insert)
#guard (verifyForcedCode (selectZero (valid 0) (typed 0) .zero 0 1)).isSome
#guard (verifyForcedCode (selectZero narrowValid narrowTyped .zero 0 1)).isNone

private def fixture (point : IntervalExpr k) : Application (ctx k) 1 :=
  ⟨.top, ends k 1, .plain, Fin.last 0, tuple point⟩

private def premises (point : IntervalExpr k) : Premises (fixture point) :=
  ⟨valid k, formed (ctx k), typed k⟩

private def source := evaluate 2 (premises r)

private def restrictTo (σ : ShapeTuple l 2) :
    Option (Evaluation ((fixture r).onShapes σ .top)) := do
  let start ← source.toOption
  let target ← (start.reevaluate σ .top (by intro _ _ _; rfl) 2
    (premises (r.subst σ))).toOption
  return target.val

private def observe {Γ : Block k n} {app : Application Γ arity}
    (e : Option (Evaluation app)) : Option (Option Nat × TypeAt k n 0) :=
  e.map fun v => (v.readback.position, v.readback.type)

example : observe source.toOption = some (none, (fixture r).type) := rfl

example : observe (restrictTo stillFree) =
    some (none, ((fixture r).onShapes stillFree .top).type) := rfl

example : observe (restrictTo left) = some (some 0, .unit) := rfl

example : observe (restrictTo right) = some (some 1, .marked) := rfl

private def replays {Γ : Block k n} {app : Application Γ arity}
    (e : Option (Evaluation app)) : Bool :=
  e.any fun v => (verifyTypeEq v.readback.decoded.certificate).isSome

#guard replays source.toOption
#guard replays (restrictTo stillFree)
#guard replays (restrictTo left)
#guard replays (restrictTo right)

private def position {Γ : Block k n} {app : Application Γ arity} {A : LiteralType k n}
    (res : Except (Failure app) (Comparison app A)) : Option Nat :=
  res.toOption.map fun proof => proof.hit.index

#guard position (compare 2 (premises (r.subst left)) .unit) == some 0
#guard position (compare 2 (premises (r.subst right)) .marked) == some 1
#guard (compare 2 (premises (r.subst right)) .unit).toOption.isNone
#guard (compare 2 (premises r) .marked).toOption.isNone

private def exhausted {Γ : Block k n} {app : Application Γ arity} {α : Type} :
    Except (Failure app) α → Bool
  | .error .exhausted => true
  | _ => false

#guard exhausted (evaluate 1 (premises r))
#guard exhausted (compare 1 (premises (r.subst right)) .marked)

-- The selected quote occurs in the patch face. Its instance is read at the root.
private def recordedBlocks :=
  ((Footprint.occurrenceAt [] 0 (first 0 1) [0]).toList.flatMap
    Footprint.Occurrence.scopes).map fun s =>
      (⟨s.coords, ⟨s.terms, s.block⟩⟩ : Σ k n, Option (Block k n))

example : recordedBlocks =
    [⟨1, 1, some (ctx 1)⟩,
     ⟨2, 1, some (((ctx 1).domain 1 .top).restrict (.le (.coord (Fin.last 1)) .zero))⟩,
     ⟨1, 1, some (ctx 1)⟩] := rfl

-- Inspect retains even a rejected request's written fiber level. A patch
-- position is a list index and leaves the universe reserve unchanged.
private def overstated := first 0 77

#guard (verifyForcedCode overstated).isNone
#guard (Footprint.inspect overstated).targetLevel == 77
#guard (Footprint.inspect overstated).proofLevel == 77
#guard (Footprint.inspect overstated).reserve == 78
#guard (Footprint.inspect (first 77 1)).reserve == (Footprint.inspect (first 0 1)).reserve

-- No reading on an empty guard, even though both endpoint tests then pass.
private def dead := (ctx 2).restrict .bot
private def deadApp : Application dead 1 :=
  ⟨.top, ends 2 1, .plain, Fin.last 0, tuple r⟩

private def deadPremises : Premises deadApp :=
  let v : Forest [.valid dead] := .cons .restrict (valid 2) .nil
  ⟨v, formed dead, .cons (.lookup (Fin.last 0)) v .nil⟩

#guard deadPremises.head.replay.isSome
#guard match evaluate 2 deadPremises with
  | .error .emptyGuard => true
  | _ => false

-- Replay the producer's actual certificates at the requested endpoints.
private def compared {Γ : Block k n} {app : Application Γ arity} {A : LiteralType k n}
    (res : Except (Failure app) (Comparison app A)) : Bool :=
  res.toOption.any fun proof => (verifyForcedCode proof.replay.selection).isSome &&
    (verifyTypeEq proof.certificate).isSome

#guard compared (compare 2 (premises (r.subst left)) .unit)
#guard compared (compare 2 (premises (r.subst right)) .marked)

end RzkCore.C1.CodeConversion.Tests
