import RzkCore.C1.Footprint

/-! Explicit universe lifts in a directed root. Hub #2353 and #2180. -/

namespace RzkCore.C1.Verify.ExplicitLiftTests

open Judgment

private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev frame (u : Nat) : Block 0 1 := (Block.empty .top).snoc (.universe u)
private abbrev decoded (u : Nat) : TypeAt 0 1 u := .el u (.var (Fin.last 0))
private abbrev label (u : Nat) : TypeAt 0 2 u := .el u (.var (0 : Fin 2))
private abbrev x : Term 0 2 := .var (Fin.last 1)
private abbrev base (u : Nat) := (frame u).snoc (decoded u)
private abbrev upper (u : Nat) := (frame u).snoc (.lift (decoded u))

private def valid (u : Nat) : Forest [.valid (frame u)] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def formed (u : Nat) : Forest [.form (frame u) (decoded u)] :=
  .cons .elForm (.cons (.lookup (Fin.last 0)) (valid u) .nil) .nil

private def lifted (u : Nat) : Forest [.form (frame u) (.lift (decoded u))] :=
  .cons .liftForm (formed u) .nil

private def lowerValid (u : Nat) : Forest [.valid (base u)] :=
  .cons .snoc (valid u ::ᶠ formed u) .nil

private def upperValid (u : Nat) : Forest [.valid (upper u)] :=
  .cons .snoc (valid u ::ᶠ lifted u) .nil

-- The type annotation depends on A. The operand is a different variable.
private def lowerInputs (u : Nat) :
    Forest [.form (base u) (.lift (label u)), .typing (base u) x (label u)] :=
  .cons .liftForm (.cons .elForm (.cons (.lookup (0 : Fin 2)) (lowerValid u) .nil) .nil)
    (.cons (.lookup (Fin.last 1)) (lowerValid u) .nil)

private def upperInputs (u : Nat) :
    Forest [.form (upper u) (label u), .typing (upper u) x (.lift (label u))] :=
  .cons .elForm (.cons (.lookup (0 : Fin 2)) (upperValid u) .nil)
    (.cons (.lookup (Fin.last 1)) (upperValid u) .nil)

example (u : Nat) : CheckedTyping (base u) (.up (label u) x) (.lift (label u)) :=
  verifyTyping_sound (proof := lowerValid u ::ᶠ .cons .up (lowerInputs u) .nil) rfl

example (u : Nat) : CheckedTyping (upper u) (.down (label u) x) (label u) :=
  verifyTyping_sound (proof := upperValid u ::ᶠ .cons .down (upperInputs u) .nil) rfl

private def lowerRound (u : Nat) : Forest [.valid (base u),
    .termEq (base u) (.down (label u) (.up (label u) x)) x (label u)] :=
  lowerValid u ::ᶠ .cons .downUp (lowerInputs u) .nil

private def upperRound (u : Nat) : Forest [.valid (upper u),
    .termEq (upper u) (.up (label u) (.down (label u) x)) x (.lift (label u))] :=
  upperValid u ::ᶠ .cons .upDown (upperInputs u) .nil

#guard (verifyTermEq (lowerRound 0)).isSome
#guard (verifyTermEq (lowerRound 1)).isSome
#guard (verifyTermEq (upperRound 0)).isSome
#guard (verifyTermEq (upperRound 1)).isSome

private theorem checkLower (u : Nat) :
    CheckedTermEq (base u) (.down (label u) (.up (label u) x)) x (label u) :=
  verifyTermEq_sound (proof := lowerRound u) rfl

private theorem checkUpper (u : Nat) :
    CheckedTermEq (upper u) (.up (label u) (.down (label u) x)) x (.lift (label u)) :=
  verifyTermEq_sound (proof := upperRound u) rfl

-- Cut A := quote₁(U₀) under the second binder. Both copies of the old
-- label must change while the newer variable stays in place.
private abbrev code : Term 0 0 := .quote (.universe 0)
private abbrev result (n : Nat) : TypeAt 0 n 1 := .el 1 (.quote (.universe 0))

private theorem cut : TypedMap (frame 1) (.empty .top) (Substitution.single code) :=
  .single .empty (.quote .universe .universe)

private theorem display : Form (frame 1) (decoded 1) :=
  .el (cut.codomainValid.variable (Fin.last 0))

private abbrev y : Term 0 1 := .var (Fin.last 0)

example : CheckedTermEq ((Block.empty .top).snoc (result 0))
    (.down (result 1) (.up (result 1) y)) y (result 1) :=
  (checkLower 1).subst (cut.bind display)

example : CheckedTermEq ((Block.empty .top).snoc (.lift (result 0)))
    (.up (result 1) (.down (result 1) y)) y (.lift (result 1)) :=
  (checkUpper 1).subst (cut.bind (.lift display))

example : Form (upper 1) (label 1) :=
  (checkUpper 1).derives.typings.2.formation.liftPremise

-- The endpoint alone says Unit ≡ Unit. Its proof uses a round trip
-- through Lift (Lift Unit) at level two.
private def star {Γ : Block k n} : Forest [.typing Γ .star .unit] :=
  .cons .star (leaf .unit) .nil

private def one {Γ : Block k n} : Forest [.form Γ (.lift .unit)] :=
  .cons .liftForm (leaf .unit) .nil

private def nested {Γ : Block k n} :
    Forest [.termEq Γ (.down (.lift .unit) (.up (.lift .unit) (.up .unit .star)))
      (.up .unit .star) (.lift .unit)] :=
  .cons .downUp (.cons .liftForm one .nil ::ᶠ .cons .up (one ::ᶠ star) .nil) .nil

private def insertConstant {Γ : Block k n} {A : TypeAt k n u} {s t : Term k n}
    (f : Forest [.form Γ A]) (e : Forest [.termEq Γ s t A]) :
    Forest [.typeEq Γ .unit .unit] :=
  .cons (.singleInsertion (B := .unit) (a := s) (b := t))
    (f ::ᶠ leaf .unit ::ᶠ e ::ᶠ leaf .unit ::ᶠ leaf .unit) .nil

private def detour : Forest [.valid (Block.empty (k := 0) .top),
    .typeEq (Block.empty (k := 0) .top) .unit .unit] :=
  leaf .empty ::ᶠ insertConstant one nested

#guard (verifyTypeEq detour).isSome
#guard (Footprint.inspect detour).targetLevel == 0
#guard (Footprint.inspect detour).proofLevel == 2
#guard (Footprint.inspect detour).reserve == 2

-- A failed guard inside a conversion cannot be discarded just because
-- the displayed round trip also has a different, valid proof.
private def guarded (φ : Tope 0) : Forest [.valid (Block.empty φ),
    .termEq (Block.empty φ) (.down .unit (.up .unit .star)) .star .unit] :=
  let e : Forest [.termEq (Block.empty φ) .star .star .unit] :=
    .cons .falseTermEq (star ::ᶠ star ::ᶠ leaf .entails) .nil
  let via : Forest [.typing (Block.empty φ) .star .unit] :=
    .cons .convert (star ::ᶠ insertConstant (leaf .unit) e ::ᶠ leaf .unit) .nil
  leaf .empty ::ᶠ .cons .downUp (one ::ᶠ via) .nil

#guard (verifyTermEq (guarded .bot)).isSome
#guard (verifyTermEq (guarded .top)).isNone

example : ¬ ∃ d, Decorated.erase d = guarded .top := by
  intro h
  exact Bool.noConfusion (show false = true from (verifyTermEq_iff_decorated _).mpr h)

-- Unit and marked are both at zero. Changing the annotation on only one
-- map or the subject of a premise is ill-indexed even at matching levels.
example {Γ : Block k n} : Rule [.form Γ (.lift .unit), .typing Γ .star .unit]
    (.termEq Γ (.down .unit (.up .unit .star)) .star .unit) := by
  fail_if_success
    have _ := (Rule.downUp : Rule [.form Γ (.lift .unit), .typing Γ .star .unit]
      (.termEq Γ (.down .unit (.up .marked .star)) .star .unit))
  fail_if_success
    have _ := (Rule.down : Rule [.form Γ .unit, .typing Γ (.up .unit .star) (.lift .marked)]
      (.typing Γ (.down .unit (.up .unit .star)) .unit))
  fail_if_success
    have _ := (Rule.up : Rule [.form Γ (.lift .unit), .typing Γ .star .unit]
      (.typing Γ .star (.lift .unit)))
  exact .downUp

#print axioms Form.liftPremise
#print axioms TermEq.computeDownUp
#print axioms TermEq.computeUpDown
#print axioms CheckedTermEq.subst
#print axioms Rule.sound
#print axioms verifyTyping_sound
#print axioms verifyTermEq_sound
#print axioms verifyTermEq_iff_decorated

end RzkCore.C1.Verify.ExplicitLiftTests
