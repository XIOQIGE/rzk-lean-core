import RzkSource.C1.SelectorSource

namespace RzkSource.C1.Selector.Source.Tests

-- These are the inputs to the checker. No supplied AST, side or derivation.
private def input := "#define pick (A : U 0) (x : A) (y : A) : A := "
private def left := (input ++ "x").toUTF8
private def right := (input ++ "y").toUTF8

private def result (bytes : ByteArray) : Evidence :=
  (check bytes).toOption.getD ⟨bytes, [], .left⟩

-- Kernel reduction, including UTF-8 decoding and replay, for the emitter.
private theorem acceptedLeft : Accepted left (result left) := check_sound rfl
private theorem acceptedRight : Accepted right (result right) := check_sound rfl

private def codes : Codes := ⟨Unit, fun _ => Bool⟩
private def pick (x y : Bool) := acceptedLeft.checked.denote codes () x y
private def swapped (x y : Bool) := acceptedRight.checked.denote codes () x y

private theorem pick_eq (x y : Bool) : pick x y = x :=
  acceptedLeft.checked.denote_eq codes () x y

private theorem swapped_eq (x y : Bool) : swapped x y = y :=
  acceptedRight.checked.denote_eq codes () x y

example : ¬ (∀ x y, swapped x y = x) := by
  intro h
  have no := h true false
  rw [swapped_eq] at no
  contradiction

#guard (result left).name = ⟨"pick", ⟨8, 12⟩⟩
#guard (result left).code = ⟨"A", ⟨14, 15⟩⟩
#guard (result left).first = ⟨"x", ⟨24, 25⟩⟩
#guard (result left).second = ⟨"y", ⟨32, 33⟩⟩
#guard (result left).body = ⟨"x", ⟨46, 47⟩⟩
#guard (result right).body = ⟨"y", ⟨46, 47⟩⟩

private def selects (s : String) (side : Side) : Bool :=
  match check s.toUTF8 with
  | .ok e => decide (e.side = side)
  | .error _ => false

#guard selects "\t#define pick2(T:U 0)(y:T)(x:T):T:=x\r\n" .right
#guard selects "#define p (T' : U 0) (one : T') (two : T') : T' := one" .left
#guard selects (input ++ "x ") .left

private def rejects (bytes : ByteArray) (why : Failure) : Bool :=
  match check bytes with
  | .error err => decide (err = why)
  | .ok _ => false

#guard rejects (left.push 255) (.utf8 47)
#guard rejects (input ++ "z").toUTF8 (.unresolved ⟨"z", ⟨46, 47⟩⟩)
#guard rejects (input ++ "A").toUTF8 (.unresolved ⟨"A", ⟨46, 47⟩⟩)
#guard rejects (input ++ "x y").toUTF8 .syntaxError
#guard rejects (input ++ "x!").toUTF8 (.unexpected 47)
#guard rejects (input ++ "xy").toUTF8 (.unresolved ⟨"xy", ⟨46, 48⟩⟩)
#guard rejects (input.replace "y : A" "y : B" ++ "x").toUTF8 .syntaxError
#guard rejects (input.replace "A :=" "B :=" ++ "x").toUTF8 .syntaxError
#guard rejects (input.replace "y : A" "x : A" ++ "x").toUTF8 .badBinders
#guard rejects (input.replace "U 0" "U" ++ "x").toUTF8 .syntaxError
#guard rejects (input.replace "U 0" "U 1" ++ "x").toUTF8
  (.unsupportedLevel ⟨"1", ⟨20, 21⟩⟩)
#guard rejects (input.replace "U 0" "U u" ++ "x").toUTF8
  (.unsupportedLevel ⟨"u", ⟨20, 21⟩⟩)

#guard rejects (input.replace "U 0" "U (0 + 1)" ++ "x").toUTF8
  (.unsupportedLevel ⟨"(", ⟨20, 21⟩⟩)
#guard rejects (input.replace "U 0" "U (max u v)" ++ "x").toUTF8
  (.unsupportedLevel ⟨"(", ⟨20, 21⟩⟩)
#guard rejects (input.replace "U 0" "U0" ++ "x").toUTF8 .syntaxError
#guard rejects (input.replace ":=" ": =" ++ "x").toUTF8 (.unexpected 45)
#guard rejects (input ++ "x\n" ++ input ++ "y").toUTF8 .syntaxError

private def stale (bytes : ByteArray) (e : Evidence) : Bool :=
  match recheck bytes e with
  | .error .stale => true
  | _ => false

#guard (recheck left (result left)).toOption.isSome
#guard stale right (result left)
#guard stale (left.push 32) (result left)
#guard stale left { result left with side := .right }
#guard stale left { result left with tokens := (result left).tokens.set 21 ⟨"x", ⟨24, 25⟩⟩ }

example : recheck right (result left) ≠ .ok () := by
  intro h
  have impossible := same_revision (a := left) (e := result left) rfl h
  exact (by decide : left ≠ right) impossible

#print axioms Written.unique
#print axioms check_sound
#print axioms recheck_iff
#print axioms recheck_sound
#print axioms same_revision
#print axioms pick_eq
#print axioms swapped_eq

end RzkSource.C1.Selector.Source.Tests
