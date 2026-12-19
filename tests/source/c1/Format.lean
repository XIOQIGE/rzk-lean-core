import RzkSource.C1.Format

namespace RzkSource.C1.Format.Tests

private def prints (style : Style) (s : String) (md := false) : Option String := do
  let out ← (format style s.toUTF8 md).toOption
  String.fromUTF8? out

-- Both canonical outputs, both idempotence checks, both cross-style trips
-- and the complete concrete parse after printing.
private def roundTrips (s u a : String) (md := false) : Bool := Id.run do
  let .ok parsed := parse s.toUTF8 md | return false
  for input in [s, u, a] do
    let .ok d := parse input.toUTF8 md | return false
    unless d.canonical == parsed.canonical && d.revision == input.toUTF8 do return false
    unless prints .unicode input md == some u && prints .ascii input md == some a do
      return false
  return true

#guard roundTrips "Π [j <= i], P (w j)" "Π [j ≤ i], P (w j)" "Pi [j <= i], P (w j)"
#guard roundTrips "Pi [j ≤ i], P (w j)" "Π [j ≤ i], P (w j)" "Pi [j <= i], P (w j)"
#guard roundTrips "Pi (II : U 0), Σ (const : II), II → II"
  "Π (II : U 0), Σ (const : II), II → II" "Pi (II : U 0), Sigma (const : II), II -> II"
#guard roundTrips "λ [i : II] => s @ i" "λ [i : 𝕀] ⇒ s @ i" "\\ [i : II] => s @ i"
#guard roundTrips "t[i |-> j ∨ k /\\ l]" "t[i ↦ j ∨ k ∧ l]" "t[i |-> j \\/ k /\\ l]"
#guard roundTrips "⟨ Pi [i : II], D >^f" "⟨ Π [i : 𝕀], D ⟩ᶠ" "< Pi [i : II], D >^f"
#guard roundTrips "⟨ Π [i : II], Sigma (x : A), D >^m(y ↦ snd y)"
  "⟨ Π [i : 𝕀], Σ (x : A), D ⟩ᵐ(y ↦ snd y)"
  "< Pi [i : II], Sigma (x : A), D >^m(y |-> snd y)"
#guard roundTrips "φ a (id-hom A a)" "φ a (id-hom A a)" "φ a (id-hom A a)"

private def overloaded := "#define Pi (II : U 0) (const : II) (Sigma : II) : II := const"
#guard roundTrips overloaded overloaded overloaded

-- A string or comment can contain delimiters, built-ins and escaped quotes.
private def gap := " {- Π {- λ -} |-> -}\t"
private def tailText := "\"[II] => \\\"λ\\\"\" -- Π ∧ Pi\r\n"
#guard roundTrips ("Π" ++ gap ++ "(Pi : U 0), " ++ tailText)
  ("Π" ++ gap ++ "(Pi : U 0), " ++ tailText)
  ("Pi" ++ gap ++ "(Pi : U 0), " ++ tailText)

private def badAt (s : String) (offset : Nat) (md := false) : Bool :=
  match parse s.toUTF8 md with
  | .error e => e.offset == offset
  | .ok _ => false

#guard badAt "Π (9bad : A), B" "Π (".utf8ByteSize
#guard badAt "#define 2x : A := x" "#define ".utf8ByteSize
#guard badAt "λ (x : A) ⇒ $" "λ (x : A) ⇒ ".utf8ByteSize
#guard badAt "Π [i : II |-> k], D" "Π [i : II ".utf8ByteSize
#guard badAt "Pi [i : II], A |-> x" "Pi [i : II], A ".utf8ByteSize
#guard badAt "Pi [i : IIX], D" "Pi [i : ".utf8ByteSize
#guard badAt "A -- x\n {-bad" 8
#guard badAt "λ (x : A) ⇒ \"unterminated" "λ (x : A) ⇒ ".utf8ByteSize
#guard badAt "Pi (x : U), x" "Pi (x : U".utf8ByteSize
#guard badAt "Π (x : A), x )" "Π (x : A), x ".utf8ByteSize

private def stale : Bool := Id.run do
  let bytes := "#define\tpick(A:U 0)(x:A)(y:A):A:=x\r\n".toUTF8
  let .ok old := Selector.Source.check bytes | return false
  for style in [Style.unicode, .ascii] do
    let .ok out := format style bytes | return false
    unless out == "#define pick (A : U 0) (x : A) (y : A) : A := x\r\n".toUTF8 do return false
    let .error .stale := Selector.Source.recheck out old | return false
    let .ok fresh := Selector.Source.check out | return false
    unless fresh.revision == out && fresh.body.text == "x" do return false
    let .ok () := Selector.Source.recheck out fresh | return false
  return true
#guard stale

private def variants (mask : Nat) : String :=
  let op (i : Nat) (u a : String) := if mask.testBit i then u else a
  op 0 "⟨" "<" ++ " " ++ op 1 "Π" "Pi" ++ " [i : " ++ op 2 "𝕀" "II" ++
    " | i " ++ op 3 "≤" "<=" ++ " j], A | i " ++ op 4 "≡" "===" ++
    " 0 " ++ op 5 "↦" "|->" ++ " a, i " ++ op 6 "≡" "===" ++ " 1 " ++
    op 7 "↦" "|->" ++ " b " ++ op 8 "⟩" ">"

-- Every independent spelling of the nine built-ins, including both patch arrows.
private def mixed : Bool := Id.run do
  let unicode := "⟨ Π [i : 𝕀 | i ≤ j], A | i ≡ 0 ↦ a, i ≡ 1 ↦ b ⟩"
  let ascii := "< Pi [i : II | i <= j], A | i === 0 |-> a, i === 1 |-> b >"
  unless roundTrips (variants 17) unicode ascii do return false
  for mask in [:512] do
    let s := variants mask
    unless prints .unicode s == some unicode && prints .ascii s == some ascii do return false
  return true

#guard mixed

private def prose := "# Π → Pi 🟣\r\n~~~text\r\nΠ / λ\r\n~~~\r\n~~~rzk\r\n"
private def suffix := "\r\n~~~\r\nΠ (outside : U 0), outside"
#guard roundTrips (prose ++ "#define f : A := λ (x : A) => x" ++ suffix)
  (prose ++ "#define f : A := λ (x : A) ⇒ x" ++ suffix)
  (prose ++ "#define f : A := \\ (x : A) => x" ++ suffix) true
#guard badAt (prose ++ "Π (1A : A), A" ++ suffix) (prose ++ "Π (").utf8ByteSize true

private def locations : Bool := Id.run do
  let bytes := (prose ++ "Π [i : II], φ {-注-} @ i" ++ suffix).toUTF8
  let .ok d := parse bytes true | return false
  unless d.tokens.size == 10 && d.revision == bytes do return false
  for t in d.tokens do
    unless bytes.extract t.span.start t.span.stop == t.text.toUTF8 do return false
  return true
#guard locations

#guard match parse (ByteArray.mk #[65, 255]) with
  | .error e => e.offset == 1
  | .ok _ => false

-- Tokens with the same spelling in different roles. Neither an application
-- of a variable named Pi nor a declaration named const is a built-in.
#guard roundTrips "#define const (Pi : A) : B := Pi (II)"
  "#define const (Pi : A) : B := Pi (II)" "#define const (Pi : A) : B := Pi (II)"
#guard roundTrips "Π [II : II], II" "Π [II : 𝕀], II" "Pi [II : II], II"
#guard roundTrips "λ(i:A)⇒i" "λ(i:A)⇒i" "\\(i:A)=>i"
#guard roundTrips "<Pi[i:II],A|i===0|->x,i≡1↦y>^m"
  "⟨Π[i:𝕀],A|i≡0↦x,i≡1↦y⟩ᵐ" "<Pi[i:II],A|i===0|->x,i===1|->y>^m"
#guard badAt "< Pi [i : II], D >^q" "< Pi [i : II], D >".utf8ByteSize
#guard badAt "Pi (U : A), U" "Pi (".utf8ByteSize
#guard badAt "#define bad-name- : A := x" "#define bad-name".utf8ByteSize
#guard badAt "A <= " "A <= ".utf8ByteSize

-- A Unicode binder can be adjacent to a word. Both styles introduce the
-- necessary separator without merging identifiers or shifting source spans.
#guard roundTrips "fΠ(x:A),B" "f Π(x:A),B" "f Pi(x:A),B"
#guard roundTrips "fΣ(x:A),B" "f Σ(x:A),B" "f Sigma(x:A),B"
#guard roundTrips "xΣ[i:II],F" "x Σ[i:𝕀],F" "x Sigma[i:II],F"
#guard roundTrips "aΠ[i:II],B" "a Π[i:𝕀],B" "a Pi[i:II],B"
#guard roundTrips "φ'Π(x:A),x" "φ' Π(x:A),x" "φ' Pi(x:A),x"
#guard roundTrips "φΠ(x:A),x" "φ Π(x:A),x" "φ Pi(x:A),x"
#guard roundTrips "(f)Π(x:A),B" "(f)Π(x:A),B" "(f)Pi(x:A),B"
#guard roundTrips "f{-Π-}Π(x:A),B" "f{-Π-}Π(x:A),B" "f{-Π-}Pi(x:A),B"

-- The ASCII tag's last letter does not make the tag a word. Exercise
-- both paths even when the entire expression has no spaces.
#guard roundTrips "⟨Π[i:II],D⟩ᵐΠ(x:A),B"
  "⟨Π[i:𝕀],D⟩ᵐΠ(x:A),B" "<Pi[i:II],D>^mPi(x:A),B"
#guard roundTrips "<Π[i:𝕀],D>^fΣ(x:A),B"
  "⟨Π[i:𝕀],D⟩ᶠΣ(x:A),B" "<Pi[i:II],D>^fSigma(x:A),B"

private def adjacency : Bool := Id.run do
  for lead in ["f", "0", "φ", "X'", "(f)", "\"Pi\"", "f{-comment-}", "s@i", "t[i↦j]",
      "⟨Π[i:II],D⟩", "⟨Π[i:II],D⟩ᵐ", "⟨Π[i:II],D⟩ᶠ", "<Pi[i:II],D>^m", "<Pi[i:II],D>^f"] do
    for op in ["Π", "Σ", "λ", "\\"] do
      for arg in ["(x:A)", "[i:II]", "[j≤i]"] do
        let sep := if op == "λ" || op == "\\" then "⇒" else ","
        let s := lead ++ op ++ arg ++ sep ++ "A"
        let some u := prints .unicode s | return false
        let some a := prints .ascii s | return false
        unless roundTrips s u a do return false
  return true
#guard adjacency

#print axioms parse
#print axioms format

end RzkSource.C1.Format.Tests
