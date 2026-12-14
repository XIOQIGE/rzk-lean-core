import RzkSource.Basic

/-! UTF-8 lexing for the provisional J0.1 source fragment. -/

namespace RzkSource

private def whitespace (c : Char) : Bool :=
  [' ', '\t', '\r', '\n'].contains c

private def punctuation (c : Char) : Bool :=
  ['(', ')', '[', ']', ':', ',', 'Π', 'λ'].contains c

private def tokenAt (offset : Nat) (text : String) : Token :=
  ⟨text, ⟨offset, offset + text.utf8ByteSize⟩⟩

/-- The complete tokenization of a character list starting at a UTF-8 byte offset.
Identifiers and `:=` consume their longest permitted prefix. -/
inductive LexesFrom : Nat → List Char → List Token → Prop where
  | empty : LexesFrom offset [] []
  | space (allowed : whitespace c = true)
      (suffix : LexesFrom (offset + c.utf8Size) rest tokens) :
      LexesFrom offset (c :: rest) tokens
  | identifier (first : wordStart c = true) (continuation : ∀ d ∈ name, wordRest d = true)
      (maximal : ∀ d, rest.head? = some d → wordRest d = false)
      (suffix : LexesFrom (tokenAt offset (String.ofList (c :: name))).span.stop rest tokens) :
      LexesFrom offset (c :: (name ++ rest))
        (tokenAt offset (String.ofList (c :: name)) :: tokens)
  | assign (suffix : LexesFrom (tokenAt offset ":=").span.stop rest tokens) :
      LexesFrom offset (':' :: '=' :: rest) (tokenAt offset ":=" :: tokens)
  | symbol (allowed : punctuation c = true)
      (maximal : ¬ (c = ':' ∧ rest.head? = some '='))
      (suffix : LexesFrom (tokenAt offset (String.singleton c)).span.stop rest tokens) :
      LexesFrom offset (c :: rest) (tokenAt offset (String.singleton c) :: tokens)

/-- The given tokens account for the entire UTF-8 input. -/
def Lexes (input : ByteArray) (tokens : List Token) : Prop :=
  ∃ chars : List Char, chars.utf8Encode = input ∧ LexesFrom 0 chars tokens

private theorem dropWhile_length_le (chars : List Char) :
    (chars.dropWhile wordRest).length ≤ chars.length := by
  have h := congrArg List.length (List.takeWhile_append_dropWhile (p := wordRest) (l := chars))
  simp only [List.length_append] at h
  omega

private def lexChars (offset : Nat) (chars : List Char) (acc : List Token) :
    Except Diagnostic (List Token) :=
  match chars with
  | [] => .ok acc.reverse
  | c :: rest =>
    if whitespace c then
      lexChars (offset + c.utf8Size) rest acc
    else if wordStart c then
      let name := rest.takeWhile wordRest
      let tok := tokenAt offset (String.ofList (c :: name))
      lexChars tok.span.stop (rest.dropWhile wordRest) (tok :: acc)
    else if c = ':' ∧ rest.head? = some '=' then
      let tok := tokenAt offset ":="
      lexChars tok.span.stop rest.tail (tok :: acc)
    else if punctuation c then
      let tok := tokenAt offset (String.singleton c)
      lexChars tok.span.stop rest (tok :: acc)
    else
      .error ⟨offset, s!"unsupported character {repr c}"⟩
termination_by chars.length
decreasing_by
  · simp
  · have := dropWhile_length_le rest
    simp only [List.length_cons]
    omega
  · rw [List.length_tail]
    simp only [List.length_cons]
    omega
  · simp

private def invalidUTF8Offset (input : ByteArray) (offset : Nat) : Nat :=
  if offset < input.size then
    match input.utf8DecodeChar? offset with
    | none => offset
    | some c => invalidUTF8Offset input (offset + c.utf8Size)
  else
    offset
termination_by input.size - offset
decreasing_by
  have := c.utf8Size_pos
  omega

/-- Lexes the whole input, recording half-open UTF-8 byte spans for each token. -/
def lex (input : ByteArray) : Except Diagnostic (List Token) :=
  match String.fromUTF8? input with
  | none => .error ⟨invalidUTF8Offset input 0, "invalid UTF-8"⟩
  | some decoded => lexChars 0 decoded.toList []

private theorem lexChars_sound (offset : Nat) (chars : List Char) (acc : List Token)
    {tokens : List Token} (ok : lexChars offset chars acc = .ok tokens) :
    ∃ suffix, LexesFrom offset chars suffix ∧ tokens = acc.reverse ++ suffix := by
  fun_induction lexChars offset chars acc generalizing tokens
  case case1 =>
    exact ⟨[], .empty, by simpa using (Except.ok.inj ok).symm⟩
  case case2 offset acc c rest isSpace ih =>
    obtain ⟨suffix, h, rfl⟩ := ih ok
    exact ⟨suffix, .space isSpace h, rfl⟩
  case case3 offset acc c rest _ isWord name tok ih =>
    obtain ⟨suffix, tailLexes, eq⟩ := ih ok
    have continuation : ∀ d ∈ name, wordRest d = true :=
      List.all_eq_true.mp List.all_takeWhile
    have maximal : ∀ d, (rest.dropWhile wordRest).head? = some d → wordRest d = false := by
      intro d hd
      simpa [hd] using List.head?_dropWhile_not wordRest rest
    have nameLexes : LexesFrom offset (c :: (name ++ rest.dropWhile wordRest)) (tok :: suffix) :=
      .identifier isWord continuation maximal tailLexes
    exact ⟨tok :: suffix, by simpa only [name, List.takeWhile_append_dropWhile] using nameLexes,
      by simpa [List.reverse_cons, List.append_assoc] using eq⟩
  case case4 offset acc c rest _ _ isAssign tok ih =>
    obtain ⟨rfl, head⟩ := isAssign
    obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp head
    obtain ⟨suffix, h, eq⟩ := ih ok
    exact ⟨tok :: suffix, .assign h, by simpa [List.reverse_cons, List.append_assoc] using eq⟩
  case case5 offset acc c rest _ _ notAssign isSymbol tok ih =>
    obtain ⟨suffix, h, eq⟩ := ih ok
    exact ⟨tok :: suffix, .symbol isSymbol notAssign h,
      by simpa [List.reverse_cons, List.append_assoc] using eq⟩
  case case6 => cases ok

theorem lex_sound {input : ByteArray} {tokens : List Token} (ok : lex input = .ok tokens) :
    Lexes input tokens := by
  unfold lex at ok
  cases decodedEq : String.fromUTF8? input with
  | none => simp [decodedEq] at ok
  | some decoded =>
    simp only [decodedEq] at ok
    obtain ⟨suffix, h, rfl⟩ := lexChars_sound 0 decoded.toList [] ok
    refine ⟨decoded.toList, ?_, h⟩
    rw [String.utf8Encode_toList]
    unfold String.fromUTF8? at decodedEq
    split at decodedEq
    · cases decodedEq
      rfl
    · cases decodedEq

end RzkSource
