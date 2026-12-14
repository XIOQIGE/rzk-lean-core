import RzkSource.Lexer
import RzkSource.Parser

/-! Executable, single-file interface to the provisional J0.1 syntax. -/

namespace RzkSource

/-- A complete source consists of a valid UTF-8 tokenization and one
definition with no unconsumed tokens. No scope or typing claim is made. -/
def Source (input : ByteArray) (d : Declaration) : Prop :=
  ∃ ts, Lexes input ts ∧ Grammar.Definition ts d []

def parse (input : ByteArray) : Except Diagnostic Declaration :=
  match lex input with
  | .error e => .error e
  | .ok ts =>
    match parseTokens input.size ts with
    | .error e => .error e
    | .ok d => .ok d.val

theorem parse_sound {input : ByteArray} {d : Declaration} (ok : parse input = .ok d) :
    Source input d := by
  unfold parse at ok
  split at ok
  · contradiction
  next ts h =>
    split at ok
    · contradiction
    next parsed _ =>
      cases ok
      exact ⟨ts, lex_sound h, parsed.property⟩

end RzkSource
