/-! Shared data for the provisional J0.1 source fragment. -/

namespace RzkSource

/-- Half-open UTF-8 byte offsets in the original input. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

structure Token where
  text : String
  span : Span
  deriving Repr, DecidableEq

structure Diagnostic where
  offset : Nat
  message : String
  deriving Repr, DecidableEq

def wordStart (c : Char) : Bool := c.isAlpha || c == '_'

def wordRest (c : Char) : Bool := wordStart c || c.isDigit || c == '\''

end RzkSource
