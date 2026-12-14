import RzkSource

open RzkSource

private def token (text : String) (start : Nat) : Token :=
  ⟨text, ⟨start, start + text.utf8ByteSize⟩⟩

private def ref (text : String) (start : Nat) : Atom :=
  .ref (token text start)

private def univ (start : Nat) (level : String) (levelStart : Nat) : Atom :=
  .univ (token "U" start) (token level levelStart)

private def identity (bodyName : String) : Declaration :=
  { name := token "id" 4
    level := token "i" 8
    type := ⟨[⟨token "A" 17, univ 21 "i" 23, ⟨16, 25⟩⟩,
      ⟨token "x" 27, ref "A" 31, ⟨26, 33⟩⟩], ref "A" 35, ⟨13, 36⟩⟩
    body := ⟨[⟨token "A" 44, univ 48 "i" 50, ⟨43, 52⟩⟩,
      ⟨token "x" 54, ref "A" 58, ⟨53, 60⟩⟩], ref bodyName 62, ⟨40, 63⟩⟩
    span := ⟨0, 63⟩ }

private def renamed : Declaration :=
  { name := token "identity'2" 6
    level := token "_level2" 18
    type := ⟨[⟨token "Thing_2" 37, univ 47 "_level2" 49, ⟨36, 57⟩⟩,
      ⟨token "_item'3" 59, ref "Thing_2" 69, ⟨58, 77⟩⟩], ref "Thing_2" 79, ⟨33, 86⟩⟩
    body := ⟨[⟨token "Carrier_2" 98, univ 110 "_level2" 112, ⟨97, 120⟩⟩,
      ⟨token "value'4" 122, ref "Carrier_2" 132, ⟨121, 142⟩⟩], ref "value'4" 144, ⟨94, 151⟩⟩
    span := ⟨2, 151⟩ }

private def generalized : Declaration :=
  { name := token "d" 5
    level := token "i" 8
    type := ⟨[⟨token "A" 14, univ 16 "i" 18, ⟨13, 20⟩⟩], univ 21 "i" 23, ⟨11, 24⟩⟩
    body := ⟨[⟨token "X" 31, univ 33 "i" 35, ⟨30, 37⟩⟩,
      ⟨token "x" 38, ref "X" 40, ⟨37, 42⟩⟩,
      ⟨token "y" 43, ref "x" 45, ⟨42, 47⟩⟩], univ 48 "i" 50, ⟨28, 51⟩⟩
    span := ⟨1, 51⟩ }

private def expectDeclaration (label : String) (input : ByteArray) (expected : Declaration) :
    IO Unit :=
  match parse input with
  | .ok actual => unless actual = expected do
      throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")
  | .error diagnostic =>
      throw (IO.userError s!"{label}: byte {diagnostic.offset}: {diagnostic.message}")

private def expectError (label : String) (input : ByteArray) (offset : Nat) (reason : String) :
    IO Unit :=
  match parse input with
  | .ok actual =>
      throw (IO.userError s!"{label}: expected rejection, parsed {actual.name.text}")
  | .error diagnostic => unless diagnostic.offset = offset && diagnostic.message.contains reason do
      throw (IO.userError
        s!"{label}: expected '{reason}' at byte {offset}, got {repr diagnostic}")

def main : IO Unit := do
  let original ← IO.FS.readBinFile "tests/source/identity.rzk"
  expectDeclaration "identity" original (identity "x")
  expectDeclaration "renamed" (← IO.FS.readBinFile "tests/source/renamed.rzk") renamed
  expectDeclaration "changed body" (← IO.FS.readBinFile "tests/source/wrong-body.rzk") (identity "A")
  expectDeclaration "unequal telescope lengths"
    "\tdef d [i]:Π(A:U\ti),U i:=\r\nλ(X:U i)(x:X)(y:x),U i \r\n".toUTF8 generalized
  expectError "malformed binder"
    "def id [i] : Π (A U i) (x : A), A := λ (A : U i) (x : A), x".toUTF8 19 "expected :"
  expectError "empty body"
    "def id [i] : Π (A : U i) (x : A), A := λ (A : U i) (x : A), \t\n".toUTF8 64
    "expected identifier at end of input"
  expectError "empty type telescope"
    "def id [i] : Π, A := λ (A : U i) (x : A), x".toUTF8 15 "expected ("
  expectError "empty body telescope"
    "def id [i] : Π (A : U i) (x : A), A := λ, x".toUTF8 42 "expected ("
  expectError "unsupported command"
    "\tpostulate id [i] : Π (A : U i) (x : A), A := λ (A : U i) (x : A), x".toUTF8 1
    "expected def"
  expectError "invalid UTF-8" (original ++ ByteArray.mk #[0xff]) original.size "invalid UTF-8"
  expectError "NUL" (original ++ ByteArray.mk #[0]) original.size "unsupported character"
  expectError "trailing declaration" (← IO.FS.readBinFile "tests/source/trailing.rzk") 64
    "expected end of input after one declaration"
  IO.println "Source parser tests passed"
