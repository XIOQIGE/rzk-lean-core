import RzkSource.C1.YonedaCheck
import RzkSource.C1.Format

/-!
# Examples 0.1 Y, the three byte sequences and the resolution oracle
Hub #1993, issuecomment-7858163291. The formatter is a test comparator.
-/

namespace RzkSource.C1.Yoneda.Source.Tests

private def unicodeY : String :=
  "#define hom (A : U 0) (x : A) (y : A) : U 0 := ⟨ Π [i : 𝕀], A | i ≡ 0 ↦ x, i ≡ 1 ↦ y ⟩\n#define id-hom (A : U 0) (x : A) : hom A x x := λ [i : 𝕀] ⇒ x\n#define evid (A : U 0) (a : A) (C : A → U 0) (φ : Π (z : A), hom A a z → C z) : C a := φ a (id-hom A a)\n"

private def asciiY : String :=
  "#define hom (A : U 0) (x : A) (y : A) : U 0 := < Pi [i : II], A | i === 0 |-> x, i === 1 |-> y >\n#define id-hom (A : U 0) (x : A) : hom A x x := \\ [i : II] => x\n#define evid (A : U 0) (a : A) (C : A -> U 0) (φ : Pi (z : A), hom A a z -> C z) : C a := φ a (id-hom A a)\n"

private def mixedY : String :=
  "#define hom (A : U 0) (x : A) (y : A) : U 0 := ⟨ Pi [i : II], A | i ≡ 0 |-> x, i === 1 ↦ y >\n#define id-hom (A : U 0) (x : A) : hom A x x := λ [i : II] => x\n#define evid (A : U 0) (a : A) (C : A → U 0) (φ : Pi (z : A), hom A a z -> C z) : C a := φ a (id-hom A a)\n"

private def oracle : List (Nat × List Nat) :=
  [(1,[58,102]), (3,[11,16,30]), (9,[36]), (14,[42]), (25,[32,38]),
   (45,[117]), (47,[55,59]), (53,[60,61,70]), (65,[]), (72,[]),
   (74,[82,87,99,103,118]), (80,[104,112,115,119]), (85,[107,111]),
   (93,[114]), (97,[105,108])]

private def occurrences (e : Evidence) :=
  bindings.map fun b => (b.site,
    e.refs.filterMap fun (i,j) => if b.site == j then some i else none)

private def matchesBytes (s : String) (n : Nat) (style : Style) (spans : List Span) : Bool :=
  let bytes := s.toUTF8
  match check bytes, Format.parse bytes with
  | .ok e, .ok parsed =>
    bytes.size == n && e.source.style == style && e.revision == bytes &&
    e.file == origin && e.tokens.length == 121 && e.tokens == parsed.tokens.toList &&
    e.tokens.all (fun t => bytes.extract t.span.start t.span.stop == t.text.toUTF8) &&
    occurrences e == oracle && e.refs.length == 29 &&
    e.calls == [(58,1), (102,1), (117,45)] &&
    ([(32,36), (38,42), (63,70), (93,93), (111,112), (114,120)].map
      fun (i,j) => e.span i j) == spans.map some &&
    validate bytes e
  | _, _ => false

#guard matchesBytes unicodeY 282 .unicode
  [⟨70,83⟩, ⟨85,98⟩, ⟨151,170⟩, ⟨219,221⟩, ⟨257,260⟩, ⟨264,281⟩]
#guard matchesBytes asciiY 270 .ascii
  [⟨66,79⟩, ⟨81,94⟩, ⟨145,160⟩, ⟨208,210⟩, ⟨245,248⟩, ⟨252,269⟩]
#guard matchesBytes mixedY 274 .mixed
  [⟨68,81⟩, ⟨83,96⟩, ⟨147,163⟩, ⟨212,214⟩, ⟨249,252⟩, ⟨256,273⟩]

private def renamed := unicodeY.replace "z" "target"
#guard matchesBytes renamed 297 .unicode
  [⟨70,83⟩, ⟨85,98⟩, ⟨151,170⟩, ⟨219,221⟩, ⟨272,275⟩, ⟨279,296⟩]

#guard match read unicodeY.toUTF8 with
  | .ok e => recheck unicodeY.toUTF8 e
  | _ => false

-- Rename each telescope independently, including the shape names.
private def independent : String :=
  "#define hom (T : U 0) (p : T) (q : T) : U 0 := ⟨ Π [j : 𝕀], T | j ≡ 0 ↦ p, j ≡ 1 ↦ q ⟩\n" ++
  "#define id-hom (U0 : U 0) (a : U0) : hom U0 a a := λ [k : 𝕀] ⇒ a\n" ++
  "#define evid (X : U 0) (p : X) (B : X → U 0) (f : Π (x : X), hom X p x → B x) : B p := f p (id-hom X p)\n"

#guard (check independent.toUTF8).toOption.isSome

private def failure (bytes : ByteArray) (stage : Stage) (start stop : Nat) : Bool :=
  match check bytes with
  | .ok _ => false
  | .error d => d == ⟨stage, ⟨start, stop⟩⟩

private def bad (old new : String) (stage : Stage) (start stop : Nat) : Bool :=
  failure (unicodeY.replace old new).toUTF8 stage start stop

-- Both orientations, both faces, both arguments before specialization.
#guard bad "↦ x" "↦ y" .expected 82 83
#guard bad "↦ y" "↦ x" .expected 97 98
#guard bad "↦ x, i ≡ 1 ↦ y" "↦ y, i ≡ 1 ↦ x" .expected 82 83
#guard bad "≡ 0" "≡ 1" .expected 76 77
#guard bad "≡ 1" "≡ 0" .expected 91 92
#guard bad "hom A a z" "hom A z a" .expected 242 243
#guard bad "hom A a z" "hom A a a" .expected 244 245
#guard bad "C z" "C a" .expected 252 253
#guard bad ": C a" ": C z" .expected 259 260
#guard bad "⇒ x" "⇒ i" .expected 169 170
#guard bad "hom A x x" "hom A x A" .expected 146 147
#guard bad "≡ 0 ↦ x" "≡ 0 ↦ i" .expected 82 83

-- A stale binder, capture and an ordinary application changed to a
-- shape evaluation or substitution fail at their different premises.
#guard bad "z" "a" .scope 228 229
#guard bad "(φ :" "(f :" .scope 263 265
#guard bad "(z :" "(q :" .expected 244 245
#guard bad "(z :" "(C :" .scope 228 229
#guard bad "(z :" "(U :" .scope 228 229
#guard bad "φ a (" "φ @ a (" .argument 267 268
#guard bad "φ a (" "φ [a ↦ a] (" .argument 267 268
#guard bad "id-hom A a)" "hom A a)" .dependency 270 273
#guard bad "id-hom A a)" "id-hom A z)" .argument 279 280
#guard bad "hom A a z" "evid A a z" .dependency 236 240
#guard bad "A → U 0" "A → U 1" .level 215 216
#guard bad "U 0" "U 1" .level 19 20
#guard bad "⟩" "⟩ᶠ" .syntax 102 105
#guard bad "⟩" "⟩ᵐ" .syntax 102 105
#guard failure (unicodeY.toUTF8.push 255) .encoding 282 283
#guard failure (unicodeY.dropEnd 1).toString.toUTF8 .stale 0 281
#guard failure (unicodeY ++ " ").toUTF8 .stale 0 283

private def control (f : Evidence → Bool) : Bool :=
  match read unicodeY.toUTF8 with
  | .ok e => f e
  | _ => false

#guard control fun e => [asciiY, mixedY, renamed, independent].all fun s =>
  !validate s.toUTF8 e && !recheck s.toUTF8 e &&
    !validate s.toUTF8 { e with revision := s.toUTF8 }

private def rejectEdit (f : Evidence → Evidence) : Bool :=
  control fun e =>
    !validate unicodeY.toUTF8 (f e) && !recheck unicodeY.toUTF8 (f e)

#guard rejectEdit fun e => { e with file := { e.file with path := "Other.mrsk" } }
#guard rejectEdit fun e => { e with file := { e.file with imports := ["hom"] } }
#guard rejectEdit fun e => { e with file := { e.file with height := 1 } }
#guard rejectEdit fun e => { e with file := { e.file with mode := .flat } }
#guard rejectEdit fun e => { e with file := { e.file with locks := ["C"] } }
#guard rejectEdit fun e => { e with source := { e.source with style := .ascii } }
#guard rejectEdit fun e => { e with revision := mixedY.toUTF8 }
#guard rejectEdit fun e => { e with tokens := e.tokens.set 93 ⟨"φ", ⟨219,220⟩⟩ }
#guard rejectEdit fun e => { e with refs := e.refs.map fun (i,j) => (i, if i == 117 then 1 else j) }
#guard rejectEdit fun e => { e with refs := e.refs.map fun (i,j) => (i, if i == 114 then 97 else j) }
#guard rejectEdit fun e => { e with steps := e.steps.reverse }

-- Even a single missing edge or omitted insertion fails. The shape
-- coordinate cannot be supplied as an ordinary argument.
#guard control fun e => e.refs.all fun r =>
  !validate unicodeY.toUTF8 { e with refs := e.refs.erase r }
#guard control fun e => e.steps.all fun step =>
  !validate unicodeY.toUTF8 { e with steps := e.steps.erase step }
#guard (localTerm references 32 1 3).isNone
#guard (localTerm references 105 0 3).isNone
#guard (useHom references 117 3).isNone
#guard (ordered (references.erase (38,25))).isNone
#guard (secondApp (references.erase (115,80))).isNone
#guard (secondApp (references.erase (117,45))).isNone

#print axioms validate_iff
#print axioms WrittenAt.endpoints
#print axioms WrittenAt.arguments
#print axioms WrittenAt.linked
#print axioms check_sound
#print axioms check_result
#print axioms recheck_iff
#print axioms same_revision

end RzkSource.C1.Yoneda.Source.Tests
