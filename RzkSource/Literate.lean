import RzkSource.Lexer

/-!
Provisional line grammar for literate Rzk sources.

The entire input must be UTF-8. Lines end with LF or CRLF, and the final line may end at EOF.
A delimiter begins after zero to three ASCII spaces and consists of at least three consecutive
backticks or at least three consecutive tildes. Outside a fence, a delimiter opens a fence.
Its info words are separated by ASCII spaces or tabs. The first word `rzk` (case-sensitive)
selects an active block and may be followed only by spaces or tabs. Other info strings,
including an empty one, open inactive blocks. Markdown containers and inline markup do not
affect delimiter recognition.

Inside a fence, only a delimiter using the same marker and at least the opening run's length
can close it. Only spaces and tabs may follow the closing delimiter. Other lines are body
lines, including lines that would open a fence outside the block. An unclosed fence is an
error even when inactive. A file must contain at least one active block.

The output retains active body lines verbatim and all LF and CRLF line endings. Each other
byte becomes one ASCII space, including each byte of a multibyte character in prose. Thus
active code reaches the lexer at its original byte offsets.
-/

namespace RzkSource

private def horizontalSpace (byte : UInt8) : Bool :=
  byte == 32 || byte == 9

private def skipWhile (input : ByteArray) (start stop : Nat) (accepts : UInt8 → Bool)
    (ordered : start ≤ stop) (bounded : stop ≤ input.size) :
    { next : Nat // start ≤ next ∧ next ≤ stop } :=
  if h : start < stop then
    if accepts (input[start]'(by omega)) then
      let next := skipWhile input (start + 1) stop accepts (by omega) bounded
      have := next.property
      ⟨next, by omega⟩
    else ⟨start, Nat.le_refl _, ordered⟩
  else ⟨start, Nat.le_refl _, ordered⟩
termination_by stop - start

private inductive FenceInfo where
  | empty | rzk | rzkWithOptions | other
  deriving BEq

private structure Fence where
  marker : UInt8
  length : Nat
  offset : Nat
  info : FenceInfo

private def fenceAt (input : ByteArray) (start stop : Nat)
    (ordered : start ≤ stop) (bounded : stop ≤ input.size) : Option Fence := do
  let markerAt := skipWhile input start stop (· == 32) ordered bounded
  have := markerAt.property
  if h : markerAt.val < stop ∧ markerAt.val - start ≤ 3 then
    let marker := input[markerAt.val]'(by omega)
    if marker != 96 && marker != 126 then failure
    let afterRun := skipWhile input markerAt stop (· == marker) (by omega) bounded
    let length := afterRun.val - markerAt.val
    if length < 3 then failure
    let infoAt := skipWhile input afterRun stop horizontalSpace afterRun.property.2 bounded
    let wordEnd := skipWhile input infoAt stop (!horizontalSpace ·) infoAt.property.2 bounded
    let info : FenceInfo :=
      if infoAt.val == stop then .empty
      else if wordEnd.val - infoAt.val == 3 && input.extract infoAt wordEnd == "rzk".toUTF8 then
        let afterWord := skipWhile input wordEnd stop horizontalSpace wordEnd.property.2 bounded
        if afterWord.val == stop then .rzk else .rzkWithOptions
      else .other
    return ⟨marker, length, markerAt, info⟩
  else
    none

private structure FenceState where
  opened : Option Fence := none
  seenActive : Bool := false

/-- The Boolean indicates whether to retain this line's body bytes. -/
private def advance (state : FenceState) (delimiter : Option Fence) :
    Except Diagnostic (FenceState × Bool) :=
  match state.opened, delimiter with
  | some opened, candidate =>
    let closes := candidate.any fun fence =>
      fence.marker == opened.marker && fence.length >= opened.length && fence.info == .empty
    if closes then .ok ({ state with opened := none }, false)
    else .ok (state, opened.info == .rzk)
  | none, none => .ok (state, false)
  | none, some opening =>
    if opening.info == .rzkWithOptions then
      .error ⟨opening.offset, "unexpected options after rzk fence tag"⟩
    else
      .ok (⟨some opening, state.seenActive || opening.info == .rzk⟩, false)

private def mask (output : ByteArray) (start : Nat) (count : Nat)
    (bounded : start + count ≤ output.size) :
    { masked : ByteArray // masked.size = output.size } :=
  match count with
  | 0 => ⟨output, rfl⟩
  | count + 1 =>
    let next := output.set start 32 (by omega)
    have size : next.size = output.size := by
      simp [next, ByteArray.set, ← ByteArray.size_data]
    let masked := mask next (start + 1) count (by omega)
    ⟨masked, masked.property.trans size⟩

private def scan (input : ByteArray) (start : Nat) (state : FenceState)
    (output : { bytes : ByteArray // bytes.size = input.size }) :
    Except Diagnostic { bytes : ByteArray // bytes.size = input.size } :=
  if h : start < input.size then
    let lf := skipWhile input start input.size (· != 10) (by omega) (Nat.le_refl _)
    have bounds := lf.property
    let next := if lf.val < input.size then lf.val + 1 else lf.val
    let bodyEnd :=
      if crlf : start < lf.val ∧ lf.val < input.size then
        if input[lf.val - 1]'(by omega) == 13 then lf.val - 1 else lf.val
      else lf.val
    have bodyBounds : start ≤ bodyEnd ∧ bodyEnd ≤ input.size := by
      dsimp [bodyEnd]
      split
      · split <;> omega
      · omega
    have progresses : start < next := by
      dsimp [next]
      split <;> omega
    match advance state (fenceAt input start bodyEnd bodyBounds.1 bodyBounds.2) with
    | .error e => .error e
    | .ok (state, keep) =>
      let output := if keep then output else
        let masked := mask output start (bodyEnd - start) (by
          have := output.property
          omega)
        ⟨masked, masked.property.trans output.property⟩
      scan input next state output
  else
    match state.opened with
    | some opening => .error ⟨opening.offset, "unclosed Markdown fence"⟩
    | none =>
      if state.seenActive then .ok output
      else .error ⟨0, "no active rzk fence"⟩
termination_by input.size - start
decreasing_by
  change input.size - next < input.size - start
  omega

private def extractLiterate (input : ByteArray) :
    Except Diagnostic { bytes : ByteArray // bytes.size = input.size } :=
  if input.validateUTF8 then scan input 0 {} ⟨input, rfl⟩
  else .error ⟨invalidUTF8Offset input 0, "invalid UTF-8"⟩

/-- Mask a UTF-8 literate source for lexing at the original byte offsets. -/
def literate (input : ByteArray) : Except Diagnostic ByteArray :=
  (extractLiterate input).map Subtype.val

theorem literate_size {input output : ByteArray} (ok : literate input = .ok output) :
    output.size = input.size := by
  unfold literate at ok
  cases h : extractLiterate input with
  | error e => simp [h, Except.map] at ok
  | ok result =>
    have eq : result.val = output := by simpa [h, Except.map] using ok
    exact eq ▸ result.property

end RzkSource
