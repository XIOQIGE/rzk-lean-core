import RzkSource.Lexer

/-!
G0.1 line grammar for literate Rzk sources.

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

namespace LiterateSyntax

def horizontalSpace (byte : UInt8) : Bool :=
  byte == 32 || byte == 9

inductive FenceInfo where
  | empty | rzk | rzkWithOptions | other
  deriving BEq, DecidableEq

structure Fence where
  marker : UInt8
  length : Nat
  offset : Nat
  info : FenceInfo

structure FenceState where
  opened : Option Fence := none
  seenActive : Bool := false

/-- A maximal run of matching bytes within the indicated interval. -/
structure Run (input : ByteArray) (accepts : UInt8 → Bool) (start stop last : Nat) : Prop where
  start_le : start ≤ last
  le_stop : last ≤ stop
  matching : ∀ i, start ≤ i → i < last → accepts input[i]! = true
  maximal : last < stop → accepts input[last]! = false

/-- A line's body ends before its LF or CRLF, or at EOF. -/
inductive Line (input : ByteArray) (start : Nat) : Nat → Nat → Prop where
  | lf {finish} (body : Run input (· != 10) start input.size finish)
      (inBounds : finish < input.size)
      (noCR : start < finish → input[finish - 1]! ≠ 13) : Line input start finish (finish + 1)
  | crlf {finish} (body : Run input (· != 10) start input.size finish)
      (inBounds : finish < input.size) (nonempty : start < finish)
      (cr : input[finish - 1]! = 13) : Line input start (finish - 1) (finish + 1)
  | eof (body : Run input (· != 10) start input.size input.size) (nonempty : start < input.size) :
      Line input start input.size input.size

/-- The tag and options following a delimiter's marker run. -/
inductive Info (input : ByteArray) (stop : Nat) : Nat → FenceInfo → Prop where
  | empty {start} (padding : Run input horizontalSpace start stop stop) : Info input stop start .empty
  | rzk {start word last} (padding : Run input horizontalSpace start stop word)
      (tag : Run input (!horizontalSpace ·) word stop last)
      (spelling : input.extract word last = "rzk".toUTF8)
      (trailing : Run input horizontalSpace last stop stop) : Info input stop start .rzk
  | rzkWithOptions {start word last extra} (padding : Run input horizontalSpace start stop word)
      (tag : Run input (!horizontalSpace ·) word stop last)
      (spelling : input.extract word last = "rzk".toUTF8)
      (trailing : Run input horizontalSpace last stop extra) (hasExtra : extra < stop) :
      Info input stop start .rzkWithOptions
  | other {start word last} (padding : Run input horizontalSpace start stop word)
      (hasWord : word < stop) (tag : Run input (!horizontalSpace ·) word stop last)
      (spelling : input.extract word last ≠ "rzk".toUTF8) : Info input stop start .other

/-- A delimiter candidate occupies the start of a line's body. -/
structure Delimiter (input : ByteArray) (start stop : Nat) (fence : Fence) : Prop where
  indentation : Run input (· == 32) start stop fence.offset
  columns : fence.offset - start ≤ 3
  marker : fence.marker = 96 ∨ fence.marker = 126
  markers : Run input (· == fence.marker) fence.offset stop (fence.offset + fence.length)
  length : 3 ≤ fence.length
  info : Info input stop (fence.offset + fence.length) fence.info

def Candidate (input : ByteArray) (start stop : Nat) : Option Fence → Prop
  | none => ∀ fence, ¬ Delimiter input start stop fence
  | some fence => Delimiter input start stop fence

def Closes (opened candidate : Fence) : Prop :=
  candidate.marker = opened.marker ∧ opened.length ≤ candidate.length ∧ candidate.info = .empty

/-- `keep` records whether this line is active body text. -/
inductive Step : FenceState → Option Fence → FenceState → Bool → Prop where
  | prose {seen} : Step ⟨none, seen⟩ none ⟨none, seen⟩ false
  | openActive {seen opening} (active : opening.info = .rzk) :
      Step ⟨none, seen⟩ (some opening) ⟨some opening, true⟩ false
  | openInactive {seen opening} (inactive : opening.info = .empty ∨ opening.info = .other) :
      Step ⟨none, seen⟩ (some opening) ⟨some opening, seen⟩ false
  | close {seen opened candidate} (closes : Closes opened candidate) :
      Step ⟨some opened, seen⟩ (some candidate) ⟨none, seen⟩ false
  | body {seen opened candidate keep} (continues : ∀ fence ∈ candidate, ¬ Closes opened fence)
      (retain : keep = true ↔ opened.info = .rzk) :
      Step ⟨some opened, seen⟩ candidate ⟨some opened, seen⟩ keep

/-- Every byte in a line's body is masked or kept, and every ending byte is kept. -/
def LineBytes (input code : ByteArray) (start finish next : Nat) (keep : Bool) : Prop :=
  ∀ i, start ≤ i → i < next →
    code[i]! = if keep = true ∨ finish ≤ i then input[i]! else 32

/-- The successive lines from an offset, ending at EOF outside all fences. -/
inductive Lines (input code : ByteArray) : Nat → FenceState → Prop where
  | done : Lines input code input.size ⟨none, true⟩
  | line {start finish next state candidate updated keep}
      (line : Line input start finish next) (delimiter : Candidate input start finish candidate)
      (step : Step state candidate updated keep) (bytes : LineBytes input code start finish next keep)
      (rest : Lines input code next updated) : Lines input code start state

end LiterateSyntax

open LiterateSyntax

/-- The original document is UTF-8 and the code is its linewise byte selection. -/
structure Selection (input code : ByteArray) : Prop where
  utf8 : input.IsValidUTF8
  size : code.size = input.size
  lines : Lines input code 0 ⟨none, false⟩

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

private theorem Run.unique {input accepts start stop a b}
    (left : Run input accepts start stop a) (right : Run input accepts start stop b) : a = b := by
  have notAB : ¬ a < b := by
    intro h
    have h₁ := left.maximal (Nat.lt_of_lt_of_le h right.le_stop)
    have h₂ := right.matching a left.start_le h
    simp_all
  have notBA : ¬ b < a := by
    intro h
    have h₁ := right.maximal (Nat.lt_of_lt_of_le h left.le_stop)
    have h₂ := left.matching b right.start_le h
    simp_all
  omega

private theorem skipWhile_sound (input : ByteArray) (start stop : Nat) (accepts : UInt8 → Bool)
    (ordered : start ≤ stop) (bounded : stop ≤ input.size) :
    Run input accepts start stop (skipWhile input start stop accepts ordered bounded).val := by
  rw [skipWhile]
  split
  · rename_i inBounds
    split
    · rename_i first
      dsimp only
      have rest := skipWhile_sound input (start + 1) stop accepts (by omega) bounded
      refine ⟨by have := rest.start_le; omega, rest.le_stop, ?_, rest.maximal⟩
      intro i lo hi
      by_cases same : i = start
      · subst i
        simpa only [getElem!_pos input start (by omega)] using first
      · exact rest.matching i (by omega) hi
    · rename_i first
      dsimp only
      exact ⟨Nat.le_refl _, ordered, by omega, fun _ => by
        simpa only [getElem!_pos input start (by omega), Bool.not_eq_true] using first⟩
  · rename_i finished
    dsimp only
    exact ⟨Nat.le_refl _, ordered, by omega, by omega⟩
termination_by stop - start

private def readInfo (input : ByteArray) (start stop : Nat)
    (ordered : start ≤ stop) (bounded : stop ≤ input.size) : FenceInfo :=
  let infoAt := skipWhile input start stop horizontalSpace ordered bounded
  let wordEnd := skipWhile input infoAt stop (!horizontalSpace ·) infoAt.property.2 bounded
  if infoAt.val == stop then .empty
  else if wordEnd.val - infoAt.val == 3 && input.extract infoAt wordEnd == "rzk".toUTF8 then
    let afterWord := skipWhile input wordEnd stop horizontalSpace wordEnd.property.2 bounded
    if afterWord.val == stop then .rzk else .rzkWithOptions
  else .other

private theorem byteArray_beq {a b : ByteArray} : (a == b) = true ↔ a = b := by
  change (a.data == b.data) = true ↔ a = b
  rw [beq_iff_eq, ByteArray.ext_iff]

private theorem readInfo_sound (input : ByteArray) (start stop : Nat)
    (ordered : start ≤ stop) (bounded : stop ≤ input.size) :
    Info input stop start (readInfo input start stop ordered bounded) := by
  unfold readInfo
  let infoAt := skipWhile input start stop horizontalSpace ordered bounded
  let wordEnd := skipWhile input infoAt stop (!horizontalSpace ·) infoAt.property.2 bounded
  let afterWord := skipWhile input wordEnd stop horizontalSpace wordEnd.property.2 bounded
  have pad := skipWhile_sound input start stop horizontalSpace ordered bounded
  have word := skipWhile_sound input infoAt stop (!horizontalSpace ·) infoAt.property.2 bounded
  have trailing := skipWhile_sound input wordEnd stop horizontalSpace wordEnd.property.2 bounded
  change Run input horizontalSpace start stop infoAt.val at pad
  change Run input horizontalSpace wordEnd.val stop afterWord.val at trailing
  change Info input stop start (if infoAt.val == stop then .empty
    else if wordEnd.val - infoAt.val == 3 && input.extract infoAt wordEnd == "rzk".toUTF8 then
      if afterWord.val == stop then .rzk else .rzkWithOptions
    else .other)
  split
  · rename_i empty
    have eq : infoAt.val = stop := beq_iff_eq.mp empty
    exact .empty (Eq.mp (congrArg (Run input horizontalSpace start stop) eq) pad)
  · rename_i nonempty
    have hasWord : infoAt.val < stop :=
      Nat.lt_of_le_of_ne infoAt.property.2 (fun eq => nonempty (beq_iff_eq.mpr eq))
    split
    · rename_i isRzk
      have spelling := byteArray_beq.mp (Bool.and_eq_true_iff.mp isRzk).2
      split
      · rename_i noOptions
        have eq : afterWord.val = stop := beq_iff_eq.mp noOptions
        exact .rzk pad word spelling (Eq.mp (congrArg (Run input horizontalSpace wordEnd.val stop) eq) trailing)
      · rename_i options
        exact .rzkWithOptions pad word spelling trailing
          (Nat.lt_of_le_of_ne afterWord.property.2 (fun eq => options (beq_iff_eq.mpr eq)))
    · rename_i isOther
      apply Info.other pad hasWord word
      intro spelling
      apply isOther
      have size := congrArg ByteArray.size spelling
      have length : wordEnd.val - infoAt.val = 3 := by
        change (input.extract infoAt.val wordEnd.val).size = 3 at size
        rwa [ByteArray.size_extract, Nat.min_eq_left (Nat.le_trans wordEnd.property.2 bounded)] at size
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr length, byteArray_beq.mpr spelling⟩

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
    let info := readInfo input afterRun stop afterRun.property.2 bounded
    return ⟨marker, length, markerAt, info⟩
  else
    none

private theorem fenceAt_sound (input : ByteArray) (start stop : Nat)
    (ordered : start ≤ stop) (bounded : stop ≤ input.size) :
    Candidate input start stop (fenceAt input start stop ordered bounded) := by
  let markerAt := skipWhile input start stop (· == 32) ordered bounded
  have indent : Run input (· == 32) start stop markerAt.val :=
    skipWhile_sound input start stop (· == 32) ordered bounded
  have candidateOffset {fence} (f : Delimiter input start stop fence) : fence.offset = markerAt.val :=
    Run.unique f.indentation indent
  have candidateBeforeEnd {fence} (f : Delimiter input start stop fence) : fence.offset < stop := by
    have := f.length
    have := f.markers.le_stop
    omega
  unfold fenceAt
  dsimp only
  split
  · rename_i markerBounds
    change markerAt.val < stop ∧ markerAt.val - start ≤ 3 at markerBounds
    let marker := input[markerAt.val]'(by omega)
    let afterRun := skipWhile input markerAt stop (· == marker) (by omega) bounded
    have run : Run input (· == marker) markerAt.val stop afterRun.val :=
      skipWhile_sound input markerAt stop (· == marker) (by omega) bounded
    have markerByte {fence} (f : Delimiter input start stop fence) : fence.marker = marker := by
      have atMarker := f.markers.matching fence.offset (Nat.le_refl _)
        (by have := f.length; omega)
      have byte := (beq_iff_eq.mp atMarker).symm
      rw [candidateOffset f] at byte
      simpa only [getElem!_pos input markerAt.val (by omega)] using byte
    split
    · rename_i invalidMarker
      change (marker != 96 && marker != 126) = true at invalidMarker
      simp only [Bool.and_eq_true_iff, bne_iff_ne] at invalidMarker
      intro fence f
      have valid := f.marker
      rw [markerByte f] at valid
      exact valid.elim invalidMarker.1 invalidMarker.2
    · rename_i validMarker
      change ¬ (marker != 96 && marker != 126) = true at validMarker
      have symbol : marker = 96 ∨ marker = 126 := by
        by_cases backtick : marker = 96
        · exact Or.inl backtick
        · by_cases tilde : marker = 126
          · exact Or.inr tilde
          · exact False.elim (validMarker (by simp [backtick, tilde]))
      split
      · rename_i short
        change afterRun.val - markerAt.val < 3 at short
        intro fence f
        have markers := f.markers
        rw [candidateOffset f, markerByte f] at markers
        have := Run.unique markers run
        have := f.length
        omega
      · rename_i long
        change ¬ afterRun.val - markerAt.val < 3 at long
        have finish : markerAt.val + (afterRun.val - markerAt.val) = afterRun.val := by
          have := afterRun.property.1
          omega
        refine ⟨indent, markerBounds.2, symbol, ?_, Nat.le_of_not_gt long, ?_⟩
        · exact Eq.mpr (congrArg (Run input (· == marker) markerAt.val stop) finish) run
        · exact Eq.mpr (congrArg (fun endpoint => Info input stop endpoint
            (readInfo input afterRun stop afterRun.property.2 bounded)) finish)
            (readInfo_sound input afterRun stop afterRun.property.2 bounded)
  · rename_i noMarker
    change ¬ (markerAt.val < stop ∧ markerAt.val - start ≤ 3) at noMarker
    intro fence f
    exact noMarker ⟨candidateOffset f ▸ candidateBeforeEnd f, candidateOffset f ▸ f.columns⟩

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

private theorem fenceInfo_beq {a b : FenceInfo} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem advance_sound {state delimiter updated keep}
    (ok : advance state delimiter = .ok (updated, keep)) : Step state delimiter updated keep := by
  obtain ⟨opened, seen⟩ := state
  cases opened with
  | none =>
    cases delimiter with
    | none =>
      cases ok
      exact .prose
    | some opening =>
      cases tag : opening.info with
      | empty =>
        simp [advance, tag, fenceInfo_beq, show (FenceInfo.empty == FenceInfo.rzk) = false from rfl] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact .openInactive (Or.inl tag)
      | rzk =>
        simp [advance, tag, fenceInfo_beq, show (FenceInfo.rzk == FenceInfo.rzk) = true from rfl] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact .openActive tag
      | rzkWithOptions => simp [advance, tag, fenceInfo_beq] at ok
      | other =>
        simp [advance, tag, fenceInfo_beq, show (FenceInfo.other == FenceInfo.rzk) = false from rfl] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact .openInactive (Or.inr tag)
  | some opened =>
    cases delimiter with
    | none =>
      cases ok
      exact .body (by simp) fenceInfo_beq
    | some candidate =>
      have closeTest : (candidate.marker == opened.marker && candidate.length >= opened.length &&
          candidate.info == .empty) = true ↔ Closes opened candidate := by
        simp only [Closes, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq, fenceInfo_beq, and_assoc]
      change (if (candidate.marker == opened.marker && candidate.length >= opened.length &&
        candidate.info == .empty) = true then .ok (⟨none, seen⟩, false)
        else .ok (⟨some opened, seen⟩, opened.info == .rzk) : Except Diagnostic (FenceState × Bool)) =
        .ok (updated, keep) at ok
      split at ok
      · rename_i passed
        simp only [Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact .close (closeTest.mp passed)
      · rename_i failed
        simp only [Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact .body (by simpa using fun closes => failed (closeTest.mpr closes)) fenceInfo_beq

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

private theorem set_byte (bytes : ByteArray) (start i : Nat) (value : UInt8)
    (validStart : start < bytes.size) (validI : i < bytes.size) :
    (bytes.set start value validStart)[i]! = if start = i then value else bytes[i]! := by
  cases bytes with
  | mk data =>
    have inBounds : i < ((⟨data⟩ : ByteArray).set start value validStart).size := by
      simpa [ByteArray.set, ← ByteArray.size_data] using validI
    rw [getElem!_pos ((⟨data⟩ : ByteArray).set start value validStart) i inBounds,
      getElem!_pos (⟨data⟩ : ByteArray) i validI]
    exact Array.getElem_set validStart inBounds

private theorem mask_sound (output : ByteArray) (start count : Nat)
    (bounded : start + count ≤ output.size) (i : Nat) (valid : i < output.size) :
    (mask output start count bounded).val[i]! =
      if start ≤ i ∧ i < start + count then 32 else output[i]! := by
  cases count with
  | zero => rw [mask, ite_eq_right (by omega)]
  | succ count =>
    rw [mask]
    let next := output.set start 32 (by omega)
    have sameSize : next.size = output.size := by
      simp [next, ByteArray.set, ← ByteArray.size_data]
    change (mask next (start + 1) count (by omega)).val[i]! = _
    rw [mask_sound next (start + 1) count (by omega) i (by omega),
      set_byte output start i 32 (by omega) valid]
    split <;> split <;> (first | rfl | omega | (split <;> (first | rfl | omega)))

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

private theorem scan_sound (input : ByteArray) (start : Nat) (state : FenceState)
    (output : { bytes : ByteArray // bytes.size = input.size })
    (result : { bytes : ByteArray // bytes.size = input.size }) (startBound : start ≤ input.size)
    (unchanged : ∀ i, start ≤ i → i < input.size → output.val[i]! = input[i]!)
    (ok : scan input start state output = .ok result) :
    Lines input result.val start state ∧ ∀ i, i < start → result.val[i]! = output.val[i]! := by
  rw [scan] at ok
  split at ok
  · rename_i hasLine
    let lf := skipWhile input start input.size (· != 10) (by omega) (Nat.le_refl _)
    let next := if lf.val < input.size then lf.val + 1 else lf.val
    let bodyEnd := if crlf : start < lf.val ∧ lf.val < input.size then
        if input[lf.val - 1]'(by omega) == 13 then lf.val - 1 else lf.val
      else lf.val
    have lfRun : Run input (· != 10) start input.size lf.val :=
      skipWhile_sound input start input.size (· != 10) (by omega) (Nat.le_refl _)
    have lfBounds := lf.property
    have bodyBounds : start ≤ bodyEnd ∧ bodyEnd ≤ next := by
      dsimp only [bodyEnd, next]
      split
      · split <;> split <;> omega
      · split <;> omega
    have nextBounds : start < next ∧ next ≤ input.size := by
      dsimp only [next]
      split <;> omega
    have line : Line input start bodyEnd next := by
      by_cases lfFound : lf.val < input.size
      · by_cases nonempty : start < lf.val
        · have crInBounds : lf.val - 1 < input.size := by omega
          by_cases cr : input[lf.val - 1]! = 13
          · have byte : input[lf.val - 1]'crInBounds = 13 := by
              simpa only [getElem!_pos input (lf.val - 1) crInBounds] using cr
            simpa only [bodyEnd, next, lfFound, nonempty, and_self, dite_true, ite_true, byte,
              beq_self_eq_true] using Line.crlf lfRun lfFound nonempty cr
          · have byte : input[lf.val - 1]'crInBounds ≠ 13 := by
              simpa only [getElem!_pos input (lf.val - 1) crInBounds] using cr
            simpa only [bodyEnd, next, lfFound, nonempty, and_self, dite_true, ite_true, beq_iff_eq,
              byte, ite_false] using Line.lf lfRun lfFound (fun _ => cr)
        · simpa only [bodyEnd, next, lfFound, nonempty, false_and, dite_false, ite_true]
            using Line.lf lfRun lfFound (fun h => False.elim (nonempty h))
      · have atEnd : lf.val = input.size := by omega
        have eofRun := Eq.mp (congrArg (Run input (· != 10) start input.size) atEnd) lfRun
        simpa only [bodyEnd, next, lfFound, Nat.lt_irrefl, and_false, dite_false, ite_false, atEnd]
          using Line.eof eofRun hasLine
    let candidate := fenceAt input start bodyEnd bodyBounds.1 (by omega)
    have delimiter : Candidate input start bodyEnd candidate := fenceAt_sound input start bodyEnd
      bodyBounds.1 (by omega)
    have outSize := output.property
    let update (keep : Bool) : { bytes : ByteArray // bytes.size = input.size } :=
      if keep then output else
        let masked := mask output.val start (bodyEnd - start) (by omega)
        ⟨masked.val, masked.property.trans outSize⟩
    change (match advance state candidate with
      | .error e => Except.error e
      | .ok (updated, keep) => scan input next updated (update keep)) = Except.ok result at ok
    cases advanced : advance state candidate with
    | error e => simp [advanced] at ok
    | ok stepResult =>
      obtain ⟨updated, keep⟩ := stepResult
      have step : Step state candidate updated keep := advance_sound advanced
      simp only [advanced] at ok
      have getUpdated (i : Nat) (inBounds : i < input.size) : (update keep).val[i]! =
          if keep = false ∧ start ≤ i ∧ i < bodyEnd then 32 else output.val[i]! := by
        by_cases kept : keep = true
        · simp [update, kept]
        · have dropped : keep = false := Bool.eq_false_iff.mpr kept
          have masked := mask_sound output.val start (bodyEnd - start) (by omega) i (by omega)
          have finish : start + (bodyEnd - start) = bodyEnd := by omega
          have endpoint := congrArg (fun last => if start ≤ i ∧ i < last then 32 else output.val[i]!) finish
          simpa [update, dropped] using masked.trans endpoint
      have nextUnchanged (i : Nat) (afterLine : next ≤ i) (inBounds : i < input.size) :
          (update keep).val[i]! = input[i]! := by
        rw [getUpdated i inBounds, ite_eq_right (by omega)]
        exact unchanged i (by omega) inBounds
      obtain ⟨rest, beforeNext⟩ := scan_sound input next updated (update keep) result
        nextBounds.2 nextUnchanged ok
      constructor
      · apply Lines.line line delimiter step _ rest
        intro i lo hi
        rw [beforeNext i hi, getUpdated i (by omega), unchanged i lo (by omega)]
        by_cases inBody : i < bodyEnd
        · by_cases kept : keep = true
          · simp [kept]
          · simp [Bool.eq_false_iff.mpr kept, lo, inBody, Nat.not_le.mpr inBody]
        · simp [inBody, Nat.le_of_not_gt inBody]
      · intro i beforeLine
        rw [beforeNext i (by omega), getUpdated i (by omega), ite_eq_right (by omega)]
  · rename_i noLine
    have atEnd : start = input.size := by omega
    obtain ⟨opened, seen⟩ := state
    cases opened <;> cases seen <;> simp at ok
    subst result
    exact ⟨Eq.mpr (congrArg (fun offset => Lines input output.val offset ⟨none, true⟩) atEnd)
      Lines.done, by intros; rfl⟩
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

/-- A successful extraction selects exactly the active bytes at their original offsets. -/
theorem literate_sound {input code : ByteArray} (ok : literate input = .ok code) :
    Selection input code := by
  unfold literate extractLiterate at ok
  split at ok
  · rename_i utf8
    cases scanned : scan input 0 {} ⟨input, rfl⟩ with
    | error error => simp [scanned, Except.map] at ok
    | ok result =>
      have eq : result.val = code := by simpa [scanned, Except.map] using ok
      subst code
      exact ⟨ByteArray.validateUTF8_eq_true_iff.mp utf8, result.property,
        (scan_sound input 0 {} ⟨input, rfl⟩ result (Nat.zero_le _) (by intros; rfl) scanned).1⟩
  · cases ok

end RzkSource
