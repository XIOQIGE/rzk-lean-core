import RzkSource.C1.Selector
import RzkSource.Syntax
import RzkSource.Lexer

/-!
# mRsk selector v1 (Hub #2175)

One UTF-8 file, default directed root, no BOM, comments, imports or assumptions.

    #define name (A : U 0) (x : A) (y : A) : A := b EOF

Names use RzkSource.identifier. The three binders are distinct. The declaration
is nonrecursive. The annotations repeat the first binder. The last word must
name the second or third binder. Fields are maximal runs of wordRest or '#'.
Parentheses, ':' and ':=' delimit fields. A nonzero or named level, or a
parenthesized level (including '+'), is outside this profile. Skip only space, tab, CR and LF.
Spans are half-open byte offsets. The revision is the full original byte array,
including any trailing whitespace. The profile is distinct from C1v1 and G0.1.

C1 8c97f8ab716bc372, judgments (lookup, Π, U/El). The source relation below
does not call the checker. Only the closed terms of #2176 are admitted.
-/

namespace RzkSource.C1.Selector.Source

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

private def space (c : Char) : Bool := [' ', '\t', '\r', '\n'].contains c
private def field (c : Char) : Bool := wordRest c || c == '#'
private def symbol (c : Char) : Bool := ['(', ')', ':', '+'].contains c

private def atByte (pos : Nat) (s : String) : Token :=
  ⟨s, ⟨pos, pos + s.utf8ByteSize⟩⟩

/-- Complete token coverage, including exact spans and maximal fields. -/
inductive Covers : Nat → List Char → List Token → Prop where
  | eof : Covers pos [] []
  | skip (ws : space c) (more : Covers (pos + c.utf8Size) cs ts) :
      Covers pos (c :: cs) ts
  | word (first : field c) (rest : ∀ a ∈ tail, field a = true)
      (maximal : ∀ a, cs.head? = some a → field a = false)
      (more : Covers (atByte pos (String.ofList (c :: tail))).span.stop cs ts) :
      Covers pos (c :: (tail ++ cs)) (atByte pos (String.ofList (c :: tail)) :: ts)
  | assign (more : Covers (pos + 2) cs ts) :
      Covers pos (':' :: '=' :: cs) (atByte pos ":=" :: ts)
  | mark (allowed : symbol c) (more : Covers (pos + c.utf8Size) cs ts) :
      Covers pos (c :: cs) (atByte pos (String.singleton c) :: ts)

deriving instance DecidableEq for Side

/-- All occurrences are retained. These projections are token positions, not
byte offsets. The complete spelling below rules out absent positions. -/
structure Evidence where
  revision : ByteArray
  tokens : List Token
  side : Side
  deriving DecidableEq

def Evidence.token (e : Evidence) (i : Nat) : Token :=
  e.tokens[i]?.getD ⟨"", ⟨0, 0⟩⟩

def Evidence.name (e : Evidence) := e.token 1
def Evidence.code (e : Evidence) := e.token 3
def Evidence.first (e : Evidence) := e.token 9
def Evidence.second (e : Evidence) := e.token 14
def Evidence.body (e : Evidence) := e.token 21

/-- An occurrence refers to its binder by spelling, never by a built-in name. -/
inductive Refers (e : Evidence) : Side → Prop where
  | first (eq : e.body.text = e.first.text) : Refers e .left
  | second (eq : e.body.text = e.second.text) : Refers e .right

def shape (e : Evidence) (level : String) : List String :=
  ["#define", e.name.text, "(", e.code.text, ":", "U", level, ")",
    "(", e.first.text, ":", e.code.text, ")", "(", e.second.text, ":", e.code.text, ")",
    ":", e.code.text, ":=", e.body.text]

def Names (e : Evidence) : Prop :=
  identifier e.name.text ∧ identifier e.code.text ∧ identifier e.first.text ∧
    identifier e.second.text ∧ [e.code.text, e.first.text, e.second.text].Nodup

instance (e : Evidence) : Decidable (Names e) := by unfold Names; infer_instance

/-- The revision, declaration, annotations, scopes and chosen occurrence are
all justified by the same input. The final list equality enforces EOF. -/
structure Written (bytes : ByteArray) (e : Evidence) : Prop where
  revision : e.revision = bytes
  coverage : ∃ cs : List Char, cs.utf8Encode = bytes ∧ Covers 0 cs e.tokens
  spelling : e.tokens.map Token.text = shape e "0"
  names : Names e
  binding : Refers e e.side

/-- Even though both lookups have the same type, a written occurrence can
refer to only one of the two distinct argument binders. -/
theorem Written.unique {bytes e s} (w : Written bytes e) (h : Refers e s) :
    s = e.side := by
  have ne : e.first.text ≠ e.second.text := by
    have nd := (List.nodup_cons.mp w.names.2.2.2.2).2
    simpa using nd
  have aux : ∀ {i j}, Refers e i → Refers e j → i = j := by
    intro i j hi hj
    cases hi <;> cases hj
    · rfl
    · rename_i a b
      exact False.elim (ne (a.symm.trans b))
    · rename_i a b
      exact False.elim (ne (b.symm.trans a))
    · rfl
  exact aux h w.binding

def term : Side → Term 0 0
  | .left => close (.var (1 : Fin 3))
  | .right => close (.var (2 : Fin 3))

inductive Failure where
  | utf8 (offset : Nat)
  | unexpected (offset : Nat)
  | syntaxError
  | unsupportedLevel (level : Token)
  | badBinders
  | unresolved (occurrence : Token)
  | replay
  | stale
  deriving Repr, DecidableEq

/-- As in RzkSource.Lexer, but the new profile needs '#define' and numerals.
The structural fuel (one per input character plus EOF) also allows kernel
reduction of a concrete check in a generated module. -/
private def scan : Nat → Nat → List Char → List Token → Except Failure (List Token)
  | 0, pos, _, _ => .error (.unexpected pos)
  | _ + 1, _, [], acc => .ok acc.reverse
  | n + 1, pos, c :: cs, acc =>
    if space c then scan n (pos + c.utf8Size) cs acc
    else if field c then
      let t := atByte pos (String.ofList (c :: cs.takeWhile field))
      scan n t.span.stop (cs.dropWhile field) (t :: acc)
    else if c = ':' ∧ cs.head? = some '=' then
      scan n (pos + 2) cs.tail (atByte pos ":=" :: acc)
    else if symbol c then
      scan n (pos + c.utf8Size) cs (atByte pos (String.singleton c) :: acc)
    else .error (.unexpected pos)

private theorem scan_sound {fuel pos cs acc ts} (ok : scan fuel pos cs acc = .ok ts) :
    ∃ rest, Covers pos cs rest ∧ ts = acc.reverse ++ rest := by
  induction fuel generalizing pos cs acc with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => exact ⟨[], .eof, by simpa using (Except.ok.inj ok).symm⟩
    | cons c cs =>
      rw [scan] at ok
      split at ok
      · rename_i ws
        obtain ⟨rest, h, eq⟩ := ih ok
        exact ⟨rest, .skip ws h, eq⟩
      split at ok
      · rename_i start
        obtain ⟨rest, h, eq⟩ := ih ok
        have maximal : ∀ a, (cs.dropWhile field).head? = some a → field a = false := by
          intro a ha
          simpa [ha] using List.head?_dropWhile_not field cs
        have cov := Covers.word start (List.all_eq_true.mp List.all_takeWhile) maximal h
        rw [List.takeWhile_append_dropWhile] at cov
        exact ⟨_, cov, by simpa [List.reverse_cons, List.append_assoc] using eq⟩
      split at ok
      · rename_i assign
        obtain ⟨rfl, head⟩ := assign
        obtain ⟨cs, rfl⟩ := List.head?_eq_some_iff.mp head
        obtain ⟨rest, h, eq⟩ := ih ok
        exact ⟨_, .assign h, by simpa [List.reverse_cons, List.append_assoc] using eq⟩
      split at ok
      · rename_i allowed
        obtain ⟨rest, h, eq⟩ := ih ok
        exact ⟨_, .mark allowed h, by simpa [List.reverse_cons, List.append_assoc] using eq⟩
      · cases ok

private def tokenize (bytes : ByteArray) : Except Failure (List Token) :=
  match String.fromUTF8? bytes with
  | none => .error (.utf8 (invalidUTF8Offset bytes 0))
  | some s => scan (s.toList.length + 1) 0 s.toList []

private theorem tokenize_sound {bytes ts} (ok : tokenize bytes = .ok ts) :
    ∃ cs : List Char, cs.utf8Encode = bytes ∧ Covers 0 cs ts := by
  unfold tokenize at ok
  split at ok
  · cases ok
  · rename_i s decoded
    obtain ⟨rest, h, rfl⟩ := scan_sound ok
    refine ⟨s.toList, ?_, h⟩
    rw [String.utf8Encode_toList]
    unfold String.fromUTF8? at decoded
    split at decoded <;> cases decoded
    rfl

-- The closed proof skeleton from Core #265, shared with the selector tests.
private def leaf (rule : Rule [] goal) : Forest [goal] := .cons rule .nil .nil

private def prepend : Forest [goal] → Forest rest → Forest (goal :: rest)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private abbrev Γ₁ := empty.snoc (.universe 0)
private abbrev Γ₂ := Γ₁.snoc (decoded 0)
private abbrev Γ₃ := Γ₂.snoc (decoded 1)

private def valid₁ : Forest [.valid Γ₁] :=
  .cons .snoc (leaf .empty ::ᶠ leaf .universeForm) .nil

private def el₁ : Forest [.form Γ₁ (decoded 0)] :=
  .cons .elForm (.cons (.lookup 0) valid₁ .nil) .nil

private def valid₂ : Forest [.valid Γ₂] :=
  .cons .snoc (valid₁ ::ᶠ el₁) .nil

private def el₂ : Forest [.form Γ₂ (decoded 1)] :=
  .cons .elForm (.cons (.lookup 0) valid₂ .nil) .nil

private def valid₃ : Forest [.valid Γ₃] :=
  .cons .snoc (valid₂ ::ᶠ el₂) .nil

private def el₃ : Forest [.form Γ₃ (decoded 2)] :=
  .cons .elForm (.cons (.lookup 0) valid₃ .nil) .nil

private def replay {body : Term 0 3}
    (typed : Forest [.typing Γ₃ body (decoded 2)]) :
    Forest [.valid empty, .typing empty (close body) selectorType] :=
  let py : Forest [.form Γ₂ (.pi yBinder)] := .cons .pi (el₂ ::ᶠ el₃) .nil
  let px : Forest [.form Γ₁ (.pi xBinder)] := .cons .pi (el₁ ::ᶠ py) .nil
  let pa : Forest [.form empty selectorType] := .cons .pi (leaf .universeForm ::ᶠ px) .nil
  let ly : Forest [.typing Γ₂ (.lam yBinder body) (.pi yBinder)] :=
    .cons .lam (py ::ᶠ typed) .nil
  leaf .empty ::ᶠ .cons .lam (pa ::ᶠ .cons .lam (px ::ᶠ ly) .nil) .nil

/-- Replay both root validity and typing. The earlier argument still has
type El₀ A after weakening by the second. -/
def forest : (s : Side) → Forest [.valid empty, .typing empty (term s) selectorType]
  | .left => replay (body := .var (1 : Fin 3)) (.cons (.lookup 1) valid₃ .nil)
  | .right => replay (body := .var (2 : Fin 3)) (.cons (.lookup 2) valid₃ .nil)

/-- Both parts refer to the same selected binder and the same C1 term.
Use checked.denote_eq for #2179 after proving success on the actual bytes. -/
structure Accepted (bytes : ByteArray) (e : Evidence) : Prop where
  written : Written bytes e
  replayed : (verifyTyping (forest e.side)).isSome = true
  checked : Checked (term e.side) e.side

private def resolve (bytes : ByteArray) (ts : List Token) : Except Failure Evidence :=
  let e : Evidence := ⟨bytes, ts, .left⟩
  if ts.map Token.text = shape e (e.token 6).text then
    if (e.token 6).text = "0" then
      if Names e then
        if e.body.text = e.first.text then .ok e
        else if e.body.text = e.second.text then .ok { e with side := .right }
        else .error (.unresolved e.body)
      else .error .badBinders
    else .error (.unsupportedLevel (e.token 6))
  else if (e.token 5).text = "U" ∧ (e.token 6).text = "(" then
    .error (.unsupportedLevel (e.token 6))
  else .error .syntaxError

private theorem resolve_sound {bytes ts e}
    (coverage : ∃ cs : List Char, cs.utf8Encode = bytes ∧ Covers 0 cs ts)
    (ok : resolve bytes ts = .ok e) : Written bytes e := by
  unfold resolve at ok
  dsimp only at ok
  split at ok
  case isFalse => split at ok <;> cases ok
  rename_i spelling
  split at ok
  case isFalse => cases ok
  rename_i level
  rw [level] at spelling
  split at ok
  case isFalse => cases ok
  rename_i names
  split at ok
  · rename_i first
    obtain rfl := Except.ok.inj ok
    exact ⟨rfl, coverage, spelling, names, .first first⟩
  · split at ok
    · rename_i second
      obtain rfl := Except.ok.inj ok
      exact ⟨rfl, coverage, spelling, names, .second second⟩
    · cases ok

/-- The only input is the complete, unmodified file. -/
def check (bytes : ByteArray) : Except Failure Evidence :=
  match tokenize bytes with
  | .error err => .error err
  | .ok ts =>
    match resolve bytes ts with
    | .error err => .error err
    | .ok e =>
      if (verifyTyping (forest e.side)).isSome then .ok e else .error .replay

theorem check_sound {bytes e} (ok : check bytes = .ok e) : Accepted bytes e := by
  unfold check at ok
  split at ok
  · cases ok
  · rename_i ts parsed
    split at ok
    · cases ok
    · rename_i candidate resolved
      split at ok
      · rename_i success
        obtain rfl := Except.ok.inj ok
        refine ⟨resolve_sound (tokenize_sound parsed) resolved, success,
          verifyTyping_sound success, ?_⟩
        cases candidate.side
        · exact .left
        · exact .right
      · cases ok

/-- Recompute from the current bytes before accepting any cached evidence.
Comparing only a name, result type or revision would allow stale selections. -/
def recheck (bytes : ByteArray) (cached : Evidence) : Except Failure Unit :=
  match check bytes with
  | .error err => .error err
  | .ok current => if current = cached then .ok () else .error .stale

theorem recheck_iff {bytes cached} :
    recheck bytes cached = .ok () ↔ check bytes = .ok cached := by
  unfold recheck
  split
  · simp_all
  · split <;> simp_all

theorem recheck_sound {bytes cached} (ok : recheck bytes cached = .ok ()) :
    Accepted bytes cached :=
  check_sound (recheck_iff.mp ok)

theorem same_revision {a b e} (old : check a = .ok e) (now : recheck b e = .ok ()) :
    a = b :=
  (check_sound old).written.revision.symm.trans (recheck_sound now).written.revision

end RzkSource.C1.Selector.Source
