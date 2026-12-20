import RzkSource.C1.SelectorSource

/-!
# Lean export for the mRsk selector profile (Hub #2179)

The native program is an untrusted producer. The generated module recomputes
the evidence from the full source and proves acceptance by kernel reduction.
A separate freshness check compares the entire file with regeneration. The
module alone cannot say that a file outside Lean has not since changed.
-/

namespace RzkSource.C1.Selector.Export

open Source

/-- Emit no raw source text as Lean syntax. The only interpolated identifier
comes from the checked ASCII word grammar (which excludes both guillemets).
Quote it even when it looks like a keyword. Keep every helper under the
exported name, so a second generated module can share the namespace. -/
private def moduleText (text : String) (e : Evidence) : String :=
  let name := e.name.text
  -- Lean reserves internal components such as _hyg and _root_. Prevent
  -- a second definition called f_eq from occupying the theorem slot of f.
  -- '!' cannot occur in a source name, so the escape is injective.
  let stem := if name.startsWith "_" || name.endsWith "_eq" then "m!" ++ name ++ "!" else name
  let fn := "Generated.«" ++ stem ++ "»"
  let eqn := "Generated.«" ++ stem ++ "_eq»"
  let ref := "_root_." ++ fn
  let sel := "_root_.RzkSource.C1.Selector."
  let src := sel ++ "Source."
  let (side, arg) := match e.side with
    | .left => ("left", "x")
    | .right => ("right", "y")
  String.intercalate "\n" [
    "-- mRsk selector v1 | Lean 4.35.0 | C1 8c97f8ab716bc372",
    "-- Directed root, U 0, product levels 1/0/0. No source imports or assumptions.",
    "-- Dependencies: RzkSource.C1.SelectorSource (Core 49491ced1f801ccc46e93f2241acea0d323fe3db).",
    "-- Source identity is the complete UTF-8 revision below.",
    "import RzkSource.C1.SelectorSource",
    "set_option maxRecDepth 4096",
    "set_option maxHeartbeats 1000000",
    "",
    "def " ++ fn ++ ".source : _root_.ByteArray := " ++ reprStr text ++ ".toUTF8",
    "def " ++ fn ++ ".evidence : " ++ src ++ "Evidence :=",
    "  ⟨" ++ ref ++ ".source,",
    "   ((" ++ src ++ "check " ++ ref ++ ".source).toOption.map",
    "     " ++ src ++ "Evidence.tokens).getD [], ." ++ side ++ "⟩",
    "theorem " ++ fn ++ ".accepted : " ++ src ++ "Accepted " ++ ref ++ ".source " ++ ref ++ ".evidence :=",
    "  " ++ src ++ "check_sound rfl",
    "theorem " ++ fn ++ ".declared : " ++ ref ++ ".evidence.name.text = " ++ reprStr name ++ " := rfl",
    "",
    "def " ++ fn ++ ".codes (α : Type) : " ++ sel ++ "Codes := ⟨_root_.Unit, fun _ => α⟩",
    "def " ++ fn ++ " {α : Type} (x y : α) : α :=",
    "  " ++ ref ++ ".accepted.checked.denote (" ++ ref ++ ".codes α) () x y",
    "@[simp] theorem " ++ eqn ++ " {α : Type} (x y : α) : " ++ ref ++ " x y = " ++ arg ++ " :=",
    "  " ++ ref ++ ".accepted.checked.denote_eq (" ++ ref ++ ".codes α) () x y",
    ""]

/-- The initial kernel-reduced export targets small files. Native checking
alone does not exercise the kernel's recursion and heartbeat budgets. -/
def render (bytes : ByteArray) : Except String String :=
  if bytes.size > 256 then .error "selector export supports at most 256 UTF-8 bytes" else
  match check bytes with
  | .error fault => .error (reprStr fault)
  | .ok e =>
    match String.fromUTF8? bytes with
    | none => .error "invalid UTF-8"
    | some text => .ok (moduleText text e)

/-- The producer runs the actual byte checker. The emitted Lean proof checks
the selected side again. This lemma makes no claim about the Lean parser. -/
theorem render_checked {bytes output} (h : render bytes = .ok output) :
    ∃ e, check bytes = .ok e ∧ Accepted bytes e := by
  unfold render at h
  split at h
  case isTrue => cases h
  split at h
  · cases h
  · rename_i e ok
    exact ⟨e, ok, check_sound ok⟩

end RzkSource.C1.Selector.Export
