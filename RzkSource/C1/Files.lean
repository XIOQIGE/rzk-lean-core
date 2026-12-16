import RzkSource.Project
import RzkSource.Correspondence

/-! Ordered local C1 projects, starting at the bytes supplied by the reader. -/

namespace RzkSource.C1

open RzkCore
open Ordinary (bind_ok)
open Project (Failure framed located moduleName)

private def decode (bytes : ByteArray) (subject : String) : Except Diagnostic String :=
  match String.fromUTF8? bytes with
  | some text => .ok text
  | none => .error ⟨invalidUTF8Offset bytes 0, s!"invalid UTF-8 in {subject}"⟩

private theorem decode_sound {bytes subject text} (ok : decode bytes subject = .ok text) :
    text.toUTF8 = bytes := by
  unfold decode at ok
  split at ok
  · rename_i eq
    cases ok
    unfold String.fromUTF8? at eq
    split at eq <;> cases eq
    rfl
  · cases ok

private theorem moduleName_sound {line suffix name : String} {offset : Nat}
    (ok : moduleName line suffix offset = .ok name) :
    identifier name = true ∧ line = name ++ suffix := by
  unfold moduleName at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    obtain ⟨ends, validName⟩ := Bool.and_eq_true_iff.mp valid
    obtain rfl := Except.ok.inj ok
    have suffixOf : suffix.toList <:+ line.toList := by
      simpa only [String.copy_toSlice] using
        String.Slice.endsWith_string_iff.mp (show line.toSlice.endsWith suffix from ends)
    obtain ⟨stem, chars⟩ := List.suffix_iff_exists_eq_append.mp suffixOf
    exact ⟨validName, by
      rw [← String.toList_inj]
      simp [String.Slice.toString_eq, chars, ← String.length_toList]⟩
  · cases ok

private def manifestLines (text : String) : List String :=
  (text.replace "\r\n" "\n").splitOn "\n"

private def trimFinalLine (lines : List String) : List String :=
  if lines.getLast? = some "" then lines.dropLast else lines

private theorem trimFinalLine_sound {lines paths : List String}
    (eq : trimFinalLine lines = paths) :
    lines = paths ∨ lines = paths ++ [""] := by
  unfold trimFinalLine at eq
  split at eq
  · rename_i last
    obtain ⟨prior, rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp at eq
    exact Or.inr (by simp [eq])
  · exact Or.inl eq

private def isLiterate (path : String) : Bool := path.endsWith ".rzk.md"

private def suffix (path : String) : String :=
  if isLiterate path then ".rzk.md" else ".rzk"

-- Count offsets with the original lines so that CRLF contributes both bytes.
private def duplicateOffset (seen : List String) (offset : Nat) :
    List (String × String) → Nat
  | [] => offset
  | (name, raw) :: rest =>
    if name ∈ seen then offset
    else duplicateOffset (name :: seen) (offset + raw.utf8ByteSize + 1) rest

private def parseManifest (text : String) : Except Diagnostic (List String) := do
  let lines := trimFinalLine (manifestLines text)
  if lines.length < 2 then throw ⟨0, "expected a signature module and at least one definition"⟩
  let names ← lines.mapM (fun path => moduleName path (suffix path) 0)
  unless names.Nodup do
    throw ⟨duplicateOffset [] 0 (names.zip (text.splitOn "\n")), "duplicate module name"⟩
  return lines

/-- The original basenames in manifest order, including their suffixes. -/
def manifest (bytes : ByteArray) : Except Diagnostic (List String) := do
  parseManifest (← decode bytes "manifest")

/-- Each path is a simple module name with an allowed extension, in order. -/
inductive ManifestModules : List String → List String → Prop where
  | nil : ManifestModules [] []
  | cons {path name : String} {paths names : List String}
      (valid : identifier name = true)
      (spelling : path = name ++ ".rzk" ∨ path = name ++ ".rzk.md")
      (rest : ManifestModules paths names) : ManifestModules (path :: paths) (name :: names)

/-- The manifest has at least two distinct module names, with either extension
at any position, using LF or CRLF and at most one final newline. -/
structure ManifestSource (input : ByteArray) (paths : List String) : Prop where
  spelling : ∃ text : String, text.toUTF8 = input ∧
    ((text.replace "\r\n" "\n").splitOn "\n" = paths ∨
      (text.replace "\r\n" "\n").splitOn "\n" = paths ++ [""])
  modules : 2 ≤ paths.length ∧ ∃ names, names.Nodup ∧ ManifestModules paths names

private theorem manifestModules_sound {paths names : List String}
    (ok : paths.mapM (fun path => moduleName path (suffix path) 0) = .ok names) :
    ManifestModules paths names := by
  induction paths generalizing names with
  | nil =>
    cases ok
    exact .nil
  | cons path paths ih =>
    simp only [List.mapM_cons] at ok
    obtain ⟨name, one, ok⟩ := bind_ok ok
    obtain ⟨rest, tail, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨valid, spelling⟩ := moduleName_sound one
    refine .cons valid ?_ (ih tail)
    unfold suffix at spelling
    split at spelling
    · exact Or.inr spelling
    · exact Or.inl spelling

private theorem parseManifest_sound {bytes text paths}
    (utf8 : text.toUTF8 = bytes) (ok : parseManifest text = .ok paths) :
    ManifestSource bytes paths := by
  unfold parseManifest at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i notShort
    obtain ⟨names, listed, ok⟩ := bind_ok ok
    split at ok
    · rename_i unique
      cases ok
      exact ⟨⟨text, utf8, trimFinalLine_sound rfl⟩, Nat.le_of_not_gt notShort,
        names, unique, manifestModules_sound listed⟩
    · cases ok

theorem manifest_sound {bytes paths} (ok : manifest bytes = .ok paths) :
    ManifestSource bytes paths := by
  obtain ⟨_, decoded, parsed⟩ := bind_ok ok
  exact parseManifest_sound (decode_sound decoded) parsed

structure ModuleFile where
  path : String
  name : String
  key : SourceFiles.FileKey
  tokens : List Token

private structure ModuleText where
  path : String
  name : String
  original : String
  active : String
  tokens : List Token

private def ModuleText.toFile (m : ModuleText) (revision : String) : ModuleFile :=
  ⟨m.path, m.name, ⟨"local/C1v1", revision, m.path, m.path, m.original, m.active⟩, m.tokens⟩

private theorem unlocated {α : Type} {path : String} {r : Except Diagnostic α} {x : α}
    (ok : located path r = .ok x) : r = .ok x := by
  cases r <;> cases ok
  rfl

private def readCode (path : String) (bytes : ByteArray) : Except Diagnostic ByteArray :=
  if isLiterate path then literate bytes else .ok bytes

private def readModule (payload : String × ByteArray) : Except Failure ModuleText := do
  let (path, bytes) := payload
  let name ← located path (moduleName path (suffix path) 0)
  let original ← located path (decode bytes "source")
  let code ← located path (readCode path bytes)
  let active ← located path (decode code "selected code")
  let tokens ← located path (lex code)
  return ⟨path, name, original, active, tokens⟩

/-- Load the payloads in exact manifest order. The revision length-frames
the original manifest and every complete original module, including prose.
The lexer receives all selected code, including the version and import tokens. -/
def readFiles (contents : ByteArray) (payloads : List (String × ByteArray)) :
    Except Failure (List ModuleFile) := do
  let text ← located "<manifest>" (decode contents "manifest")
  let paths ← located "<manifest>" (parseManifest text)
  unless payloads.map Prod.fst = paths do
    throw ⟨"<manifest>", ⟨0, "payload paths must match the manifest in order"⟩⟩
  let data ← payloads.mapM readModule
  let revision := framed text ++ String.join (data.map fun m => framed m.original)
  return data.map (·.toFile revision)

/-- The path, raw and active text, and all tokens are tied to this payload. -/
structure ModuleSource (revision : String) (payload : String × ByteArray)
    (file : ModuleFile) : Prop where
  path : file.path = payload.1
  name : identifier file.name = true ∧
    payload.1 = file.name ++ (if payload.1.endsWith ".rzk.md" then ".rzk.md" else ".rzk")
  key : file.key = ⟨"local/C1v1", revision, file.path, file.path, file.key.digest, file.key.codeDigest⟩
  original : file.key.digest.toUTF8 = payload.2
  selected : if payload.1.endsWith ".rzk.md" then Selection payload.2 file.key.codeDigest.toUTF8
    else file.key.codeDigest.toUTF8 = payload.2
  lexes : Lexes file.key.codeDigest.toUTF8 file.tokens

/-- All payloads have exactly one result in the original order. -/
inductive ModuleSources (revision : String) : List (String × ByteArray) → List ModuleFile → Prop where
  | nil : ModuleSources revision [] []
  | cons : ModuleSource revision payload file → ModuleSources revision payloads files →
      ModuleSources revision (payload :: payloads) (file :: files)

/-- File reading accounts for the original bytes, path order, complete revision,
literate selection, and complete tokenization. -/
structure ReadFiles (contents : ByteArray) (payloads : List (String × ByteArray))
    (files : List ModuleFile) : Prop where
  manifest : ManifestSource contents (files.map ModuleFile.path)
  order : payloads.map Prod.fst = files.map ModuleFile.path
  modules : ∃ text : String, text.toUTF8 = contents ∧
    ModuleSources (framed text ++ String.join (files.map fun f => framed f.key.digest)) payloads files

private theorem readModule_sound {payload data}
    (ok : readModule payload = .ok data) (revision : String) :
    ModuleSource revision payload (data.toFile revision) := by
  rcases payload with ⟨path, bytes⟩
  unfold readModule at ok
  dsimp only at ok
  obtain ⟨name, named, ok⟩ := bind_ok ok
  obtain ⟨original, raw, ok⟩ := bind_ok ok
  obtain ⟨code, selected, ok⟩ := bind_ok ok
  obtain ⟨active, decoded, ok⟩ := bind_ok ok
  obtain ⟨tokens, lexed, ok⟩ := bind_ok ok
  cases ok
  have spell := decode_sound (unlocated decoded)
  refine ⟨rfl, moduleName_sound (unlocated named), rfl, decode_sound (unlocated raw), ?_, ?_⟩
  · have picked := unlocated selected
    unfold readCode at picked
    dsimp only [ModuleText.toFile]
    rw [spell]
    split at picked
    · rename_i hl
      simp only [isLiterate] at hl
      simp only [hl, ite_true]
      exact literate_sound picked
    · rename_i hl
      simp only [isLiterate] at hl
      simp only [hl]
      exact (Except.ok.inj picked).symm
  · dsimp only [ModuleText.toFile]
    rw [spell]
    exact lex_sound (unlocated lexed)

private theorem readModules_sound {payloads data} (ok : payloads.mapM readModule = .ok data)
    (revision : String) :
    ModuleSources revision payloads (data.map (·.toFile revision)) ∧
    payloads.map Prod.fst = data.map ModuleText.path := by
  induction payloads generalizing data with
  | nil =>
    cases ok
    exact ⟨.nil, rfl⟩
  | cons payload payloads ih =>
    simp only [List.mapM_cons] at ok
    obtain ⟨file, inspected, ok⟩ := bind_ok ok
    obtain ⟨files, rest, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨checked, order⟩ := ih rest
    have one := readModule_sound inspected revision
    exact ⟨.cons one checked, by simp [← one.path, ModuleText.toFile, order]⟩

theorem readFiles_sound {contents payloads files} (ok : readFiles contents payloads = .ok files) :
    ReadFiles contents payloads files := by
  unfold readFiles at ok
  obtain ⟨text, decoded, ok⟩ := bind_ok ok
  obtain ⟨paths, parsed, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · rename_i pathsMatch
    obtain ⟨data, loaded, ok⟩ := bind_ok ok
    cases ok
    have utf8 := decode_sound (unlocated decoded)
    have manifestOK := parseManifest_sound utf8 (unlocated parsed)
    let revision := framed text ++ String.join (data.map fun m => framed m.original)
    obtain ⟨modules, order⟩ := readModules_sound loaded revision
    have outputOrder : payloads.map Prod.fst =
        (data.map (·.toFile revision)).map ModuleFile.path := by
      simpa only [List.map_map, Function.comp_def, ModuleText.toFile] using order
    refine ⟨?_, outputOrder, text, utf8, ?_⟩
    · rw [← outputOrder, pathsMatch]
      exact manifestOK
    · simpa only [List.map_map, Function.comp_def, ModuleText.toFile] using modules
  · contradiction

end RzkSource.C1
