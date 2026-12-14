import RzkSource.ProjectSyntax

/-! The G0.1 manifest grammar and its correspondence with the parser. -/

namespace RzkSource.Project

/-- Two distinct Names with their prescribed suffixes, separated by LF or CRLF,
with at most one optional final LF or CRLF. The text encodes the original bytes. -/
structure ManifestSource (input : ByteArray) (m : Modules) : Prop where
  baseName : identifier m.base = true
  clientName : identifier m.client = true
  distinct : m.base ≠ m.client
  spelling : ∃ text : String, text.toUTF8 = input ∧
    ((text.replace "\r\n" "\n").splitOn "\n" = [m.source, m.document] ∨
      (text.replace "\r\n" "\n").splitOn "\n" = [m.source, m.document, ""])

private theorem append_of_endsWith {line suffix : String}
    (ends : line.endsWith suffix = true) :
    line = (line.dropEnd suffix.length).toString ++ suffix := by
  have suffixOf : suffix.toList <:+ line.toList := by
    simpa only [String.copy_toSlice] using
      String.Slice.endsWith_string_iff.mp (show line.toSlice.endsWith suffix from ends)
  obtain ⟨stem, chars⟩ := List.suffix_iff_exists_eq_append.mp suffixOf
  rw [← String.toList_inj]
  simp [String.Slice.toString_eq, chars, ← String.length_toList]

private theorem moduleName_sound {line suffix name : String} {offset : Nat}
    (ok : moduleName line suffix offset = .ok name) :
    identifier name = true ∧ line = name ++ suffix := by
  unfold moduleName at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    obtain ⟨ends, nameValid⟩ := Bool.and_eq_true_iff.mp valid
    obtain rfl := Except.ok.inj ok
    exact ⟨nameValid, append_of_endsWith ends⟩
  · cases ok

private theorem lines_of_dropFinal {lines : List String} {first second : String}
    (eq : (if lines.getLast? = some "" then lines.dropLast else lines) = [first, second]) :
    lines = [first, second] ∨ lines = [first, second, ""] := by
  split at eq
  · rename_i last
    obtain ⟨prior, rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp at eq
    exact Or.inr (by simp [eq])
  · exact Or.inl eq

theorem manifest_sound {input : ByteArray} {m : Modules}
    (ok : manifest input = .ok m) : ManifestSource input m := by
  unfold manifest at ok
  cases decoded : String.fromUTF8? input with
  | none => simp [decoded] at ok
  | some text =>
    simp only [decoded] at ok
    split at ok
    · rename_i first second lines
      cases base : moduleName first ".rzk" 0 with
      | error => simp [base, Bind.bind, Except.bind] at ok
      | ok b =>
        simp only [base, Bind.bind, Except.bind] at ok
        cases client : moduleName second ".rzk.md"
            (first.utf8ByteSize + if text.startsWith (first ++ "\r\n") then 2 else 1) with
        | error =>
          rw [client] at ok
          cases ok
        | ok c =>
          simp only [client] at ok
          split at ok
          · simp at ok
          · rename_i distinct
            obtain rfl : (⟨b, c⟩ : Modules) = m := Except.ok.inj ok
            obtain ⟨validBase, firstEq⟩ := moduleName_sound base
            obtain ⟨validClient, secondEq⟩ := moduleName_sound client
            refine ⟨validBase, validClient, distinct, text, ?_, ?_⟩
            · unfold String.fromUTF8? at decoded
              split at decoded
              · cases decoded
                rfl
              · cases decoded
            · simpa [firstEq, secondEq, Modules.source, Modules.document] using
                lines_of_dropFinal lines
    · simp at ok

end RzkSource.Project
