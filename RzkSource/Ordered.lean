/-!
# Ordered resolution

The legacy three-slot checker selects by a full key and expected judgment.
C1v1 resolves a written name in the already verified prefix, retaining the
selected declaration with its qualified key and certificate.
-/

namespace RzkSource.Ordered

variable {α κ : Type} [DecidableEq κ]

def lookup (prior : List α) (key : α → κ) (wanted : κ) : Option α :=
  prior.find? (fun row => decide (key row = wanted))

theorem lookup_iff {prior : List α} {key : α → κ} {wanted : κ} :
    (lookup prior key wanted).isSome = true ↔ ∃ row ∈ prior, key row = wanted := by
  simp only [lookup, List.find?_isSome, decide_eq_true_eq]

theorem lookup_sound {prior : List α} {key : α → κ} {wanted : κ} {row : α}
    (ok : lookup prior key wanted = some row) : row ∈ prior ∧ key row = wanted := by
  unfold lookup at ok
  have matched := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok, of_decide_eq_true matched⟩

end RzkSource.Ordered
