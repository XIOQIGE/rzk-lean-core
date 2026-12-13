import Semantics.HeightComparison
import RzkCore.HistoryHeight

/-!
# Comparing each selected declaration with the same taller interpretation

The checked import closure shares the root assignment. The surrounding
history need not share it. Validity remains conditional in both directions.
-/

namespace Semantics.PartialInterpretation

open RzkCore RzkCore.FullVerify RzkCore.FullVerify.HistoryHeight

variable {M : CCTTWithShapes} {n : Nat}
  {ds : List CheckedDeclaration} {d e : CheckedDeclaration}
  {allowed : List ExternalAssumption} {inputs : List (DeclarationSubmission Certificate)}

/-- Restrict one interpretation over the root valuation to the height
recorded in the checked closure. This compares the actual judgments
even when a level needed for a subproof is absent from the inventory. -/
theorem valid_selected_iff (runOk : run allowed inputs = some ds) (hd : d ∈ ds)
    (external : ∀ a ∈ allowed, Derivable (atKey a.use.key) a.use.expected)
    (h : recorded ds d ≤ n) (he : e ∈ selected ds d)
    (I : PartialInterpretation M {d.declaration.instanceData.limits with height := n}) :
    (I.prefix h).Valid e.declaration.instanceData.judgment ↔
      I.Valid e.declaration.instanceData.judgment := by
  have de := derive runOk hd external (Nat.le_refl _) he
  have eq : e.declaration.instanceData.values = d.declaration.instanceData.values :=
    (selected_same runOk hd he).1
  have sameLimits :
      ({e.declaration.instanceData.limits with height := recorded ds d} : UniverseLimits) =
      {d.declaration.instanceData.limits with height := recorded ds d} := by
    simp only [SchemaInstance.limits, eq]
  rw [sameLimits] at de
  exact I.valid_prefix_iff h de

end Semantics.PartialInterpretation
