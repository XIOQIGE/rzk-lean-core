import RzkCore.C1.Verify

/-!
# Certified one-step readback of level-zero decoding

This implements the quotation computation of the C1 equality policy and the
literal-quote and live-variable cases of N §§3 and 6, at specification
`8c97f8ab716bc372` in reading edition `d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`.
The caller supplies ambient validity and the premise for the written code.
The result retains an explicit equality certificate whose left endpoint is
the written decoding.
-/

namespace RzkCore.C1.Quotation

open Judgment Verify

/-- Successful readback retains the endpoint, its replayable certificate,
and the checked equality returned by independent replay. -/
structure Reading (Γ : Block k n) (code : Term k n) where
  type : TypeAt k n 0
  certificate : Forest [.valid Γ, .typeEq Γ (.el 0 code) type]
  checked : CheckedTypeEq Γ (.el 0 code) type
  accepted : verifyTypeEq certificate = some ⟨checked⟩

/-- The outcome of checking evidence and reading the supplied code. -/
inductive Result (Γ : Block k n) (code : Term k n) where
  | read (reading : Reading Γ code)
  | invalidEvidence
  | unsupported

private def prepend : Forest [goal] → Forest goals → Forest (goal :: goals)
  | .cons rule children .nil, rest => .cons rule children rest

/-- A quote supplies formation of its argument. A variable supplies typing at
`U₀`. The evidence type for other codes is `Unit`. -/
def Evidence (Γ : Block k n) : Term k n → Type
  | .quote (level := 0) A => Forest [.form Γ A]
  | .var i => Forest [.typing Γ (.var i) (.universe 0)]
  | _ => Unit

private def finish {Γ : Block k n} {code : Term k n} {A : TypeAt k n 0}
    (certificate : Forest [.valid Γ, .typeEq Γ (.el 0 code) A]) : Result Γ code :=
  match accepted : verifyTypeEq certificate with
  | none => .invalidEvidence
  | some checked => .read ⟨A, certificate, checked.down, accepted⟩

private theorem finish_type {Γ : Block k n} {code : Term k n} {A : TypeAt k n 0}
    {certificate : Forest [.valid Γ, .typeEq Γ (.el 0 code) A]} {reading : Reading Γ code}
    (h : finish certificate = .read reading) : reading.type = A := by
  unfold finish at h
  split at h
  · cases h
  · cases h
    rfl

/-- Decode a literal level-zero quote, or retain the decoding of a code
variable on a live guard. This performs one step on the supplied code. -/
def readback {Γ : Block k n} :
    (code : Term k n) → Forest [.valid Γ] → Evidence Γ code → Result Γ code
  | .quote (level := 0) _, valid, formed =>
    let typed := Forest.cons .quote (prepend formed (.cons .universeForm .nil .nil)) .nil
    let decoded := Forest.cons .elForm typed .nil
    finish (prepend valid (.cons .elQuote (prepend decoded formed) .nil))
  | .var _, valid, typed =>
    match finish (prepend valid (.cons .reflType (.cons .elForm typed .nil) .nil)) with
    | .read reading => if Γ.guard.checkEntails .bot then .unsupported else .read reading
    | .invalidEvidence => .invalidEvidence
    | .unsupported => .unsupported
  | _, _, _ => .unsupported

/-- A successful quotation readback returns the exact written argument. -/
theorem readback_quote_type {Γ : Block k n} {A : TypeAt k n 0}
    {valid : Forest [.valid Γ]} {formed : Forest [.form Γ A]}
    {reading : Reading Γ (.quote A)}
    (h : readback (.quote A) valid formed = .read reading) : reading.type = A := by
  simp only [readback] at h
  exact finish_type h

/-- A successful variable readback preserves the written decoding, and the
guard admits a chain. -/
theorem readback_var_type {Γ : Block k n} {i : Fin n}
    {valid : Forest [.valid Γ]} {typed : Forest [.typing Γ (.var i) (.universe 0)]}
    {reading : Reading Γ (.var i)}
    (h : readback (Γ := Γ) (.var i) valid typed = .read reading) :
    reading.type = .el 0 (.var i) ∧ ¬ Γ.guard.Entails .bot := by
  simp only [readback] at h
  split at h
  · rename_i equation
    split at h
    · cases h
    · rename_i live
      refine ⟨finish_type (equation.trans h), ?_⟩
      exact fun empty => live ((Tope.checkEntails_eq_true_iff _ _).mpr empty)
  · cases h
  · cases h

end RzkCore.C1.Quotation
