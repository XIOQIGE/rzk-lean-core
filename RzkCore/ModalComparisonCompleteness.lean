import RzkCore.ModalContext

/-!
# Completeness for annotated modal head comparisons

This module proves the converse directions for the executable telescope
builder, head step and comparison verifier of `RzkCore.ModalContext`.
The completeness domain is the existing judgment `Comparison`, with its
exact annotations and syntactic second-projection guard. Substitution
stability uses `Admissible` and successfully built source and target
telescopes. These results support Hub #1616 (DTT-II.8) and the scoped
comparison with dependent locks in Hub #1596.
-/

namespace RzkCore.Modal

open Layer Tm

variable {Γ Δ : Ctx} {tel target : Telescope} {t r A : Tm} {s : Sub}

/-- Telescope formation retains each mode and annotation in newest-first
order. Every annotation is formed in the earlier prefix at its own lock. -/
inductive Telescope.Formed : Telescope → Ctx → Prop where
  | nil : Telescope.Formed [] empty
  | cons {tail : Telescope} {Γ : Ctx} {m : Mode} {A : Tm} {i : Nat} :
      Telescope.Formed tail Γ → Has (lock Γ m) A (.univ i) →
      Telescope.Formed ((m, A) :: tail) (extend Γ m A)

/-- The builder realizes exactly the supplied declaratively formed telescope. -/
theorem build_iff_formed : build tel = some Γ ↔ Telescope.Formed tel Γ := by
  constructor
  · intro h
    induction tel generalizing Γ with
    | nil =>
      cases h
      exact .nil
    | cons entry tail ih =>
      obtain ⟨m, A⟩ := entry
      simp only [build, Option.bind_eq_some_iff, Option.map_eq_some_iff, level_iff] at h
      obtain ⟨_, earlier, _, annotation, rfl⟩ := h
      exact .cons (ih earlier) (infer_sound annotation)
  · intro h
    induction h with
    | nil => rfl
    | cons _ annotation earlier =>
      simp [build, earlier, annotation.synthesized, level]

/-- Every declarative head step computes its specified reduct. The second
projection uses the equality of the two instantiated codomain annotations. -/
theorem Step.computed (h : Step t r) : step t = some r := by
  cases h with
  | idJ => simp [step]
  | app => simp [step]
  | fst => rfl
  | snd guard => simp [step, guard]
  | letM => simp [step]

/-- The executable head step agrees with the declarative step relation. -/
theorem step_iff : step t = some r ↔ Step t r :=
  ⟨step_sound, Step.computed⟩

/-- A comparison derivation over the built context passes the verifier. -/
theorem Comparison.verified (h : Comparison Γ t r A) (built : build tel = some Γ) :
    verify tel t r A = true := by
  simp only [verify, built, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  cases h with
  | same typing => exact ⟨typing.synthesized, Or.inl rfl⟩
  | beta typing reduction => exact ⟨typing.synthesized, Or.inr reduction.computed⟩

/-- Over a successfully built telescope, acceptance is equivalent to the
comparison judgment at the exact supplied type. -/
theorem verify_iff_comparison (built : build tel = some Γ) :
    verify tel t r A = true ↔ Comparison Γ t r A := by
  constructor
  · intro accepted
    obtain ⟨Γ', built', _, comparison⟩ := verify_sound accepted
    have sameContext : Γ = Γ' := Option.some.inj (built.symm.trans built')
    exact sameContext ▸ comparison
  · exact fun h => h.verified built

/-- Acceptance transports under an admissible substitution, with the
annotation substituted along with both compared terms. -/
theorem verify_subst (sourceBuilt : build tel = some Γ) (targetBuilt : build target = some Δ)
    (admissible : Admissible Γ Δ s) (accepted : verify tel t r A = true) :
    verify target (t.sub s) (r.sub s) (A.sub s) = true :=
  ((verify_iff_comparison sourceBuilt).mp accepted).subst admissible |>.verified targetBuilt

end RzkCore.Modal

namespace RzkCore.Modal.ComparisonExamples

open Tm

-- The motive depends on the boxed bound value. The branch sees its
-- contents at the composite lock and reboxes them to produce reflexivity.
private def boxedUnit := Tm.box .flat .unitType
private def boxAt (a : Tm) := Tm.intro .flat a
private def motive := Tm.identity boxedUnit (.var 0) (.var 0)
private def branch := Tm.refl boxedUnit (boxAt (.var 0))
private def redex (a : Tm) := Tm.letM .id .flat .unitType motive (boxAt a) branch
private def reduct (a : Tm) := Tm.refl boxedUnit (boxAt a)
private def result (a : Tm) := Tm.identity boxedUnit (boxAt a) (boxAt a)

-- The target contains a flat point c and an ordinary proof of c = c.
-- The source adds another flat point. Substitution sends that point to c
-- across the ordinary proof binder, changing var 0 to var 1.
private def pointTel : Telescope := [(.flat, .unitType)]
private def proofAnnotation := Tm.identity .unitType (.var 0) (.var 0)
private def targetTel : Telescope := (.id, proofAnnotation) :: pointTel
private def targetCtx := extend (extend empty .flat .unitType) .id proofAnnotation
private def sourceTel : Telescope := (.flat, .unitType) :: targetTel
private theorem targetBuilt : build targetTel = some targetCtx := rfl
private theorem sourceBuilt : build sourceTel = some (extend targetCtx .flat .unitType) := rfl
private theorem replacementTyped : Has (Layer.lock targetCtx .flat) (.var 1) .unitType :=
  .var rfl

example : Telescope.Formed targetTel targetCtx :=
  build_iff_formed.mp targetBuilt

private theorem sourceAccepted : verify sourceTel (redex (.var 0)) (reduct (.var 0))
    (result (.var 0)) = true := rfl

example : verify targetTel (redex (.var 1)) (reduct (.var 1)) (result (.var 1)) = true :=
  verify_subst sourceBuilt targetBuilt (Admissible.one replacementTyped) sourceAccepted

-- The target result annotation is exact, including the substituted index.
-- The alternative below is itself an accepted type in the target context.
example : verify targetTel (result .unit) (result .unit) (.univ 0) = true := rfl
example : verify targetTel (redex (.var 1)) (reduct (.var 1)) (result .unit) = false := rfl

-- Changing the older slot's mode blocks reading that point under flat.
private def inaccessibleTel : Telescope :=
  [(.id, proofAnnotation), (.id, .unitType)]

example : verify inaccessibleTel (.var 1) (.var 1) .unitType = true := rfl
example : verify inaccessibleTel (redex (.var 1)) (reduct (.var 1))
    (result (.var 1)) = false := rfl

-- Formation checks the annotation under the mode of the new binder.
-- The previous proof annotation loses access to an ordinary c here.
example : build [(.flat, proofAnnotation), (.id, .unitType)] = none := rfl
example : Telescope.Formed [(.id, proofAnnotation), (.id, .unitType)]
    (extend (extend empty .id .unitType) .id proofAnnotation) :=
  build_iff_formed.mp rfl

-- The ordinary second projection retains a dependent result annotation.
-- Its stored second component is typed, but the two fibers differ exactly.
private def dependentFamily := Tm.identity .unitType (.var 1) (.var 0)
private def stored := Tm.refl .unitType (.var 0)
private def storedType := Tm.identity .unitType (.var 0) (.var 0)
private def dependentPair := Tm.pair .id .unitType dependentFamily (.var 0) stored
private def projectedType := Tm.identity .unitType (.var 0) (.fst dependentPair)

example : step (.snd dependentPair) = none := rfl
example : verify pointTel (.snd dependentPair) (.snd dependentPair) projectedType = true := rfl
example : verify pointTel stored stored storedType = true := rfl
example : verify pointTel (.snd dependentPair) stored projectedType = false := rfl
example : verify pointTel (.snd dependentPair) stored storedType = false := rfl

-- When both instantiations give the same fiber, the second projection
-- computes even though that fiber still depends on the earlier point.
private def constantFamily := Tm.identity .unitType (.var 1) (.var 1)
private def constantPair := Tm.pair .id .unitType constantFamily .unit stored

example : step (.snd constantPair) = some stored := rfl
example : verify pointTel (.snd constantPair) stored storedType = true := rfl

-- Each mode supports formation of this pair. Projection of either field
-- is supported only for the identity binder.
private def product (m : Mode) := Tm.pair m .unitType .unitType .unit .unit

example (m : Mode) : verify [] (product m) (product m) (.sigma m .unitType .unitType) = true := by
  cases m <;> rfl

example : verify [] (.fst (product .id)) .unit .unitType = true := rfl
example : verify [] (.snd (product .id)) .unit .unitType = true := rfl
example (m : Mode) (nonidentity : m ≠ .id) :
    verify [] (.fst (product m)) .unit .unitType = false ∧
    verify [] (.snd (product m)) .unit .unitType = false := by
  cases m <;> first | contradiction | exact ⟨rfl, rfl⟩

end RzkCore.Modal.ComparisonExamples
