import RzkBridge.LowerCoherence
import RzkCore.ClosureInventory
import Semantics.HistoryHeight

/-!
# Finite ordinal classifiers at the levels of an audited closure

Keep the ambient cardinal of the taller stack. The measured prefix supplies
indices for level checks. The recorded prefix also preserves declaration
identities and the hypotheses of the checked derivations.
-/

open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open RzkCore RzkCore.FullVerify RzkCore.FullVerify.ClosureInventory

namespace RzkBridge.ReplayHeight

universe u

structure Closure where
  allowed : List ExternalAssumption
  inputs : List (DeclarationSubmission Certificate)
  rows : List Row
  root : Row
  success : audit allowed inputs = some rows
  rootMem : root ∈ rows

namespace Closure

variable (s : Closure) {r : Row} {l : Level}

abbrev measured := height s.rows s.root
abbrev recorded := HistoryHeight.recorded (s.rows.map Row.entry) s.root.entry
abbrev selectedRows := selected s.rows s.root

theorem measured_le : s.measured ≤ s.recorded :=
  height_le_recorded s.success s.rootMem

theorem original_height : s.recorded = s.root.entry.key.height :=
  HistoryHeight.recorded_eq (exact_run s.success).1 (List.mem_map_of_mem s.rootMem)

theorem selected_entry (hr : r ∈ s.selectedRows) :
    r.entry ∈ HistoryHeight.selected (s.rows.map Row.entry) s.root.entry := by
  rw [← selected_entries]
  exact List.mem_map_of_mem hr

/-- At the original assignment the entire row passes the executable level
and constraint checks. The arity on the signature is the actual arity. -/
theorem bounds (hr : r ∈ s.selectedRows) :
    r.entry.declaration.instanceData.values.length = r.entry.declaration.signature.arity ∧
    checkUniverseBounds r.entry.declaration.signature.arity
      r.entry.declaration.instanceData.limits.valuation r.entry.declaration.signature.constraints
      s.measured r.levels = true := by
  have h := HistoryHeight.levels_admissible (exact_run s.success).1
    (List.mem_map_of_mem s.rootMem) (s.selected_entry hr)
    (submitted_le_height s.success s.rootMem)
  have arity : r.entry.declaration.instanceData.limits.arity =
      r.entry.declaration.signature.arity := h.1
  refine ⟨h.1, checkUniverseBounds_iff.mpr ⟨h.2.1, ?_, height_le_iff.mp le_rfl r hr⟩⟩
  intro level hl
  rw [← arity]
  exact (UniverseLimits.checkLevel_sound (List.all_eq_true.mp
    ((height_checks_iff s.success s.rootMem).mp (le_refl s.measured) r hr) level hl)).1

def index (hr : r ∈ s.selectedRows) (hl : l ∈ r.levels) : Fin s.measured :=
  ⟨l.eval r.entry.declaration.instanceData.limits.valuation,
    height_le_iff.mp le_rfl r hr l hl⟩

def predecessor (hr : r ∈ s.selectedRows) (hl : Level.succ l ∈ r.levels) : Fin s.measured :=
  ⟨l.eval r.entry.declaration.instanceData.limits.valuation,
    ((height_le_iff.mp le_rfl r hr).formation hl).1⟩

theorem predecessor_lt (hr : r ∈ s.selectedRows) (hl : Level.succ l ∈ r.levels) :
    s.predecessor hr hl < s.index hr hl := Nat.lt_succ_self _

/-- This construction needs the finite classifier size gaps alone. It
does not supply dependent-product closure at those cardinals. -/
noncomputable def standard : OrdinalHierarchy (OrdinalHierarchy.bound.{u} s.recorded) s.recorded :=
  OrdinalHierarchy.standard s.recorded

variable {μ : Cardinal.{u}} {n : ℕ} (H : OrdinalHierarchy μ n) (h : s.recorded ≤ n)

def stack := H.prefix (s.measured_le.trans h)

/-- At every consulted index, including the last, the selected generic
display has a fibrant base and classifies by a pullback. -/
theorem classifier (hr : r ∈ s.selectedRows) (hl : l ∈ r.levels) :
    let κ := (s.stack H h).size (s.index hr hl)
    IsReedyFibrant (ordinalCodes κ μ) ∧
    ∀ {B : BisimplicialSet.{u}} (A : SmallReedyDisplay B κ),
      ∃ (f : B ⟶ ordinalCodes κ μ) (a : A.total ⟶ (ordinalGeneric κ μ).total),
        IsPullback a A.proj (ordinalGeneric κ μ).proj f :=
  (s.stack H h).classifier (s.index hr hl)

variable {B D : BisimplicialSet.{u}} {k : Fin n}

/-- Substitute the actual lower-universe name from the measured prefix,
then lift into the taller stack. This gives the direct name as a section,
before applying the decoder. -/
theorem lift_subst_lower (hr : r ∈ s.selectedRows) (hl : Level.succ l ∈ r.levels)
    (up : (s.index hr hl).castLE (s.measured_le.trans h) ≤ k) (g : D ⟶ B) :
    H.lift up ((s.stack H h).subst (i := s.index hr hl) g
      ((s.stack H h).lower (s.predecessor_lt hr hl) B)) =
    H.lower (i := (s.predecessor hr hl).castLE (s.measured_le.trans h))
      (lt_of_lt_of_le (s.predecessor_lt hr hl) up) D := by
  rw [(s.stack H h).subst_lower]
  exact H.lift_lower (i := (s.predecessor hr hl).castLE (s.measured_le.trans h))
    (s.predecessor_lt hr hl) up D

theorem decode_subst_lower (hr : r ∈ s.selectedRows) (hl : Level.succ l ∈ r.levels)
    (up : (s.index hr hl).castLE (s.measured_le.trans h) ≤ k) (g : D ⟶ B) :
    H.decode k (H.lift up ((s.stack H h).subst (i := s.index hr hl) g
      ((s.stack H h).lower (s.predecessor_lt hr hl) B))) =
      (H.family ((s.predecessor hr hl).castLE (s.measured_le.trans h))).U D := by
  rw [s.lift_subst_lower H h hr hl up, H.decode_lower]

/-- Compatibility includes the choice of comprehension. The dependent
pair keeps the type of the decoder tied to that same choice. -/
def Compatible (M : Semantics.CCTTWithShapes.{u+1,u,u})
    (e : M.toSplitComprehensionCat = ordinalSplit μ)
    {limits : UniverseLimits} (I : Semantics.PartialInterpretation M limits)
    (T : OrdinalHierarchy μ limits.height) : Prop :=
  (⟨I.comprehension, I.universes⟩ : Σ P, Semantics.DecodedUniverses M P limits.height) =
    ⟨e.symm ▸ ordinalComprehension μ, T.decoded M e⟩

/-- A single compatible taller interpretation restricts to the actual
recorded ordinal prefix. Compare validity only on checked judgments,
with the same external support. This does not assert validity itself. -/
theorem comparison (M : Semantics.CCTTWithShapes.{u+1,u,u})
    (e : M.toSplitComprehensionCat = ordinalSplit μ)
    (I : Semantics.PartialInterpretation M
      {s.root.entry.declaration.instanceData.limits with height := n})
    (compatible : Compatible M e I H)
    (external : ∀ a ∈ s.allowed, Derivable (atKey a.use.key) a.use.expected) :
    Compatible M e (I.prefix h) (H.prefix h) ∧
    ∀ r ∈ s.selectedRows, (I.prefix h).Valid r.entry.declaration.instanceData.judgment ↔
      I.Valid r.entry.declaration.instanceData.judgment := by
  constructor
  · unfold Compatible
    rw [H.decoded_prefix h]
    exact congrArg (fun p : (Σ P, Semantics.DecodedUniverses M P n) =>
      (⟨p.1, p.2.prefix h⟩ : Σ P, Semantics.DecodedUniverses M P s.recorded)) compatible
  · intro r hr
    exact Semantics.PartialInterpretation.valid_selected_iff (exact_run s.success).1
      (List.mem_map_of_mem s.rootMem) external h (s.selected_entry hr) I

end Closure

/-- Every valuation admits a finite height for this universe formation. -/
theorem successor_height (ρ : ℕ → ℕ) :
    requiredUniverseHeight ρ [.var 0, .succ (.var 0)] = ρ 0 + 2 := by
  change max (ρ 0 + 1) (max (ρ 0 + 2) 0) = ρ 0 + 2
  rw [Nat.max_eq_left (Nat.zero_le _), Nat.max_eq_right (Nat.le_succ _)]

/-- Even with a single scoped parameter and no constraints there is no
finite height sufficient for this formation at every valuation. -/
theorem no_uniform_successor :
    ¬ ∃ n, ∀ ρ : ℕ → ℕ, LevelsFit ρ n [.var 0, .succ (.var 0)] := by
  rintro ⟨n, fit⟩
  have h := requiredUniverseHeight_le_iff.mpr (fit (fun _ => n))
  rw [successor_height] at h
  exact Nat.not_succ_le_self n (Nat.le_trans (Nat.le_succ _) h)

theorem strict_cycle (ρ : ℕ → ℕ) (n : ℕ) :
    checkUniverseBounds 1 ρ [.le (.succ (.var 0)) (.var 0)] n [] = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.not_succ_le_self _ ((checkUniverseBounds_iff.mp ok).1
    (.le (.succ (.var 0)) (.var 0)) (by simp)).2

end RzkBridge.ReplayHeight
