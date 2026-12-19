import RzkCore.UniverseBounds
import RzkCore.C1.Footprint

/-!
# Simultaneous level assignments and the height of one C1 replay

Hub #2180, L0.1 (#1101), and the occurrence report of #1668. Level
parameters are external to C1 scopes. An image is inserted once, so its
variables still refer to the caller. This file neither searches for an
assignment nor asserts model compatibility at the resulting height.
-/

namespace RzkCore

/-- Simultaneous substitution, without following variables in the images. -/
def Level.replace (σ : Nat → Level) : Level → Level
  | .zero => .zero
  | .var i => σ i
  | .succ a => .succ (a.replace σ)
  | .max a b => .max (a.replace σ) (b.replace σ)

theorem Level.eval_replace (ρ : Nat → Nat) (σ : Nat → Level) (l : Level) :
    (l.replace σ).eval ρ = l.eval (fun i => (σ i).eval ρ) := by
  induction l <;> simp_all [replace, eval]

theorem Level.replace_comp (σ τ : Nat → Level) (l : Level) :
    (l.replace σ).replace τ = l.replace (fun i => (σ i).replace τ) := by
  induction l <;> simp_all [replace]

theorem Level.WellScoped.replace {a b : Nat} {l : Level} (h : l.WellScoped a)
    {σ : Nat → Level} (images : ∀ i, i < a → (σ i).WellScoped b) :
    (l.replace σ).WellScoped b := by
  induction l <;> simp only [Level.replace, WellScoped] at * <;> grind

/-- Values outside the supplied telescope are immaterial for scoped expressions. -/
theorem Level.WellScoped.eval_congr {a : Nat} {l : Level} (h : l.WellScoped a)
    {ρ τ : Nat → Nat} (agree : ∀ i, i < a → ρ i = τ i) : l.eval ρ = l.eval τ := by
  induction l <;> simp only [Level.eval, WellScoped] at * <;> grind

def LevelConstraint.replace (σ : Nat → Level) : LevelConstraint → LevelConstraint
  | .le l k => .le (l.replace σ) (k.replace σ)
  | .eq l k => .eq (l.replace σ) (k.replace σ)

theorem LevelConstraint.holds_replace (ρ : Nat → Nat) (σ : Nat → Level) (c : LevelConstraint) :
    (c.replace σ).holds ρ ↔ c.holds (fun i => (σ i).eval ρ) := by
  cases c <;> simp [replace, holds, Level.eval_replace]

namespace C1.Levels

/-- These extensions are used only after exact arity and scope checks. -/
def valuation (values : List Nat) (i : Nat) : Nat := values[i]?.getD 0

def images (args : List Level) (i : Nat) : Level := args[i]?.getD .zero

theorem eval_images (ρ : Nat → Nat) (args : List Level) (i : Nat) :
    (images args i).eval ρ = valuation (args.map (Level.eval ρ)) i := by
  simp only [images, valuation, List.getElem?_map]
  cases args[i]? <;> rfl

theorem eval_apply (ρ : Nat → Nat) (args : List Level) (l : Level) :
    (l.replace (images args)).eval ρ = l.eval (valuation (args.map (Level.eval ρ))) := by
  rw [Level.eval_replace]
  exact congrArg (fun f => l.eval f) (funext (eval_images ρ args))

theorem holds_apply (ρ : Nat → Nat) (args : List Level) (c : LevelConstraint) :
    (c.replace (images args)).holds ρ ↔ c.holds (valuation (args.map (Level.eval ρ))) := by
  cases c <;> simp [LevelConstraint.replace, LevelConstraint.holds, eval_apply]

/-- Strict height for the entire written proof. The localization reserve
may equal the maximum proof level, which is insufficient as a strict bound. -/
def requiredHeight (r : Footprint.Report) : Nat :=
  max r.targetLevel r.proofLevel + 1

def Fits (r : Footprint.Report) (height : Nat) : Prop :=
  (∀ l ∈ r.targetLevels, l < height) ∧ (∀ l ∈ r.proofLevels, l < height)

theorem fits_of_height {r : Footprint.Report} {height : Nat}
    (h : requiredHeight r ≤ height) : Fits r height := by
  have lt : max r.targetLevel r.proofLevel < height := h
  exact ⟨fun _ hl => Nat.lt_of_le_of_lt
           (Nat.le_trans (r.le_targetLevel hl) (Nat.le_max_left _ _)) lt,
         fun _ hl => Nat.lt_of_le_of_lt
           (Nat.le_trans (r.le_proofLevel hl) (Nat.le_max_right _ _)) lt⟩

end C1.Levels
end RzkCore
