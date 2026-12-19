import RzkCore.C1.Levels

/-!
# A sufficient test for symbolic universe inequalities

These are constraints on external natural number parameters. They do not
convert two C1 types or insert a lift. Failure to discharge an obligation
is inconclusive. The checker does not search for a satisfying valuation.
-/

namespace RzkSource.C1.Instance.Schema

open RzkCore

def Satisfies (bounds : List LevelConstraint) (ρ : Nat → Nat) : Prop :=
  ∀ c ∈ bounds, c.holds ρ

private def direct (bounds : List LevelConstraint) (x y : Level) : Bool :=
  decide (x = y ∨ x = .zero ∨ .le x y ∈ bounds ∨ .eq x y ∈ bounds ∨ .eq y x ∈ bounds)

/-- Decompose upper maxima and successors. Matching lower constructors
can be compared componentwise. Keep the exact input expressions. -/
def below (bounds : List LevelConstraint) (x y : Level) : Bool :=
  direct bounds x y || match y with
    | .succ b =>
      below bounds x b || match x with
        | .succ a => below bounds a b
        | _ => false
    | .max b d =>
      below bounds x b || below bounds x d || match x with
        | .max a c => below bounds a b && below bounds c d
        | _ => false
    | _ => false
termination_by structural y

def discharges (bounds : List LevelConstraint) : LevelConstraint → Bool
  | .le a b => below bounds a b
  | .eq a b => below bounds a b && below bounds b a

variable {bounds : List LevelConstraint} {ρ : Nat → Nat} {x y : Level}

private theorem direct_sound (h : Satisfies bounds ρ) (ok : direct bounds x y = true) :
    x.eval ρ ≤ y.eval ρ := by
  unfold direct at ok
  rcases of_decide_eq_true ok with rfl | rfl | le | eq | rev
  · exact Nat.le_refl _
  · exact Nat.zero_le _
  · exact h _ le
  · exact Nat.le_of_eq (h _ eq)
  · exact Nat.le_of_eq (Eq.symm (h _ rev))

theorem below_sound (h : Satisfies bounds ρ) (ok : below bounds x y = true) :
    x.eval ρ ≤ y.eval ρ := by
  induction y generalizing x with
  | zero | var =>
    simp only [below, Bool.or_false] at ok
    exact direct_sound h ok
  | succ y ih =>
    simp only [below, Bool.or_eq_true] at ok
    rcases ok with d | step
    · exact direct_sound h d
    rcases step with weak | both
    · exact Nat.le_succ_of_le (ih weak)
    cases x <;> try contradiction
    exact Nat.succ_le_succ (ih both)
  | max y z left right =>
    simp only [below, Bool.or_eq_true] at ok
    rcases ok with d | step
    · exact direct_sound h d
    rcases step with either | both
    · rcases either with l | r
      · exact Nat.le_trans (left l) (Nat.le_max_left _ _)
      · exact Nat.le_trans (right r) (Nat.le_max_right _ _)
    cases x <;> try contradiction
    rw [Bool.and_eq_true] at both
    obtain ⟨l, r⟩ := both
    exact Nat.max_le.mpr ⟨Nat.le_trans (left l) (Nat.le_max_left _ _),
      Nat.le_trans (right r) (Nat.le_max_right _ _)⟩

theorem discharges_sound {c : LevelConstraint} (h : Satisfies bounds ρ)
    (ok : discharges bounds c = true) : c.holds ρ := by
  cases c with
  | le => exact below_sound h ok
  | eq =>
    rw [discharges, Bool.and_eq_true] at ok
    obtain ⟨l, r⟩ := ok
    exact Nat.le_antisymm (below_sound h l) (below_sound h r)

end RzkSource.C1.Instance.Schema
