import RzkBridge.DirectSubstitution
import RzkBridge.DirectApplication

open CategoryTheory Semantics RzkCore RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Substitution
open RzkBridge.Direct.PointedSyntax (L one zero allowed)

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3)
private abbrev base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => pointContext

-- Given A : U₁ and x : A, replace A by U₀ and x by T from the target T : U₀.
private def Γ : Context := ⟨[], [], [(.id, .var 0), (.id, .univ one)]⟩
private def Δ : TyCtx := [(.id, .univ .zero)]
private def δ := Γ.retype Δ
private def t : TermSubst := Substitution.cons (.var 0) (.single (.univ .zero))

private theorem source : CheckedTelescope L Γ.types :=
  .cons (.cons .nil ((PrincipalLevel.univ one).universeType ⟨trivial, by decide⟩))
    ((PrincipalLevel.var (i := 0) rfl).universeType allowed)

private theorem target : CheckedTelescope L Δ :=
  .cons .nil ((PrincipalLevel.univ .zero).universeType allowed)

private theorem fits : Fits L Γ.types δ t := by
  intro i A e
  match i with
  | 0 =>
    change some (Modality.id, Expr.var 0) = some (.id, A) at e
    cases e
    exact .var (A := .univ .zero) (j := 0) rfl
  | 1 =>
    change some (Modality.id, Expr.univ one) = some (.id, A) at e
    cases e
    exact .lower allowed allowed (by decide)
  | i+2 => cases e

example : CheckedTermSubst L Γ Δ t := fits.checked source (.boundedContext rfl target)

example : Derivable L (.hasType δ (.var 0) (.univ .zero)) ∧
    (initial L K base).Valid (.hasType δ (.var 0) (.univ .zero)) := by
  obtain ⟨_, _, _, _, sub⟩ := fits.sound K base rfl source target
  exact sub (Initial.var (A := .var 0) (k := 0) rfl)

-- The same substitution also carries the higher classifier of the older slot.
example : (initial L K base).Valid (.hasType δ (.univ .zero) (.univ (.succ one))) := by
  obtain ⟨_, _, _, _, sub⟩ := fits.sound K base rfl source target
  exact (sub (.liftMember (l := one) (j := .succ one)
    (.var (A := .univ one) (k := 1) rfl) ⟨trivial, by decide⟩ (by decide))).2

example : ∃ (s : Assignment L K base Γ Δ t) (v : K.Code s.source.1 1),
    evalType L K Δ s.target (.univ .zero) = some (K.decode _ (K.subst s.map v)) := by
  obtain ⟨_, s, _, families, _⟩ := fits.sound K base rfl source target
  obtain ⟨_, a, _, _, ha⟩ := families
    ((PrincipalLevel.var (i := 1) rfl).universeType allowed)
  exact ⟨s, a, ha⟩

-- Keep the older image fixed. Sending x to U₀ would require U₀ : U₀.
example : ¬ Fits L Γ.types δ (Substitution.cons (.univ .zero) (.single (.univ .zero))) := by
  intro h
  have bad : Image L Δ (.univ .zero) (.univ .zero) := h (i := 0) (A := .var 0) rfl
  cases bad with
  | lower _ _ lt => exact (Nat.lt_irrefl _ lt)

-- Extend the target by a dependent declaration. The original x must now
-- reference variable 1. The composite uses the very same semantic map.
example (s : Assignment L K base Γ Δ t) (T : RealizedTable μ μ s.target.1) :
    Replaces (initial L K base) s.source (push s.target T)
      (fun i => (t i).substTerm Γ.cubes (fun j => .var (j+1)))
      (T.display.proj ≫ s.map) :=
  s.comp source fits ((Renames.drop s.target T).replaces rfl)

example (s : Assignment L K base Γ Δ t) (T : RealizedTable μ μ s.source.1) :
    Replaces (initial L K base) (push s.source T) (push s.target (T.reindex s.map))
      t.lift ((ordinalComprehension μ).square s.map T).map :=
  s.replaces.lift rfl T

-- A missing index cannot replace the argument of the dependent application.
open RzkBridge.PointedDomain
variable (hμ : μ.IsInaccessible)

local notation "F" => Direct.Pointed.telescope K hμ pointContext
local notation "M" => Direct.Pointed.model K hμ pointContext

example : Replaces M F F Expr.var (𝟙 (F).1) :=
  (Renames.refl F).replaces rfl

example : ¬ Replaces M F F (fun i => .var (i+1)) (𝟙 (F).1) := by
  intro bad
  have ready : (M).ContextReady PointedSyntax.Γ F :=
    (Application.selected hμ (X K hμ pointContext) (Y K hμ pointContext)
      (body K hμ pointContext)).ready
  have miss := bad.variable (i := 0) (c := top (X K hμ pointContext)) rfl ready []
  change (M).values.read (F).2 1 = some _ at miss
  have absent : (M).values.read (F).2 1 = none := rfl
  cases absent.symm.trans miss

end
