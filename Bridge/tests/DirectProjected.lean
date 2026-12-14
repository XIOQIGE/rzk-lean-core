import RzkBridge.DirectProjected
import RzkBridge.IntervalObstruction

open CategoryTheory RzkCore RzkBridge
open Semantics hiding BisimplicialSet
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Terms RzkBridge.IntervalObstruction

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)
    (atlas : Horizontal.Atlas μ)

private def base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
private abbrev one : Level := .succ .zero
local notation "Formed" => Form (L := L) K

private theorem univ_form (Δ : TyCtx) : Formed Δ U one :=
  .basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)

private theorem code {Δ : TyCtx} (i : ℕ) (e : Δ[i]? = some (.id, U)) :
    Formed Δ (.var i) .zero :=
  .basic ((PrincipalLevel.var e).universeType zero)

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil (univ_form K [])) (code K 0 rfl)) (code K 1 rfl)

private def pointed := Expr.pair A x
private def codes : Hints := fun _ _ => some (U, .var 0)
private theorem member : Typing (L := L) K codes Γ.cubes Γ.types A U :=
  .var (A := U) (i := 2) rfl

private theorem admissible : Admissible Γ.types U A := by
  intro l e
  cases e
  exact ⟨2, rfl, rfl⟩

private theorem pointed_typed : Typing (L := L) K codes Γ.cubes Γ.types pointed
    (.sigma U (.var 0)) :=
  .pair (univ_form K _) (code K 0 rfl) (member K)
    (.var (A := .var 0) (i := 1) rfl) admissible rfl

local notation "J" => Projected.model (L := L) K hμ codes atlas base

-- The original first projection is the raw result type.
example :
    let j := Judgment.hasType Γ (.snd pointed) (.fst pointed)
    Derivable L j ∧ (J).Valid j :=
  Projected.snd (tel K) rfl zero (pointed_typed K) rfl rfl

example :
    let j := Judgment.termEq Γ (.snd pointed) x (.fst pointed)
    Derivable L j ∧ (J).Valid j :=
  Projected.sndBeta (tel K) rfl zero (univ_form K _) (member K)
    (.var (A := .var 0) (i := 1) rfl) rfl rfl rfl rfl rfl

example :
    let j := Judgment.isType Γ (.fst pointed) .zero
    Derivable L j ∧ (J).Valid j :=
  (Projected.formation (atlas := atlas) (hμ := hμ) (base := base) (ctx := Γ) (tel K) rfl zero
    (.fst (univ_form K _) (code K 0 rfl) (pointed_typed K) rfl)
    (B := .var 0) rfl).2.1

example {D : BisimplicialSet.{0}} (g : D ⟶ HorizontalEnds.H) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (z : Entry μ G.1),
      (J).interpCtx Γ = some G ∧
      (J).interpType Γ G (.fst pointed) = some z.1 ∧
      run (L := L) K hμ codes Γ.types G (.snd pointed) = some z ∧
      Projected.read (L := L) K hμ codes Γ.types F (.fst pointed) = some (pull σ z).1 ∧
      run (L := L) K hμ codes Γ.types F (.snd pointed) = some (pull σ z) := by
  obtain ⟨G, F, σ, _, _, e, _, _, _, _, z, a, b, a', b'⟩ :=
    Projected.tests (hμ := hμ) (tel K) zero (univ_form K _) (pointed_typed K) rfl rfl g
  exact ⟨G, F, σ, z, e, a, b, a', b'⟩

private def missing : Hints := fun Δ a =>
  match a with
  | .fst _ => none
  | _ => codes Δ a

-- Same raw derivation, but the first projection has no classifier hint.
example : Derivable L (.hasType Γ (.snd pointed) (.fst pointed)) ∧
    ¬ (Projected.model (L := L) K hμ missing atlas base).Valid
      (.hasType Γ (.snd pointed) (.fst pointed)) := by
  refine ⟨.sigmaSnd ((pointed_typed K).erase ctx rfl rfl), ?_⟩
  rintro ⟨G, _, X, t, _⟩
  change none = some X at t
  cases t

end
