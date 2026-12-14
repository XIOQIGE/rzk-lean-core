import RzkBridge.DirectTerms
import RzkBridge.IntervalObstruction

open CategoryTheory RzkCore Semantics RzkBridge
open LeanFormalizations.CompleteSegalSpaces
open RzkBridge.Direct RzkBridge.Direct.Formation RzkBridge.Direct.Substitution
open RzkBridge.Direct.Terms RzkBridge.IntervalObstruction

noncomputable section

variable {μ : Cardinal.{0}} (K : OrdinalHierarchy μ 3) (hμ : μ.IsInaccessible)

private def base : CubeCtx → TopeCtx → BisimplicialSet.{0} := fun _ _ => HorizontalEnds.H
private abbrev one : Level := .succ .zero
private abbrev low : Level := .max .zero .zero
private def family := Expr.pi (.var 0) (.var 1)
private def poly := Expr.lam U (.lam (.var 0) (.var 0))
private def specialized := Expr.app poly A
private def applied := Expr.app specialized x
private def pair := Expr.pair applied y
private def hints : Hints := fun _ e =>
  if e = specialized then some (U, family) else some (A, .var 3)

local notation "Formed" => Form (L := L) K
local notation "Typed" => Typing (L := L) K hints Γ.cubes
local notation "I" => Terms.model (L := L) K hμ hints base

private theorem univ_form (Δ : TyCtx) : Formed Δ U one :=
  .basic ((PrincipalLevel.univ .zero).universeType ⟨trivial, by decide⟩)

private theorem code {Δ : TyCtx} (i : ℕ) (e : Δ[i]? = some (.id, U)) :
    Formed Δ (.var i) .zero :=
  .basic ((PrincipalLevel.var e).universeType zero)

private theorem tel : Telescope (L := L) K Γ.types :=
  .extend (.extend (.extend .nil (univ_form K [])) (code K 0 rfl)) (code K 1 rfl)

private theorem typed_x : Typed Γ.types x A := .var (A := .var 0) (i := 1) rfl
private theorem typed_y : Typed Γ.types y A := .var (A := .var 1) (i := 0) rfl

private theorem applied_typing (hi : (K.size 0).IsInaccessible) :
    Typed Γ.types applied A := by
  have fam : Formed ((.id, U) :: Γ.types) family low :=
    .pi (code K 0 rfl) (code K 1 rfl) ⟨⟨trivial, trivial⟩, by decide⟩ hi
  have d : Typed Γ.types poly (.pi U family) :=
    .lam (univ_form K _) fam (.lam (code K 0 rfl) (code K 1 rfl)
      (.var (A := .var 0) (i := 0) rfl))
  have a : Typed Γ.types A U := .var (A := U) (i := 2) rfl
  have adm : Admissible Γ.types U A := by
    intro l e
    cases e
    exact ⟨2, rfl, rfl⟩
  have f : Typed Γ.types specialized (.pi A (.var 3)) :=
    .app (univ_form K _) fam d a adm (by simp [hints, specialized, A])
  exact .app (code K 2 rfl) (code K 3 rfl) f (typed_x K)
    (by intro l e; cases e) (by simp [hints, specialized, poly, A])

private theorem pair_typing (hi : (K.size 0).IsInaccessible) :
    Typed Γ.types pair (.sigma A (.var 3)) :=
  .pair (code K 2 rfl) (code K 3 rfl) (applied_typing K hi) (typed_y K)
    (by intro l e; cases e) (by simp [hints, specialized, A])

example (hi : (K.size 0).IsInaccessible) :
    Derivable L (.hasType Γ applied A) ∧ (I).Valid (.hasType Γ applied A) :=
  (applied_typing K hi).sound (tel K) rfl

example (hi : (K.size 0).IsInaccessible) :
    Derivable L (.hasType Γ (.fst pair) A) ∧ (I).Valid (.hasType Γ (.fst pair) A) :=
  (Typing.fst (code K 2 rfl) (code K 3 rfl) (pair_typing K hi)
    (by simp [hints, specialized, A])).sound (tel K) rfl

example (hi : (K.size 0).IsInaccessible) :
    Derivable L (.hasType Γ (.snd pair) A) ∧ (I).Valid (.hasType Γ (.snd pair) A) :=
  (Typing.snd (code K 2 rfl) (code K 3 rfl) (pair_typing K hi)
    (by intro l e; cases e) (by simp [hints, specialized, A])).sound (tel K) rfl


-- The context extension preserves all three variables, at every test.
example (hi : (K.size 0).IsInaccessible) {D : BisimplicialSet.{0}} (g : D ⟶ HorizontalEnds.H) :
    ∃ (G F : Tel μ) (σ : F.1 ⟶ G.1) (z : Entry μ G.1),
      telescope (L := L) K hμ HorizontalEnds.H Γ.types = some G ∧
      telescope (L := L) K hμ D Γ.types = some F ∧
      Computes (L := L) K hμ hints Γ.types G pair (.sigma A (.var 3)) z ∧
      Computes (L := L) K hμ hints Γ.types F pair (.sigma A (.var 3)) (pull σ z) := by
  obtain ⟨G, F, σ, _, _, e, e', _, _, _, z, a, b⟩ :=
    (pair_typing K hi).tests (hμ := hμ) (tel K) g
  exact ⟨G, F, σ, z, e, e', a, b⟩

-- Keep the raw application and replace just the domain hint by a missing slot.
private def wrong : Hints := fun Δ e =>
  if e = applied then some (.var 3, .var 3) else hints Δ e

example : ¬ (Terms.model (L := L) K hμ wrong base).Valid (.hasType Γ applied A) := by
  rintro ⟨G, _, X, _, v, den⟩
  have bad : binder (L := L) K hμ wrong Γ.types G applied = none := by
    have m : evaluate (L := L) K hμ Γ.types G (.var 3) = none := rfl
    simp only [binder, wrong, ↓reduceIte, Option.bind_some, m, Option.bind_none]
  have err : run (L := L) K hμ wrong Γ.types G applied = none := by
    unfold applied at *
    simp only [run, bad, Option.bind_eq_bind, Option.bind_none]
  change (match run (L := L) K hμ wrong Γ.types G applied with
    | some z => check X z
    | none => (Formation.model (L := L) K hμ base).interpOtherTerm Γ G X applied) = some v at den
  rw [err] at den
  cases den

end
