import RzkSource.Correspondence
import RzkSource.Project

/-!
# The two applications in a G0.1 project

The body retains the actual earlier function and both arguments. The
second domain is obtained after substituting the first argument.
-/

namespace RzkSource.Project
open RzkCore RzkCore.FullVerify Synthesis Ordinary

inductive Call (earlier : Judgment) (Γ : List Expr) : Expr → Expr → List Level → Prop where
  | apply {f A B C D x y} :
      earlier = .hasType ⟨[], [], []⟩ f (.pi A B) →
      Body Γ x A [] →
      B.substTerm [] (.single x) = .pi C D →
      Body Γ y C [] →
      Call earlier Γ (.app (.app f x) y) (D.substTerm [] (.single y)) []

private theorem argument {s pos t p L prior Δ T} (gen : termAtom s pos t = .ok p)
    (valid : Replays L prior Δ t T p) : Body s.types t T [] := by
  apply body_ok (pos := pos) (a := ⟨p, []⟩) _ valid
  have notPair : ∀ a b, t ≠ .sigma a b := by intro a b e; subst t; cases gen
  unfold bodyTerm
  split
  · exact (notPair _ _ rfl).elim
  · rw [gen]; rfl

private theorem app_replay {L prior Δ t T A B f x p q}
    (ok : Replays L prior Δ t T (core (.app A B f x) [p, q])) :
    t = .app f x ∧ T = B.substTerm Δ.cubes (.single x) ∧
      Replays L prior Δ f (.pi A B) p ∧ Replays L prior Δ x A q := by
  obtain ⟨_, plan, eq⟩ := goal_ok ok
  rw [Verify.compile] at plan
  cases plan
  cases eq
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    unfold Replays at * <;>
    simp only [core, Proof.node, List.foldr, replay, Rule.references, Rule.planAt, Verify.compile,
      FullVerify.comparison, FullVerify.convert, Judgment.context, Bool.false_or, ↓reduceDIte,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some] at ok <;>
    apply Decidable.byContradiction <;>
    intro bad <;>
    simp [premises, Option.not_isSome_iff_eq_none.mp bad] at ok

theorem call_ok {dep : DeclarationInstance} (closed : dep.instanceData.judgment.context = ⟨[], [], []⟩)
    {s pos t ev L prior Δ T} (gen : applyEarlier dep s pos t = .ok ev)
    (valid : Replays L prior Δ t T ev.proof) (cubes : Δ.cubes = []) :
    Call dep.instanceData.judgment s.types t T ev.levels := by
  unfold applyEarlier at gen
  split at gen <;> try contradiction
  next eq =>
    rw [eq] at closed
    split at gen <;> try contradiction
    obtain ⟨_, one, rest⟩ := bind_ok gen
    dsimp only at rest
    split at rest <;> try contradiction
    next family =>
      obtain ⟨_, two, done⟩ := bind_ok rest
      cases done
      obtain ⟨raw, result, first, second⟩ := app_replay valid
      obtain ⟨_, _, _, arg⟩ := app_replay first
      rw [raw, result, cubes]
      exact .apply (by rw [eq]; cases closed; rfl) (argument one arg) family (argument two second)

end RzkSource.Project
