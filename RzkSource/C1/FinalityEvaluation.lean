import RzkSource.C1.FinalityApplication
import RzkSource.C1.FinalityBeta

/-!
# Evaluate the actual component at a free coordinate

The ordinary applications of the components map remain on the left.
To use their equality inside directed evaluation, apply the same
ordinary function λ z. z @ i to the two sections. Its two ordinary β
equations give evaluation congruence here with no new kernel rule.
-/

namespace RzkSource.C1.FinalityEvaluation

open RzkCore.C1 RzkCore.C1.Judgment
open FinalityComponents (arrow cod b f tuple withArgument body)
open FinalityBeta (interval atArg label inside redex right)

/-- Weaken the unreduced (s h) a by the standing shape i. -/
def sectionAt (u v : Nat) : Term 1 6 :=
  (FinalityApplication.second u v).subst (Substitution.weakenShapes (root 0 6) 1)

def point (u v : Nat) : Term 1 6 :=
  .eval (label u v) (sectionAt u v) tuple

def family (u v : Nat) : Term 1 5 :=
  .lam (arrow u v 1 3) (point u v)

private theorem sections (u v : Nat) :
    CheckedTermEq (atArg u v) (sectionAt u v)
      (.abs (label u v) (inside u v)) (.extension (label u v)) := by
  let q := (FinalityApplication.checked u v).componentAt
  have p : TypedMap (withArgument u v) (atArg u v)
      (Substitution.weakenShapes (root 0 6) 1) :=
    TypedMap.onShapes q.valid (ShapeTuple.weaken 0 1)
      (atArg u v).guard (fun _ _ _ => rfl)
  exact q.subst p

-- The extra ordinary variable z occupies slot 6. The argument a stays in 5.
private abbrev extended (u v : Nat) : Label 1 7 1 v :=
  PlainHom.label (cod v 1 5)
    (.app (arrow u v 1 5) (f 1 3) (.var (5 : Fin 7))) (b 1 4)

private abbrev observe (u v : Nat) : Term 1 7 :=
  .eval (extended u v) (.var (6 : Fin 7)) tuple

/-- Before directed β, both evaluations use the same label and tuple. -/
theorem compareAt (u v : Nat) :
    CheckedTermEq (atArg u v) (point u v) (redex u v) (cod v 1 4) := by
  have q := sections u v
  have e := q.derives
  have h := e.typings.1.formation
  have x : HasType ((atArg u v).snoc (.extension (label u v)))
      (.var (6 : Fin 7)) (.extension (extended u v)) :=
    (q.valid.snoc h).variable 6
  have t : HasType ((atArg u v).snoc (.extension (label u v)))
      (observe u v) (cod v 1 5) :=
    x.evaluate (tuple := tuple) (q.valid.snoc h) (fun _ _ _ => rfl)
  have fn := HasType.lam (.pi h t.formation) t
  have a := TermEq.computeLam fn t q.valid e.typings.1
  have z := TermEq.computeLam fn t q.valid e.typings.2
  have eq := TermEq.applyCongr q.valid (.refl fn) e
  have start := TermEq.symm a.typings.2 a.typings.1 a
  have mid := TermEq.trans start.typings.1 eq.typings.2 start eq
  exact ⟨q.valid, .trans mid.typings.1 z.typings.2 mid z⟩

/-- ((s h) a) @ i ≡ (h @ i) a at El B. -/
theorem pointChecked (u v : Nat) :
    CheckedTermEq (atArg u v) (point u v) (body u v) (cod v 1 4) := by
  have e := compareAt u v
  have d := (FinalityBeta.pointChecked u v).derives
  exact ⟨e.valid, .trans e.derives.typings.1 d.typings.2 e.derives d⟩

/-- Abstract over a with i still free. The right side is the body of θ(L)(h). -/
theorem checked (u v : Nat) :
    CheckedTermEq (interval u v) (family u v) (right u v) (.pi (arrow u v 1 3)) := by
  have e := FinalityBeta.checked u v
  have d := TermEq.abstractCongr e.derives.typings.1.formation (compareAt u v).derives
  exact ⟨e.valid, .trans d.typings.1 e.derives.typings.2 d e.derives⟩

end RzkSource.C1.FinalityEvaluation
