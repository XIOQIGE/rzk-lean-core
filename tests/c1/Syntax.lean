import RzkCore.C1.Syntax

namespace RzkCore.C1.SyntaxTests

-- Small scoped implementations of the two independent shape parameters.
private inductive Point (arity : Nat) where
  | zero | one
  | coord : Fin arity → Point arity

private inductive Face (arity : Nat) where
  | top
  | le : Point arity → Point arity → Face arity

private abbrev parentBase : Scope .flat := .root .flat 0
private abbrev parent : Scope .flat := .root .flat 1
private abbrev freshChild : Scope .directed := parent.freshChild .C
private abbrev child : Scope .directed := .locked parent .C (.directed 1) 2

-- A parent declaration for a boxed function of type Π x : D, P(x).
private def dependentFunction (base : Scope .flat) :
    Ty Point Face (base.freshChild .C) 0 :=
  .pi (.mk .marked (.family (.var (show Fin (base.freshChild .C).bind.terms from ⟨0, Nat.zero_lt_succ 0⟩))))

private def parentContext : Context Point Face parent :=
  .root .flat (.snoc .nil (.modal .C (dependentFunction parentBase)))

private def freshContext : Context Point Face freshChild :=
  .locked .C parentContext (.directed .top) .nil

private def childContext : Context Point Face child :=
  .locked .C parentContext (.directed .top)
    (.snoc (.snoc .nil .marked) (.family (.var ⟨0, by decide⟩)))

-- The function annotation uses only its own fresh binder, even under a local child suffix.
private def opened : Tm Point Face child :=
  .openBox .C (dependentFunction parent) (.var ⟨0, by decide⟩)

example : Tm Point Face child :=
  .app (.mk .marked (.family (.var ⟨2, by decide⟩))) opened (.line (.coord ⟨0, by decide⟩))

-- Parent lookup weakens the annotation under both the lock and its dependent binder.
example : parentContext.lookup? 0 = some ⟨0, .modal .C (dependentFunction parent)⟩ := rfl

-- The two child entries have the exact prefix types D and P(x).
example : childContext.lookup? 0 = some ⟨0, .marked⟩ := rfl
example : childContext.lookup? 1 = some ⟨0, .family (.var ⟨0, by decide⟩)⟩ := rfl

-- The same position is unavailable directly across the lock, before any local declarations.
example : freshContext.lookup? 0 = none := rfl
example (position : Fin freshChild.terms) : False := Fin.elim0 position

-- Renaming at the actual child preserves the opening's parent operand and fresh annotation.
example :
    opened.rename (TermRename.prefixInclusion (child.withTerms 3) 2 (by decide)) =
      Tm.openBox .C (shapes := .directed 1) (terms := 3) (dependentFunction parent)
        (.var ⟨0, by decide⟩) := rfl

private abbrev directedBase : Scope .directed := .root (.directed 0) 0

-- Distinct ordered endpoints and a moving observer of the displayed value.
private def movingLabel : Extension Point Face directedBase 1 0 :=
  .mk 1 .top .marked
    (.cons (.le (.coord ⟨0, by decide⟩) .zero) (.line .zero)
      (.cons (.le .one (.coord ⟨0, by decide⟩)) (.line .one) .nil))
    (.moving (.var ⟨0, by decide⟩))

example : Tm Point Face directedBase :=
  .eval movingLabel (.abs movingLabel (.line (.coord ⟨0, by decide⟩))) (fun _ => .one)

-- The two directed-to-flat letters and reversal are independently representable.
example : Scope .flat := child.freshChild .H
example : Scope .flat := child.freshChild .Q
example : Scope .directed := child.freshChild .R

end RzkCore.C1.SyntaxTests
