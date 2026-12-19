import RzkSource.C1.UniverseInstance

/-!
# C1 targets for the first explicit section

Hub #2181, J0.1 and Decl 0.1. The open directed block contains a code A
and two values a,b of its decoding. An external term parameter is supplied
by selecting a or b in that block. It has no object binder. The section
then introduces x,y : A or a single shape i : II. Object indices count
from the beginning of the active block.
-/

namespace RzkSource.C1.Section

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

inductive Projection where
  | first | second
  deriving DecidableEq, Repr

/-- An occurrence of the supplied parameter is distinct from a direct
reference to the variable selected by its actual argument. -/
inductive Ref where
  | first | second | parameter | x | y
  deriving DecidableEq, Repr

inductive Action where
  | keep (arg : Ref)
  | applyId (arg : Ref)
  | raise (arg : Ref)
  | star
  | applyUnit
  | line
  deriving DecidableEq, Repr

abbrev empty : Block 0 0 := .empty .top

abbrev decoded (u n : Nat) : TypeAt 0 (n+1) u := .el u (.var (0 : Fin (n+1)))

abbrev ambient (u : Nat) : Block 0 3 :=
  ((empty.snoc (.universe u)).snoc (decoded u 0)).snoc (decoded u 1)

abbrev localBlock (u : Nat) : Block 0 5 :=
  ((ambient u).snoc (decoded u 2)).snoc (decoded u 3)

def Projection.term : Projection → Term 0 3
  | .first => .var (1 : Fin 3)
  | .second => .var (2 : Fin 3)

def Ref.term (p : Projection) : Ref → Term 0 5
  | .first => .var (1 : Fin 5)
  | .second => .var (2 : Fin 5)
  | .parameter => p.term.subst (.ofRename (Rename.weakenTerms (Judgment.root 0 3) 5 (by decide)))
  | .x => .var (3 : Fin 5)
  | .y => .var (4 : Fin 5)

/-- Move the actual checked callee under the section binders. -/
abbrev identityAt (n : Nat) : Term 0 5 :=
  (Instance.Recipe.identity n).subject.term.subst
    (.ofRename (Rename.weakenTerms (Judgment.root 0 0) 5 (by decide)))

abbrev inner (n : Nat) : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 6) n n :=
  .mk (.el n (.var (5 : Fin 6))) (.el n (.var (5 : Fin 7)))

abbrev outer (n : Nat) : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 5) (n+1) (max n n) :=
  .mk (.universe n) (.pi (inner n))

def applyIdentity (n : Nat) (code arg : Term 0 5) : Term 0 5 :=
  .app (.mk (.el n code) (.el n (code.subst (.weakenTerm (Judgment.root 0 5)))))
    (.app (outer n) (identityAt n) code) arg

structure Target where
  {level : Nat}
  term : Term 0 3
  type : TypeAt 0 3 level

def Target.goals (u : Nat) (t : Target) : List Goal :=
  [.valid (ambient u), .typing (ambient u) t.term t.type]

def close (u : Nat) (B : TypeAt 0 5 l) (body : Term 0 5) : Target :=
  let y : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 4) u l := .mk (decoded u 3) B
  let x : RzkCore.C1.Binder IntervalExpr Tope (Judgment.root 0 3) u (max u l) := .mk (decoded u 2) (.pi y)
  ⟨.lam x (.lam y body), .pi x⟩

abbrev segment : Label 0 3 1 0 := .mk 1 .top .marked .nil .plain

def Action.target (u : Nat) (p : Projection) : Action → Target
  | .keep r => close u (decoded u 4) (r.term p)
  | .applyId r => close u (decoded u 4) (applyIdentity u (.var (0 : Fin 5)) (r.term p))
  | .raise r => close u (.lift (decoded u 4)) (.up (decoded u 4) (r.term p))
  | .star => close u .unit .star
  | .applyUnit => close u .unit (applyIdentity 0 (.quote .unit) .star)
  | .line => ⟨.abs segment (.line (.coord (0 : Fin 1))), .extension segment⟩

end RzkSource.C1.Section
