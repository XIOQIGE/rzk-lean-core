import RzkCore.C1.Verify

/-!
# Native interpretation of the two closed C1 selectors

Hub #2176, C1 `8c97f8ab716bc372`, judgments §C1 (lookup, Π and U/El).
In the empty directed block the type is Π (A : U₀) (x y : El₀ A), El₀ A.
The outer product has level one. The two inner products have level zero.
Variables count from the start of the block, so A stays at position 0.

For #2179, use #2175's source correspondence to establish `Selects t side`
for the resolved binder and `Verify.verifyTyping_sound` on the same t for
`Checked.typed`. Apply `Checked.denote_eq` to that evidence. Neither source
correspondence nor an interpretation of arbitrary checked C1 terms follows
from this fragment.
-/

namespace RzkSource.C1.Selector

open RzkCore.C1 RzkCore.C1.Judgment

abbrev empty : Block 0 0 := .empty .top

/-- El₀ A with n further declarations in scope. -/
abbrev decoded (n : Nat) : TypeAt 0 (n + 1) 0 := .el 0 (.var (0 : Fin (n + 1)))

abbrev yBinder : Binder IntervalExpr Tope (root 0 2) 0 0 :=
  .mk (decoded 1) (decoded 2)

abbrev xBinder : Binder IntervalExpr Tope (root 0 1) 0 0 :=
  .mk (decoded 0) (.pi yBinder)

abbrev codeBinder : Binder IntervalExpr Tope (root 0 0) 1 0 :=
  .mk (.universe 0) (.pi xBinder)

abbrev selectorType : TypeAt 0 0 1 := .pi codeBinder

def close (body : Term 0 3) : Term 0 0 :=
  .lam codeBinder (.lam xBinder (.lam yBinder body))

inductive Side where
  | left
  | right

def Side.project {α : Type} (side : Side) (x y : α) : α :=
  match side with
  | .left => x
  | .right => y

/-- Exact annotated syntax, independent of the source parser and of replay. -/
inductive Selects : Term 0 0 → Side → Prop where
  | left : Selects (close (.var (1 : Fin 3))) .left
  | right : Selects (close (.var (2 : Fin 3))) .right

/-- Typing alone cannot distinguish the two bodies at this common type. -/
structure Checked (t : Term 0 0) (side : Side) : Prop where
  typed : CheckedTyping empty t selectorType
  selects : Selects t side

/-- External choices for the A slot. Both the codes and each decoded carrier
live in Lean `Type 0`. No closure operations, C1 quotation of native types,
or identification of U₀ with a Lean universe are assumed. -/
structure Codes where
  Code : Type
  El : Code → Type

variable {t : Term 0 0} {side : Side} (U : Codes) (a : U.Code) (x y : U.El a)

/-- Erase the three labels for evaluation only. In the environment [a, x, y]
the code itself is unavailable as a value of its decoding. -/
private def eval : Term 0 0 → Option (U.El a)
  | .lam _ (.lam _ (.lam _ (.var i))) =>
    match i.val with
    | 1 => some x
    | 2 => some y
    | _ => none
  | _ => none

private theorem eval_some (h : Selects t side) : (eval U a x y t).isSome = true := by
  cases h <;> rfl

/-- The body index in t determines the result. The evidence rules out failure. -/
def Checked.denote (h : Checked t side) : U.El a :=
  (eval U a x y t).get (eval_some U a x y h.selects)

theorem Checked.denote_eq (h : Checked t side) :
    h.denote U a x y = side.project x y := by
  cases h.selects <;> rfl

end RzkSource.C1.Selector
