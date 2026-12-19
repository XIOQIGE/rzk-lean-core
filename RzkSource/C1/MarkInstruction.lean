import RzkCore.C1.Verify

/-!
# Explicit guards for one-coordinate C1 abstractions

Hub #2182, C1 8c97f8ab716bc372, K §§5–7. The input is scoped syntax with
replayable premises. The instruction guides checking and is erased from the
resulting C1 term. No parser, normalization or search is assumed here.
-/

namespace RzkSource.C1.MarkInstruction

open RzkCore.C1 RzkCore.C1.Judgment RzkCore.C1.Verify

variable {k n level : Nat}

/-- An omitted observer denotes the fresh variable, subject to checking at D. -/
inductive Postfix (k n : Nat) where
  | plain
  | fixed (observer : Option (Term k (n + 1)))
  | moving (observer : Option (Term k (n + 1)))

def Postfix.expand : Postfix k n → Mark k n
  | .plain => .plain
  | .fixed o => .fixed (o.getD (.var (Fin.last n)))
  | .moving o => .moving (o.getD (.var (Fin.last n)))

/-- The guard of the domain and the ordered boundary faces are separate. -/
structure Problem (k n level : Nat) where
  guard : Tope (k + 1)
  fiber : TypeAt (k + 1) n level
  patches : PatchList (k + 1) n
  tag : Postfix (k + 1) n
  body : Term (k + 1) n

def Problem.label (p : Problem k n level) : Label k n 1 level :=
  .mk 1 p.guard p.fiber p.patches p.tag.expand

/-- The label in a moving instruction is itself checked for the moving tag. -/
inductive Generator (k n : Nat) where
  | line (r : IntervalExpr k)
  | moving {a l : Nat} (E : Label k n a l) (s : Term k n) (tuple : ShapeTuple k a)

/-- The base witness lives in the parent block. Generators live in its domain. -/
inductive Instruction (k n : Nat) where
  | omitted
  | base (d : Term k n)
  | safe (g : Generator (k + 1) n)

/-- Which generator actually establishes safety of u on the whole block Y? -/
inductive Generates (Y : Block k n) (u : Term k n) : Generator k n → Prop where
  | line {r : IntervalExpr k} :
      TermEq Y (.line r) u .marked → Generates Y u (.line r)
  | moving {a l : Nat} {ψ : Tope (k + a)} {B : TypeAt (k + a) n l}
      {bs : PatchList (k + a) n} {o : Term (k + a) (n + 1)}
      {s : Term k n} {r : ShapeTuple k a} :
      HasType Y s (.extension (.mk a ψ B bs (.moving o))) →
      Y.guard.Entails (ψ.subst r.insert) →
      TermEq Y (observationAt o r (.eval (.mk a ψ B bs (.moving o)) s r)) u .marked →
      Generates Y u (.moving (.mk a ψ B bs (.moving o)) s r)

/-- Retain the selected instruction separately from the C1 typing. In
particular, a different available generator cannot justify the written one. -/
inductive Follows (Γ : Block k n) (ψ : Tope (k + 1)) (v : Term (k + 1) n) :
    Mark (k + 1) n → Instruction k n → Prop where
  | plain : Follows Γ ψ v .plain .omitted
  | base {o d} : HasType Γ d .marked →
      TermEq (Γ.domain 1 ψ) (observation o v)
        (d.subst (Substitution.weakenShapes (root k n) 1)) .marked →
      Follows Γ ψ v (.fixed o) (.base d)
  | fixed {o g} : Generates (Γ.domain 1 ψ) (observation o v) g →
      Follows Γ ψ v (.fixed o) (.safe g)
  | moving {o g} : Generates (Γ.domain 1 ψ) (observation o v) g →
      Follows Γ ψ v (.moving o) (.safe g)

inductive Failure where
  | identityNeedsLiteralD
  | unexpectedInstruction
  | missingInstruction
  | baseRequiresFixed
  | fixedElimination
  | plainElimination
  | outsideDomain
  | invalidGenerator
  | invalidBase
  | invalidTransfer
  | invalidAbstraction
  deriving Repr, DecidableEq

/-- Only an explicit observer requires supplied typing. -/
def Postfix.goals (Y : Block k n) (B : TypeAt k n level) : Postfix k n → List Goal
  | .fixed (some o) | .moving (some o) => [.typing (Y.snoc B) o .marked]
  | _ => []

def Generator.goals (Y : Block k n) (u : Term k n) : Generator k n → List Goal
  | .line r => [.typing Y u .marked, .termEq Y (.line r) u .marked]
  | .moving (.mk a ψ B bs (.moving o)) s r =>
    let E : Label k n a _ := .mk a ψ B bs (.moving o)
    [.form Y (.extension E), .typing Y s (.extension E), .form Y (instanceType B r),
      .typing Y (observationAt o r (.eval E s r)) .marked, .typing Y u .marked,
      .termEq Y (observationAt o r (.eval E s r)) u .marked]
  | .moving _ _ _ => []

def Instruction.goals (Γ : Block k n) (ψ : Tope (k + 1)) (v : Term (k + 1) n) :
    Mark (k + 1) n → Instruction k n → List Goal
  | .fixed o, .base d =>
      [.typing Γ d .marked, .termEq (Γ.domain 1 ψ) (observation o v)
        (d.subst (Substitution.weakenShapes (root k n) 1)) .marked]
  | .fixed o, .safe g | .moving o, .safe g => g.goals (Γ.domain 1 ψ) (observation o v)
  | _, _ => []

/-- The inputs contain no guard conclusion, abstraction typing or Safe oracle.
All supplied forests still have to pass the explicit verifier. -/
structure Inputs (Γ : Block k n) (p : Problem k n level) (i : Instruction k n) where
  valid : Forest [.valid Γ]
  fiber : Forest [.form (Γ.domain 1 p.guard) p.fiber]
  boundary : Forest [.patchTypes (Γ.domain 1 p.guard) p.fiber p.patches]
  overlaps : Forest [.overlaps (Γ.domain 1 p.guard) p.fiber p.patches]
  observer : Forest (p.tag.goals (Γ.domain 1 p.guard) p.fiber)
  body : Forest [.typing (Γ.domain 1 p.guard) p.body p.fiber]
  agreements : Forest [.agreements (Γ.domain 1 p.guard) p.body p.fiber p.patches]
  guard : Forest (Instruction.goals Γ p.guard p.body p.tag.expand i)

abbrev Output (Γ : Block k n) (p : Problem k n level) :=
  Forest [.valid Γ, .typing Γ (.abs p.label p.body) (.extension p.label)]

/-- The generator certificate entails the declarative safety judgment. -/
theorem Generates.safe {Y : Block k n} {u : Term k n} {g : Generator k n}
    (h : Generates Y u g) (valid : Valid Y) : Safe Y u := by
  cases h with
  | line eq => exact .eq eq.typings.2 (.line eq.typings.1) eq
  | moving typed admitted eq =>
    exact .eq eq.typings.2 (.evaluateMoving typed valid admitted) eq

theorem Follows.intro {Γ : Block k n} {ψ : Tope (k + 1)} {v : Term (k + 1) n}
    {tag : Mark (k + 1) n} {i : Instruction k n}
    (h : Follows Γ ψ v tag i) (valid : Valid Γ) : MarkIntro (arity := 1) Γ ψ tag v := by
  cases h with
  | plain => exact .plain
  | base typed eq => exact .fixedConstant typed eq
  | fixed g => exact .fixedSafe (g.safe (valid.domain ψ))
  | moving g => exact .moving (g.safe (valid.domain ψ))

private def prepend : Forest [g] → Forest gs → Forest (g :: gs)
  | .cons rule children .nil, rest => .cons rule children rest

local infixr:65 " ::ᶠ " => prepend

private def uncons : Forest (g :: gs) → Forest [g] × Forest gs
  | .cons rule children rest => (.cons rule children .nil, rest)

private def leaf (rule : Rule [] g) : Forest [g] := .cons rule .nil .nil

private def replay (f : Forest gs) (failure : Failure) : Except Failure (PLift (HoldsAll gs)) :=
  match f.replay with
  | some ok => .ok ok
  | none => .error failure

private def identityAtD (Y : Block k n) (valid : Forest [.valid Y]) :
    (B : TypeAt k n level) →
    Except Failure (Forest [.typing (Y.snoc B) (.var (Fin.last n)) .marked])
  | .marked => by
    let Z := Y.snoc (.marked : TypeAt k n 0)
    have lookup : Forest [.typing Z (.var (Fin.last n)) (Z.lookup (Fin.last n)).type] :=
      .cons (.lookup (Fin.last n)) (.cons .snoc (valid ::ᶠ leaf .marked) .nil) .nil
    unfold Z at lookup
    rw [Block.lookup_last] at lookup
    exact .ok lookup
  | _ => .error .identityNeedsLiteralD

private def mark (Y : Block k n) (B : TypeAt k n level) (valid : Forest [.valid Y])
    (formed : Forest [.form Y B]) :
    (t : Postfix k n) → Forest (t.goals Y B) → Except Failure (Forest [.mark Y B t.expand])
  | .plain, _ => .ok (leaf .plain)
  | .fixed none, _ => do
    let typed ← identityAtD Y valid B
    return .cons .fixed (formed ::ᶠ typed) .nil
  | .moving none, _ => do
    let typed ← identityAtD Y valid B
    return .cons .moving (formed ::ᶠ typed) .nil
  | .fixed (some _), typed => .ok (.cons .fixed (formed ::ᶠ typed) .nil)
  | .moving (some _), typed => .ok (.cons .moving (formed ::ᶠ typed) .nil)

private def transfer {Y : Block k n} {u g : Term k n} (typed : Forest [.typing Y u .marked])
    (safe : Forest [.safe Y g]) (eq : Forest [.termEq Y g u .marked]) : Forest [.safe Y u] :=
  .cons .safeEq (typed ::ᶠ safe ::ᶠ eq) .nil

private def safety (Y : Block k n) (u : Term k n) : (g : Generator k n) →
    Forest (g.goals Y u) → Except Failure { _proof : Forest [.safe Y u] // Generates Y u g }
  | .line r, data => do
    let (typed, eq) := uncons data
    let h ← replay eq .invalidTransfer
    let line : Forest [.typing Y (.line r) .marked] := .cons .line (leaf .marked) .nil
    return ⟨transfer typed (.cons .safeLine line .nil) eq, .line h.down.1⟩
  | .moving (.mk _ _ _ _ .plain) _ _, _ => .error .plainElimination
  | .moving (.mk _ _ _ _ (.fixed _)) _ _, _ => .error .fixedElimination
  | .moving (.mk a ψ B bs (.moving o)) s r, data => do
    let E : Label k n a _ := .mk a ψ B bs (.moving o)
    let (formed, rest) := uncons data
    let (sect, rest) := uncons rest
    let (fiber, rest) := uncons rest
    let (observed, rest) := uncons rest
    let (typed, eq) := uncons rest
    -- The tuple is checked even when the observer ignores its argument.
    let domain : Forest [.entails Y.guard (ψ.subst r.insert)] := leaf .entails
    let admitted ← replay domain .outsideDomain
    let evaluated : Forest [.typing Y (.eval E s r) (instanceType B r)] :=
      .cons .eval (formed ::ᶠ sect ::ᶠ domain ::ᶠ fiber) .nil
    let safe : Forest [.safe Y (observationAt o r (.eval E s r))] :=
      .cons (.safeMoving (ψ := ψ) (B := B) (patches := bs) (observer := o) (s := s) (tuple := r))
        (observed ::ᶠ evaluated ::ᶠ sect ::ᶠ domain) .nil
    let sectionOk ← replay sect .invalidGenerator
    let same ← replay eq .invalidTransfer
    return ⟨transfer typed safe eq, .moving sectionOk.down.1 admitted.down.1 same.down.1⟩

private def introduction (Γ : Block k n) (ψ : Tope (k + 1)) (v : Term (k + 1) n) :
    (tag : Mark (k + 1) n) → (i : Instruction k n) → Forest (Instruction.goals Γ ψ v tag i) →
    Except Failure { _proof : Forest [.markIntro Γ 1 ψ tag v] // Follows Γ ψ v tag i }
  | .plain, .omitted, _ => .ok ⟨leaf .introPlain, .plain⟩
  | .plain, _, _ => .error .unexpectedInstruction
  | .moving _, .base _, _ => .error .baseRequiresFixed
  | .fixed o, .base d, data => do
    let h ← replay data .invalidBase
    return ⟨.cons (.introFixedConstant (observer := o) (d := d)) data .nil,
      .base h.down.1 h.down.2.1⟩
  | .fixed o, .safe g, data => do
    let result ← safety (Γ.domain 1 ψ) (observation o v) g data
    return ⟨.cons .introFixedSafe result.val .nil, .fixed result.property⟩
  | .moving o, .safe g, data => do
    let result ← safety (Γ.domain 1 ψ) (observation o v) g data
    return ⟨.cons .introMoving result.val .nil, .moving result.property⟩
  | _, .omitted, _ => .error .missingInstruction

variable {Γ : Block k n} {p : Problem k n level} {i : Instruction k n}

private def run (input : Inputs Γ p i) : Except Failure
    { out : Output Γ p // (verifyTyping out).isSome = true ∧
      Follows Γ p.guard p.body p.tag.expand i } := do
  let Y := Γ.domain 1 p.guard
  let valid : Forest [.valid Y] := .cons .domain input.valid .nil
  let marked ← mark Y p.fiber valid input.fiber p.tag input.observer
  let formed : Forest [.form Γ (.extension p.label)] :=
    .cons .extension (input.fiber ::ᶠ input.boundary ::ᶠ input.overlaps ::ᶠ marked) .nil
  let chosen ← introduction Γ p.guard p.body p.tag.expand i input.guard
  let out : Output Γ p := input.valid ::ᶠ
    .cons .abs (formed ::ᶠ input.body ::ᶠ input.agreements ::ᶠ chosen.val) .nil
  if ok : (verifyTyping out).isSome = true then
    return ⟨out, ok, chosen.property⟩
  else
    throw .invalidAbstraction

/-- Reconstruct the explicit proof and replay the complete abstraction. Missing
instructions on marked terms indicate absent evidence, not nonexistence. -/
def check (input : Inputs Γ p i) : Except Failure (Output Γ p) :=
  (run input).map Subtype.val

theorem check_sound (input : Inputs Γ p i) (out : Output Γ p)
    (ok : check input = .ok out) :
    (verifyTyping out).isSome = true ∧
    CheckedTyping Γ (.abs p.label p.body) (.extension p.label) ∧
    Follows Γ p.guard p.body p.tag.expand i := by
  unfold check at ok
  cases h : run input with
  | error _ => rw [h] at ok; cases ok
  | ok result =>
    rw [h] at ok
    cases ok
    exact ⟨result.property.1, verifyTyping_sound result.property.1, result.property.2⟩

end RzkSource.C1.MarkInstruction
