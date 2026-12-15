import RzkCore.C1.Judgment

/-!
# Explicit C1 replay in a directed root block

Common specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, K §§1,2,4,6,9 and the local verifier
in N §9. The input is a finite forest of scoped rule occurrences. Each rule
fixes the entire judgment of every child, including its scope and common type.
Those fields are intrinsic indices of the input grammar. At runtime replay checks
the guard, selected index and literal result comparisons at their occurrences.

This fragment covers formation of marked extensions with arbitrary ordered
patch lists, the displayed atomic rules, level-zero quotation and decoding,
family conversion, evaluation typing on admitted tuples, and forced evaluation
at level zero with a variable, line or star result at an atomic type. The lookup and
forcing nodes expand to `Valid.variable` and `TermEq.forcePatch`. The latter
builds both endpoint typings by insertion from the checked section, patch and
entailment premises.
Validity under domain extension and restriction also uses the corresponding
derived rules. The occurrence forest retains the written premises of these
macros. The theorem `verify_iff_decorated` characterizes success by a decoration
of the exact supplied tree, retaining occurrences for later traversal.
Decoding retains the exact code typing at `U₀` and `verifyDecoding` checks the
ambient prefix. The decode-quote rule retains both endpoint formations and
`verifyTypeEq` checks the ambient prefix. The evaluation typing node retains
formation of the written label, section typing, the domain test and formation
of the instantiated fiber.
This replay has no proof search, normalization, abstraction,
safety replay or parser.
-/

namespace RzkCore.C1.Verify

open Judgment

section

variable {k n arity level : Nat}

/-- Literal endpoint annotations supported by the forced-evaluation request. -/
inductive LiteralTerm (k n : Nat) where
  | var (i : Fin n)
  | line (r : IntervalExpr k)
  | star

def LiteralTerm.term : LiteralTerm k n → Term k n
  | .var i => .var i
  | .line r => .line r
  | .star => .star

private def LiteralTerm.checkLiteral : LiteralTerm k n → Term k n → Bool
  | .var i, .var j => @decide (i = j) (instDecidableEqFin n i j)
  | .line r, .line s => @decide (r = s) (instDecidableEqIntervalExpr r s)
  | .star, .star => true
  | _, _ => false

private theorem LiteralTerm.checkLiteral_iff (t : LiteralTerm k n) (u : Term k n) :
    t.checkLiteral u = true ↔ t.term = u := by
  cases t <;> cases u <;> simp [checkLiteral, term]
  · exact ⟨fun h => congrArg Tm.var h, Tm.var.inj⟩
  · exact ⟨fun h => congrArg Tm.line h, Tm.line.inj⟩

/-- Literal level-zero type annotations for the result. -/
inductive LiteralType (k n : Nat) where
  | unit
  | marked
  | family (t : LiteralTerm k n)

def LiteralType.type : LiteralType k n → TypeAt k n 0
  | .unit => .unit
  | .marked => .marked
  | .family t => .family t.term

private def LiteralType.checkLiteral : LiteralType k n → TypeAt k n level → Bool
  | .unit, .unit | .marked, .marked => true
  | .family t, .family u => t.checkLiteral u
  | _, _ => false

private theorem LiteralType.of_checkLiteral (A : LiteralType k n) (B : TypeAt k n level)
    (accepted : A.checkLiteral B = true) (h : level = 0) : A.type = h ▸ B := by
  cases A <;> cases B <;> simp_all [checkLiteral, type, LiteralTerm.checkLiteral_iff]

private theorem LiteralType.checkLiteral_iff (A : LiteralType k n) (B : TypeAt k n 0) :
    A.checkLiteral B = true ↔ A.type = B := by
  constructor
  · intro h
    exact A.of_checkLiteral B h rfl
  · rintro rfl
    cases A <;> simp [checkLiteral, type, LiteralTerm.checkLiteral_iff]

/-- A checked forced equation with an explicitly named patch occurrence.
The two endpoints are typed at the displayed common type by `CheckedTermEq.typings`. -/
structure ForcedAt (Γ : Block k n) (E : Label k n arity 0)
    (s : Term k n) (tuple : ShapeTuple k arity) (i : Nat) (u : Term k n)
    (A : TypeAt k n 0) : Prop where
  equation : CheckedTermEq Γ (.eval E s tuple) u A
  selection : match E with
    | .mk _ ψ B patches _ =>
      Γ.guard.Entails (ψ.subst tuple.insert) ∧
        ∃ face value, PatchAt patches i face value ∧
          Γ.guard.Entails (face.subst tuple.insert) ∧
          u = instanceTerm value tuple ∧ A = instanceType B tuple

end

/-- Scoped judgments. Patch premises are factored into a list of typings and the
upper triangle of overlaps. The latter is traversed one row at a time. -/
inductive Goal where
  | valid (Γ : Block k n)
  | form (Γ : Block k n) (A : TypeAt k n level)
  | typing (Γ : Block k n) (t : Term k n) (A : TypeAt k n level)
  | typeEq (Γ : Block k n) (A B : TypeAt k n level)
  | termEq (Γ : Block k n) (t u : Term k n) (A : TypeAt k n level)
  | mark (Γ : Block k n) (B : TypeAt k n level) (tag : Mark k n)
  | patchTypes (Γ : Block k n) (B : TypeAt k n level) (patches : PatchList k n)
  | overlapRow (Γ : Block k n) (B : TypeAt k n level) (face : Tope k)
      (value : Term k n) (tail : PatchList k n)
  | overlaps (Γ : Block k n) (B : TypeAt k n level) (patches : PatchList k n)
  | patchAt (patches : PatchList k n) (i : Nat) (face : Tope k) (value : Term k n)
  | entails (φ ψ : Tope k)
  | index (expected supplied : Nat)
  | termLiteral (annotation : LiteralTerm k n) (actual : Term k n)
  | typeLiteral (annotation : LiteralType k n) (actual : TypeAt k n 0)
  | forced (Γ : Block k n) (E : Label k n arity 0) (s : Term k n) (tuple : ShapeTuple k arity)
      (i : Nat) (result : LiteralTerm k n) (type : LiteralType k n)

def Goal.holds : Goal → Prop
  | .valid Γ => Valid Γ
  | .form Γ A => Form Γ A
  | .typing Γ t A => HasType Γ t A
  | .typeEq Γ A B => TypeEq Γ A B
  | .termEq Γ t u A => TermEq Γ t u A
  | .mark Γ B tag => MarkForm Γ B tag
  | .patchTypes Γ B patches =>
    ∀ {i face value}, PatchAt patches i face value → HasType (Γ.restrict face) value B
  | .overlapRow Γ B face value tail =>
    ∀ {j other right}, PatchAt tail j other right →
      TermEq ((Γ.restrict face).restrict other) value right B
  | .overlaps Γ B patches =>
    ∀ {i j face other value right}, i < j →
      PatchAt patches i face value → PatchAt patches j other right →
      TermEq ((Γ.restrict face).restrict other) value right B
  | .patchAt patches i face value => PatchAt patches i face value
  | .entails φ ψ => φ.Entails ψ
  | .index expected supplied => expected = supplied
  | .termLiteral annotation actual => annotation.term = actual
  | .typeLiteral annotation actual => annotation.type = actual
  | .forced Γ E s tuple i result type => ForcedAt Γ E s tuple i result.term type.type

/-- Local rule schemas with their exact ordered premise judgments. -/
inductive Rule : List Goal → Goal → Type
  | empty {φ : Tope k} : Rule [] (.valid (Block.empty φ))
  | snoc {Γ : Block k n} {A : TypeAt k n level} : Rule [.valid Γ, .form Γ A] (.valid (Γ.snoc A))
  | restrict {Γ : Block k n} {φ : Tope k} : Rule [.valid Γ] (.valid (Γ.restrict φ))
  | domain {Γ : Block k n} {ψ : Tope (k + arity)} : Rule [.valid Γ] (.valid (Γ.domain arity ψ))
  | unit {Γ : Block k n} : Rule [] (.form Γ .unit)
  | marked {Γ : Block k n} : Rule [] (.form Γ .marked)
  | universeForm {Γ : Block k n} : Rule [] (.form Γ (.universe uLevel))
  | elForm {Γ : Block k n} {code : Term k n} :
      Rule [.typing Γ code (.universe 0)] (.form Γ (.el 0 code))
  | family {Γ : Block k n} {t : Term k n} : Rule [.typing Γ t .marked] (.form Γ (.family t))
  | extension {Γ : Block k n} {ψ : Tope (k + arity)} {fiber : TypeAt (k + arity) n level} {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} :
      Rule [.form (Γ.domain arity ψ) fiber,
        .patchTypes (Γ.domain arity ψ) fiber patches,
        .overlaps (Γ.domain arity ψ) fiber patches,
        .mark (Γ.domain arity ψ) fiber tag]
        (.form Γ (.extension (.mk arity ψ fiber patches tag)))
  | lookup {Γ : Block k n} (i : Fin n) : Rule [.valid Γ] (.typing Γ (.var i) (Γ.lookup i).type)
  | star {Γ : Block k n} : Rule [.form Γ .unit] (.typing Γ .star .unit)
  | line {Γ : Block k n} : Rule [.form Γ .marked] (.typing Γ (.line r) .marked)
  | quote {Γ : Block k n} {A : TypeAt k n 0} :
      Rule [.form Γ A, .form Γ (.universe 0)] (.typing Γ (.quote A) (.universe 0))
  | eval {Γ : Block k n} {ψ : Tope (k + arity)} {fiber : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {s : Term k n} {tuple : ShapeTuple k arity} :
      Rule [.form Γ (.extension (.mk arity ψ fiber patches tag)),
        .typing Γ s (.extension (.mk arity ψ fiber patches tag)),
        .entails Γ.guard (ψ.subst tuple.insert), .form Γ (instanceType fiber tuple)]
        (.typing Γ (.eval (.mk arity ψ fiber patches tag) s tuple) (instanceType fiber tuple))
  | convert {Γ : Block k n} {A : TypeAt k n level} {B : TypeAt k n level} {t : Term k n} : Rule [.typing Γ t A, .typeEq Γ A B, .form Γ B] (.typing Γ t B)
  | reflType {Γ : Block k n} {A : TypeAt k n level} : Rule [.form Γ A] (.typeEq Γ A A)
  | elQuote {Γ : Block k n} {A : TypeAt k n 0} :
      Rule [.form Γ (.el 0 (.quote A)), .form Γ A] (.typeEq Γ (.el 0 (.quote A)) A)
  | familyEq {Γ : Block k n} {t : Term k n} {u : Term k n} : Rule [.form Γ (.family t), .form Γ (.family u), .termEq Γ t u .marked]
      (.typeEq Γ (.family t) (.family u))
  | reflTerm {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} : Rule [.typing Γ t A] (.termEq Γ t t A)
  | lineEq {Γ : Block k n} {r s : IntervalExpr k} :
      Rule [.typing Γ (.line r) .marked, .typing Γ (.line s) .marked,
        .entails Γ.guard (.le r s), .entails Γ.guard (.le s r)]
        (.termEq Γ (.line r) (.line s) .marked)
  | falseTermEq {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} {u : Term k n} : Rule [.typing Γ t A, .typing Γ u A, .entails Γ.guard .bot] (.termEq Γ t u A)
  | plain {Γ : Block k n} {A : TypeAt k n level} : Rule [] (.mark Γ A .plain)
  | fixed {Γ : Block k n} {A : TypeAt k n level} {observer : Term k (n + 1)} :
      Rule [.form Γ A, .typing (Γ.snoc A) observer .marked] (.mark Γ A (.fixed observer))
  | moving {Γ : Block k n} {A : TypeAt k n level} {observer : Term k (n + 1)} :
      Rule [.form Γ A, .typing (Γ.snoc A) observer .marked] (.mark Γ A (.moving observer))
  | typesNil {Γ : Block k n} {A : TypeAt k n level} : Rule [] (.patchTypes Γ A .nil)
  | typesCons {Γ : Block k n} {φ : Tope k} {A : TypeAt k n level} {t : Term k n} {tail : PatchList k n} :
      Rule [.typing (Γ.restrict φ) t A, .patchTypes Γ A tail]
        (.patchTypes Γ A (.cons φ t tail))
  | rowNil {Γ : Block k n} {φ : Tope k} {A : TypeAt k n level} {t : Term k n} : Rule [] (.overlapRow Γ A φ t .nil)
  | rowCons {Γ : Block k n} {φ : Tope k} {A : TypeAt k n level} {t : Term k n} {u : Term k n} {other : Tope k} {tail : PatchList k n} :
      Rule [.termEq ((Γ.restrict φ).restrict other) t u A, .overlapRow Γ A φ t tail]
        (.overlapRow Γ A φ t (.cons other u tail))
  | overlapsNil {Γ : Block k n} {A : TypeAt k n level} : Rule [] (.overlaps Γ A .nil)
  | overlapsCons {Γ : Block k n} {φ : Tope k} {A : TypeAt k n level} {t : Term k n} {tail : PatchList k n} :
      Rule [.overlapRow Γ A φ t tail, .overlaps Γ A tail] (.overlaps Γ A (.cons φ t tail))
  | patchFirst {φ : Tope k} {t : Term k n} {tail : PatchList k n} : Rule [] (.patchAt ((.cons φ t tail) : PatchList k n) 0 φ t)
  | patchNext {φ : Tope k} {t : Term k n} {u : Term k n} {φ' : Tope k} {tail : PatchList k n} :
      Rule [.patchAt tail i φ t] (.patchAt ((.cons φ' u tail) : PatchList k n) (i + 1) φ t)
  | entails {φ χ : Tope k} : Rule [] (.entails φ χ)
  | index : Rule [] (.index expected supplied)
  | termLiteral {t : Term k n} : Rule [] (.termLiteral annotation t)
  | typeLiteral {T : TypeAt k n 0} : Rule [] (.typeLiteral annotation T)
  | force {Γ : Block k n} {t : Term k n} {ψ : Tope (k + arity)} {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} {fiber : TypeAt (k + arity) n 0} {tuple : ShapeTuple k arity}
      {face : Tope (k + arity)} {value : Term (k + arity) n} (candidate : Nat) :
      Rule [.valid Γ, .typing Γ t (.extension (.mk arity ψ fiber patches tag)),
        .entails Γ.guard (ψ.subst tuple.insert), .patchAt patches candidate face value,
        .entails Γ.guard (face.subst tuple.insert), .index requested candidate,
        .termLiteral result (instanceTerm value tuple), .typeLiteral type (instanceType fiber tuple)]
        (.forced Γ (.mk arity ψ fiber patches tag) t tuple requested result type)

/-- The independent mathematical side condition of each local test. -/
def Rule.condition : Rule prem goal → Prop
  | .entails => goal.holds
  | .index => goal.holds
  | .termLiteral => goal.holds
  | .typeLiteral => goal.holds
  | _ => True

instance Rule.decideCondition (rule : Rule prem goal) : Decidable rule.condition := by
  cases rule with
  | @entails _ φ χ =>
    exact decidable_of_iff (φ.checkEntails χ = true) (Tope.checkEntails_eq_true_iff φ χ)
  | index => exact inferInstanceAs (Decidable (_ = (_ : Nat)))
  | termLiteral => exact decidable_of_iff (_ = true) (LiteralTerm.checkLiteral_iff _ _)
  | typeLiteral => exact decidable_of_iff (_ = true) (LiteralType.checkLiteral_iff _ _)
  | _ => exact isTrue True.intro

/-- Truth of every premise, in the order recorded by the rule. -/
def HoldsAll : List Goal → Prop
  | [] => True
  | goal :: rest => goal.holds ∧ HoldsAll rest

theorem Rule.sound (rule : Rule prem goal) (side : rule.condition)
    (children : HoldsAll prem) : goal.holds := by
  cases rule with
  | empty => exact Valid.empty
  | snoc =>
    obtain ⟨hΓ, hA, _⟩ := children
    exact Valid.snoc hΓ hA
  | restrict =>
    exact Valid.restrict children.1 _
  | domain =>
    exact Valid.domain children.1 _
  | unit => exact Form.unit
  | marked => exact Form.marked
  | universeForm => exact Form.universe
  | elForm => exact Form.el children.1
  | family =>
    exact Form.family children.1
  | extension =>
    obtain ⟨hB, hTypes, hOverlaps, hMark, _⟩ := children
    exact Form.extension hB hTypes hOverlaps hMark
  | lookup i =>
    exact Valid.variable children.1 i
  | star =>
    exact HasType.star children.1
  | line =>
    exact HasType.line children.1
  | quote => exact HasType.quote children.1 children.2.1
  | eval =>
    obtain ⟨hE, hs, hDomain, hFiber, _⟩ := children
    exact HasType.eval hE hs hDomain hFiber
  | convert =>
    obtain ⟨h, he, hB, _⟩ := children
    exact HasType.convert h he hB
  | reflType =>
    exact TypeEq.refl children.1
  | elQuote => exact TypeEq.elQuote children.1 children.2.1
  | familyEq =>
    obtain ⟨hA, hB, he, _⟩ := children
    exact TypeEq.family hA hB he
  | reflTerm =>
    exact TermEq.refl children.1
  | lineEq =>
    obtain ⟨h, h', le, ge, _⟩ := children
    exact TermEq.line h h' ⟨le, ge⟩
  | falseTermEq =>
    obtain ⟨h, h', hf, _⟩ := children
    exact TermEq.falseGuard h h' hf
  | plain => exact MarkForm.plain
  | fixed =>
    obtain ⟨hB, ho, _⟩ := children
    exact MarkForm.fixed hB ho
  | moving =>
    obtain ⟨hB, ho, _⟩ := children
    exact MarkForm.moving hB ho
  | typesNil =>
    intro _ _ _ h
    cases h
  | typesCons =>
    obtain ⟨head, tail, _⟩ := children
    intro _ _ _ h
    cases h with
    | first => exact head
    | next h => exact tail h
  | rowNil =>
    intro _ _ _ h
    cases h
  | rowCons =>
    obtain ⟨head, tail, _⟩ := children
    intro _ _ _ h
    cases h with
    | first => exact head
    | next h => exact tail h
  | overlapsNil =>
    intro _ _ _ _ _ _ _ h _
    cases h
  | overlapsCons =>
    obtain ⟨head, tail, _⟩ := children
    intro _ _ _ _ _ _ lt h h'
    cases h with
    | first =>
      cases h' with
      | first => exact (Nat.lt_irrefl _ lt).elim
      | next h' => exact head h'
    | next h =>
      cases h' with
      | first => exact (Nat.not_lt_zero _ lt).elim
      | next h' => exact tail (Nat.lt_of_succ_lt_succ lt) h h'
  | patchFirst => exact PatchAt.first
  | patchNext =>
    exact PatchAt.next children.1
  | entails | index | termLiteral | typeLiteral => exact side
  | force =>
    obtain ⟨hΓ, hs, hψ, hpatch, hface, hindex, hu, hA, _⟩ := children
    change Valid _ at hΓ
    change HasType _ _ _ at hs
    change PatchAt _ _ _ _ at hpatch
    change _ = _ at hindex hu hA
    refine ⟨⟨hΓ, ?_⟩, hψ, _, _, ?_, hface, hu, hA⟩
    · rw [hu, hA]
      exact TermEq.forcePatch hs hΓ hψ hpatch hface
    · rw [hindex]
      exact hpatch

/-- A proof-free occurrence forest. Each node stores its rule, ordered children
and following siblings. Scoped syntax and literal requests are in its indices. -/
inductive Forest : List Goal → Type where
  | nil : Forest []
  | cons (rule : Rule premises goal) (children : Forest premises) (rest : Forest goals) :
      Forest (goal :: goals)

/-- Replay visits only the written occurrences and returns exact mathematical
evidence. The local side tests use literal syntax or finite entailment. -/
private def Forest.replay : Forest goals → Option (PLift (HoldsAll goals))
  | .nil => some ⟨True.intro⟩
  | .cons rule children rest => do
    let checkedChildren ← children.replay
    if h : rule.condition then
      let checkedRest ← rest.replay
      pure ⟨And.intro (rule.sound h checkedChildren.down) checkedRest.down⟩
    else
      none

section

variable {k n arity : Nat} {Γ : Block k n} {E : Label k n arity 0} {s : Term k n}
  {tuple : ShapeTuple k arity} {i : Nat} {result : LiteralTerm k n} {type : LiteralType k n}

/-- Replay a closed, scoped forcing request. On success the result includes
ambient validity, the typed equation and the requested ordered position. -/
def verify (proof : Forest [.forced Γ E s tuple i result type]) :
    Option (PLift (ForcedAt Γ E s tuple i result.term type.type)) :=
  proof.replay.map (fun evidence => ⟨evidence.down.1⟩)

theorem verify_sound {proof : Forest [.forced Γ E s tuple i result type]}
    (accepted : (verify proof).isSome = true) : ForcedAt Γ E s tuple i result.term type.type :=
  ((verify proof).get (by simpa using accepted)).down

end

/-- Replay ambient validity and the exact typing at the type indexed by the forest. -/
def verifyTyping {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    (proof : Forest [.valid Γ, .typing Γ t A]) : Option (PLift (CheckedTyping Γ t A)) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyTyping_sound {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    {proof : Forest [.valid Γ, .typing Γ t A]}
    (accepted : (verifyTyping proof).isSome = true) : CheckedTyping Γ t A :=
  ((verifyTyping proof).get (by simpa using accepted)).down

/-- Replay the ambient validity and exact formation of a level-zero decoding. -/
def verifyDecoding {Γ : Block k n} {code : Term k n}
    (proof : Forest [.valid Γ, .form Γ (.el 0 code)]) :
    Option (PLift (CheckedForm Γ (.el 0 code))) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyDecoding_sound {Γ : Block k n} {code : Term k n}
    {proof : Forest [.valid Γ, .form Γ (.el 0 code)]}
    (accepted : (verifyDecoding proof).isSome = true) : CheckedForm Γ (.el 0 code) :=
  ((verifyDecoding proof).get (by simpa using accepted)).down

/-- Replay the ambient validity and both exact endpoints of a type equality. -/
def verifyTypeEq {Γ : Block k n} {A B : TypeAt k n level}
    (proof : Forest [.valid Γ, .typeEq Γ A B]) : Option (PLift (CheckedTypeEq Γ A B)) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyTypeEq_sound {Γ : Block k n} {A B : TypeAt k n level}
    {proof : Forest [.valid Γ, .typeEq Γ A B]}
    (accepted : (verifyTypeEq proof).isSome = true) : CheckedTypeEq Γ A B :=
  ((verifyTypeEq proof).get (by simpa using accepted)).down

/-- A separate mathematical decoration. Side evidence here states entailment or
literal agreement, with no reference to executable acceptance. -/
inductive Decorated : List Goal → Type where
  | nil : Decorated []
  | cons (rule : Rule premises goal) (side : rule.condition)
      (children : Decorated premises) (rest : Decorated goals) : Decorated (goal :: goals)

/-- Forget semantic side evidence while retaining every rule occurrence. -/
def Decorated.erase : Decorated goals → Forest goals
  | .nil => .nil
  | .cons rule _ children rest => .cons rule children.erase rest.erase

/-- Every separately decorated proof in this rule grammar replays. -/
theorem Decorated.replays (proof : Decorated goals) : proof.erase.replay.isSome = true := by
  induction proof with
  | nil => rfl
  | cons rule side children rest childrenIH restIH =>
    cases hc : children.erase.replay with
    | none => simp [hc] at childrenIH
    | some childEvidence =>
      cases hr : rest.erase.replay with
      | none => simp [hr] at restIH
      | some restEvidence =>
        simp [erase, Forest.replay, hc, hr, side]

theorem verify_complete {k n arity : Nat} {Γ : Block k n} {E : Label k n arity 0}
    {s : Term k n} {tuple : ShapeTuple k arity} {i : Nat} {result : LiteralTerm k n}
    {type : LiteralType k n}
    (proof : Decorated [.forced Γ E s tuple i result type]) :
    (verify proof.erase).isSome = true := by
  simpa [verify] using proof.replays

theorem verifyTyping_complete {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    (proof : Decorated [.valid Γ, .typing Γ t A]) :
    (verifyTyping proof.erase).isSome = true := by
  simpa [verifyTyping] using proof.replays

theorem verifyDecoding_complete {Γ : Block k n} {code : Term k n}
    (proof : Decorated [.valid Γ, .form Γ (.el 0 code)]) :
    (verifyDecoding proof.erase).isSome = true := by
  simpa [verifyDecoding] using proof.replays

theorem verifyTypeEq_complete {Γ : Block k n} {A B : TypeAt k n level}
    (proof : Decorated [.valid Γ, .typeEq Γ A B]) :
    (verifyTypeEq proof.erase).isSome = true := by
  simpa [verifyTypeEq] using proof.replays

/-- Successful traversal certifies the very same occurrences, including
the ordered children of every conversion and overlap node. -/
private theorem Forest.decorates (proof : Forest goals)
    (accepted : proof.replay.isSome = true) : ∃ d : Decorated goals, d.erase = proof := by
  induction proof with
  | nil => exact ⟨.nil, rfl⟩
  | cons rule children rest childrenIH restIH =>
    cases hc : children.replay with
    | none => simp [Forest.replay, hc] at accepted
    | some _ =>
      by_cases h : rule.condition
      · cases hr : rest.replay with
        | none => simp [Forest.replay, hc, h, hr] at accepted
        | some _ =>
          obtain ⟨child, rfl⟩ := childrenIH (by simp [hc])
          obtain ⟨tail, rfl⟩ := restIH (by simp [hr])
          exact ⟨.cons rule h child tail, rfl⟩
      · simp [Forest.replay, hc, h] at accepted

/-- A successful certificate has an independent decoration of its exact
occurrence tree. This retains the supplied evidence for later traversal. -/
theorem verify_iff_decorated {k n arity : Nat} {Γ : Block k n} {E : Label k n arity 0}
    {s : Term k n} {tuple : ShapeTuple k arity} {i : Nat} {result : LiteralTerm k n}
    {type : LiteralType k n} (proof : Forest [.forced Γ E s tuple i result type]) :
    (verify proof).isSome = true ↔
      ∃ d : Decorated [.forced Γ E s tuple i result type], d.erase = proof := by
  constructor
  · intro h
    exact proof.decorates (by simpa [verify] using h)
  · rintro ⟨d, rfl⟩
    exact verify_complete d

/-- Typing replay succeeds exactly when the supplied forest has a decoration. -/
theorem verifyTyping_iff_decorated {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    (proof : Forest [.valid Γ, .typing Γ t A]) :
    (verifyTyping proof).isSome = true ↔
      ∃ d : Decorated [.valid Γ, .typing Γ t A], d.erase = proof := by
  constructor
  · intro h
    exact proof.decorates (by simpa [verifyTyping] using h)
  · rintro ⟨d, rfl⟩
    exact verifyTyping_complete d

/-- Decoding succeeds exactly when the supplied occurrence forest, including
the ambient validity proof, has a decoration. -/
theorem verifyDecoding_iff_decorated {Γ : Block k n} {code : Term k n}
    (proof : Forest [.valid Γ, .form Γ (.el 0 code)]) :
    (verifyDecoding proof).isSome = true ↔
      ∃ d : Decorated [.valid Γ, .form Γ (.el 0 code)], d.erase = proof := by
  constructor
  · intro h
    exact proof.decorates (by simpa [verifyDecoding] using h)
  · rintro ⟨d, rfl⟩
    exact verifyDecoding_complete d

/-- Acceptance of a type equality certifies the exact supplied forest. -/
theorem verifyTypeEq_iff_decorated {Γ : Block k n} {A B : TypeAt k n level}
    (proof : Forest [.valid Γ, .typeEq Γ A B]) :
    (verifyTypeEq proof).isSome = true ↔
      ∃ d : Decorated [.valid Γ, .typeEq Γ A B], d.erase = proof := by
  constructor
  · intro h
    exact proof.decorates (by simpa [verifyTypeEq] using h)
  · rintro ⟨d, rfl⟩
    exact verifyTypeEq_complete d

end RzkCore.C1.Verify
