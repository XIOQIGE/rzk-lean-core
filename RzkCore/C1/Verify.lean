import RzkCore.C1.Judgment

/-!
# Explicit C1 replay in a directed root block

Common specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, K §§1,2,6,9 and the local verifier
in N §9. The input is a finite forest of scoped rule occurrences. Each rule
fixes the entire judgment of every child, including its scope and common type.
Those fields are intrinsic indices of the input grammar. At runtime replay checks
the guard, selected index and literal result comparisons at their occurrences.

This fragment covers formation of marked extensions with arbitrary ordered
patch lists, the displayed atomic rules and family conversion, and forced
evaluation at level zero with a variable, line or star result at an atomic
type. The lookup and forcing nodes expand to the checked derived rules
`Valid.variable` and `TermEq.forcePatch`. The latter builds both endpoint
typings by insertion from the checked section, patch and entailment premises.
Validity under domain extension and restriction also uses the corresponding
derived rules. The occurrence forest retains the written premises of these
macros. This replay has no proof search, normalization, abstraction, safety
replay or parser.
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
  | convert {Γ : Block k n} {A : TypeAt k n level} {B : TypeAt k n level} {t : Term k n} : Rule [.typing Γ t A, .typeEq Γ A B, .form Γ B] (.typing Γ t B)
  | reflType {Γ : Block k n} {A : TypeAt k n level} : Rule [.form Γ A] (.typeEq Γ A A)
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

inductive HoldsAll : List Goal → Prop where
  | nil : HoldsAll []
  | cons : goal.holds → HoldsAll rest → HoldsAll (goal :: rest)

private theorem HoldsAll.head (holds : HoldsAll (goal :: rest)) : goal.holds := by
  cases holds with
  | cons h _ => exact h

private theorem HoldsAll.tail (holds : HoldsAll (goal :: rest)) : HoldsAll rest := by
  cases holds with
  | cons _ h => exact h

theorem Rule.sound (rule : Rule prem goal) (side : rule.condition)
    (children : HoldsAll prem) : goal.holds := by
  cases rule with
  | empty => exact Valid.empty
  | snoc =>
    have hΓ := @HoldsAll.head _ _ children
    have hA := @HoldsAll.head _ _ children.tail
    exact Valid.snoc hΓ hA
  | restrict =>
    have hΓ := @HoldsAll.head _ _ children
    exact Valid.restrict hΓ _
  | domain =>
    have hΓ := @HoldsAll.head _ _ children
    exact Valid.domain hΓ _
  | unit => exact Form.unit
  | marked => exact Form.marked
  | universeForm => exact Form.universe
  | family =>
    have h := @HoldsAll.head _ _ children
    exact Form.family h
  | extension =>
    have hB := @HoldsAll.head _ _ children
    have hTypes := @HoldsAll.head _ _ children.tail
    have hOverlaps := @HoldsAll.head _ _ children.tail.tail
    have hMark := @HoldsAll.head _ _ children.tail.tail.tail
    exact Form.extension hB hTypes hOverlaps hMark
  | lookup i =>
    have hΓ := @HoldsAll.head _ _ children
    exact Valid.variable hΓ i
  | star =>
    have h := @HoldsAll.head _ _ children
    exact HasType.star h
  | line =>
    have h := @HoldsAll.head _ _ children
    exact HasType.line h
  | convert =>
    have h := @HoldsAll.head _ _ children
    have he := @HoldsAll.head _ _ children.tail
    have hB := @HoldsAll.head _ _ children.tail.tail
    exact HasType.convert h he hB
  | reflType =>
    have h := @HoldsAll.head _ _ children
    exact TypeEq.refl h
  | familyEq =>
    have hA := @HoldsAll.head _ _ children
    have hB := @HoldsAll.head _ _ children.tail
    have he := @HoldsAll.head _ _ children.tail.tail
    exact TypeEq.family hA hB he
  | reflTerm =>
    have h := @HoldsAll.head _ _ children
    exact TermEq.refl h
  | lineEq =>
    have h := @HoldsAll.head _ _ children
    have h' := @HoldsAll.head _ _ children.tail
    have le := @HoldsAll.head _ _ children.tail.tail
    have ge := @HoldsAll.head _ _ children.tail.tail.tail
    exact TermEq.line h h' ⟨le, ge⟩
  | falseTermEq =>
    have h := @HoldsAll.head _ _ children
    have h' := @HoldsAll.head _ _ children.tail
    have hf := @HoldsAll.head _ _ children.tail.tail
    exact TermEq.falseGuard h h' hf
  | plain => exact MarkForm.plain
  | fixed =>
    have hB := @HoldsAll.head _ _ children
    have ho := @HoldsAll.head _ _ children.tail
    exact MarkForm.fixed hB ho
  | moving =>
    have hB := @HoldsAll.head _ _ children
    have ho := @HoldsAll.head _ _ children.tail
    exact MarkForm.moving hB ho
  | typesNil =>
    intro _ _ _ h
    cases h
  | typesCons =>
    have head := @HoldsAll.head _ _ children
    have tail := @HoldsAll.head _ _ children.tail
    intro _ _ _ h
    cases h with
    | first => exact head
    | next h => exact tail h
  | rowNil =>
    intro _ _ _ h
    cases h
  | rowCons =>
    have head := @HoldsAll.head _ _ children
    have tail := @HoldsAll.head _ _ children.tail
    intro _ _ _ h
    cases h with
    | first => exact head
    | next h => exact tail h
  | overlapsNil =>
    intro _ _ _ _ _ _ _ h _
    cases h
  | overlapsCons =>
    have head := @HoldsAll.head _ _ children
    have tail := @HoldsAll.head _ _ children.tail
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
    have h := @HoldsAll.head _ _ children
    exact PatchAt.next h
  | entails | index | termLiteral | typeLiteral => exact side
  | force =>
    have hΓ := @HoldsAll.head _ _ children
    have hs := @HoldsAll.head _ _ children.tail
    have hψ := @HoldsAll.head _ _ children.tail.tail
    have hpatch := @HoldsAll.head _ _ children.tail.tail.tail
    have hface := @HoldsAll.head _ _ children.tail.tail.tail.tail
    have hindex := @HoldsAll.head _ _ children.tail.tail.tail.tail.tail
    have hu := @HoldsAll.head _ _ children.tail.tail.tail.tail.tail.tail
    have hA := @HoldsAll.head _ _ children.tail.tail.tail.tail.tail.tail.tail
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
  | .nil => some ⟨.nil⟩
  | .cons rule children rest => do
    let checkedChildren ← children.replay
    if h : rule.condition then
      let checkedRest ← rest.replay
      pure ⟨.cons (rule.sound h checkedChildren.down) checkedRest.down⟩
    else
      none

section

variable {k n arity : Nat} {Γ : Block k n} {E : Label k n arity 0} {s : Term k n}
  {tuple : ShapeTuple k arity} {i : Nat} {result : LiteralTerm k n} {type : LiteralType k n}

/-- Replay a closed, scoped forcing request. On success the result includes
ambient validity, the typed equation and the requested ordered position. -/
def verify (proof : Forest [.forced Γ E s tuple i result type]) :
    Option (PLift (ForcedAt Γ E s tuple i result.term type.type)) :=
  proof.replay.map (fun evidence => ⟨evidence.down.head⟩)

theorem verify_sound {proof : Forest [.forced Γ E s tuple i result type]}
    (accepted : (verify proof).isSome = true) : ForcedAt Γ E s tuple i result.term type.type :=
  ((verify proof).get (by simpa using accepted)).down

end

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

end RzkCore.C1.Verify
