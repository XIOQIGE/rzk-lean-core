import RzkCore.C1.DependentSum
import RzkCore.C1.Identity

/-!
# Explicit C1 replay in a directed root block

Common specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, K §§1,2,4,6,9 and the local verifier
in N §9. The input is a finite forest of scoped rule occurrences. Each rule
fixes the entire judgment of every child, including its scope and common type.
Those fields are intrinsic indices of the input grammar. At runtime replay checks
the guard, selected index and literal result comparisons at their occurrences.

This fragment covers formation of marked extensions with arbitrary ordered
patch lists, the displayed atomic rules, level-indexed quotation and decoding,
both composites of explicit lift maps, family conversion, application
congruence at a fixed binder, typed term transitivity, evaluation typing
on admitted tuples, and forced evaluation at any level with exact inserted
indices. The separate literal request compares its atomic result at level
zero. The lookup and forcing nodes expand to `Valid.variable` and
`TermEq.forcePatch`. The latter builds both endpoint typings by insertion
from the checked section, patch and entailment premises.
Validity under domain extension and restriction also uses the corresponding
derived rules. The occurrence forest retains the written premises of these
macros. The theorem `verify_iff_decorated` characterizes success by a decoration
of the exact supplied tree, retaining occurrences for later traversal.
Decoding retains the exact code typing at `Uℓ` and `verifyDecoding` checks the
ambient prefix. The decode-quote rule retains both endpoint formations and
`verifyTypeEq` checks the ambient prefix. The evaluation typing node retains
formation of the written label, section typing, the domain test and formation
of the instantiated fiber.
Directed β checks the written abstraction and body, ambient validity and
an entailment at the actual tuple. Structural weakening can insert new
coordinates before a bound shape block without capturing that block.
Abstraction retains the ordered patch agreements and a separate mark
introduction. A moving observer needs safety throughout the domain. A fixed
observer can also use equality there to a weakened ambient term. A forced
equation may be reused only through the full forcing request.
Sum replay checks the common annotation, the prefix of the bound family and
the second component at the instantiated type. The second projection and its
beta rule use explicit ambient validity to form their result. The beta node
uses only the original pair premises to derive both endpoints via first beta
and fixed-family insertion. A standalone insertion comparison retains the
written family formation, index equality and both instance formations.
Based identity elimination checks the written motive in the endpoint and
path telescope, and types its branch and result at their actual instances.
Its beta rule records the literal reflexivity root.
This replay has no proof search, normalization or parser.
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
structure ForcedAt (Γ : Block k n) (E : Label k n arity level)
    (s : Term k n) (tuple : ShapeTuple k arity) (i : Nat) (u : Term k n)
    (A : TypeAt k n level) : Prop where
  equation : CheckedTermEq Γ (.eval E s tuple) u A
  selection : match E with
    | .mk _ ψ B patches _ =>
      Γ.guard.Entails (ψ.subst tuple.insert) ∧
        ∃ face value, PatchAt patches i face value ∧
          Γ.guard.Entails (face.subst tuple.insert) ∧
          u = instanceTerm value tuple ∧ A = instanceType B tuple

/-- The selected code is checked at `U₀`, with evidence for the written
position and requested fiber level. -/
structure ForcedCodeAt (Γ : Block k n) (E : Label k n arity 1)
    (s : Term k n) (tuple : ShapeTuple k arity) (i fiberLevel : Nat) (u : Term k n) : Prop where
  equation : CheckedTermEq Γ (.eval E s tuple) u (.universe 0)
  level_eq : 1 = fiberLevel
  selection : match E with
    | .mk _ ψ B patches _ =>
      B = .universe 0 ∧ Γ.guard.Entails (ψ.subst tuple.insert) ∧
        ∃ face value, PatchAt patches i face value ∧
          Γ.guard.Entails (face.subst tuple.insert) ∧ u = instanceTerm value tuple

end

/-- Scoped judgments. Patch premises are factored into a list of typings and the
upper triangle of overlaps. The latter is traversed one row at a time. -/
inductive Goal where
  | valid (Γ : Block k n)
  | form (Γ : Block k n) (A : TypeAt k n level)
  | typing (Γ : Block k n) (t : Term k n) (A : TypeAt k n level)
  | typeEq (Γ : Block k n) (A B : TypeAt k n level)
  | termEq (Γ : Block k n) (t u : Term k n) (A : TypeAt k n level)
  | safe (Γ : Block k n) (subject : Term k n)
  | agreements (Γ : Block k n) (body : Term k n) (B : TypeAt k n level)
      (patches : PatchList k n)
  | markIntro (Γ : Block k n) (arity : Nat) (ψ : Tope (k + arity))
      (tag : Mark (k + arity) n) (body : Term (k + arity) n)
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
  | forcedCode (Γ : Block k n) (E : Label k n arity 1) (s : Term k n)
      (tuple : ShapeTuple k arity) (i fiberLevel : Nat) (result : Term k n)
  | forcedInstance (Γ : Block k n) (E : Label k n arity level) (s : Term k n)
      (tuple : ShapeTuple k arity) (i : Nat) (result : Term k n) (type : TypeAt k n level)

def Goal.holds : Goal → Prop
  | .valid Γ => Valid Γ
  | .form Γ A => Form Γ A
  | .typing Γ t A => HasType Γ t A
  | .typeEq Γ A B => TypeEq Γ A B
  | .termEq Γ t u A => TermEq Γ t u A
  | .safe Γ subject => Safe Γ subject
  | .agreements Γ body B patches =>
    ∀ {i face value}, PatchAt patches i face value → TermEq (Γ.restrict face) body value B
  | .markIntro Γ arity ψ tag body => MarkIntro (arity := arity) Γ ψ tag body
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
  | .forcedCode Γ E s tuple i fiberLevel result => ForcedCodeAt Γ E s tuple i fiberLevel result
  | .forcedInstance Γ E s tuple i result type => ForcedAt Γ E s tuple i result type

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
      Rule [.typing Γ code (.universe level)] (.form Γ (.el level code))
  | liftForm {Γ : Block k n} {A : TypeAt k n level} :
      Rule [.form Γ A] (.form Γ (.lift A))
  | family {Γ : Block k n} {t : Term k n} : Rule [.typing Γ t .marked] (.form Γ (.family t))
  | identity {Γ : Block k n} {A : TypeAt k n level} {a b : Term k n} :
      Rule [.form Γ A, .typing Γ a A, .typing Γ b A] (.form Γ (.identity A a b))
  | pi {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel} :
      Rule [.form Γ A, .form (Γ.snoc A) B] (.form Γ (.pi (.mk A B)))
  | lam {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {body : Term k (n + 1)} :
      Rule [.form Γ (.pi (.mk A B)), .typing (Γ.snoc A) body B]
        (.typing Γ (.lam (.mk A B) body) (.pi (.mk A B)))
  /-- The typing of the written function supplies product formation. Validity and
  argument typing supply formation of the substituted codomain by typed insertion. -/
  | app {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {f a : Term k n} :
      Rule [.valid Γ, .typing Γ f (.pi (.mk A B)), .typing Γ a A]
        (.typing Γ (.app (.mk A B) f a) (B.subst (Substitution.single a)))
  | extension {Γ : Block k n} {ψ : Tope (k + arity)} {fiber : TypeAt (k + arity) n level} {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} :
      Rule [.form (Γ.domain arity ψ) fiber,
        .patchTypes (Γ.domain arity ψ) fiber patches,
        .overlaps (Γ.domain arity ψ) fiber patches,
        .mark (Γ.domain arity ψ) fiber tag]
        (.form Γ (.extension (.mk arity ψ fiber patches tag)))
  | sigma {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel} :
      Rule [.form Γ A, .form (Γ.snoc A) B] (.form Γ (.sigma (.mk A B)))
  | pair {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {a v : Term k n} :
      Rule [.form Γ (.sigma (.mk A B)), .typing Γ a A,
        .typing Γ v (B.subst (Substitution.single a))]
        (.typing Γ (.pair (.mk A B) a v) (.sigma (.mk A B)))
  | fst {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {p : Term k n} :
      Rule [.typing Γ p (.sigma (.mk A B))] (.typing Γ (.fst (.mk A B) p) A)
  | snd {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {p : Term k n} :
      Rule [.valid Γ, .typing Γ p (.sigma (.mk A B))]
        (.typing Γ (.snd (.mk A B) p) (B.subst (Substitution.single (.fst (.mk A B) p))))
  | lookup {Γ : Block k n} (i : Fin n) : Rule [.valid Γ] (.typing Γ (.var i) (Γ.lookup i).type)
  | star {Γ : Block k n} : Rule [.form Γ .unit] (.typing Γ .star .unit)
  | line {Γ : Block k n} : Rule [.form Γ .marked] (.typing Γ (.line r) .marked)
  | quote {Γ : Block k n} {A : TypeAt k n level} :
      Rule [.form Γ A, .form Γ (.universe level)] (.typing Γ (.quote A) (.universe level))
  | up {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} :
      Rule [.form Γ (.lift A), .typing Γ t A] (.typing Γ (.up A t) (.lift A))
  | down {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} :
      Rule [.form Γ A, .typing Γ t (.lift A)] (.typing Γ (.down A t) A)
  | identityRefl {Γ : Block k n} {A : TypeAt k n level} {a : Term k n} :
      Rule [.typing Γ a A] (.typing Γ (.refl A a) (.identity A a a))
  | j {Γ : Block k n} {A : TypeAt k n carrierLevel} {N : TypeAt k (n + 2) motiveLevel}
      {a d b e : Term k n} :
      Rule [.valid Γ, .typing Γ a A, .form ((Γ.snoc A).snoc (pathBinder A a)) N,
        .typing Γ d (instantiateMotive N a (.refl A a)), .typing Γ b A,
        .typing Γ e (.identity A a b)]
        (.typing Γ (.j A a N d b e) (instantiateMotive N b e))
  | eval {Γ : Block k n} {ψ : Tope (k + arity)} {fiber : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {s : Term k n} {tuple : ShapeTuple k arity} :
      Rule [.form Γ (.extension (.mk arity ψ fiber patches tag)),
        .typing Γ s (.extension (.mk arity ψ fiber patches tag)),
        .entails Γ.guard (ψ.subst tuple.insert), .form Γ (instanceType fiber tuple)]
        (.typing Γ (.eval (.mk arity ψ fiber patches tag) s tuple) (instanceType fiber tuple))
  | convert {Γ : Block k n} {A : TypeAt k n level} {B : TypeAt k n level} {t : Term k n} : Rule [.typing Γ t A, .typeEq Γ A B, .form Γ B] (.typing Γ t B)
  | reflType {Γ : Block k n} {A : TypeAt k n level} : Rule [.form Γ A] (.typeEq Γ A A)
  | symmType {Γ : Block k n} {A B : TypeAt k n level} :
      Rule [.typeEq Γ A B] (.typeEq Γ B A)
  | elQuote {Γ : Block k n} {A : TypeAt k n level} :
      Rule [.form Γ (.el level (.quote A)), .form Γ A] (.typeEq Γ (.el level (.quote A)) A)
  | elEq {Γ : Block k n} {c d : Term k n} :
      Rule [.termEq Γ c d (.universe level)] (.typeEq Γ (.el level c) (.el level d))
  | transType {Γ : Block k n} {A B C : TypeAt k n level} :
      Rule [.form Γ A, .form Γ C, .typeEq Γ A B, .typeEq Γ B C] (.typeEq Γ A C)
  | familyEq {Γ : Block k n} {t : Term k n} {u : Term k n} : Rule [.form Γ (.family t), .form Γ (.family u), .termEq Γ t u .marked]
      (.typeEq Γ (.family t) (.family u))
  | reflTerm {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} : Rule [.typing Γ t A] (.termEq Γ t t A)
  | symmTerm {Γ : Block k n} {A : TypeAt k n level} {t u : Term k n} :
      Rule [.termEq Γ t u A] (.termEq Γ u t A)
  | transTerm {Γ : Block k n} {A : TypeAt k n level} {t u v : Term k n} :
      Rule [.termEq Γ t u A, .termEq Γ u v A] (.termEq Γ t v A)
  /-- Only the second premise is under the new ordinary binder. -/
  | lamEq {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {t u : Term k (n + 1)} :
      Rule [.form Γ (.pi (.mk A B)), .termEq (Γ.snoc A) t u B]
        (.termEq Γ (.lam (.mk A B) t) (.lam (.mk A B) u) (.pi (.mk A B)))
  /-- The fixed product annotation determines both instances. The argument
  equality supplies the right-to-left conversion by single insertion. -/
  | appEq {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {f g a b : Term k n} :
      Rule [.valid Γ, .termEq Γ f g (.pi (.mk A B)), .termEq Γ a b A]
        (.termEq Γ (.app (.mk A B) f a) (.app (.mk A B) g b) (B.subst (Substitution.single a)))
  /-- Keep the intermediate lift formation visible even when the result is back at A. -/
  | downUp {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} :
      Rule [.form Γ (.lift A), .typing Γ t A] (.termEq Γ (.down A (.up A t)) t A)
  | upDown {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} :
      Rule [.form Γ A, .typing Γ t (.lift A)] (.termEq Γ (.up A (.down A t)) t (.lift A))
  /-- Typed insertion supplies both endpoints at the same substituted codomain. -/
  | piBeta {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {body : Term k (n + 1)} {a : Term k n} :
      Rule [.form Γ (.pi (.mk A B)), .typing (Γ.snoc A) body B, .valid Γ, .typing Γ a A]
        (.termEq Γ (.app (.mk A B) (.lam (.mk A B) body) a)
          (body.subst (Substitution.single a)) (B.subst (Substitution.single a)))
  /-- Structural weakening on a typing. The new guard is conjoined with
  the reindexed standing guard by Block.domain. -/
  | weakenShapes {Γ : Block k n} {A : TypeAt k n level} {t : Term k n}
      (extra : Nat) (χ : Tope (k + extra)) :
      Rule [.typing Γ t A]
        (.typing (Γ.domain extra χ) (t.subst (Substitution.weakenShapes (root k n) extra))
          (A.subst (Substitution.weakenShapes (root k n) extra)))
  /-- As above, in the body scope of a directed abstraction. -/
  | weakenBeforeShapes {Γ : Block k n} {ψ : Tope (k + arity)}
      {B : TypeAt (k + arity) n level} {t : Term (k + arity) n}
      (extra : Nat) (χ : Tope (k + extra)) :
      Rule [.typing (Γ.domain arity ψ) t B]
        (let s := (Substitution.weakenShapes (root k n) extra).extendShapes arity
         .typing ((Γ.domain extra χ).domain arity (ψ.subst s.shapeTuple))
           (t.subst s) (B.subst s))
  /-- Match the complete label twice. Check the domain at the actual
  tuple, then compute both the body and its type at that same tuple. -/
  | shapeBeta {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {body : Term (k + arity) n} (tuple : ShapeTuple k arity) :
      Rule [.typing Γ (.abs (.mk arity ψ B patches tag) body)
              (.extension (.mk arity ψ B patches tag)),
            .typing (Γ.domain arity ψ) body B, .valid Γ, .entails Γ.guard (ψ.subst tuple.insert)]
        (.termEq Γ
          (.eval (.mk arity ψ B patches tag) (.abs (.mk arity ψ B patches tag) body) tuple)
          (instanceTerm body tuple) (instanceType B tuple))
  | jBeta {Γ : Block k n} {A : TypeAt k n carrierLevel} {N : TypeAt k (n + 2) motiveLevel}
      {a d : Term k n} :
      Rule [.valid Γ, .typing Γ a A, .form ((Γ.snoc A).snoc (pathBinder A a)) N,
        .typing Γ d (instantiateMotive N a (.refl A a))]
        (.termEq Γ (.j A a N d a (.refl A a)) d (instantiateMotive N a (.refl A a)))
  | lineEq {Γ : Block k n} {r s : IntervalExpr k} :
      Rule [.typing Γ (.line r) .marked, .typing Γ (.line s) .marked,
        .entails Γ.guard (.le r s), .entails Γ.guard (.le s r)]
        (.termEq Γ (.line r) (.line s) .marked)
  | falseTermEq {Γ : Block k n} {A : TypeAt k n level} {t : Term k n} {u : Term k n} : Rule [.typing Γ t A, .typing Γ u A, .entails Γ.guard .bot] (.termEq Γ t u A)
  | singleInsertion {Γ : Block k n} {A : TypeAt k n domainLevel}
      {B : TypeAt k (n + 1) bodyLevel} {a b : Term k n} :
      Rule [.form Γ A, .form (Γ.snoc A) B, .termEq Γ a b A,
        .form Γ (B.subst (Substitution.single a)), .form Γ (B.subst (Substitution.single b))]
        (.typeEq Γ (B.subst (Substitution.single a)) (B.subst (Substitution.single b)))
  | fstBeta {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {a v : Term k n} :
      Rule [.form Γ (.sigma (.mk A B)), .typing Γ a A,
        .typing Γ v (B.subst (Substitution.single a))]
        (.termEq Γ (.fst (.mk A B) (.pair (.mk A B) a v)) a A)
  | sndBeta {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}
      {a v : Term k n} :
      Rule [.valid Γ, .form Γ (.sigma (.mk A B)), .typing Γ a A,
        .typing Γ v (B.subst (Substitution.single a))]
        (.termEq Γ (.snd (.mk A B) (.pair (.mk A B) a v)) v
          (B.subst (Substitution.single (.fst (.mk A B) (.pair (.mk A B) a v)))))
  | plain {Γ : Block k n} {A : TypeAt k n level} : Rule [] (.mark Γ A .plain)
  | fixed {Γ : Block k n} {A : TypeAt k n level} {observer : Term k (n + 1)} :
      Rule [.form Γ A, .typing (Γ.snoc A) observer .marked] (.mark Γ A (.fixed observer))
  | moving {Γ : Block k n} {A : TypeAt k n level} {observer : Term k (n + 1)} :
      Rule [.form Γ A, .typing (Γ.snoc A) observer .marked] (.mark Γ A (.moving observer))
  | forcedEquation {Γ : Block k n} {E : Label k n arity 0} {s : Term k n}
      {tuple : ShapeTuple k arity} {position : Nat}
      {result : LiteralTerm k n} {type : LiteralType k n} :
      Rule [.forced Γ E s tuple position result type]
        (.termEq Γ (.eval E s tuple) result.term type.type)
  | forcedCodeEquation {Γ : Block k n} {E : Label k n arity 1} {s : Term k n}
      {tuple : ShapeTuple k arity} {position fiberLevel : Nat} {result : Term k n} :
      Rule [.forcedCode Γ E s tuple position fiberLevel result]
        (.termEq Γ (.eval E s tuple) result (.universe 0))
  | instanceEquation {Γ : Block k n} {E : Label k n arity level} {s result : Term k n}
      {tuple : ShapeTuple k arity} {position : Nat} {type : TypeAt k n level} :
      Rule [.forcedInstance Γ E s tuple position result type]
        (.termEq Γ (.eval E s tuple) result type)
  | agreementsNil {Γ : Block k n} {body : Term k n} {B : TypeAt k n level} :
      Rule [] (.agreements Γ body B .nil)
  | agreementsCons {Γ : Block k n} {body value : Term k n} {B : TypeAt k n level}
      {φ : Tope k} {tail : PatchList k n} :
      Rule [.termEq (Γ.restrict φ) body value B, .agreements Γ body B tail]
        (.agreements Γ body B (.cons φ value tail))
  | safeLine {Γ : Block k n} {r : IntervalExpr k} :
      Rule [.typing Γ (.line r) .marked] (.safe Γ (.line r))
  | safeEq {Γ : Block k n} {t u : Term k n} :
      Rule [.typing Γ u .marked, .safe Γ t, .termEq Γ t u .marked] (.safe Γ u)
  | safeMoving {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {observer : Term (k + arity) (n + 1)}
      {s : Term k n} {tuple : ShapeTuple k arity} :
      Rule [.typing Γ (observationAt observer tuple
          (.eval (.mk arity ψ B patches (.moving observer)) s tuple)) .marked,
        .typing Γ (.eval (.mk arity ψ B patches (.moving observer)) s tuple) (instanceType B tuple),
        .typing Γ s (.extension (.mk arity ψ B patches (.moving observer))),
        .entails Γ.guard (ψ.subst tuple.insert)]
        (.safe Γ (observationAt observer tuple
          (.eval (.mk arity ψ B patches (.moving observer)) s tuple)))
  | introPlain {Γ : Block k n} {ψ : Tope (k + arity)} {body : Term (k + arity) n} :
      Rule [] (.markIntro Γ arity ψ .plain body)
  | introMoving {Γ : Block k n} {ψ : Tope (k + arity)}
      {observer : Term (k + arity) (n + 1)} {body : Term (k + arity) n} :
      Rule [.safe (Γ.domain arity ψ) (observation observer body)]
        (.markIntro Γ arity ψ (.moving observer) body)
  | introFixedSafe {Γ : Block k n} {ψ : Tope (k + arity)}
      {observer : Term (k + arity) (n + 1)} {body : Term (k + arity) n} :
      Rule [.safe (Γ.domain arity ψ) (observation observer body)]
        (.markIntro Γ arity ψ (.fixed observer) body)
  | introFixedConstant {Γ : Block k n} {ψ : Tope (k + arity)}
      {observer : Term (k + arity) (n + 1)} {body : Term (k + arity) n} {d : Term k n} :
      Rule [.typing Γ d .marked, .termEq (Γ.domain arity ψ) (observation observer body)
        (d.subst (Substitution.weakenShapes (root k n) arity)) .marked]
        (.markIntro Γ arity ψ (.fixed observer) body)
  | abs {Γ : Block k n} {ψ : Tope (k + arity)} {B : TypeAt (k + arity) n level}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} {body : Term (k + arity) n} :
      Rule [.form Γ (.extension (.mk arity ψ B patches tag)),
        .typing (Γ.domain arity ψ) body B,
        .agreements (Γ.domain arity ψ) body B patches,
        .markIntro Γ arity ψ tag body]
        (.typing Γ (.abs (.mk arity ψ B patches tag) body)
          (.extension (.mk arity ψ B patches tag)))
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
  | forceCode {Γ : Block k n} {t : Term k n} {ψ : Tope (k + arity)}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n} {tuple : ShapeTuple k arity}
      {face : Tope (k + arity)} {value : Term (k + arity) n} (candidate : Nat) :
      Rule [.valid Γ, .typing Γ t (.extension (.mk arity ψ (.universe 0) patches tag)),
        .entails Γ.guard (ψ.subst tuple.insert), .patchAt patches candidate face value,
        .entails Γ.guard (face.subst tuple.insert), .index requested candidate, .index 1 fiberLevel]
        (.forcedCode Γ (.mk arity ψ (.universe 0) patches tag) t tuple requested fiberLevel
          (instanceTerm value tuple))
  /-- Keep the selected occurrence even for nonliteral endpoints. Both the result
  and its type are the actual insertions, fixed by the conclusion indices. -/
  | forceInstance {Γ : Block k n} {t : Term k n} {ψ : Tope (k + arity)}
      {patches : PatchList (k + arity) n} {tag : Mark (k + arity) n}
      {fiber : TypeAt (k + arity) n level} {tuple : ShapeTuple k arity}
      {face : Tope (k + arity)} {value : Term (k + arity) n} (candidate : Nat) :
      Rule [.valid Γ, .typing Γ t (.extension (.mk arity ψ fiber patches tag)),
        .entails Γ.guard (ψ.subst tuple.insert), .patchAt patches candidate face value,
        .entails Γ.guard (face.subst tuple.insert), .index requested candidate]
        (.forcedInstance Γ (.mk arity ψ fiber patches tag) t tuple requested
          (instanceTerm value tuple) (instanceType fiber tuple))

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
  | liftForm => exact Form.lift children.1
  | family =>
    exact Form.family children.1
  | identity =>
    obtain ⟨hA, ha, hb, _⟩ := children
    exact Form.identity hA ha hb
  | pi =>
    obtain ⟨hA, hB, _⟩ := children
    exact Form.pi hA hB
  | lam =>
    obtain ⟨hPi, hBody, _⟩ := children
    exact HasType.lam hPi hBody
  | app =>
    obtain ⟨hΓ, hf, ha, _⟩ := children
    exact HasType.apply hf hΓ ha
  | extension =>
    obtain ⟨hB, hTypes, hOverlaps, hMark, _⟩ := children
    exact Form.extension hB hTypes hOverlaps hMark
  | sigma => exact Form.sigma children.1 children.2.1
  | pair =>
    obtain ⟨hS, ha, hv, _⟩ := children
    exact HasType.pair hS ha hv
  | fst => exact HasType.projectFirst children.1
  | snd => exact HasType.projectSecond children.2.1 children.1
  | lookup i =>
    exact Valid.variable children.1 i
  | star =>
    exact HasType.star children.1
  | line =>
    exact HasType.line children.1
  | quote => exact HasType.quote children.1 children.2.1
  | up => exact HasType.up children.1 children.2.1
  | down => exact HasType.down children.1 children.2.1
  | identityRefl => exact HasType.identityReflexivity children.1
  | j =>
    obtain ⟨hΓ, ha, hN, hd, hb, he, _⟩ := children
    exact HasType.eliminateIdentity hΓ ha hN hd hb he
  | eval =>
    obtain ⟨hE, hs, hDomain, hFiber, _⟩ := children
    exact HasType.eval hE hs hDomain hFiber
  | convert =>
    obtain ⟨h, he, hB, _⟩ := children
    exact HasType.convert h he hB
  | reflType =>
    exact TypeEq.refl children.1
  | symmType =>
    have h : TypeEq .. := children.1
    exact TypeEq.symm h.formations.2 h.formations.1 h
  | elQuote => exact TypeEq.elQuote children.1 children.2.1
  | elEq =>
    have h : TermEq _ _ _ (.universe _) := children.1
    exact TypeEq.el (.el h.typings.1) (.el h.typings.2) h
  | transType =>
    obtain ⟨hA, hC, hAB, hBC, _⟩ := children
    exact TypeEq.trans hA hC hAB hBC
  | familyEq =>
    obtain ⟨hA, hB, he, _⟩ := children
    exact TypeEq.family hA hB he
  | reflTerm =>
    exact TermEq.refl children.1
  | symmTerm =>
    have h : TermEq .. := children.1
    exact TermEq.symm h.typings.2 h.typings.1 h
  | transTerm =>
    have h : TermEq .. := children.1
    have k : TermEq .. := children.2.1
    exact TermEq.trans h.typings.1 k.typings.2 h k
  | lamEq => exact TermEq.abstractCongr children.1 children.2.1
  | appEq => exact TermEq.applyCongr children.1 children.2.1 children.2.2.1
  | downUp => exact TermEq.computeDownUp children.1 children.2.1
  | upDown => exact TermEq.computeUpDown children.1 children.2.1
  | piBeta =>
    obtain ⟨hPi, hBody, hΓ, ha, _⟩ := children
    exact TermEq.computeLam (HasType.lam hPi hBody) hBody hΓ ha
  | weakenShapes extra χ => exact HasType.weakenShapes children.1 χ
  | weakenBeforeShapes extra χ => exact HasType.weakenBeforeShapes children.1 χ
  | shapeBeta tuple =>
    obtain ⟨hAbs, hBody, hΓ, hψ, _⟩ := children
    exact TermEq.computeAbs hAbs hBody hΓ hψ
  | jBeta =>
    obtain ⟨hΓ, ha, hN, hd, _⟩ := children
    exact TermEq.computeJ hΓ ha hN hd
  | lineEq =>
    obtain ⟨h, h', le, ge, _⟩ := children
    exact TermEq.line h h' ⟨le, ge⟩
  | falseTermEq =>
    obtain ⟨h, h', hf, _⟩ := children
    exact TermEq.falseGuard h h' hf
  | singleInsertion =>
    obtain ⟨hA, hB, hab, hLeft, hRight, _⟩ := children
    exact TypeEq.singleInsertion hA hB hab hLeft hRight
  | fstBeta =>
    obtain ⟨hS, ha, hv, _⟩ := children
    exact TermEq.computeFst hS ha hv
  | sndBeta =>
    obtain ⟨hΓ, hS, ha, hv, _⟩ := children
    exact TermEq.computeSnd hΓ hS ha hv
  | plain => exact MarkForm.plain
  | fixed =>
    obtain ⟨hB, ho, _⟩ := children
    exact MarkForm.fixed hB ho
  | moving =>
    obtain ⟨hB, ho, _⟩ := children
    exact MarkForm.moving hB ho
  | forcedEquation | instanceEquation =>
    have result : ForcedAt .. := children.1
    exact result.equation.derives
  | forcedCodeEquation =>
    have result : ForcedCodeAt .. := children.1
    exact result.equation.derives
  | agreementsNil =>
    intro _ _ _ h
    cases h
  | agreementsCons =>
    obtain ⟨head, tail, _⟩ := children
    intro _ _ _ h
    cases h with
    | first => exact head
    | next h => exact tail h
  | safeLine => exact Safe.line children.1
  | safeEq =>
    obtain ⟨typed, safe, same, _⟩ := children
    exact Safe.eq typed safe same
  | safeMoving =>
    obtain ⟨typed, evaluated, head, admitted, _⟩ := children
    exact Safe.movingEval typed evaluated head admitted
  | introPlain => exact MarkIntro.plain
  | introMoving => exact MarkIntro.moving children.1
  | introFixedSafe => exact MarkIntro.fixedSafe children.1
  | introFixedConstant => exact MarkIntro.fixedConstant children.1 children.2.1
  | abs =>
    obtain ⟨formed, typed, agree, intro, _⟩ := children
    exact HasType.abs formed typed agree intro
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
  | forceCode =>
    obtain ⟨hΓ, hs, hψ, hpatch, hface, hindex, hlevel, _⟩ := children
    change _ = _ at hindex
    exact ⟨⟨hΓ, TermEq.forcePatch hs hΓ hψ hpatch hface⟩, hlevel,
      rfl, hψ, _, _, hindex.symm ▸ hpatch, hface, rfl⟩
  | forceInstance =>
    obtain ⟨hΓ, hs, hψ, hpatch, hface, hindex, _⟩ := children
    change _ = _ at hindex
    exact ⟨⟨hΓ, TermEq.forcePatch hs hΓ hψ hpatch hface⟩, hψ, _, _,
      hindex.symm ▸ hpatch, hface, rfl, rfl⟩

/-- A proof-free occurrence forest. Each node stores its rule, ordered children
and following siblings. Scoped syntax and literal requests are in its indices. -/
inductive Forest : List Goal → Type where
  | nil : Forest []
  | cons (rule : Rule premises goal) (children : Forest premises) (rest : Forest goals) :
      Forest (goal :: goals)

/-- Replay visits only the written occurrences and returns exact mathematical
evidence for the listed goals. It checks ambient validity only where a
validity premise is written. The local side tests use literal syntax or
finite entailment. -/
def Forest.replay : Forest goals → Option (PLift (HoldsAll goals))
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

/-- Replay a forcing request whose output is indexed by actual insertion. -/
def verifyForcedInstance {Γ : Block k n} {E : Label k n arity level} {s result : Term k n}
    {tuple : ShapeTuple k arity} {i : Nat} {A : TypeAt k n level}
    (proof : Forest [.forcedInstance Γ E s tuple i result A]) :
    Option (PLift (ForcedAt Γ E s tuple i result A)) :=
  proof.replay.map (fun evidence => ⟨evidence.down.1⟩)

theorem verifyForcedInstance_sound {Γ : Block k n} {E : Label k n arity level} {s result : Term k n}
    {tuple : ShapeTuple k arity} {i : Nat} {A : TypeAt k n level}
    {proof : Forest [.forcedInstance Γ E s tuple i result A]}
    (accepted : (verifyForcedInstance proof).isSome = true) : ForcedAt Γ E s tuple i result A :=
  ((verifyForcedInstance proof).get (by simpa using accepted)).down

/-- Replay selection at the explicitly written position and fiber level. -/
def verifyForcedCode {Γ : Block k n} {E : Label k n arity 1} {s result : Term k n}
    {tuple : ShapeTuple k arity} {i fiberLevel : Nat}
    (proof : Forest [.forcedCode Γ E s tuple i fiberLevel result]) :
    Option (PLift (ForcedCodeAt Γ E s tuple i fiberLevel result)) :=
  proof.replay.map (fun evidence => ⟨evidence.down.1⟩)

theorem verifyForcedCode_sound {Γ : Block k n} {E : Label k n arity 1} {s result : Term k n}
    {tuple : ShapeTuple k arity} {i fiberLevel : Nat}
    {proof : Forest [.forcedCode Γ E s tuple i fiberLevel result]}
    (accepted : (verifyForcedCode proof).isSome = true) : ForcedCodeAt Γ E s tuple i fiberLevel result :=
  ((verifyForcedCode proof).get (by simpa using accepted)).down

/-- Replay ambient validity and the exact typing at the type indexed by the forest. -/
def verifyTyping {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    (proof : Forest [.valid Γ, .typing Γ t A]) : Option (PLift (CheckedTyping Γ t A)) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyTyping_sound {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    {proof : Forest [.valid Γ, .typing Γ t A]}
    (accepted : (verifyTyping proof).isSome = true) : CheckedTyping Γ t A :=
  ((verifyTyping proof).get (by simpa using accepted)).down

/-- Replay ambient validity and formation of the exact decoding at its written level. -/
def verifyDecoding {Γ : Block k n} {code : Term k n}
    (proof : Forest [.valid Γ, .form Γ (.el level code)]) :
    Option (PLift (CheckedForm Γ (.el level code))) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyDecoding_sound {Γ : Block k n} {code : Term k n}
    {proof : Forest [.valid Γ, .form Γ (.el level code)]}
    (accepted : (verifyDecoding proof).isSome = true) : CheckedForm Γ (.el level code) :=
  ((verifyDecoding proof).get (by simpa using accepted)).down

/-- Replay the ambient validity and both exact endpoints of a type equality. -/
def verifyTypeEq {Γ : Block k n} {A B : TypeAt k n level}
    (proof : Forest [.valid Γ, .typeEq Γ A B]) : Option (PLift (CheckedTypeEq Γ A B)) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyTypeEq_sound {Γ : Block k n} {A B : TypeAt k n level}
    {proof : Forest [.valid Γ, .typeEq Γ A B]}
    (accepted : (verifyTypeEq proof).isSome = true) : CheckedTypeEq Γ A B :=
  ((verifyTypeEq proof).get (by simpa using accepted)).down

/-- Replay the ambient validity and both exact endpoints of a term equality. -/
def verifyTermEq {Γ : Block k n} {t u : Term k n} {A : TypeAt k n level}
    (proof : Forest [.valid Γ, .termEq Γ t u A]) : Option (PLift (CheckedTermEq Γ t u A)) :=
  proof.replay.map (fun evidence => ⟨⟨evidence.down.1, evidence.down.2.1⟩⟩)

theorem verifyTermEq_sound {Γ : Block k n} {t u : Term k n} {A : TypeAt k n level}
    {proof : Forest [.valid Γ, .termEq Γ t u A]}
    (accepted : (verifyTermEq proof).isSome = true) : CheckedTermEq Γ t u A :=
  ((verifyTermEq proof).get (by simpa using accepted)).down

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

theorem verifyForcedCode_complete {Γ : Block k n} {E : Label k n arity 1} {s result : Term k n}
    {tuple : ShapeTuple k arity} {i fiberLevel : Nat}
    (proof : Decorated [.forcedCode Γ E s tuple i fiberLevel result]) :
    (verifyForcedCode proof.erase).isSome = true := by
  simpa [verifyForcedCode] using proof.replays

theorem verifyTyping_complete {Γ : Block k n} {t : Term k n} {A : TypeAt k n level}
    (proof : Decorated [.valid Γ, .typing Γ t A]) :
    (verifyTyping proof.erase).isSome = true := by
  simpa [verifyTyping] using proof.replays

theorem verifyDecoding_complete {Γ : Block k n} {code : Term k n}
    (proof : Decorated [.valid Γ, .form Γ (.el level code)]) :
    (verifyDecoding proof.erase).isSome = true := by
  simpa [verifyDecoding] using proof.replays

theorem verifyTypeEq_complete {Γ : Block k n} {A B : TypeAt k n level}
    (proof : Decorated [.valid Γ, .typeEq Γ A B]) :
    (verifyTypeEq proof.erase).isSome = true := by
  simpa [verifyTypeEq] using proof.replays

theorem verifyTermEq_complete {Γ : Block k n} {t u : Term k n} {A : TypeAt k n level}
    (proof : Decorated [.valid Γ, .termEq Γ t u A]) :
    (verifyTermEq proof.erase).isSome = true := by
  simpa [verifyTermEq] using proof.replays

/-- Successful traversal certifies the very same occurrences, including
the ordered children of every conversion and overlap node. -/
private theorem Forest.replay_cons {rule : Rule premises goal}
    {children : Forest premises} {rest : Forest goals}
    (pass : (Forest.cons rule children rest).replay.isSome = true) :
    children.replay.isSome = true ∧ rule.condition ∧ rest.replay.isSome = true := by
  cases hc : children.replay with
  | none => simp [Forest.replay, hc] at pass
  | some _ =>
    by_cases h : rule.condition
    · cases hr : rest.replay with
      | none => simp [Forest.replay, hc, hr, h] at pass
      | some _ => exact ⟨rfl, h, rfl⟩
    · simp [Forest.replay, hc, h] at pass

/-- Reconstruct the local side evidence of a successfully replayed forest. -/
def Forest.decorate (proof : Forest goals) (pass : proof.replay.isSome = true) :
    { d : Decorated goals // d.erase = proof } :=
  match proof with
  | .nil => ⟨.nil, rfl⟩
  | .cons rule children rest =>
    have evidence := Forest.replay_cons pass
    let child := children.decorate evidence.1
    let tail := rest.decorate evidence.2.2
    ⟨.cons rule evidence.2.1 child.val tail.val, by simp [Decorated.erase, child.property, tail.property]⟩

private theorem Forest.decorates (proof : Forest goals)
    (pass : proof.replay.isSome = true) : ∃ d : Decorated goals, d.erase = proof :=
  ⟨(proof.decorate pass).val, (proof.decorate pass).property⟩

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

/-- A certificate for a nonliteral endpoint must decorate every written premise. -/
theorem verifyForcedInstance_iff_decorated {Γ : Block k n} {E : Label k n arity level}
    {s result : Term k n} {tuple : ShapeTuple k arity} {i : Nat} {A : TypeAt k n level}
    (proof : Forest [.forcedInstance Γ E s tuple i result A]) :
    (verifyForcedInstance proof).isSome = true ↔
      ∃ d : Decorated [.forcedInstance Γ E s tuple i result A], d.erase = proof := by
  constructor
  · intro h
    exact proof.decorates (by simpa [verifyForcedInstance] using h)
  · rintro ⟨d, rfl⟩
    simpa [verifyForcedInstance] using d.replays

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
    (proof : Forest [.valid Γ, .form Γ (.el level code)]) :
    (verifyDecoding proof).isSome = true ↔
      ∃ d : Decorated [.valid Γ, .form Γ (.el level code)], d.erase = proof := by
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

/-- Acceptance of a term equality certifies the exact supplied forest. -/
theorem verifyTermEq_iff_decorated {Γ : Block k n} {t u : Term k n} {A : TypeAt k n level}
    (proof : Forest [.valid Γ, .termEq Γ t u A]) :
    (verifyTermEq proof).isSome = true ↔
      ∃ d : Decorated [.valid Γ, .termEq Γ t u A], d.erase = proof := by
  constructor
  · intro h
    exact proof.decorates (by simpa [verifyTermEq] using h)
  · rintro ⟨d, rfl⟩
    exact verifyTermEq_complete d

end RzkCore.C1.Verify
