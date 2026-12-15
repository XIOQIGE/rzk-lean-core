import RzkCore.C1.Judgment

/-!
# Typed dependent pairs in the directed root block

Phase III C1 specification `8c97f8ab716bc372`, reading edition
`d63a8dfb6a436b5d542b22ddfd3334722b48b9c6`, judgments and conversion §§1–3.
The first and second projections return `A` and `B[fst(p)]`. For a pair,
first compute `fst(pair(a,v)) ≡ a : A`. Applying the fixed family to the
reverse equation gives the conversion needed to type `v` at `B[fst(pair(a,v))]`
before constructing the second equation.

`TypeEq.singleInsertion` is the finite one-entry instance of structural §6 in
this judgment presentation. It compares two insertions into the same formed
family at the same level, with every earlier entry and the shape map fixed.
`TypeEq.instantiate` obtains the two endpoint formations by typed insertion.
General functionality, row congruence and context conversion remain under
Hub #1738. Executable replay of these rules is in `RzkCore.C1.Verify`.
-/

namespace RzkCore.C1.Judgment

variable {k n domainLevel bodyLevel : Nat}
  {Γ : Block k n} {A : TypeAt k n domainLevel} {B : TypeAt k (n + 1) bodyLevel}

/-- In a valid block, both instances of a fixed family form by typed insertion. -/
theorem TypeEq.instantiate {a b : Term k n} (hΓ : Valid Γ) (hA : Form Γ A)
    (hB : Form (Γ.snoc A) B) (hab : TermEq Γ a b A) :
    TypeEq Γ (B.subst (Substitution.single a)) (B.subst (Substitution.single b)) :=
  .singleInsertion hA hB hab
    (hB.subst (.single hΓ hab.typings.1)) (hB.subst (.single hΓ hab.typings.2))

/-- The first projection has the domain of its written sum. -/
theorem HasType.projectFirst {p : Term k n} (hp : HasType Γ p (.sigma (.mk A B))) :
    HasType Γ (.fst (.mk A B) p) A :=
  .fst hp.formation.sigmaPremises.1 hp

/-- The second projection has the family instantiated at the first projection. -/
theorem HasType.projectSecond {p : Term k n} (hp : HasType Γ p (.sigma (.mk A B)))
    (hΓ : Valid Γ) :
    HasType Γ (.snd (.mk A B) p) (B.subst (Substitution.single (.fst (.mk A B) p))) :=
  .snd hp (hp.formation.sigmaPremises.2.subst (.single hΓ hp.projectFirst))

/-- First projection beta at the domain of the common annotation. -/
theorem TermEq.computeFst {a v : Term k n} (hS : Form Γ (.sigma (.mk A B)))
    (ha : HasType Γ a A) (hv : HasType Γ v (B.subst (Substitution.single a))) :
    TermEq Γ (.fst (.mk A B) (.pair (.mk A B) a v)) a A := by
  have hp := HasType.pair hS ha hv
  exact .fstBeta hp.projectFirst ha hp

/-- Second projection beta at the substituted second projection result type. -/
theorem TermEq.computeSnd {a v : Term k n} (hΓ : Valid Γ) (hS : Form Γ (.sigma (.mk A B)))
    (ha : HasType Γ a A) (hv : HasType Γ v (B.subst (Substitution.single a))) :
    TermEq Γ (.snd (.mk A B) (.pair (.mk A B) a v)) v
      (B.subst (Substitution.single (.fst (.mk A B) (.pair (.mk A B) a v)))) := by
  have hp := HasType.pair hS ha hv
  have firstBeta := TermEq.computeFst hS ha hv
  have reverseBeta := TermEq.symm ha firstBeta.typings.1 firstBeta
  have fiberEq := TypeEq.instantiate hΓ hS.sigmaPremises.1 hS.sigmaPremises.2 reverseBeta
  exact .sndBeta (hp.projectSecond hΓ) (.convert hv fiberEq fiberEq.formations.2) hp

end RzkCore.C1.Judgment
