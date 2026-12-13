# Bounded soundness for the initial kernel

[Hub #5](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5)
originally covered the 68 constructors of [Derivable](../RzkCore/Judgment.lean) at
`d80f58e2d0ad20a2def662fa18ce36bf1149967d`.
[Hub #815](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/815)
adds a 69th rule. Unchanged-term transport at stable type heads uses equality
of the type traces at each assignment, with no additional model hypothesis.
[Hub #816](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/816)
adds two typed product comparisons. The resulting 71-rule theorem has the
extra `ProductComparison` hypothesis below.
[Hub #825](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/825)
extends the count to 75. The four added comparisons use the same model
contract. Guarded application reuses sortedness, the guard and `atVal`.
A canonical forget has the value of its argument by `coerceVal`.
Consequently it respects equality, fixes an element already typed in
the ambient type, and reflects equality between members of one restriction.
Only `restrictBoundary` identifies this value with the boundary datum,
and that step requires entailment of the face.

For any fixed `L : UniverseLimits`, `M : CCTTWithShapes` and
`I : PartialInterpretation M L`, [Presentation.sound](CoreSoundness.lean)
proves `IsSoundModel I` given the following additional data.

* [Operations.Laws](ValueAlgebra.lean) is an extensional algebra of values
  with membership. Codes are members of the universe at the evaluated
  index. Lower universes, lifting, the maximum rule for Π and Σ, dependent
  introduction, elimination, computation and congruence, based J, Unit,
  guarded products, restrictions and compatible gluing are laws of these
  operations. Function beta requires a typed family, body and argument.
  Path induction is restricted to admissible motives. Requiring J on every
  set function would let a motive test equality with reflexivity and return
  an empty type otherwise, forcing path collapse. Evaluation must take the
  two-binder expressions to admissible motives. The same qualification
  applies to families and bodies in ordinary and shape binders. In
  particular, both Π introduction and beta require admissibility. Otherwise
  two unrestricted lambdas could put the same discriminator into an
  environment and recover it by two applications inside a raw motive.
  The model supplies these predicates and proves closure for denotations
  of expressions. No such closure for arbitrary set functions is inferred.
  Disagreeing branches on an overlap cannot yield a typed glue value.
* `Evaluation` supplies a compositional evaluation into that algebra. It
  totalizes raw syntax but imposes no typing on junk. It supplies satisfying
  assignments, lookup of weakened annotations, ordinary and guarded
  extension, face restriction, cube sorting and tope entailment. Each test
  assignment splits a disjunction and excludes bottom. The equations include
  weakening, single and two-variable path substitution, cube instantiation
  including the guard, and identity-on-values for the canonical cast.
* [ProductComparison](ProductComparison.lean) asks for joint injectivity of
  application on members of a common bounded product with an admissible
  family. Ordinary arguments range over all members of the domain. Shape
  arguments range over all points of the indicated cube satisfying the
  actual guard. An empty guard forces any two members of that product
  to be equal. The model must also
  interpret the newest cube variable and cube weakening correctly under
  every sorted extension of a satisfying assignment. These laws give the
  ordinary and shape product η steps. β alone would allow an extra tag
  ignored by application. For [Hub #705](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/705),
  the additional `ProductComparison.sigma` law requires reconstruction
  from both projections for each member of a bounded dependent sum
  over an admissible family. The two projection β laws constrain
  constructed pairs but leave open the possibility of extra members
  with the same projections. The new hypothesis rules these out.
  An identity proof between applications cannot be passed as a judgmental
  equality. The original FunExt assumption remains a separate obligation.
* `ProductComparison.pointEq` requires a true equality of sorted
  points at a satisfying assignment to identify their point values.
  The earlier entailment law produces a true face. It does not by
  itself relate that truth to the point evaluator. For example, one
  could evaluate points in two coordinates while testing faces only
  on the first. In the horizontal interval example the definition of
  equality of points gives this law directly. Application and dependent
  fiber agreement then follow from the value and substitution equations.
* `Presentation` realizes evaluation in the given split category. A trace
  is a function on satisfying assignments. The context interpreter must
  succeed on scoped contexts with the right telescope depth. Types factor
  through traces, even for raw expressions. Pointwise membership of traces
  gives an actual section carrying the represented value. The classifier at
  every available level must be the given stack type. Its sections decode
  to the type of the represented code. The proof uses `decodeSmall` on this
  very section. Lookup of a variable must read the represented value from
  the telescope, also when the requested classifier is higher. Nonvariable
  interpretation must return an existing section with that value. Inclusions
  are represented by actual type morphisms, preserving encoded sections.
  These are strong representability and interpreter equations. No hypothesis
  takes the soundness of a typing judgment, or injectivity of a type former.

[Evaluation.fundamental](Fundamental.lean) handles context, universe,
variable, Π, Σ, Id, Unit, shape, empty face, disjunction, restriction,
subtyping, both conversion judgments and both typed equalities by explicit
induction. A new constructor leaves a missing case. Bounds on levels and
variable indices are checked independently of the existence of assignments.
The boundary value is part of the restriction operation. The morphism
identified by `Presentation.boundary` is the interpreted explicit forgetful
map. The legacy field `CCTTWithShapes.Restrict` has no boundary argument
and does not specify that operation. The separate [typed boundary
interface](BoundaryValidity.lean) proves local results from a representing
display. The trace model does not assume that all such displays have an
extensional presentation.

`substTerm` and `substCube` give validity after every checked substitution
by composing the kernel substitution theorems with soundness. For comparison
with a particular model arrow, `Change` supplies the equations for reindexing
types and pulling back values on structurally scoped expressions only.
The proof establishes this scope by induction. In particular two substitutions
out of the empty telescope may disagree on the unused index zero. `pullTerm` and `pullCube` then identify the
actual common section for a conversion after substitution using naturality.
The same comparison holds for typed equality, including η, via
`pullTermEq` and `pullCubeEq`. The original and substituted equations use
one interpretation.

[ProductSections](ProductSections.lean) proves the corresponding equality
test on ordinary sections and on guarded bisimplicial sections. Quantify
over arguments **after arbitrary base change**. For ordinary functions
choose the projection and generic member. Their pair is the identity, so
the comparison recovers the two function bodies. For guarded products,
take the projection from the pullback of the domain and use its other
projection as argument. This recovers evaluation on the entire guarded
context. [Two parallel arrows](../tests/conversion-certificate/GenericEdge.lean)
demonstrate the failure of a test using only vertices. To consume these
section theorems in a model one must still identify its evaluations with
the applications in the tests and justify the range of test assignments.

[Examples](Examples/CoreSoundness.lean) inhabit the full contract at all
heights with terminal ordinary fibers and the horizontal interval at degree
(0,0). They instantiate a polymorphic identity, two classifiers for one
variable, an endpoint restriction with a generic restricted variable and
both substitutions. They exclude the opposite endpoint and reject missing
context, type, term and coercion data. For separate, nonconstant local
examples see [ordinary families](Examples/DependentTypes.lean) and
[bisimplicial restrictions](Restriction.lean).

## Comparing finite heights (#700, #1274)

Fix the model, universe arity and valuation. For n ≤ K the restriction in
[HeightComparison](HeightComparison.lean) keeps the exact interpretation
functions and pulls back the stack along the inclusion of the first n
indices. For any judgment derivable at n, `Derivable.raiseHeight` gives a
derivation at K and `PartialInterpretation.valid_prefix_iff` identifies
validity at both heights. The latter theorem transports existing evidence
in either direction. It does not supply a valid interpretation of a
derivation. Reflection uses checked contexts and the classifier bounds
for type formation and invariant type equality.

The [finite example](Examples/FiniteUniverses.lean) substitutes a code
into a family with distinct fibers. Formation of U₁ at level 2 illustrates
why unrestricted reflection fails when the shorter stack ends at level 1.
The [ordinal comparison](../Bridge/RzkBridge/HeightComparison.lean)
preserves the ambient bound, selected names and decoding.

The comparison assumes a short derivation. Computing sufficient heights
still requires tracking subderivations and dependencies, including imports,
conversions and coercions whose intermediate levels can exceed those of
the conclusion. This gives no uniform height for arbitrary valuations,
comparison of independent presentations or type-former closure (#696).
Future rules must preserve the height induction and classifier bounds.

### Names for lower universes (#1280)

A section chosen to name Uᵢ at k and a lift of the name at j can decode
to the same type while remaining distinguishable by a family over the
universe. The [finite model](Examples/FiniteUniverses.lean) exhibits this
using two names for one type. Substitution gives empty and unit fibers.

[LowerCoherence](LowerCoherence.lean) offers a choice for presentations
free to choose higher names. Lift the existing name from i+1 to every
higher level. This preserves decoding, commutes with substitution and
literal prefixes, and leaves the original names unchanged exactly when
they satisfy the triangle `CoherentLower`. An interpreter already using
the direct names needs this condition or a separate comparison of its
dependent operations. No existing interpreter is changed here.

For the [ordinal model](../Bridge/RzkBridge/LowerCoherence.lean) the
triangle follows from the selected tables at fixed ambient bound.
These results do not compare independently built ambient categories.

## Outstanding consumers

* BR-1 (#697) must derive the exact source judgment, including any new
  conversion rules it needs. A successful source audit alone supplies no
  derivation. Feed a verified derivation to `Presentation.sound` at the
  same limits.
* BR-2 (#696, #703) still needs a concrete model, universe closure, stability
  maps, and interpretations of the transitive library assumptions including
  FunExt. Pointwise extensional operations on all traces are restrictive.
  Generalized cells and their natural families may require a different
  presentation and a corresponding induction. In particular, pointwise
  face membership alone does not establish the all-arrows condition in
  [Restriction](Restriction.lean). No Reedy instance is claimed here.
* #530 tracks the full language including modalities, generated rules and
  library replay. These are outside the current induction.

Run `lake --wfail build` and
`lake env lean -DwarningAsError=true tests/soundness/initial.lean` for
the build, examples and dependency audit.
