# Reedy model and transport package

The repository root builds the `RzkCore` and abstract `Semantics` libraries on Lean 4.35.0. This downstream package imports them through the parent path and imports the analytic foundation at the full commit pinned in `lakefile.toml`. The two Lake manifests give the dependency graphs for their respective builds.

```sh
lake build
cd Bridge
lake build
```

The parent and downstream commands start from the root of a fresh checkout. The analytic foundation pins Mathlib to v4.35.0. Use a replacement foundation pin only after verifying the imports and the downstream build on the shared Lean toolchain.

Concrete Reedy semantics and comparisons with the analytic realization belong here. The foundation owns reusable theorems about simplicial sets, Reedy fibrations and complete Segal spaces. The parent `Semantics` library owns the abstract split comprehension operations used to specify what the concrete model must implement. The parent package has an empty Lake dependency list.

The analytic foundation's `BisimplicialSet` is `SimplicialObject SSet`. It has the identity and composition laws in each direction. `Semantics.BisimplicialSet` stores bisimplices and restriction operations, with the laws recorded by `IsDiagram`. The Bridge uses the lawful foundation type directly. [Foundation theorem at the pin](https://github.com/higher-category-formalization/lean-formalizations/blob/db44b88b44d9e2020a6b55a57e3ff26b874a93ab/LeanFormalizations/CompleteSegalSpaces/CompleteSegalPullbacks.lean#L40-L50)

## Analytic targets for transport

The former lock `0bb4217` predates both target modules. The published
foundation `893ee2f` and the selected descendant `db44b88` have identical
`Finality` and `YonedaEvaluation` sources, Lean toolchain and dependency
manifest. The Bridge lock uses the latter revision.

From `Bridge`, build the modules before running the standalone test.

```sh
lake --wfail build LeanFormalizations.CompleteSegalSpaces.Finality LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
lake env lean -DwarningAsError=true tests/TransportTargets.lean
```

The test checks finality of the constant vertex in the functor object.
It also checks the map from the vertical slice mapping space to the
strict fiber and its value on the identity section after projection.
Transporting a checked source proof to these targets remains open in
[Hub #707](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/707)
and [Hub #706](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/706).

## Small Reedy displays

`RzkBridge.BisimplicialPullback` sends any actual cartesian square to a
pullback of types in each bidegree. Over a specified bisimplex of the
new base, the two pullback legs identify the projection fiber with the
corresponding fiber of the original display. The equivalence commutes
with restriction in the horizontal and vertical directions, using the
natural identification of the new basepoint. The resulting small Reedy
display has the original cardinal bound after the explicit universe
lifts. Its cartesian square records the two actual projections.

Run `lake env lean tests/Fibers.lean` from `Bridge`. The example pulls
back a discrete two-point base along the transposition. The two fibers
are inhabited and empty at different vertices, and both satisfy the
finite size bound. The fiber comparison itself uses only the cartesian
square. The Reedy package adds the original fibration hypothesis and the
analytic foundation's pullback theorem.

## Split comprehension

`RzkBridge.SplitDisplays` uses a local universe presentation. A type
over a bisimplicial context gives a small relative Reedy display and a
name into its base. Each actual display has an identity-named
presentation. The chosen context extension is the geometric pullback
of the display along the name, and morphisms of types are maps of
these extensions over the context. The context category has a terminal
object, and extension over a Reedy-fibrant context preserves fibrancy.
[Context tower and source audit](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/552#issuecomment-7627182917)

Reindexing keeps the display and precomposes the name, so the type
equalities come from categorical identity and associativity. The
cartesian map composes the context projection with the substitution
and retains the coordinate in the original display. Its type transports
preserve both projections. The jointly monic projections prove the
identity and composition equations in `Semantics.Comprehension`.
Independent geometric pullbacks are compared by a canonical isomorphism
over both legs. The concrete fiber equivalence supplies the size bound.

Run `lake env lean tests/SplitDisplays.lean` from `Bridge`. The example
uses a discrete two-point base with one and two points in its respective
fibers. It compares the two successive base changes with the composite
name, recovers the chosen section from the generic term, and checks
both projections at degree zero. The two points over the larger fiber
keep the same base and distinct display coordinates. The test's weighted-limit helper adapts Keima Akasaka's proof under
the retained MIT grant. [Upstream notice](tests/LEAN-FORMALIZATIONS-LICENSE-MIT)

Type former
closure, shape interpretation and the universe classifiers remain
separate stages of the construction.

## Ordinal display presentations

Replacing each fiber with the carrier of its initial ordinal gives an
actual bisimplicial display isomorphic to the original over its base.
The two simplicial actions are conjugated by the chosen fiber
bijections. The projection retains the base coordinate, and the
relative Reedy condition and cardinal bound pass through the
cartesian comparison. Base change preserves the initial ordinal of
the fiber at the image bisimplex.

Exact decoding of all raw `NamedDisplay` values exceeds the size
budget for a nested universe. Over the discrete one-point context,
every point of an upper-bound-sized base names a distinct small
identity display, with singleton fibers. Distinct decodings require
distinct sections of the lower classifier. Evaluation at bidegree
zero embeds all those sections in a fiber of the lower classifier,
contradicting its strict upper-level size bound. The theorem applies
to any classification domain containing all those names. A selected
presentation must constrain the actual represented data, including
the names admitted for its types.

## Classifying maps with selected coordinates

Fix cardinals `κ ≤ μ` in the universe of the cells. Each fiber of size
strictly below `κ` can be labeled by an initial segment of the ordinal
of `μ`. A table records the cuts and the graphs of restriction in both
directions. Realizability asks for a small Reedy display and charts
giving exactly this table. It keeps the witnesses in a proposition.

`ordinalCodes κ μ` evaluates the presheaf of realizable tables on
representable bisimplices. A charted display gives a map into these
codes by restriction. Reading at the identity pairs recovers the
original table, and pullback acts by precomposition. Conversely,
a map into the codes gives a table realizable on each bisimplex.
The locality lemmas test the Reedy condition and the strict fiber
bound on a given projection by its pullbacks to those bisimplices.

For an existing cartesian extension over a mono, the extended charts
recover the old classifying map exactly. Run
`lake env lean tests/OrdinalCodes.lean` from `Bridge` to check this
on the inclusion of one endpoint into the discrete two-point space.

## The generic small relative Reedy fibration

The local tables determine a unique simplicial action on each interval
of labels. The total space has cells consisting of a base cell and a
label in its interval. Local comparison with the charted projections
proves the relative Reedy condition and the strict cardinal bound.
This gives a natural equivalence between realizable tables and maps
into the codes. Decoding the identity yields the generic projection.
Every charted display is its pullback along the classifying map.
The strict round trip recovers the table. The comparison with the
original total space is an isomorphism over the base.

The extended `tests/SplitDisplays.lean` checks two successive base
changes and the table round trip. It distinguishes the singleton
fiber over false from the two-point fiber over true inside the
generic family.

For `κ ≤ μ`, `ordinalCodes_fibrant_iff` identifies fibrancy of the
space of codes with extending actual small Reedy displays across
the exterior boundary–horn generators. In one direction the chart
extension preserves the prescribed map. In the other direction
a lift into the codes gives an extension by decoding it.

For infinite κ, `extendsSmallReedyDisplays` proves this extension
property directly on the generators. Thus `ordinalCodes_fibrant`
gives Reedy fibrancy for κ ≤ μ. The broader result for acyclic
cofibrations in elegant Reedy presheaves uses a matching-object
induction and the universe of small Kan fibrations.
[Shulman, Lemma 6.3 and Theorem 6.4](https://arxiv.org/pdf/1307.6248v2#page=21)
· [Track 05 classifier work](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/690)

Run `lake env lean tests/ReedyClassifiers.lean` from `Bridge` to
replay the finite size obstruction and preservation of two distinct
coordinates in the same fiber.

## Lifting a vertical homotopy relative to a subobject

At each horizontal degree, the cylinder of X is the product of that
row with Δ[1]. Fix a monomorphism i from A into X, a Reedy fibration
p from E to B and a homotopy H on X with values in B. Choose either
vertex e of Δ[1]. Supply lifts of H on the entire cylinder of A and
on X at e, agreeing on A at e. Then
`RzkBridge.exists_relativeVerticalHomotopyLift` gives one map on the
cylinder of X that restricts to both supplied maps and projects to H.
Only one endpoint on X is prescribed. The coface omitting vertex 1
selects vertex 0, and conversely.

The lifting problem transposes to a relative cotensor. Its Reedy
trivial fibrancy follows by testing horizontal restrictions and using
the simplicial pushout product of a monomorphism with an anodyne map.
The [lifting characterization at the Bridge pin](https://github.com/higher-category-formalization/lean-formalizations/blob/db44b88b44d9e2020a6b55a57e3ff26b874a93ab/LeanFormalizations/CompleteSegalSpaces/BisimplicialReedyTrivialLifting.lean#L241-L244)
then gives lifting against i. Ordinary Reedy fibrancy of p alone
would not give lifting against every monomorphism.

For a bisimplex y in Y and a boundary–horn generator j into Y,
take X to be the domain of y and i to be `pullback.fst y j`.
The lemma `mono_of_reedyGeneratingTrivialCofibrations` gives
monicity of j, preserved by pullback. This lets the lift retain
a homotopy already specified over the part lying in the generator.
Counting possible lifts, constructing the extended display and
recovering its prescribed pullback are separate problems.

Run `lake env lean -DwarningAsError=true tests/VerticalLifting.lean`
from `Bridge` after the build.

## Transport on a boundary–horn generator

For a generator j from X to the bisimplex Y, let i be the index of
the vertical horn. The map r from Y to X resets the vertical coordinate
to i and leaves the horizontal one fixed. On X, two vertical homotopies
start at the identity and at j ≫ r. Both end at the map taking a
vertical vertex v to max(v, i). Every output vertex is either v or i.
Thus a simplex missing a vertex other than i still misses that vertex.
The restrictions to the horn and the horizontal boundary agree on
their intersection, so both homotopies descend to X.

Given a Reedy fibration p from E to X, lift the first homotopy from
the identity of E at time zero. Lift the second from the resulting
common endpoint at time one. Its value at zero gives a map c from E
to E satisfying c ≫ p = p ≫ j ≫ r. This uses the relative lifting
lemma above twice, with the empty subobject.

For a small display, `SmallReedyDisplay.exists_preliminaryTransport`
produces the base change along **r**, retaining the strict fiber
bound. The maps c and p ≫ j together give a comparison into that
display. The comparison need not be cartesian over **j**. The separate
[degreewise approach](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1083#issuecomment-7666114349)
still needs its small Kan extension.

Run `lake env lean -DwarningAsError=true tests/GeneratorTransport.lean`
from `Bridge`. The two 1-horns use the empty horizontal boundary.
For the inner 2-horn the test exhibits a point on the horizontal
boundary where the reset moves vertex 0 to 1. It also checks both
lifted legs and the comparison for a product with a nontrivial fiber.

## Correcting transport relative to a subobject

Write F for the pullback along the reset and c for the comparison
from E to F. Suppose i from A to B is a mono. We are given x from
B to X, u from A to E over i ≫ x, and v from B to F over x ≫ j,
with u ≫ c = i ≫ v. Then `GeneratorTransport.exists_correction`
extends u to b over x. It supplies a vertical path in F from v to
b ≫ c over the fixed base x ≫ j, constant on A.

The proof starts at the first coordinate of v and lifts the reset
leg K from time zero. It then lifts the identity leg H from time one.
Both lifts use the chosen transport on A. At time zero of H the
result agrees with the start of the forward transport of b. The
comparison of lifts runs first from zero to one along H, then from
one to zero along K.

For each comparison, `compare_vertical_lifts` prescribes both ends
of the path and its values on A. The union of these parts embeds in
the cylinder by Mathlib's pushout-product result for monomorphisms
in an adhesive category. Relative vertical lifting then transports
the path across the square.

Run `lake env lean -DwarningAsError=true tests/TransportCorrection.lean`
from `Bridge`. This correction on the old part is an input to Reedy
lifting for the glued projection below.

## Cartesian recovery along the generator

Let c from E to F compare p over X with q over Y along a mono j.
For every test T, a pair consists of a map a from T to F and a lift
b from T ×_Y X to E over X. Here T maps to Y by a ≫ q. Require
b ≫ c = pr₁ ≫ a. Restriction along a test map acts on b via the
induced map of pullbacks. Evaluating this presheaf on bisimplices
gives the glued object G with its forgetful map to F.

If a ≫ q factors through X, the first projection of T ×_Y X is
invertible. Thus b recovers a map into E, and compatibility recovers a.
`DisplayGluing.isPullback` proves that E is the pullback of G along j.
`SmallReedyDisplay.exists_generatorGluing` applies this to the transport
comparison above. Reedy lifting for G over Y also uses the relative
correction property of that comparison.

Run `lake env lean -DwarningAsError=true tests/DisplayGluing.lean`
from `Bridge`. The test distinguishes old lifts with identical images,
excludes a new point whose proposed lifts all fail compatibility,
and checks cartesian recovery on a boundary–horn generator.

## Maps into the glued object

For a mono j and a commuting comparison c, `DisplayGluing.pairEquiv`
identifies compatible pairs on any bisimplicial test T with maps from
T to G. Restricting a pair along S → T corresponds to precomposing
the map. This lets us use a test such as the entire domain of a
boundary–horn inclusion, even when it is not a bisimplex.

Given a pair (a, b), the map h obtained by classifying it satisfies
h ≫ forget = a on T and pr₁ ≫ h = b ≫ includeOld on T ×_Y X.
`DisplayGluing.pairEquiv_unique` shows that these equations determine h.
Both matter when different old lifts have the same image under the
comparison. Run
`lake env lean -DwarningAsError=true tests/GluingUniversal.lean`
from `Bridge` to check this case.

## Counting lifts on the part already prescribed

Fix an infinite cardinal κ. Let D be a subobject of the bisimplex
Δ[m] ⊠ Δ[n], let x map D into X, and let every fiber of p over X
have cardinal strictly below κ. There are strictly fewer than κ maps
h with h ≫ p = x. In particular, for a boundary–horn generator
j from X to Y and a bisimplex y in Y, take D to be the pullback of
j along y and x its projection to X. This counts possible lifts of
the restriction through a given small display on X. The cardinal
comparisons lift both sides to a common universe, so the universe
of κ can differ from the universe of the bisimplicial sets.

In each direction, factor a simplex through its image and choose a
section of the surjection onto the image. Since D embeds into the
bisimplex, the same restriction and degeneracy recover the original
cell of D. Naturality therefore determines h on all cells from its
values in degrees at most m and n. These degrees contain only finitely
many cells, so a finite product of the corresponding fibers suffices.
This estimate uses neither regularity nor a fibrancy assumption.

The source result for elegant Reedy categories uses a fibrant
universe of small Kan fibrations in its
induction. [Shulman, Lemma 6.3](https://arxiv.org/pdf/1307.6248v2#page=21)
and the universe hypotheses of Theorem 6.4 remain separate from
this finite calculation.

Run `lake env lean -DwarningAsError=true tests/BisimplexLiftBound.lean`
from `Bridge` after the build. The test distinguishes two lifts on a
square and instantiates the bound on a boundary–horn generator.
For κ = 1, the empty projection to a point has empty fibers but
there is exactly one lift from the empty subobject. The strict
inequality would fail without a condition on κ.

## Size of the glued fibers

Fix a bisimplex y in Y. A point of the glued fiber determines a
point of the fiber of q over y and a lift on the pullback of j along y.
The first point recovers a by the bisimplex equivalence. The second
component then recovers b on its specified domain. This injection
bounds the fiber by a product of two cardinals strictly below κ.
For infinite κ the product is still strictly below κ, even for a
singular cardinal.

`DisplayGluing.hasSmallFibers` uses the two given fiber bounds and
monicity of j. For the generator, base change along the reset supplies
the second display with the same bound. The projection in
`SmallReedyDisplay.exists_boundedGeneratorGluing` satisfies both this
estimate and the prescribed pullback square.

Run `lake env lean -DwarningAsError=true tests/GluingBound.lean` from
`Bridge`. The regression uses separate cardinal and bisimplicial
universes and checks why retaining two lifts excludes a strict bound of two.

## Extending a small Reedy display

Let j from X to Y be monic, let q from F to Y be a Reedy fibration,
and let c be a comparison over j. To lift against a generator T → U
with base map U → Y, first lift into F. Put B = U ×_Y X. On B, the
relative correction property of c supplies an old lift and a path in F
from the preliminary lift to the image of the old lift. This path is stationary on T ×_U B, so it agrees there
with the constant homotopy on T. `exists_relativeUnion` combines the
two on T ∪ B and extends the homotopy over U using Reedy lifting in F.

At the other endpoint we now have compatible maps on U and B.
`DisplayGluing.existsUnique_map` gives a map U → G. Its restriction
to T agrees with the prescribed map because both the F component and
the old lift on T ×_U B agree. This proves
`DisplayGluing.isReedyFibration` for any comparison with the relative
correction property.

For a boundary–horn generator j, `GeneratorTransport.gluedDisplay`
uses this lifting result and the strict fiber bound on the very same
projection. `GeneratorTransport.glued_isPullback` recovers the original
display along j. This proves the generator criterion used by
[Hub #690](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/690).
The level gaps, shape structure and closure under type formers
are separate requirements.

Run `lake env lean -DwarningAsError=true tests/GeneratorExtension.lean`
from `Bridge` after the build.

## Lifts and the size of the lower classifier

Fix one ambient bound μ. Increasing κ preserves the table and its
canonical projection. The inclusion on codes is monic and the generic
projection pulls back along it. All levels decode into realized
tables at μ, where level smallness tests the actual display fibers.
Classification and decoding are inverse on this selected domain.
The tests in `tests/OrdinalCodes.lean` check a singleton against the
strict bounds 1 and 2, and decode its code before and after inclusion.

For infinite κ, each bidegree of `ordinalCodes κ μ` has cardinal at
most `2 ^ κ`, independently of μ. The graphs determine the cuts via
the identity actions. Their entries have rank below the ordinal of κ.
Over a representable the positions of graph entries are indexed by
countably many probes and two such labels.

For `2 ^ κ < ν ≤ μ`, the lower classifier is therefore small at ν.
By `ordinalCodes_fibrant` its terminal map is also a relative Reedy
fibration. Classify this map at ν using charts chosen once at μ.
The same table is recovered at every admissible higher level, including
after substitution. The cardinal estimate and lifts do not require the
extension hypothesis.

## Finite stacks of selected universes

`ordinalSplit μ` takes realized tables at μ as types and uses their
canonical total spaces for context extension. Substitution acts on the
base coordinate and preserves the label. Sections of a universe type
are equivalent to maps to its classifier. Under this equivalence,
reindexing precomposes and the universe type morphism postcomposes
with the level inclusion.

For any finite height, `OrdinalHierarchy.ofBounds` takes infinite
cardinals κᵢ, gaps `2 ^ κᵢ < κⱼ` for every i < j and a common bound μ
with `2 ^ κᵢ < μ` even at the top. It proves the extension field at
each level from infinitude. `OrdinalHierarchy.classifier` gives
fibrancy of the space of codes and a cartesian classification of each
small Reedy display by the generic projection at that level.

`OrdinalHierarchy.standard n` starts at ℵ₀ and uses the successor
cardinal of the power set cardinal at each step. The first n bounds
are the levels. Bound n supplies the ambient μ outside the stack.
These inequalities suffice for the classifiers. They do not give
the large cardinal hypotheses for closure under arbitrary small sums
or products in [Shulman, Theorem 5.1](https://arxiv.org/pdf/1307.6248v2).

`OrdinalHierarchy.decoded` supplies `Semantics.DecodedUniverses` for
any shape and restriction structure whose underlying split category
is `ordinalSplit μ`. Constructing the concrete shape and restriction
structure and proving closure under type formers remain open.

Run `lake env lean -DwarningAsError=true tests/OrdinalHierarchy.lean`
from `Bridge`. At height two the test classifies the singleton and
the discrete Boolean family. Lifting a Boolean code preserves its
decoding and commutes with substitution. A separate code at the upper
level classifies the lower classifier itself. There is no level in
the stack above level one.

## Comparing two heights in one hierarchy

`OrdinalHierarchy.prefix` keeps the ambient μ, including the original
outer bounds and display extensions. `decoded_prefix` identifies the
whole decoded structure with its restriction along the index inclusion.
For example, cutting `standard 3` at two levels retains ambient bound 3.
Building `standard 2` independently would instead use ambient bound 2.
Run `lake env lean -DwarningAsError=true tests/HeightComparison.lean` to
check substitution of a lower-universe code from the prefix and its
subsequent lift into the extra level. No comparison of independently
chosen names in different ambient categories is asserted.

## Direct and lifted lower-universe codes

`OrdinalHierarchy.lift_lower` identifies the actual section naming Uᵢ
at k with the result of lifting its name at j, for i < j ≤ k.
The proof uses injectivity of decoding into **selected tables** at
a fixed level. Equality of displayed types up to isomorphism would
not suffice. `reindex_lift_lower` compares the substitutions into any
family over the extended context. Both agree with the original choices.

Run `lake env lean -DwarningAsError=true tests/LowerCoherence.lean` for
a three-level prefix of the four-level hierarchy, with a change of base.
The generic [counterexample](../Semantics/Examples/FiniteUniverses.lean)
explains why the existing laws of a decoded stack alone do not imply
this equality of sections.

## Finite classifiers for one audited closure

[ReplayHeight](RzkBridge/ReplayHeight.lean) takes a successful ordinary
audit and a root in its output. `Closure.bounds` checks the arity,
constraints and collected levels of every selected entry at the measured
height. A level is evaluated at its entry's assignment. At the resulting
index, `classifier` gives a fibrant base and a pullback for each small
Reedy display. The last level also has this property. A level above it
inside the stack is unnecessary.

Choose a tall hierarchy with ℵ₀ ≤ κᵢ, 2^κᵢ < κⱼ for i < j, and
2^κᵢ < μ for every i. `Closure.standard` supplies such a hierarchy at
the recorded height. The measured prefix uses the same ambient μ.
For an observed successor, `lift_subst_lower` compares the name after
substitution and lifting with the direct name at the target index.
`decode_subst_lower` identifies the resulting displayed type.

`Closure.comparison` uses the **recorded** prefix. Supply a shape and
restriction layer with the specified underlying split category, an
interpretation with that comprehension and decoded hierarchy, and
derivations of the authorized assumptions at their original keys.
The result equates validity in that prefix and the taller interpretation.
It does not construct the shape layer, prove validity or change a key.
New rules must preserve the interpretation data and short derivability
used by the prefix proof or supply a separate comparison.

Run `lake env lean -DwarningAsError=true tests/ReplayHeight.lean` from
`Bridge`. The top index of the measured prefix comes from a formation
inside an imported proof. Height two is insufficient. At the recorded
height, omitting authorization fails independently. The general height
for a variable and its successor is its value plus two. A strict cycle
fails at every height and valuation.

## Dependent sums of Reedy displays

[ReedyClosure](RzkBridge/ReedyClosure.lean) uses the composite projection
for a dependent sum. This is the dependent-sum argument at the start of
[Shulman §5](https://arxiv.org/pdf/1307.6248v2). For the choice of
relative Reedy fibrations for dependent families see
[Riehl–Shulman, Appendix A, Theorem A.3 and the paragraph after it](https://arxiv.org/pdf/1705.07442v5).
The proof uses the pinned composition theorem for relative Reedy
fibrations directly. It makes no appeal to the general univalent
universe or model existence conclusions of those sources.

Each bidegree fiber of the composite is equivalent to the dependent
sum of the two fibers. Restricting in either simplicial direction
commutes with this equivalence. Regularity of κ bounds the sum of fewer
than κ cardinals below κ. Both size universes are retained. Two supplied
cartesian squares paste to the square for the composite.

Generalized sections over a map into the base are equivalent to pairs
whose second section lies over the first. Pairing and projections
commute with precomposition. Strict operations on selected tables and
their decoding equations remain separate obligations under #696.

Run `lake env lean -DwarningAsError=true tests/ReedyClosure.lean` from
`Bridge`. Two successive Boolean fibers give a four-element fiber.
The finite bound three fails for the composite even though both inputs
fit. Pulling back to the true vertex preserves all four points.

## Choosing coordinates for a dependent sum

[OrdinalSigma](RzkBridge/OrdinalSigma.lean) takes two selected tables
over one ambient ordinal μ. At a base cell x it enumerates the pairs
of labels (i, j) with i below the first cut at x and j below the
second cut at (x, i). Substitution changes the base cell while retaining
these exact intervals. Thus the new enumeration agrees with restriction
of the old one. The cartesian comparison of charts gives equality of
whole tables, including their action graphs.

Regularity of μ bounds the ambient composite. For a regular κ, if both
inputs are κ-small, then so is the selected sum. The canonical total
is isomorphic over the base to the original two-stage total.
`OrdinalHierarchy.bound_regular` verifies regularity at every index of
the standard sequence, including the ambient bound. `sigmaName`
selects a section in the level universe. Its decoding is the sum table,
and substitution agrees already at the level of sections.

Run `lake env lean -DwarningAsError=true tests/OrdinalSigma.lean` in
`Bridge`. Two Boolean families give a four-element selected fiber,
with strict stability along the true vertex.

## Terms of the selected dependent sum

[OrdinalPairs](RzkBridge/OrdinalPairs.lean) gives
`ordinalDependentSums` at any regular ambient bound μ. A term of the
second family pulled back along a section a gives an arrow over a.
The comparison isomorphism carries this arrow to a section of the
selected sum. Its inverse recovers both components. The comparison
commutes with substitution because the map into the original total
space preserves the ordinal label, even after transporting the source
along `sigma_reindex`. This proves substitution of the components,
including the change of type of the second component.

`OrdinalHierarchy.decode_pair_form` identifies the resulting family with
the decoding of its level code when both inputs satisfy the same regular
inner bound. This interprets dependent sums. Relating an individual
certificate to these sections and constructing the remaining operations
of universe closure are separate obligations.

Run `lake env lean -DwarningAsError=true tests/OrdinalPairs.lean` from
`Bridge` for the projections under substitution and a mismatched first
component.

## Restricting a family to a specified boundary value

[TypedBoundary](RzkBridge/TypedBoundary.lean) takes an inclusion
j of a face S into Γ and a section a over j of this particular
projection q. It glues the identity display on S to q using a.
The old lift in a compatible pair must be the projection to S.
Hence forgetting embeds the resulting total space into the ambient
one, and each componentwise strict cardinal bound is preserved.

For a test T → Γ, the sections correspond to ambient sections whose
restriction to T ×_Γ S agrees with a. The equivalence commutes with
precomposition in both directions. Over S the projection pulls back
to the identity, and forgetting recovers the prescribed section.
These are statements about bisimplicial sets. The relative Reedy
lifting property for horizontal faces needs a separate proof. The
discreteness hypothesis of Riehl–Shulman, Lemma A.6, does not cover
arbitrary vertical subobjects.

Run `lake env lean -DwarningAsError=true tests/TypedBoundary.lean`
from `Bridge` for a proper Boolean face, two compatible choices
differing away from it, and an incompatible value on that face.

## Relative Reedy lifting along horizontal faces

[HorizontalFace](RzkBridge/HorizontalFace.lean) shows that membership
in a pullback of a vertically discrete inclusion is reflected by every
vertical simplicial operator. This is the geometry of horizontal shapes
in Riehl–Shulman, Appendix A. Lemma A.6 concerns maps of discrete
objects. Here the context mapping to the shape may itself be arbitrary.

[HorizontalRestriction](RzkBridge/HorizontalRestriction.lean) uses the
exterior boundary–horn generators. If a cell above the face lies outside
the horizontal boundary, its horizontal operator is surjective. Restrict
along a section of this surjection and use vertical reflection. The
entire base bisimplex then factors through the face and the prescribed
value gives the lift. Otherwise every cell on the face is already in
the generator domain. An ambient lift agrees with the prescribed value
there, so the section equivalence lifts it to the restricted family.

`TypedBoundary.horizontalDisplay` gives the resulting relative Reedy
display with the same strict fiber bound. It requires neither a fibrant
base nor a regular cardinal. Choosing coherent universe names and
gluing compatible values over a cover are further steps in #696.

Run `lake env lean -DwarningAsError=true tests/HorizontalRestriction.lean`
from `Bridge`. A horizontal vertex gives a proper face. A vertical vertex
in the simplicial interval fails the reflection condition. Failure of
that sufficient condition alone does not decide relative fibrancy.

## Prescribing values on a covered union

[BoundaryCover](RzkBridge/BoundaryCover.lean) starts with two
subobjects covering a union U in each bidegree and their pullback
intersection. This gives a pushout. For a display over Γ, two
prescriptions over the pieces glue uniquely on U precisely when
their restrictions to the intersection agree.

Over any test of Γ, a section satisfies the glued prescription exactly
when it satisfies both local prescriptions. The proof checks each
bisimplex separately, so a test need not factor through a single piece.
Precomposition acts on the same underlying section. For a horizontal
union the correspondence uses the actual small relative Reedy display.
Existence of the boundary on U does not imply existence of a section
over all of Γ.

Run `lake env lean -DwarningAsError=true tests/BoundaryCover.lean`
from `Bridge`. Two faces cover {0, 1, 2} and meet at 0. Changing just
the prescribed value at 0 on one side prevents any gluing.

## Changing base for the whole restriction

[BoundaryBaseChange](RzkBridge/BoundaryBaseChange.lean) takes pullback
squares of both the face and the ambient family along the same map.
It lifts the specified value into the new family. For a monic face
the resulting map of restricted totals makes two pullback squares,
one for the forgetful inclusions and one for the family projections.
Even a comparison commuting only with the inclusions forces the
new prescription to map to the old value.

For horizontal faces `horizontalBaseChange` packages the new
restriction as a cartesian display with the original strict fiber
bound. These squares compare the underlying diagrams. Strict
substitution of chosen ordinal coordinates still requires a choice
of charts compatible with those squares.

Run `lake env lean -DwarningAsError=true tests/BoundaryBaseChange.lean`
from `Bridge` to test a swap of the Boolean vertices and an incompatible
choice at the new vertex.

## Selected tables and universe names for restrictions

[OrdinalRestriction](RzkBridge/OrdinalRestriction.lean) embeds each
constrained fiber into the ambient ordinal by reading the old label
after forgetting. [RangeChart](RzkBridge/RangeChart.lean) chooses an
enumeration of the image of this embedding. The new labels may differ
from the old labels. Under substitution the old labels agree on
corresponding cells of the cartesian square, so both the image and its
enumeration agree. This gives equality of the selected tables, including
their two simplicial actions.

The chart comparison is an isomorphism over the base. Any smaller
strict bound on the original family is inherited by the selected
restriction. At each eligible level, decoding the selected name
recovers the table. For horizontal faces
`OrdinalHierarchy.subst_horizontalRestrictionName` gives equality of the
names after substitution. The two horizontal squares supply the
required fibrations. No additional cardinal regularity is needed.

Run `lake env lean -DwarningAsError=true tests/OrdinalRestriction.lean`
from `Bridge` to compare the original and selected restricted fibers
over a proper Boolean face and check the corresponding term equations.

## Terms and forgetting for selected restrictions

[OrdinalRestrictionTerms](RzkBridge/OrdinalRestrictionTerms.lean)
transports the inclusion through the chart isomorphism. For a monic
face and an explicit relative Reedy witness for the constrained
projection, `restrictionSections` identifies sections of the selected
table with ambient sections whose composite with the face inclusion is
the prescribed value. Its forward map is the action of the forgetful
type map. Its inverse introduces the agreeing term. The two inverse laws
follow from the equivalence. `restriction_compute` expresses the boundary
equation as equality of terms of the reindexed ambient family.

Both operations commute with arbitrary substitution along a pullback of
the face. The proof compares base cells and ordinal labels after
transporting the selected presentation and then descends the resulting
square along the chart isomorphism. Horizontal faces provide both Reedy
witnesses. The Boolean test constructs a lift of the constant false
section and excludes every lift of the constant true section for the
same prescription. This concerns the selected model in #696. Evaluation
of checked syntax in this model remains open.

## Dependent-product fibers over bisimplices

[DependentProduct](RzkBridge/DependentProduct.lean) specializes the
presheaf of compatible pairs to maps `F → E → Γ` using the identity
display of Γ. A cell over a bisimplex of Γ is equivalent to a lift to
F over the pullback of E to that bisimplex. This retains compatibility
in both simplicial directions. Changing the probe precomposes the lift
by the induced pullback map. The indexing family can have multiple
points over a cell.

For a common strongly inaccessible κ, the projection has κ-small
fibers whenever both inputs do. [PiLiftBound](RzkBridge/PiLiftBound.lean)
uses countability of the cells of a representable, regularity for
the two dependent sums, and the strong limit property to bound graphs
of possible lifts. The cardinal and bisimplicial universe levels are
independent. See [Shulman §5](https://arxiv.org/pdf/1307.6248v2#page=17)
and [the model assumptions](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/552#issuecomment-7627182917).

Run `lake env lean -DwarningAsError=true tests/DependentProduct.lean`
from `Bridge`. Both Boolean input families have fibers of size two,
but the product fiber has at least four distinct choices. A shared
strict bound of three fails. The test also instantiates the theorem
at the universe cardinal.

[SectionAdjunction](RzkBridge/SectionAdjunction.lean) extends the fiber
description to any test σ : T → Γ. For p : E → Γ and q : F → E,
`DependentProduct.sectionEquiv` identifies maps over Γ from σ to the
product projection with lifts of T ×[Γ] E → E through q. Evaluation
reads the lift at the specified index. Abstraction classifies the
restrictions of the lift. The inverse equations `apply_abstract` and
`abstract_apply` hold for maps on the whole tests. Precomposition
on T corresponds to the actual induced pullback map in both directions
(`apply_natural`, `abstract_natural`). On a bisimplex, `sectionEquiv_probe`
recovers `fiberEquiv`.

This uses the ordinary presheaf construction without size, fibrancy or
monicity assumptions. The same test above distinguishes all four Boolean
choices over the representable. Over the two-point test the parity
section sends (a,b) to (b,a XOR b). Precomposing with the swap of test
points yields (b,(NOT a) XOR b), with the index b unchanged.

## Relative Reedy fibrancy of dependent products

For relative Reedy fibrations p : E → Γ and q : F → E, the theorem
[`DependentProduct.reedy`](RzkBridge/ReedyProduct.lean) proves relative
Reedy fibrancy of the same product projection. Γ is arbitrary. The proof
uses the matching-map condition of [Riehl–Shulman, Appendix A, Definition
A.2](https://arxiv.org/pdf/1705.07442v5#page=65) via its exterior
boundary–horn lifting criterion. This supplies the relative Π operation
for the interpretation in Theorem A.3.

1. Each [generator](RzkBridge/GeneratorHomotopy.lean) has a vertical
   zigzag on its codomain from the identity to a map factoring through
   the domain. Both homotopies preserve the domain, though they may move
   its points.
2. Lift both legs through a Reedy fibration. They preserve the inverse
   image of the domain by the pullback property. In any square from the
   pulled-back generator to q, start at the factored endpoint and lift
   back through q. Prescribe the top map along both restricted homotopies
   to recover the entire original side.
3. For a test Y → Γ, pull back p to Y. This gives exactly the lifting
   problem for the change-of-test map in `pullLift`. Abstraction,
   naturality and the inverse equation give the diagonal over Γ.

`SmallReedyDisplay.pi` combines this with the existing bound at a common
strongly inaccessible κ. The lifting argument itself needs no size bound.
Run `lake env lean -DwarningAsError=true tests/ReedyProduct.lean` from
`Bridge` for a family with different fiber sizes and an obstruction when
the indexing map fails the fibration hypothesis.
The horizontal-zero, vertical-one horn pulled back along its missing
vertex has empty domain and inhabited target. Lifting fails against the
empty display over that vertex. The test also proves that this display
is Reedy while the resulting product projection is not.

## Substitution for the ambient dependent product

[ProductBaseChange](RzkBridge/ProductBaseChange.lean) starts with two
cartesian squares. Reindex p along σ : Δ → Γ, obtaining p′ : E′ → Δ
and e : E′ → E. Reindex q along e, obtaining q′ : F′ → E′ and f : F′ → F.

For any test τ : T → Δ, the first square identifies T ×[Δ] E′ with
T ×[Γ] E over both T and E. The second square lifts sections uniquely.
Together they give `changeSection`. Transporting universal evaluation
and abstracting it defines the map from Π(p′,q′) to Π(p,q) over σ.

- `apply_compare` identifies evaluation after comparison with the
  original section transported by the indexing isomorphism and f.
  `compare_abstract` gives the corresponding abstraction equation.
- `compareEquiv` gives a bijection on maps over every test. This yields
  the universal property in `pull_cartesian`. Neither map has to be
  monic or Reedy for this comparison.
- For two small relative Reedy displays at one strongly inaccessible κ,
  `SmallReedyDisplay.piBaseChange` packages that square with the actual
  product of the two reindexed displays. Closure for a whole hierarchy
  of selected tables also requires an ambient bound.

Run `lake env lean -DwarningAsError=true tests/ProductBaseChange.lean`
from `Bridge` for a face substitution with a nonmonic index and a
failure when the dependent family square is only commutative.

## Selected products and strict substitution

Let A be a realized ordinal table over Γ and B one over A's selected
total. A product cell over x is a section on the indexing family
pulled back to the bisimplex of x. To choose an order that survives
substitution, [SectionLabels](RzkBridge/SectionLabels.lean) records
the graph of this whole section. Each entry contains three coordinates.

1. The cell of the test, in its horizontal and vertical degrees.
2. The local label of the index over that cell.
3. The local label of the dependent value at that index.

The first two recover the point of the indexing pullback. The last
then recovers the value. This proves injectivity. Under substitution,
the indexing isomorphism preserves the test cell and the reindex maps
preserve both labels. The evaluation equation from
[ProductBaseChange](RzkBridge/ProductBaseChange.lean) therefore gives
literal equality of the corresponding graphs over every test.

[OrdinalProduct](RzkBridge/OrdinalProduct.lean) uses
[`OrdinalChart.ofRange`](RzkBridge/RangeChart.lean) to enumerate the
image of the graph embedding. Only that image needs to be small.
`piCharts_reindex` gives equality of the charts after comparison and
`RealizedTable.pi_reindex` gives equality of the complete tables,
including the horizontal and vertical actions. `piComparison` is an
isomorphism from the actual product to the selected display over Γ.

The construction assumes a strongly inaccessible ambient μ for the
product of arbitrary μ-small displays. With a separate strongly
inaccessible κ, `pi_small` transfers κ-smallness of the inputs to the
result. A hierarchy with cardinal gaps alone does not supply these
assumptions. See [Shulman §5](https://arxiv.org/pdf/1307.6248v2#page=17)
and [Riehl–Shulman Theorem A.3](https://arxiv.org/pdf/1705.07442v5#page=65).

Run `lake env lean -DwarningAsError=true tests/OrdinalProduct.lean`
from `Bridge` for Boolean sections, size and substitution controls.

## Terms and names of the selected dependent product

[OrdinalFunctions](RzkBridge/OrdinalFunctions.lean) constructs
`ordinalDependentProducts` for `ordinalComprehension μ` when μ is
strongly inaccessible. A body over Γ.A gives a section on the pullback
of the index along the identity of Γ. Abstract this section by the
adjunction, then compose with `piComparison`. Both operations are
invertible. The inverse recovers the whole body, so application
specializes that body along the given argument.

`currySection_map` compares the actual abstractions by evaluating
over the same test. `piComparison_reindex` checks that the selected
labels agree after transporting the reindexed table. Together these
give `piSections_reindex`. The resulting structure supplies β and η
and the substitution laws for abstraction, bodies and application,
including transport of the dependent result type.

`OrdinalHierarchy.piName` names that table at a separately supplied
strongly inaccessible level where both input displays are small.
The name commutes with substitution and with lifting to a higher
admissible level. This construction does not produce the required
cardinals. The remaining operations in
[issue #696](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/696),
concrete validity and proof transfer remain open.

Run `lake env lean -DwarningAsError=true tests/OrdinalFunctions.lean`
from `Bridge` to compare a body returning its argument with a constant
false body before and after substitution along the true vertex.

## The two-point restriction at level zero

[SelectedBool](RzkBridge/SelectedBool.lean) names the small Reedy projection
with constant discrete Boolean fiber. The pullback square for `read`
identifies the decoded display with the product over the base. Its name is
stable under substitution. Two points fit in every infinite level.

[HorizontalEnds](RzkBridge/HorizontalEnds.lean) presents the union of the
vertices of the horizontal 1-simplex as a pushout over the empty intersection.
[DecodedInterval](RzkBridge/DecodedInterval.lean) glues the two prescribed
sections there. At index zero in any height-three ordinal hierarchy,
`section_iff` characterizes sections of the **decoded restriction** by equality
of the two colors. Forgetting gives a section agreeing on the union.
Reading its color on the identity edge forces both vertex values to agree.
Conversely a constant section gives the extension for equal colors.
See [Riehl–Shulman v5, Definition 7.1](https://arxiv.org/pdf/1705.07442v5#page=34)
and [Lemma A.6](https://arxiv.org/pdf/1705.07442v5#page=68) for the geometric context.

For [#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703),
`after_substitution` requires a map from sections of the substituted type to
agreeing ambient sections. An equality of substituted codes suffices by
`compare_of_subst`. The first missing comparison is to instantiate the
interpreted telescope of [#1402](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1402)
with this Boolean code and its two sections, compute both variable lookups
and identify the resulting boundary. The theorem supplies neither this
interpretation nor naturality of arbitrary traces. Evaluation coherence and
validity of the full model remain open.

Run `lake env lean -DwarningAsError=true tests/DecodedInterval.lean` in
`Bridge` for the standard height-three hierarchy, both constant sections,
both incompatible prescriptions and a substitution check.

## Substituting into the interval telescope

[IntervalTelescope](RzkBridge/IntervalTelescope.lean) extends the horizontal
edge successively by the selected universe at index zero, the decoding
of its generic code, and that same type weakened over the first element.
The substitution `assign` pairs the identity with the two-point code and
the sections for u and v. It leaves the interval fixed. The code lookup
traverses both projections. The older element traverses one, while the
newest is the generic section of the last extension.

`lookupCode_test`, `older_test` and `newest_test` compute these sections
after any test into the edge. The two element equations use a common
equality of decoded types to transport both terms. This is the ordinary
variable part of [#1402](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1402).
The next step for [#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703)
is to pull the endpoint union back along the telescope projection and
identify the glued branches after substitution. Comparison of the
restriction itself and general evaluation coherence remain open.

Run `lake env lean -DwarningAsError=true tests/IntervalTelescope.lean`
from `Bridge` for the standard stack, a code test on the union, and
Boolean readouts distinguishing the two variable orders.

## The endpoint prescription over the telescope

[IntervalBoundary](RzkBridge/IntervalBoundary.lean) pulls the endpoint
union back along the interval projection. The preimages of the two
vertices cover the resulting face in each bidegree and have empty
intersection. The semantic `recOr` glues the older section over zero
and the newest over one. The theorem `on_side` computes its value on
every test factoring through one of those pieces.

After the two-point assignment, the face pulls back to the original
union. Transport the ambient cartesian square along the lookup type
equality. The lookup equations identify the two branches, so pushout
uniqueness and the cartesian square give `recOr_assign`, equality of
the pulled-back typed boundary with the prescription in
[DecodedInterval](RzkBridge/DecodedInterval.lean). See
[Riehl–Shulman v5, Appendix A.9](https://arxiv.org/pdf/1705.07442v5#page=69)
for gluing over unions. This uses no extension off the face.

Run `lake env lean -DwarningAsError=true tests/IntervalBoundary.lean`
from `Bridge` for the actual pulled-back colors. The next comparison
for [#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703)
is the selected restriction and its forgetting map under this change
of base. General syntactic interpretation and model validity remain open.

## The selected restriction and forgetting

[IntervalRestriction](RzkBridge/IntervalRestriction.lean) names the
restriction of the decoded variable type to the glued prescription over
the telescope. Smallness follows from the generic code. The horizontal
face supplies relative Reedy closure. Eliminating the lookup table
equality and the boundary equality reduces substitution to the chosen
restriction and forgetting laws.

At index zero of the height-three hierarchy, `name_assign` identifies
the substituted code with the code in `DecodedInterval`. The theorem
`compare_forget` computes the forgetful map on any section over the
assignment. In particular, `diagonal_value` recovers the given color.
The substituted type has a section iff the two colors agree. A global
section on the telescope would specialize to the mixed assignment, so
`no_section` rules it out. Run
`lake env lean -DwarningAsError=true tests/IntervalRestriction.lean`
in `Bridge` for the standard stack, including rejection of the ambient
code as a substitute for the mixed restriction.

This is the selected geometric interpretation of the example in
[#1402](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1402).
[Riehl–Shulman v5 A.9–10](https://arxiv.org/pdf/1705.07442v5#page=69)
describe gluing and extensions along a fresh shape variable. Here the
interval already belongs to the context. For
[#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703)
the next comparison is between the type of the actual bounded expression
under the proposed valuation and this selected table. Any identification
taking a section supplied by unrestricted trace realization to a global
section here is impossible. This leaves the conditional soundness theorem
intact. General evaluation coherence and concrete bounded validity remain
open.

## Why unrestricted realization fails for these choices

[IntervalObstruction](RzkBridge/IntervalObstruction.lean) checks the
[bounded probe](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1402#issuecomment-7688134094)
at `RzkCore.Verify.limits`. In the interval context with A, x and y,
the kernel derives formation of the restriction T. The proof uses a
tope certificate for the empty overlap. It never derives a term of T.
The actual semantic telescope looks up A, x and y at indices 2, 1
and 0. Substitution of its tagged results recovers the selected code
and both ordered values.

Under the evaluation laws and product comparison, choosing the boundary
value on the face and x elsewhere gives pointwise membership. This case
split is external. `no_realization` rules out producing a section of the
selected restriction for every such trace. The proof uses the absence of
a section over the mixed assignment. Matching endpoints admit sections.

For a proposed presentation, `incompatible` needs just a map on sections
after substitution to the mixed instance. The stronger strict comparison
is also explicit. If the underlying split comprehension category is the
chosen one, `no_interpretation` excludes agreement of the actual partial
interpreter's context and type outputs with this telescope and table
under the same hypotheses. Neither comparison follows from the existing
interface. This leaves `Presentation.sound` conditional on its hypotheses.

The next step for [#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703)
is a positive evaluator whose results respect restriction along every
test, including the codes and forgetful maps. These calculations give no
such general induction, concrete sound model or proof transfer.
Run `lake env lean -DwarningAsError=true tests/IntervalObstruction.lean`
in `Bridge` for the standard hierarchy.

## Evaluating a raw endpoint recursor

[IntervalRecOr](RzkBridge/IntervalRecOr.lean) interprets a raw
`RzkCore.Expr.recOr` with guards i = 0 and i = 1 in that order. Each
branch may independently select either of the two element variables.
`element` reads the actual interpreted telescope and transports the
returned section to the common type. The selected semantics uses
classical equality of tables. This partial evaluator is a mathematical
definition in Bridge. It makes no change to executable acceptance.

`combine` glues the two sections over the generic face, using the
empty intersection. See [Riehl–Shulman v5, A.9](https://arxiv.org/pdf/1705.07442v5#page=69).
`test_left` and `test_right` compute the value on each side.
`natural` handles arbitrary changes of test on the entire union,
including maps that meet both pieces. Under the same two-point
assignment, interchanging the variables exchanges the prescribed
colors. The definition chooses no side for a test spanning the union.

Run `lake env lean -DwarningAsError=true tests/IntervalRecOr.lean`
from `Bridge`. Unsupported indices, guards and term forms return
`none` within this fragment. The next step for
[#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703)
is to evaluate the enclosing raw restriction, including substitution
of its code and the forgetful action on sections. General coherent
evaluation, concrete model validity and transfer remain open.

## Evaluating the free-standing restriction

[EvaluateRestriction](RzkBridge/EvaluateRestriction.lean) reads the
universe variable from the interpreted telescope and checks that it
decodes to the common type of the two branches. For the specified face,
the result of the raw recursor supplies the prescription. The selected
restriction constructor gives the level-zero name. The equations
`evaluate_T`, `natural` and `evaluate_decode` compute this code and
its decoding under arbitrary tests. In particular the two-point
assignment produces exactly the code in `DecodedInterval`.

A term on a test is a section of that decoded result. Pair it with
the test and apply the actual selected forgetful map. The equation
`forget_natural` identifies its pullback with forgetting after a
further change of test. Whenever the composite reaches the face,
`original_boundary` computes the result by evaluation of the raw
boundary. The generic section over the projection supplies a witness
without requiring a global section. The tests pull it back to the
face and recover the entire prescribed value.

Run `lake env lean -DwarningAsError=true tests/EvaluateRestriction.lean`
from `Bridge`. This partial interpretation supports the stated variable,
face and recursor fragment. It adds no certificate acceptance.

## Generic coercion and its boundary conversion

[IntervalCoercion](RzkBridge/IntervalCoercion.lean) proves the two
remaining bounded judgments from the [interval probe](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1402#issuecomment-7688134094).
In the context extended by `z : T`, the kernel derives the typing of
the generic forgetting term (`czd`) and its conversion to the weakened
recursor on the face (`czbd`). These are derivations at the verification
limits. This work adds no parser or certificate case.

For the selected hierarchy of height three, `evaluated` computes
the table used for the extension. Lookup reads the generic section
and pulls older variables back along the projection. The partial
evaluator recognizes the displayed inclusion and newest variable.
It computes the chosen forgetful map and gives a section of the
weakened ambient type. The recursor evaluator on the face first
inverts one weakening, checking the round trip to exclude capture.

The equation `substitute` computes the value after substituting any
decoded term for z. Both evaluations commute with further tests.
On every test that projects into the face, `boundary_test` identifies
their results. The regression pulls the generic term back over both
endpoints with distinct assigned values. It requires no section over
the entire interval.

Run `lake env lean -DwarningAsError=true tests/IntervalCoercion.lean`
from `Bridge`. These comparisons cover the specified terms and tests.
Coherence for general syntax and concrete model soundness remain open
in [#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703).
