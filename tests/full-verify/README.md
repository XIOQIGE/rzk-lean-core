# Ordinary certificate replay

Run from the Core repository with Lean 4.35.0.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/full-verify/Ordinary.lean
python3 -B tests/soundness/run.py --checker lean
```

The [paired runner](../soundness/README.md) also compares pinned release
`fbd8b2676c1aeabdad4ec3fc4df8b0948218584a` with the fixes through
`575d5954fec92e539f05511b2c7c1c9c3bc1ddf1`. Keep the [#682 matrix](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/682#issuecomment-7638456687)
and [#705](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/705)
open for comparison as the language grows.

| Resolved judgment | Replay branch | Controls |
| --- | --- | --- |
| Ordinary contexts, scope, variables, stratified universes, Π, Σ, identity | `Rule.core` through `Verify.compile` at the instance valuation | Formation at the successor succeeds. A self-membership tree fails at its formation premise. The full Hurkens fixture runs with safety off and in error mode on the release pin. |
| Unit, ordinary let, Σ second-component conversion | `unitType`, `unit`, `letTerm`, `fstBeta`, `sndConvert` | Empty stack, missing extension and substitution in the typed body and transport to a nonconstant identity fiber |
| Directed cubes, guarded Π, one boundary, binary covered split, empty elimination | Shared shape, restriction and split plans plus `recBot` | Empty versus inhabited context, wrong face on a conversion dependency |
| [Bounded tope families](TopeFamily.lean) | Ordered `topeFamily` checks a closed local application. Its inclusion proof uses only the original bound. | Widening, forbidden narrowing, clipping, ambient assumptions, wrong point and dependent result |
| [Guarded applications at two points](../shape/README.md#named-dependencies-of-a-comparison) | `Ordered.Command.replayPoints` checks a resolved comparison at its ordinary prefix and audits both dependency ledgers in order. | [Stale slots, forward references and nested conversion dependencies](ShapePointReplay.lean), [parameter authorization, bounds and ledger order](ShapePointParameters.lean) |
| [Ordinary pattern binders](../patterns/README.md) and [realized points](../realization/README.md) | `binder`, `shapePoint` | Projection order, a discarded subject, the point guard, constancy of a recursion family and collisions with earlier declarations |
| [Resolved guarded matches](../realization/README.md#resolved-point-matches) | `shapeMatch`, [ordered Shape](../realization/README.md#ordered-shape-declaration) | Generic guarded method, exact earlier keys, proof versus conversion references, [specialization at the point](ShapeMatch.lean) |
| [Finite face systems](../recor/README.md) and [restrictions](../restriction/README.md) | `faceList`, `facePairs`, `boundaries`, `restrictedCase`, `commonCase`, `boundaryChange` | Admission of live faces, coverage, overlap equations, branch-local pruning, repeated terms, weakening versus invariant comparison |
| [Dependent applications](../conversion-certificate/README.md#dependent-applications) | `appCongrAt` | [Free neutral head](Application.lean), reversed fiber equality, wrong result type, repeated conversion references |
| [Identity terms](../conversion-certificate/README.md#identity-terms) | `reflCongr`, `idElimCongr` | [Dependent motive](IdentityCongruence.lean), changed endpoints, methods and paths, wrong fibers and ordered conversion references |
| [Dependent pairs and projections](../conversion-certificate/README.md#dependent-pairs-and-projections) | `pairCongr`, `fstCongr`, `sndCongr` | [Projection-headed types](Projections.lean), mismatched fibers, changed heads and ordered conversion references |
| Explicit transformations | `adapt` | Restrictions, dependent function arguments, pair fibers at the transformed first component and [shape functions under the target guard](../shape/README.md) |
| Subtyping and explicit coercion | `subRefl`, `subConv`, `forget`, `coerce` | Ordered premises and unchanged target checked separately |
| Primitive comparisons and invariant conversion | `convType`, `convTerm`, `piCongr`, `familyCongr`, `refineType`, `refineTerm`, shared `ConversionRule.plan` | The two identity types form. Both endpoint proofs check. A valid forgetting map fails in the equality slot. |
| Supplied instances, named references and assumptions | `replay`, `checkSchemaReferences`, `run`, `project` | Transitive reports through a conversion, valuation change, cycle, missing proof, unauthorized parameter and incorrect reference count |

The caller supplies the resolved instances and signature environment.
The verifier checks the declared prefix kinds, scope and levels, and
resolves named schema references. It does not elaborate raw arguments
or prove the supplied signature from source. Ordinary rule plans consume
their exact ordered premises. The conversion ledger contains references
under a comparison, an explicit conversion plan, `subConv` or
`sndConvert`. Other proof references and named schema arguments go to
the proof ledger. Reports describe the submitted tree. Source-level
elaborator consultations remain a separate input of BR-1.

`closed_sound` removes the earlier declarations by induction. With an
allowlist, `project` needs the judgments of the allowed assumptions at
their own bounds. Permission alone cannot derive a postulate.

## Polymorphic arguments and identity endpoints

[Diagonal.lean](Diagonal.lean) replays two resolved obligations from
[Hurkens](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/docs/docs/en/reference/limitations/hurkens.rzk.md#L28-L42).
For `X : U₀`, the predicate type `P X = X → U₀` belongs to `U₁`.
The outer predicate former can take this argument when its domain is
raised. The expanded type `V` also forms at 1. Given `s : V`, replay
accepts `s Unit` and rejects the attempt to apply `s` to that same `V`.
`FullVerify.reject_sameLevelProduct` excludes a closed certificate for
either same-level argument at every valuation and height. These are
stratified Core checks. Rzk with safety off accepts the file. Its
safe-mode rejection at line 31 uses schematic kinds.

In the corrected [all-equal fixture](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/test/typecheck/cases/ill-variance-all-equal.rzk#L4-L6),
let `R = A [TOP ↦ a]` with arbitrary `A : U₀` and `a : A`.
Both `Id U₀ R R` and `Id U₀ R A` form. Their carrier and first endpoint
comparisons pass. The checked forgetful map from R to A fails at the
last endpoint, which requires equality of the two codes in `U₀`.
The all-reflexive neighbor passes. Raw source translation is separate.

## Indexed point matches

[PointReplay.run](../patterns/README.md#indexed-point-programs) checks
a local point signature, the proposed eliminator and a written match
against a supplied typed instance after the ordinary prefix. Its
specialized report retains the ordered method symbols and the dependent
function with its constructor equations. The methods are intrinsic
inputs to this replay. They do not extend the ordinary kernel history.

## Specialized path computation types

```sh
lake env lean -DwarningAsError=true tests/full-verify/Path.lean
lake env lean -DwarningAsError=true tests/full-verify/PathDependent.lean
```

For the [one-path fragment](../paths/README.md), `Rule.pathLaw` checks
a local resolved signature against earlier ordinary declarations and
validates the exact normalized computation request. A finite table
interprets the fields, maps, points and point methods. Only their
occurrences in the specialized judgments are checked.
`PathStep.Ready.independent` proves that changing the default value
outside the table cannot change any realized input.

The eight subtrees establish formation of the carrier, the two endpoints,
the constructor path, the J motive under two binders, its reflexivity
case, the branch at the point images and the equality of its type with
the instantiated motive. The final subtree contributes to the conversion
ledger, including repeated references in the two endpoint comparisons.
The conclusion is formation of the computation type at level zero.
It introduces neither an inhabitant of that type nor a reduction rule.

The recursion test uses two free paths and two endpoint β steps.
The induction test uses a free family and section, with an inner J
for transport and an outer J for dependent action. Both reductions
are tested at reflexivity and rejected on a free path.

### Ordered computation witnesses

[OrderedPaths](../../RzkCore/OrderedPaths.lean) installs the resolved
one-path signature after checking the normalized ascriptions. Ordered
slots count backwards through path declarations only. The ordinary
history and all declaration lists share reserved names. Both Rzk
pins generate only ordinary eliminators when paths are present.

A use checks the entire installed signature, the qualified computation
name and the exact equation. It then checks the eight formation
premises through `Rule.pathLaw` and the supplied term at the resulting
identity type. Both trees use a local context with no external or
earlier declaration references. The path lookup record retains slot,
source, generated entry and mode in order. `CheckedAt.pathTerms`
derives formation and typing for every use in the accepted stream.

[PathWitness](PathWitness.lean) specializes the constructor path to
reflexivity for recursion and dependent induction. The dependent test
leaves the family and section arbitrary. Replacing J computation by a
reflexive comparison preserves formation but fails the witness check.
The paired [Rzk cases](../paths/install-ordered.rzk) use the actual
opaque computation constants. Replacing the induction computation by
reflexivity fails on the generic path. An arbitrary path witness,
a single interpretation of all heads across uses, multiple paths per
block and source elaboration remain outside the ordered fragment.

## Finite modal commands

```sh
lake env lean -DwarningAsError=true tests/full-verify/Locked.lean
```

`Locked.run` checks the ordinary prefix without external assumptions.
It uses its names to check freshness of generated point declarations.
Those blocks are available to later modal matches by position and exact
qualified identity. Installation freezes the identity annotation for
each ordinary field. In the corrected profile, recursive points have only
ordinary eliminators. Nonrecursive points add opposite and flat, with
sharp precisely for one constructor. The names follow Decl.hs 1124–1135
and Decl/Data.hs 174–182 at 575d5954. Three paired local Rzk fixtures
check the two sharp-name collisions and an unrelated name. The mode, arity, motive, coverage and recursion
checks belong to the use site. An ordinary recursive declaration can
therefore succeed before a flat match fails at the recursion check.

The second result lists each generated family lookup in command order,
including repetitions. A use selects the full generated constructor
telescope of that family. No command treats an ordinary declaration as
a modal constant or exports a modal derivation as an ordinary axiom.
Ordinary dependencies and bounds remain those of the ordinary history.

For [modal](../modal/) terms with literal natural levels, every checked
occurrence has a synthesized type whose levels fit the supplied height.
A bare
universe can serve as the highest available classifier. For every other
inferred type, `Safe.formation` supplies a typing derivation at an
available classifier. This additional synthesis check is conservative
when the ambient lock hides data needed to reconstruct a type.
The audit traverses the actual lock and binder contexts, generated
methods, branches and both endpoints of a comparison. The tests include
a discarded argument that needs height three for a result in Unit.
The audit repeats synthesis on nested terms. Its cost can be quadratic
even before accounting for substitution.

Term telescopes, face premises and any listed local boundary equations
are explicit hypotheses. Coverage and overlap use the same supplied
lock. The examples isolate invalid sharp distribution at the coverage
and overlap checks, with controls at a stronger premise or changed lock.
The latter does not move an equation to a new stage.

The ordinary cases above include specialized paths, shape points, pattern
binders and finite lists of faces. The modal commands check generated
point methods and conditional splits. General mixed term formation,
cross-fragment conversion and integration of arbitrary matches remain
open in #705.
Source elaboration, upstream implementation verification and model
soundness are separate obligations.

## Mixed interval atoms in a local split

```sh
lake env lean -DwarningAsError=true tests/full-verify/Mixed.lean
```

`Mixed.verify` takes a resolved local split and the same explicit
hypotheses as `Locked.splitAt`. Its ordered coordinates are directed
or auxiliary. Meet, join, both endpoints and directed inclusion use the
[interval rules](../lattice/README.md) at Rzk 0.11.4. The lock and
uniformity conventions are those of [the corrected modal checks](../modal/README.md)
at 575d5954. Terms are already oriented at the local stage. There is no
implicit reindexing of an outer assumption across a lock.

For a comparison, the operands must be accessible in the source context.
Then the translation tests the comparison at every Boolean row of the
probe. The internal sharp guard implements the universal row test.
It cannot grant access to an otherwise hidden coordinate. A disjunction
between formulas needs a single alternative valid on the entire probe.
This distinction persists for arm domains and local equations on overlaps.
The two-row example refutes every possible certificate for splitting a
join equality into a uniform choice between the two operand equalities.

`Mixed.certified` specializes an accepted lattice inequality or equality
to the row model. Its conclusion concerns truth at those rows. Sorting
and lock access for a split are enforced separately by `Mixed.verify`.
The specialization excludes the directed cover rule. These comparisons
do not establish a concrete semantics for modal terms or completeness
of the guard solver. Arbitrary term formation across fragments, paths
and general source-level boundary elaboration remain open.

Singleton Boolean enumeration alone would make every two auxiliary
points comparable and every directed point an endpoint. For every
input, `Valid.vertex` replays the certificates at one vertex with
arbitrary Boolean factors. Directed coordinates form a chain in the
product order. Flat coordinates of either sort satisfy the endpoint
axiom. Coverage has special cases for the two opposite directed
comparisons and for a flat point's two endpoints. Domains and local
equations still need a uniform choice. Structural agreement requires
actual equality of the arm terms.

Local hypotheses are introduced after the enclosing lock. A local
sharp assumption cannot supply a plain comparison, even in a split
already under sharp. `Valid.localUse` rechecks coverage, each domain
and overlap after weakening explicit sharp subformulas of the premise
and the two faces to truth wherever they are used as hypotheses.
This happens before translating atoms, so their internal comparison
tests are preserved. The paired hidden/local fixtures check all three
uses against the pinned Rzk checker.

[Mixed.run](../../RzkCore/MixedReplay.lean) checks a sequence of these
splits with declarations, uses and comparisons after the ordinary
prefix. [MixedProgram](MixedProgram.lean) checks the ordered family
lookups, including repeated uses, and the projection to ordinary history.

The combined check is conservative. In particular, reusing a sharp
assumption for a new sharp goal can require a separate change of
context that this local replay does not implement. Other valid inputs
may need different certificates for different checks. The lower-level
`Locked.splitAt` proves the original row-relative judgment alone.
Use `Mixed.verify` for the combined checks.

[MixedCover](MixedCover.lean) also exercises the ordered checker on
[finite mixed covers](../modal/README.md#nonempty-mixed-covers). The
projected binary split checks coverage using the first face and the
union of the rest. A singleton repeats its only face. The original
command retains the domain, reachability and bounded agreement checks
for every arm, including the first. These local inputs add no lookups.

## Shared point declarations

[Ordered.run](../../RzkCore/OrderedReplay.lean) accepts a closed ordinary
history and a sequence of declarations, modal uses, ordinary matches,
mixed splits, bounded comparisons and [conversion traces](../modal/README.md#conversion-traces). Each new point block occupies
point slot zero and shifts the older point blocks one place. Uses preserve the
prefix. Ordinary matches check the full signature and canonical
eliminator of the selected block. A matching source name alone cannot
justify a different constructor order. Both kinds of use at one slot
of the same prefix resolve to the same family by `Accepted.shared`.

`run_sound` retains the original history and its proof and conversion
reports at each declaration's bounds. An ordinary result records its
entry, motive, selected method symbols in constructor order and typed
evaluation function. `Accepted.compute` relates each constructor to its
selected method with recursive results supplied for its children.
Erasing ordinary matches and all non-point commands gives a `Locked.Checked` derivation.
`modalDependencies` identifies the resulting lookup list including
repetitions. Each mixed split still satisfies `Mixed.Valid`.

[Ordered.lean](Ordered.lean) exercises a shared two-constructor family,
a shifted slot, conflicting signatures, generated names, local methods,
mixed coverage and an indexed recursion. On the same recursive block
ordinary evaluation succeeds and the flat use fails at the recursion
check. Generated names follow the corrected Rzk revision `575d5954`.

The typed parameters, scrutinee, motive and method implementations remain
inputs local to the ordinary match. Its result adds no axiom to the
history. The point block format requires ordinary field annotations.
General indexed modal motives, path entries, raw source translation and
a semantic model for these commands remain separate obligations.

## Modal directed cube fields

[CubeFieldReplay](../../RzkCore/CubeFieldReplay.lean) checks a closed,
nonrecursive family with one constructor and one or more directed
interval fields. The declaration fixes their modalities. These are
cube fields in the sense of `checkDataConFieldLayers` in Rzk 575d5954.
The existing layered match checker keeps the cube private to domain
positions. `Locked.boundPlan` audits the generated methods and motive
at the supplied height. Arbitrary shape guards and indexed motives
are outside this fragment.

Cube slots count backwards through cube declarations. Point slots are
unchanged. The two lists share the ordinary and generated namespace.
An ordinary match's local symbols must also avoid earlier cube names.
`Ordered.cubeDependencies` records every cube use with its slot, source
and mode before projection to the point checker.

[CubeFields.lean](CubeFields.lean) checks the same two fields under
opposite and flat matches. With an opposite match only the opposite
field is accessible to a plain consumer. Both fields are usable under
flat. The paired fixtures in [modal](../modal/) check these uses and
name collisions. Both Rzk pins reserve `rec-b-CubePair`. Only the
corrected revision reserves `rec-sharp-CubePair`, as does this checker.

## Modal induction at one index

[IndexedModal](../../RzkCore/IndexedModal.lean) checks a family at
fixed term parameters, with one small index type and one nullary
constructor at a specified index. Installation checks the parameters
and the constructor index before introducing the family. A use selects
a declaration by reverse slot and exact source. Its mode determines the
locks on the parameters, index and subject. The family application
itself takes an ordinary argument. The explicit motive binds both the
index and an element of its fiber.

The checker specializes the motive twice. The single branch must inhabit
the fiber at the constructor index and constructor. The claimed goal must
use the supplied index and subject. Both specializations preserve typing
by substitution and both are audited at the declared height. At the
constructor, the checked method already inhabits the goal. The additional
semantic computation theorem assumes a free one-point family and a local
interpretation preserving the constructor and motive substitution. A
general interpretation of locks and arbitrary parameter instantiation
remain open.

[IndexedModal.lean](IndexedModal.lean) tests the Tagged and Id patterns
from Rzk 575d5954, including a motive depending on both binders.
[OrderedIndexed.lean](OrderedIndexed.lean) checks slot shifts, namespace
collisions and interleaved lookups. Indexed slots count only indexed
declarations. All declaration lists reserve names together, including generated
eliminators. `Ordered.indexedDependencies` retains slot, family, mode and
index argument for each use in order.

The [flat](../modal/idx-flat.rzk) and [sharp](../modal/idx-sharp.rzk)
fixtures change the binder type, branch or goal independently. The Lean
Route examples abstract the index type and origin as parameters, including
the roles of Stop and north in the flat example. They do not import the
Stop declaration. Both Rzk pins check flat. Only 575d5954 checks sharp,
so failures on v0.11.4 for sharp do not count as targeted rejections.

[ModalAscription.lean](ModalAscription.lean) checks an explicit annotation
at a converted family and a two-arm split under a sharp lock. The ordered
checker retains the original subjects and traces through
`CheckedAt.localValid`. Its projection uses the left term at the source
type on both faces to replay just the guard obligations. An invalid right
term can pass that projection. The full verifier separately checks the
actual terms at their shared source, then uses the same invariant type
comparison for both ascriptions. These syntactic judgments require agreement
throughout the locked context. Conversions valid only in the overlap and
implicit transport in downstream applications remain outside this rule.
The tests specialize the abstract crisp type of the Rzk examples to Unit
and retain the two distinct variables.

## Computation of unit and product cubes

[CubeCompute](CubeCompute.lean) checks uniqueness at the unit cube,
both projections of a pair and reconstruction from both projections.
Each certificate checks the complete goal, including unused coordinates
inside an intermediate equation. Reversal uses symmetry. The tests
substitute a pair into a conjunction of all four rules and interpret it
at an arbitrary point of a directed interval.

Both Rzk pins discharge [unit uniqueness](../tope/cube-unit-both.rzk),
[nested projection](../tope/cube-nested.rzk) and
[product reconstruction](../tope/cube-eta.rzk). They reject swapping
the components. The older [projection from an assumed equality](../tope/projection-release-gap.rzk)
uses a different rule. The Lean certificates for congruence can still
prove more than the pinned solvers.

### Binary splits in ordered programs

[Ordered.lean](Ordered.lean) exercises both admission routes of
`Mixed.SourceSplit`. Supply one row of bits per face, or prove that
the local premise entails bottom. The rows need not coincide. An empty
bit list specifies the all-false point. The theorem
`Mixed.SourceSplit.Valid.admitted` recovers both domains at those points
or excludes the premise in all three guard interpretations.
`OrderedAt.splits` retains this evidence through the command stream.

[Mixed.lean](Mixed.lean) also uses the underlying `Mixed.verify` for
synthetic coverage problems. A redundant empty face can be useful
there. That check alone no longer admits a binary ordered command.
The converted and finite cover commands keep their existing point
requirements. General contradiction search is outside this fragment.

## Bounded tope families

Both pinned copies of `TypeCheck/Unify.hs` compare the bounds of
functions into TOPE covariantly. From `t ≡ 0₂` one may widen to
`TOP`. The reverse comparison fails even if the current local faces
or the body could prove the endpoint. The application retains both
the original bound and the concrete body under the wider bound.
The test replays the function first, checks the sorted argument
and the entire guard, and compares the substituted result exactly.

The pinned `happy-subtype-variance-tope-family` and
`ill-subtype-variance-tope-family` cases compare the direction inside
an enclosing function domain. The independent Lean controls isolate
the family rule itself. In `ill-tope-family-domain-non-instance`, a
body returning TOP on the empty domain cannot be applied to obtain
an arbitrary type. The Lean test accepts the function and rules out
every certificate for that point in the unrestricted context.
The same application is valid under BOT.

This command consumes a resolved concrete family. Inferring family
parameters, inserting bounds in source syntax and reproducing warnings
remain separate. The local proof uses no declaration references.

## Declaration heights (#1284)

Run these tests under the root lock.

```sh
lake env lean -DwarningAsError=true tests/full-verify/HistoryHeight.lean
lake env lean -DwarningAsError=true tests/certificates/HeightBounds.lean
```

[HistoryHeight](../../RzkCore/HistoryHeight.lean) selects a checked root
and entries named by its transitive declaration report, including uses
charged to conversion. Selection tests the full key. The original ordered
reports and external assumptions are retained. Multiple uses of one
entry do not increase a maximum.

* `required` is the least joint bound for the **submitted inventories**.
  Each uses its own assignment, signature levels, raw judgment, telescope
  and schema arguments. At or above this bound each selected inventory
  meets its original scope and constraint checks.
* `recorded` bounds the **checked derivations**. An ordinary import edge
  requires agreement of all level values and the recorded height. This
  extends transitively, so the maximum equals the root's recorded height
  even if an unrelated declaration in the history uses a different assignment.
  Raising a judgment retains the original keys and requires derivations
  for authorized external assumptions. It does not rerun a certificate
  against rewritten keys.

The [semantic comparison](../../Semantics/HistoryHeight.lean) uses the
same taller partial interpretation for the selected declarations and
its literal prefix at the recorded height. It transfers validity under
the original hypotheses without supplying a soundness instance.

An intermediate classifier can be absent from all submitted inventories.
Computing a smaller sufficient bound from the entire checked proof tree
still needs an account of such steps (#700). Increasing the height cannot
resolve a contradictory constraint or yield one finite height for all
unbounded valuations.

## Intermediate judgment levels (#1290)

`LevelTrace.audit` uses `FullVerify.replay` at the original limits and
prior declarations. A successful report retains the exact proof and
conversion ledgers. Deriving the judgment still requires `Supports`,
including evidence for external assumptions. Source acceptance is unchanged.

[The observer](../../RzkCore/LevelTrace.lean) revisits the proof after
success, recomputing the plans to record each goal in pre-order. The
`Traversal` and `Forest` relations match every child to its planned
premise in order. A visit marks whether a reference at that judgment
would be charged to conversion. Conversion rules also pass this status
to their premises. All occurrences contribute the levels of the judgment
and its telescope, including references and repeated uses.

Run `lake env lean -DwarningAsError=true tests/full-verify/LevelTrace.lean`.
The inline conversion in the coercion now contributes the missing classifier.
The computed height is least for these observed judgment checks. Unit
introduction demonstrates a separate local level-zero guard on a tree
whose judgments mention no levels. Its observed height is zero and
replay requires at least one. See the following sections for internal guards and
imported proof trees.

## Local height guards (#1293)

[RuleGuards](../../RzkCore/RuleGuards.lean) keeps the original report
and appends the local checks in proof-tree order to the judgment levels.
Repeated and already visible levels are retained. The following table
identifies the height-sensitive tests of the ordinary plans on this pin.

| Plan | Local levels | Where the test occurs |
| --- | --- | --- |
| Unit formation, introduction and η | 0 | `Rule.planAt`, `ConversionRule.plan` |
| Universe formation | successor of the universe index | `Verify.compile` |
| Decoding, type and membership lifts, invariant type equality lift | requested level | `Verify.compile`, `ConversionRule.plan` |
| Π and Σ formation | maximum of the input levels and requested output level | `Verify.binary` |
| Shape point and match | 1 | `RealizedShape.checkDeclaration` |
| Local path computation | 1 | `PathData.verify` through `PointData.check` |

Run `lake env lean -DwarningAsError=true tests/full-verify/RuleGuards.lean`
and the Shape and Path fixtures in this directory. The combined minimum
for unit introduction is one. Shape and path declarations must also
accommodate level one.

`inspect_height_iff` characterizes passing the collected level checks at
fixed arity and valuation. Its proof uses the scope information recovered
from accepted replay. The correspondence of the table with every plan's
implementation should be reviewed whenever a rule changes. The theorem
does not establish successful replay after changing the height. Reference
keys include an exact height. Their original dependencies and the need
for support remain in force. Imported proof trees, schema metadata and
checks outside ordinary replay require their own evidence.

## Imported proof trees (#1298)

Run `lake env lean -DwarningAsError=true tests/full-verify/HistoryHeight.lean`.
[ClosureInventory](../../RzkCore/ClosureInventory.lean) runs the ordinary
checker first. `audit_isSome` proves agreement on acceptance. `exact_run`
recovers the entire checked output, newest first, and pairs every entry
with the submitted certificate replayed at its original prior prefix.
`Aligned.cons` keeps each tree's report and the schema argument references
separate. Appending the latter to the proof dependencies yields exactly
the checked footprint, including both lists of assumptions.

Choose a root in that output. `selected_entries` and `covers` connect
the rows to the checked transitive closure by full key. Each row uses its
own valuation for the submitted levels, visited judgments, listed
rule guards and named argument checks (see #1303 below). `height_checks_iff` gives the least height passing those
level checks. The regression compares three bounds.

| Case | Submitted | With proof trees | Recorded |
| --- | ---: | ---: | ---: |
| Lower comparison | 2 | 2 | 2 |
| Imported inline conversion | 2 | 3 | 3 |
| Same conversion with slack | 2 | 3 | 4 |

An unrelated row requiring six contributes nothing to the selected
closure. A schema-only import contributes the unit guard. The expected
judgment of an external assumption is checked. Its proof is still an
external obligation.

Changing only the consumer's height in the last case breaks the exact
key check. `derive` uses the recorded bound and still needs evidence for
every authorized external assumption. The existing `valid_selected_iff`
applies to the projected entries with that evidence and a single compatible
interpretation. No validity in a concrete model, source elaboration, or
replay at the smaller measured height follows from this audit alone.

## Named schema arguments (#1303)

Run `lake env lean -DwarningAsError=true tests/full-verify/SchemaHeight.lean`.
The ordinary proof tree does not visit the judgments of named schema
arguments. The separate validator in
[Certificate](../../RzkCore/Certificate.lean) checks their written levels
and scans their local telescopes. Each row now appends these extra levels
in reference order, retaining repeated arguments. Telescope classifiers
are recorded newest first. A variable reads its annotation in the older
part of the telescope.

For example, consider a unit proof with an authorized section parameter
whose expected judgment is `X : U₁ ⊢ unit : Unit`. The tree needs only
height one. The written level of `U₁` requires height two, and checking
its classifier requires height three. Rebuilding the inputs at height
two succeeds for `X : U₀` and fails for `X : U₁`.

For an accepted reference list, `checkSchemaReferences_levels_iff`
characterizes the context and level checks at any candidate limits.
`checkSchemaReferences_checks` separately proves that every consumed
key has the recorded height. The inventory alone cannot validate an
ill-formed telescope, change a key or authorize a missing assumption.
