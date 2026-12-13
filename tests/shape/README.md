# Shape contexts and tope semantics

```sh
lake --wfail build
lake env lean tests/shape/Semantics.lean
```

At each bisimplicial degree, the interval has a bounded total order with
distinct endpoints. Restrictions preserve the endpoints and order. The
standard horizontal interval supplies these laws: its points are the monotone
maps `[p] → [1]`, ordered pointwise, with trivial vertical restriction.
Each map has a single threshold, so two maps from the same `[p]` are
comparable at the whole simplex.

Sorted cube terms induce natural maps. The tests interpret both ordered
faces of the square and show that each has a point outside the other. They
also check the empty endpoint intersection, the edge outside the union of
its endpoints, and the pullback of a guard on an already restricted domain.
The semantic entailment theorem covers the declarative rules, and the
certificate corollary uses the existing verifier's scope and soundness
theorems. Malformed terms have only the fallback evaluation used in the
proof about raw reflexivity rules. Certificate acceptance still checks
their cube sorts.

`ShapeRealization` states what a comprehension model supplies to use these
shape diagrams as the bases of its interpreted telescopes. The subobjects
and their pullbacks here concern the cube and tope layers. Interpretation of
guarded dependent types, their sections and their computation belongs to
the follow-up unit. [Guarded family interpretation](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/551)

## Directed comparison of ordinary shape functions

[Adapt.shape](../../RzkCore/AdaptReplay.lean) produces an explicit shape
abstraction over the target domain. Its cube sort must equal the source
sort. Check the source guard under the target guard and the shifted
ambient hypotheses. Under this same binder, weaken the source function,
apply it to the fresh coordinate and transform the result. The lemma
`CubeSubst.fresh_lift_weaken` recovers the original family, including
its older cube coordinates. The proof children after input typing are
formation of the target family and the children of the body transformation.

Run `lake env lean -DwarningAsError=true tests/full-verify/ShapeVariance.lean`
after the build. The free function has a restriction at j = i. The
checker uses the new diagonal hypothesis together with the older k = 1
hypothesis. Under the diagonal the restriction at j = i supplies a
prescription everywhere. Under just j ≤ i it cannot. A comparison
under the wrong guard or at the wrong coordinate fails. A named corner
equation must retain the exact extended context.

### Domain used for comparing results

The [release unifier](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Unify.hs#L338-L346)
checks domain entailment but omits the local target guard while comparing
codomains. The [corrective revision](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/src/Rzk/TypeCheck/Unify.hs#L340-L358)
uses the supertype domain. Check each file separately with both binaries
using `rzk typecheck --rstt-safe=off` and `rzk typecheck --json`.

| Comparison | v0.11.4 | 575d595 |
| --- | --- | --- |
| [Narrow to the diagonal](compare-narrow.rzk) | Accept | Accept |
| [Widen off the diagonal](compare-widen.rzk) | TypeErrorTopeNotSatisfied 5:33 | Same |
| [Different result coordinate](compare-fiber.rzk) | TypeErrorTopeNotSatisfied 5:35 | Same |
| [Swap on the diagonal](compare-diagonal.rzk) | TypeErrorTopeNotSatisfied 5:34 | Accept |
| [Symmetric guard](compare-restriction.rzk) | Accept | Accept |
| [Prescribe everywhere locally](compare-restriction-local.rzk) | TypeErrorTopeNotSatisfied 5:40 | Accept |
| [Wrong prescribed value](compare-restriction-wrong.rzk) | TypeErrorUnifyTerms 5:44 | Same |

The Lean transformation uses the target context as in the corrective
revision. These are reference diagnostics. In particular, the swap
of arguments to a neutral family exercises Rzk unification. The local
Lean transformation still needs a checked body transformation and
does not derive general equality of distinct neutral applications.

### One function at two locally equal points

**Historical source examples.** [Swap](point-swap.rzk) supplies the
diagonal face explicitly. Replace only that face by [an inequality](point-le.rzk).
Both arguments still belong to the square, but at i = 0 and j = 1 the
swapped pairs differ. [Changing a coordinate](point-wrong.rzk) instead
fails even on the diagonal at i = j = 1. The historical cube comparison
checks entailment in the local context
([release](https://github.com/rzk-lang/rzk/blob/fbd8b2676c1aeabdad4ec3fc4df8b0948218584a/rzk/src/Rzk/TypeCheck/Unify.hs#L190),
[postfix](https://github.com/rzk-lang/rzk/blob/575d5954fec92e539f05511b2c7c1c9c3bc1ddf1/rzk/src/Rzk/TypeCheck/Unify.hs#L195)).
These fixtures give no source acceptance result for the revised language.

**Certificate.** Run
`lake env lean -DwarningAsError=true tests/full-verify/ShapePoints.lean`.
`Comparison.verify_sound` checks the resolved function, both cube typings,
both guards, local point equality and the result fiber. In the
[dependent example](point-fiber.rzk) the two fibers differ syntactically.
Moving the second application into the first fiber requires a checked
type equality in that direction. [An unavailable guard](point-unavailable.rzk)
fails earlier and counts only as a guard test. The original ordered command
`shapePoints` adds no history lookups. Its result gives both typing derivations and
`Comparison.Valid.termEq` gives the exact kernel equality. The
executable checker and its certificate syntax are unchanged.

**Model.** In the bisimplicial restriction model the two guarded maps
coincide over the given faces. For a supplied dependent display, a
section of its shape product and a lawful test diagram,
`shapePoints_applyAt` proves equality of the two evaluation lifts.
The test instantiates this statement on the horizontal interval.
Interpreting arbitrary checked functions and their fiber conversions
remains a separate obligation.

### Which kernel equalities follow?

For `ok : Comparison.Valid L c`, the target `Derivable L c.termEqJudgment`
expands to

```lean
Derivable L (.termEq c.ctx (.shapeApp c.fn c.left)
  (.shapeApp c.fn c.right) c.result)
```

The function typing supplies `ok.checkedContext`. With its tope scope,
each sorted point and its own guard give `ok.leftMap` and `ok.rightMap`.
The result is the left fiber. In the moving-fiber test, the right fiber
differs, so `ok.typed` uses invariant type equality from right to left
and the allowed transport target to type the right application there.
This transport concludes a typing judgment.

* For identical raw arguments, `ok.termEq_of_samePoint` applies
  `shapeAppCongr` to reflexivity of the function.
* At the swapped points under i = j, the two substitution maps differ
  on their newest variable. The test rules out every direct instance
  of the conclusion of `shapeAppCongr`, which repeats one argument.
  The same congruence certificate succeeds at the repeated point and
  fails at the swapped pair.
* A constant shape abstraction at those different arguments has a
  checked equality by two β steps, symmetry and transitivity. The
  variable head in the swap example has no such β redex. Shape η
  compares functions at one fresh coordinate. Expanding that head
  and reducing at each point returns the original two applications.

These checks isolate a missing step in those routes. In particular,
the restricted Unit example admits a shortcut via forgetting, Unit
uniqueness and restriction extensionality. The fixture also compares
a moving restriction of U₀ whose boundary fixes the code only at zero.

[Hub #1164](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1164)
adds one [kernel rule](../../RzkCore/Judgment.lean), `shapeAppCongrAt`.
It uses one typed function, a scoped guard, both point sorts, both
guard entailments and the local point equation. Its result type is the
left fiber. With no conversion the right fiber must be literally the
same expression. A supplied level requires a permitted transport target
and invariant right-to-left type equality at that level. The conversion
premise participates in derivation induction. Cube reindexing and term
substitution commute with both fiber instantiations. A reversed proof
fails as submitted. An explicit application of symmetry may reorient it.

Replacing i = j with i ≤ j preserves the two endpoint typings, but
(0,1) refutes the swap. The guard requiring zero fails even on the
diagonal at (1,1). Bad certificates for the individual guards are
separate from a false guard.

### What the interpretations establish

In the [initial semantics](../../Semantics/Initial.md) the extra
`ProductComparison.pointEq` law identifies the points of a true
equation at a satisfying assignment. `ProductComparison.shapeAppAt`
computes both actual application values using the same function and
environment. Both extended assignments satisfy the guard and coincide,
so the two dependent fiber values agree.
[`Presentation.shapePoints`](../../Semantics/ShapePoints.lean)
realizes each occurrence in its own fiber. The right section transports
to the left along every identification of those interpreted types,
including that obtained from the checked conversion.
`Examples.Initial.guardedComparison` uses the horizontal interval at
(0,0) with terminal ordinary values. A presentation connecting arbitrary
interpreted terms to the bisimplicial lifts above remains open.

### Named dependencies of a comparison

Run both fixtures from the repository root after `lake --wfail build`.

```sh
lake env lean -DwarningAsError=true tests/full-verify/ShapePointReplay.lean
lake env lean -DwarningAsError=true tests/full-verify/ShapePointParameters.lean
```

`FullVerify.ShapePointReplay.run values height prior allowed request`
takes a resolved comparison, its proposed dependency lists and the
corresponding declaration slots. Supply the checked prefix available
**before** the comparison, newest declaration first. Slot zero is the
latest declaration in that prefix. Each slot must select the exact
key and judgment found by replay. A section parameter consumes no slot.

The adapter replays the function first and the optional invariant
conversion from the right fiber into the left second. It appends
their proof lists and their conversion lists separately, retaining
order and repetitions. References below a conversion belong to the
conversion list even within the function proof. Every reference
must match the full level assignment and height. In the parameter
fixture, changing a level unused in the judgment still fails.

`run_closed_iff` proves that on an empty history, empty authorization
list and empty report, acceptance agrees with `Comparison.verify`.
`run_exact` identifies the returned footprint with the request.
`run_supported` derives validity given support for that footprint.
`run_sound` takes the checked history and derivations of the authorized
external judgments at their own bounds. It returns `Comparison.Valid`
for that same request. In the named example, the function is at slot
one. Slot zero provides a typing used only inside the fiber conversion.
Moving the comparison before that declaration prevents replay.
Deleting its entry from the report fails even with both declarations
available. Neither test changes the two points.

`run_termEq` projects the equality with the same checked history and
external premises.

### Ordered comparisons

[Hub #1270](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1270)
connects the adapter to [OrderedReplay](../../RzkCore/OrderedReplay.lean).
The two commands have distinct input contracts.

* `shapePoints` still uses local verification. Its equality is
  `Sound.shapePointEquality` at the supplied limits.
* `replayPoints` checks a request against the ordinary prefix visible
  at that command. `Ordered.run` checks the ordinary declarations first,
  then runs commands with **no external authorization**. Installing a
  modal block preserves the ordinary prefix. An ordinary declaration
  missing from that prefix cannot be supplied by a later command.
  The request uses `Shapes.values L` and `L.height`. As for named shape
  lookups, `Shapes.bounds L` retains the arity, height and all in-range
  values, extending the finite valuation by zero outside the arity.

`CheckedAt.replayed` recovers successful replay and equality of the
submitted and computed footprints. `CheckedAt.pointDependencies`
compares actual replay results with the ordered lookup audit, including
declaration slots and both assumption lists. For an accepted run every
entry succeeds. A repeated request gives a second entry. The fixture
interleaves two comparisons with a modal installation and lookup and
a closed comparison. The first conversion uses one declaration twice.
A stale slot, missing declaration, omitted or misclassified dependency,
or unauthorized assumption fails at the comparison.

`Sound.replayPointEquality` and `Sound.replayPointTerms` give the exact
equality and both endpoint typings at the left fiber. No kernel rule
changes here. Interleaving new ordinary declarations within this stream,
source elaboration and transfer to the intended Reedy model remain open.
