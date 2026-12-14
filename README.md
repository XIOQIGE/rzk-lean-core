# `rzk-lean-core`

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

This Lean 4 project develops an independent verifier for a universe-stratified revision of Rzk and a proof that checked declarations hold in a specified model.

## Read one annotated declaration

The [Lean frontend](RzkSource.lean) reads UTF-8 bytes without a source capture
or an external parser. The following commands run from the repository root.

```sh
lake --wfail build
lake env lean --run tools/Parse.lean tests/source/identity.rzk
lake env lean -DwarningAsError=true --run tests/source/Parse.lean
```

```text
def id [i] : Π (A : U i) (x : A), A := λ (A : U i) (x : A), x
```

The inspection command prints the written syntax tree. It returns 0 on
parse success, 1 for a source diagnostic and 2 for usage or I/O errors.
Every span is a zero-based, half-open byte interval. The declaration
spans the first through last tokens, excluding surrounding whitespace.

This spelling is provisional for [J0.1](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1100#issuecomment-7666320238).
The level and grammar decisions in #1101 and #1102 will govern migration.

```text
definition ::= "def" name "[" name "]" ":" "Π" binder+ "," atom ":=" "λ" binder+ "," atom EOF
binder     ::= "(" name ":" atom ")"
atom       ::= name | "U" name
```

Names match `[A-Za-z_][A-Za-z_0-9']*` except for `def` and `U`. Words
and `:=` use longest match. Only spaces, tabs, CR and LF are skipped.
The level parameter is separate from the two ordered lists of ordinary
binders. There is no schematic prefix in this fragment.

[RzkSource.parse_sound](RzkSource.lean) proves that successful parsing
gives a complete [lexical derivation](RzkSource/Lexer.lean) whose
characters encode back to the supplied bytes, and a [grammar derivation](RzkSource/Syntax.lean)
for the returned declaration with empty suffix. Both relations account
for the written names, annotations and byte positions. The theorem starts
at the bytes delivered by file I/O and assumes the Lean runtime executes
the definitions faithfully. It makes no completeness claim.

The [changed body](tests/source/wrong-body.rzk) parses as `A`. Determining
that it fails typing belongs to #1092. The [second declaration](tests/source/trailing.rzk)
fails at its first token. The installed checker, correspondence to the
adopted grammar and checked judgment, and model interpretation remain
separate obligations under #1093, #1374 and #530.

## What the code establishes

- [RzkCore](RzkCore) contains checked components for universe bounds, cubes, tope certificates, scope, substitution, bounded judgments and schematic instances. [Checking an ordered declaration history](RzkCore/Declarations.lean) uses a per-declaration verifier. [Indexed replay](RzkCore/Verify.lean) checks the [37 instantiated declarations for constant finality](tools/final-object/README.md#check-every-declaration) against an independently supplied source capture and trusted finite elaboration plan. Full-language elaboration and checking remain open.
- [Two interval sorts](tests/lattice/README.md) check bounded distributive lattice comparisons and the inclusion of directed points. Ordered cover is restricted to the directed sort.
- [Modal contexts](tests/modal/README.md) check accessibility at all three layers, typed substitution, dependent modal lets and head computation.
- [Locked case analysis](tests/modal/README.md#locked-case-analysis) checks generated modal methods, disjunction coverage and conversion on overlaps.
- [Resolved patterns](tests/patterns/README.md) translate tuple binders to typed projections and compile checked branches in constructor order.
- [Unindexed path constructors](tests/paths/README.md) check endpoint images, dependent methods and generated propositional computation types under explicit realization premises.
- [Semantics](Semantics) develops split comprehension, section reindexing and decoded universe interfaces. [Ordinary dependent types](Semantics/DependentTypes.lean) give the split data and derive stability of the section operations. [Local validity](Semantics/DependentValidity.lean) ties them to raw judgments at one valuation and height, assuming the relevant classifier closure and interpreter equations. [Examples](Semantics/Examples/DependentTypes.lean) exercise the same inputs in the kernel and in a two-level family model. [Initial soundness](Semantics/Initial.md) proves the [model contract](Semantics/Soundness.lean) for all current rules under explicit evaluation and realization hypotheses. The [raw bisimplicial data](Semantics/Bisimplicial.lean) still need a concrete interpretation with the required laws.

## Roadmap

[Hub #5](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5) integrates the initial rules. [Hub #31](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/31) connects certificate replay and a concrete model to the first final-object and Yoneda transports. [Hub #530](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/530) tracks the stronger result for every admitted rule, checked imports and all recorded assumptions, followed by replay of both Rzk libraries.

The [planned Bridge package](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/675) imports the kernel and the shared analytic foundation downstream. This keeps both foundations independently buildable. See [the Lane C guide](AGENTS.md) for the queue and review steps.

## Palomar Hygiene

- Zero `sorry` and zero custom `axiom` declarations on `main`.
- `RzkCore` stays permanently Mathlib-free.

## Build

```sh
lake build
```
