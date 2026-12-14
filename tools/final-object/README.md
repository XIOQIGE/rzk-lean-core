# BR-1 source input for constant finality

[Hub #699](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/699)
binds the [actual source](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/01-final-objects.rzk.md#L8-L22)
to a **raw verification input**. The output JSON includes the closed goal,
37 instances including the root, the ordered earlier environment, and a
plan with the pinned module manifest and exact source commands. The root
is a function taking FunExt explicitly as its first argument. The checked
history has no external assumptions. This says nothing about discharging
that parameter at a use site.

## Reproduce

Use Lean 4.35, Python 3.11+ (without -O), Rzk 0.11.4 and the pinned Git
trees from [source-files](../source-files/README.md). Generate the independent
formalizations capture as `$scratch/f.json` there. From the same checkouts
generate the [#666 dependency evidence](../corpus/dependencies/README.md)
as `$scratch/deps.json` and the [#669 universe report](../corpus/universes/README.md)
as `$scratch/levels.json`. Use the current compact schema for #666.

Prepare the trusted finite elaborator's two external inputs in a **new**
directory under trusted scratch space. Run from the Core root.

```sh
python -B -m unittest discover -s tools/final-object -p 'test_prepare_helpers.py'
python -B tools/final-object/prepare_helpers.py "$scratch/helpers"
```

The preparation command reads the two public GitHub API comments below.
For an offline run, append `--archive "$archive"` where the directory contains
the original GitHub REST comment objects as `7630089798.json` and
`7630452425.json`. The command checks the source IDs, extracts the first
tilde-fenced Python block from each, normalizes LF endings and verifies
both SHA-256 digests before writing any helper. It refuses an existing
destination. If either source changes or disappears, use an independently
preserved matching archive. Do not refresh digests to silence a mismatch.

Preparation never executes the helpers. Review their contents before the
following replay steps. The generator retains its own digest checks.
A matching digest establishes input identity only. To independently
check replay, use a fresh directory and the pinned sources, regenerate the
capture and plan independently of the exporter, then check the actual
request, proof and rejection controls below. Record the exact revisions,
assumptions and results. The finite elaboration remains trusted.

* [#707, comment 7630089798](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/707#issuecomment-7630089798) as `verify_final_object.py` extracts the 38-definition slice and five supplementary checks.
* [#703, comment 7630452425](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703#issuecomment-7630452425) as `verify_bridge.py` supplies the finite elaboration, including fresh section slots and implicit applications.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/source-replay/Audit.lean
python -B "$scratch/helpers/verify_final_object.py" --create \
  --formalizations "$FORMALIZATIONS" --upstream "$FORMALIZATIONS/dependencies/sHoTT" \
  --rzk "$(command -v rzk)"
python -B tools/final-object/generate.py "$scratch/helpers" "$scratch/f.json" \
  "$scratch/deps.json" "$scratch/levels.json" "$scratch/plan.json"
lake env lean -DwarningAsError=true --run tools/final-object/Driver.lean \
  "$scratch/f.json" "$scratch/plan.json" emit "$scratch/request.json"
lake env lean -DwarningAsError=true --run tools/final-object/Driver.lean \
  "$scratch/f.json" "$scratch/plan.json" check "$scratch/request.json"
```

The capture and plan are trusted, independently regenerated inputs. Only
the final argument to `check` is exporter-controlled. The observed plan
SHA-256 was `0de2d15bf0a0ce9908c3de870adcdd6178a565f4e0a89b6c5a9e82b9d2520d18`.
The request SHA-256 was `2131d1d4cd8681a851d1cf7d218a6a8dcc5d57acaf38cc10dcd3ce8f8b173cfe`.

## Evidence and limits

* The root's seven written references agree with #666. The lookup ledger
  also records all 19 distinct earlier declarations inspected when
  elaborating the root, including unfolding and type comparison. It includes
  ordinary lookups, so these two lists can overlap. Reduction caches are
  cleared between declarations. #669 explicitly skips this source template.
  We supply the finite rank proposal of #703 instead and check the
  assignment 0, the two higher signature levels and height 3 through #553.
* The independent adapter supplies the closure, lexical binding, section
  abstraction (including the slice's scoped funext at eq-htpy), level
  decoration, implicit spines and reduction consultations. It projects the
  single shape schema Δ¹ to the full interval, represents the two faces
  by a disjunction and recOr, inserts explicit forgetting witnesses, and
  applies the based J motive under the two kernel binders. These choices,
  their completeness, the #698 parser and Git boundary remain trusted.
  The upstream check is a comparison. No supplementary test becomes a premise.
* Lean resolves the complete #698 input, locates the pinned commands and
  expands the 37 ordinary templates in dependency order by capture-avoiding
  substitution. It checks surviving slots against the two ledgers and
  compares the FunExt domain and annotation with the earlier definition.
  #556 checks exact references including judgments, #553 checks object
  scope, levels and schema saturation. Every earlier entry must occur in
  the transitive support of the root.
* `accepts_sound` identifies the actual audited root and all prior judgments
  and ledgers. `exact_replay` proves uniqueness at fixed inputs. The
  recording verifier authenticates footprints only. The additional pass
  below checks derivations, including conversions and typed η laws.
  The BR-3a consumer (#707) needs the interpretation and transport.
* The driver exercises a swapped module, missing direct and conversion
  dependencies, a missing declaration, a changed level, low height, a
  different goal, a removed FunExt binder and altered profile flags.

## Check every declaration

[Hub #697](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/697)
adds [indexed proof replay](../../RzkCore/Verify.lean). Continue from the
same scratch directory and files above. The request and proof can be
provided by an untrusted exporter. Keep the independent capture and
reviewed plan fixed.

```sh
lake --wfail build
lake env lean -DwarningAsError=true tests/source-replay/Verified.lean
python -B tools/final-object/certify.py "$scratch/request.json" "$scratch/proof.json"
lake env lean -DwarningAsError=true --run tools/final-object/Replay.lean \
  "$scratch/f.json" "$scratch/plan.json" "$scratch/request.json" \
  "$scratch/proof.json" --controls
```

With the request digest above, the observed proof SHA-256 is
`76ecad0f6a0939bff0e726b7e13cc912b60bca219085ee1204684d4d6937d613`.
The run reconstructs 37 derivations from 60,535 rows. The root has
seven written references and 19 consultations. All 36 prior keys occur
in its transitive closure. The external assumption list is empty.
FunExt is still the first argument of the reconstructed function.

The optional controls change a child, a level, a boundary datum, coverage
evidence, an imported assertion, the conversion ledger and the FunExt
binder. They also swap two proof roots without changing the source input.
Each failure must occur at the expected check. The smaller Lean test
covers backward indexing, scope, lifting and exact judgment comparison.

### Certificate and trust boundary

1. `certify.py` searches for a derivation of each expanded judgment. It
   shares syntax and subproofs, guesses classifiers, exposes type aliases
   and uses typed β, comparison of functions at fresh variables, and
   comparison through explicit restriction forgets. A failed search is
   inconclusive. The script adds no assumptions to the verifier.
2. `Replay.lean` decodes a syntax table, contexts, proof rows and one root
   per declaration in source order. Indices are zero-based. A proof row
   contains an operation, context index, operands and an ordered list of
   previous row numbers. Shape lambdas here use the full interval. A
   universe index n denotes n successors of level parameter 0. The JSON
   reader and this compact encoding are outside the theorem. The theorem
   takes the decoded Lean objects as inputs.
3. The kernel reconstructs the conclusion and all ordered premises of
   every row at the same bounds. A reference to a closed derivation uses
   checked reindexing and weakening. There is no operation that assumes a
   global judgment. `Verify.checker` exposes single-goal verification.
   `Verify.declarationVerifier` requires agreement with the exact expanded
   judgment, using a table of already derived facts.
4. `Verify.run_sound` proves agreement with the independent #699 pass and
   a checked history at parameter value 0 and height 3. The two named
   dependency lists come from source elaboration. The proof program works
   on the expanded terms. Its internal indices identify subproofs, so they
   need no global name resolution. `Verified.support` proves derivability
   of every referenced judgment and absence of reported external
   assumptions. `Verified.prepared` hands the same goal to a consumer of
   the independently prepared input at `Verify.limits`.

The 37-entry result is an execution of the proved-sound checker. The
repository does not store a kernel-normalized proof of this particular
execution. The independent plan still trusts the elaboration decisions
listed above. No total elaborator, concrete Reedy interpretation, FunExt
witness or analytic transport follows from this check.

## Conditional interpretation of the verified root

The replay command above now calls
[`Semantics.FinalitySection.certify`](../../Semantics/FinalitySection.lean).
For the same decoded capture `i`, trusted plan `p`, request `r` and program
`c`, `certify_eq_run` proves identical success and failure after erasing
the extra proof. The driver instantiates the proof at Lean universes
`.{1,1,1}`. The theorem is universe polymorphic. Its object-language
limits stay fixed at valuation `[0]` and height 3.

Given `ok : Verify.run i p r c = .ok ds`, use
`(run_section ok).sectionOf I sound` for an interpretation `I` at those
limits and `sound : IsSoundModel I`. The [consumer test](../../tests/semantics/FinalitySection.lean)
recovers the actual context, interpreted root type and section. The
partial lookup `extract I r` succeeds, the evaluator sends this root
lambda to that section, and composing it with the type projection
gives the identity on the interpreted empty context. The same result's
`verified` field keeps the ordered history, derivations and exact reports.
Its `shape` identifies the first domain in both the type and the lambda
with the value of the earlier FunExt declaration. A use of the function
still requires a FunExt argument.

The command executes the verifier with the conditional proof erased.
It supplies no concrete sound model and makes no new claim about source
elaboration or decoding. To reach
[the ordered criterion](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/683),
[#703](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/703)
and [#707](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/707)
must provide the sound interpretation with its size and fibrancy
hypotheses, interpret FunExt, identify the function object and the actual
constant point, and compare hom-types as spaces. In B the incoming fiber
of (d₁,d₀) is ordered (x,b) for every x. In the functor object it is
(f,const b) for every f. The comparison must cover those quantifiers
and preserve and reflect contractibility. The independent analytic
proof does not supply this identification.
