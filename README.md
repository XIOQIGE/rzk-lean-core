# `rzk-lean-core`

> **Organization Hub & AI Agents**: Part of [`higher-category-formalization`](https://github.com/higher-category-formalization).
> For the cross-repository Bilingual Blueprint, open problems, task queue (GitHub Issues), and LLM orchestration rules, start at [`synthetic-and-analytic-higher-categories`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories) (`AGENTS.md` → `okf/index.md`).

This Lean 4 project develops an independent verifier for a universe-stratified revision of Rzk and a proof that checked declarations hold in a specified model.

## Install and check a file

Use a clean checkout and the Lean toolchain in [lean-toolchain](lean-toolchain).
With the toolchain already installed, run these commands from the repository
root on Linux. The build has no external Lake dependencies.

```sh
lake --wfail build rzk-check
mkdir -p "$HOME/.local/bin"
install -m 755 .lake/build/bin/rzk-check "$HOME/.local/bin/rzk-check"

work=$(mktemp -d)
cp tests/source/identity.rzk "$work/example.rzk"
(
  cd "$work"
  "$HOME/.local/bin/rzk-check" example.rzk
  "$HOME/.local/bin/rzk-check" --level 1 --height 3 example.rzk
)
```

`rzk-check [--level N --height H] [--project | --functions | --paths | --paths-project] FILE` checks
one [bounded G0.1 definition](#check-one-bounded-instance) by default.
Use `--project` for an [ordered pair](#check-an-ordered-project),
`--functions` for [explicit local functions](#check-local-functions), or
`--paths` for [identity formation](#check-identity-formation),
[applied types](#decode-an-applied-type-family),
[local reflexivity](#check-local-reflexivity) and
[based elimination](#check-based-elimination). Both paths modes also support
[dependent product codes](#return-a-dependent-product-code) and
[dependent sum codes](#check-dependent-sum-codes).
Use `--paths-project` to [instantiate a named path dependency](#instantiate-a-named-path-dependency).
Use `--c1-project MANIFEST` for a [C1v1 project](#check-a-c1v1-project).
The default legacy instance has level value 0 and height 2. Supply both natural
numbers in the order shown to change them. Prefix a filename starting with
a dash with `./`. Exit 0 prints the checked name and instance. A source
failure gives exit 1 and a zero-based byte offset on stderr. Usage and
file I/O failures give exit 2.

The [driver](CheckMain.lean) reads the whole file as bytes and reports
success only on the `.ok` branch of `RzkSource.checkFile`,
`RzkSource.Project.check`, `RzkSource.Functions.checkProfile`,
`RzkSource.Functions.PathProject.check` or `RzkSource.C1.process` as appropriate. UTF-8 validation
is inside the checker. The CLI relies on the filesystem, Lean compiler,
runtime and OS to deliver the file, execute the definitions and report
the result faithfully. It does not need another Rzk installation, Stack,
Python, a network connection, source captures or an external proof.

[`tests/source/Install.sh`](tests/source/Install.sh) tests installation of the
committed HEAD. It builds in a fresh local clone without a build cache and
runs the other CLI scripts against the installed binary. Its own checks then
run in a separate client directory with an empty home and only the
installation directory on PATH. Run it from the repository root only when
the toolchain, `lakefile`, [driver](CheckMain.lean), installation steps,
checkout attributes such as `.gitattributes`, or runtime dependencies of the
installed binary change. For other changes run `lake --wfail build`,
`lake --wfail build rzk-check` and the scripts and tests for the changed path.

## Format mRsk notation

Use a separate output path. The command writes UTF-8 to stdout and leaves
its input untouched. Diagnostics use zero-based byte offsets in that input.

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check format --unicode tests/source/format/mixed.mrsk.md > unicode.mrsk.md
.lake/build/bin/rzk-check format --ascii unicode.mrsk.md > ascii.mrsk.md
lake env lean -DwarningAsError=true tests/source/c1/Format.lean
bash tests/source/Format.sh "$PWD/.lake/build/bin/rzk-check"
```

The [formatter](RzkSource/C1/Format.lean) reads a single expression or a
sequence of `#define`, `#theorem`, `#assume` and `#variable` declarations.
In `.mrsk.md` files it uses the [G0.1 extractor](RzkSource/Literate.lean)
with active `rzk` fences. Use `.mrsk` for plain text. See the byte-for-byte
[input](tests/source/format/mixed.mrsk.md), [Unicode](tests/source/format/unicode.mrsk.md)
and [ASCII](tests/source/format/ascii.mrsk.md) examples.

* Choose either spelling at each occurrence. The reader recognizes typed
  term and shape binders, Π, Σ, λ, arrows, shape comparison, meet and join,
  evaluation, substitution, ordered boundaries and plain, fixed or moving
  extension delimiters. `II` is the interval in a shape annotation. A term
  named `II` keeps its spelling. Modal notation is outside this reader.
* Names use the selector word characters, with ordinary Greek letters
  from the reader's explicit alphabet and internal hyphens before letters
  also supported for formatting. The formatter preserves names, escaped
  double-quoted literals, `--` comments, nested `{- ... -}` comments, prose
  and inactive fences in both styles. Expression nesting is bounded at 128.
* It normalizes internal spacing in bare selector v1 declarations and
  retains their outer whitespace. Both styles insert a space where a
  binder keyword would fuse with the previous word, as in `fΠ(x:A),B`.
  Other gaps remain unchanged. The reader
  compares the complete sequence of grammatical tokens after printing.
  It leaves binding, operator interpretation, levels and typing to the
  selected language profile.

Formatting is a syntax operation. Its output carries no certificate. For
the selector profile the formatter additionally runs the byte checker on
the new layout. Use the export commands below on the **actual edited file**
to obtain and verify fresh evidence. Even a whitespace edit can invalidate
an earlier export. Formatting a wider notation sample does not extend the
compiler's accepted grammar.

## Export a checked mRsk selector to Lean

Use the installed `rzk-check` built from this checkout with Lean 4.35.0.
Record `git rev-parse HEAD` for the producer. The generated module needs only
the checker and interpretation from Core `49491ced1f801ccc46e93f2241acea0d323fe3db`.
That is the dependency pin, which predates the export command.

```sh
printf '%s\n' '#define pick (A : U 0) (x : A) (y : A) : A := x' > Pick.mrsk
"$HOME/.local/bin/rzk-check" export-lean Pick.mrsk --out Generated/Pick.lean
"$HOME/.local/bin/rzk-check" verify-lean Pick.mrsk --out Generated/Pick.lean
lake env lean -DwarningAsError=true Generated/Pick.lean
```

Export v1 supports at most 256 UTF-8 bytes including whitespace. The
native source checker remains independent of that limit. Kernel reduction of
the source witness needs more than the default recursion budget even on
some short files with long runs of spaces. The generated module sets
`maxRecDepth 4096` and `maxHeartbeats 1000000` for this bounded profile.

The [selector v1 grammar](RzkSource/C1/SelectorSource.lean) accepts one
complete declaration at U 0, under an empty directed root. Rename the code
and argument binders consistently. Select either argument by its written
name. No imports, assumptions, other levels or comments are admitted.
The proof covers the two closed C1 terms with the supplied decoding of the
single Lean code to Bool. It does not interpret arbitrary mRsk programs.

The module is its own manifest. It records the profile, toolchain, dependency,
levels and complete UTF-8 revision in Lean, including whitespace. The
`Generated.pick.accepted` proof checks the concrete revision, token spans,
selected binder and replayed typing by kernel reduction. The native equation
`Generated.pick_eq` uses that proof's `checked.denote_eq`. Changing the final
x to y changes the equation to `Generated.pick x y = y`.

Always run `verify-lean` against the current input before building the client.
It recomputes the export and compares every output byte. A successful Lean
build alone can still describe an earlier file. Conversely, freshness alone
does not check the Lean proof. Use the separate Lean command above to check the proof. Keep files
stable during verification and the subsequent build.

Both commands take a `.mrsk` input and a distinct `.lean` output. Export
creates parent directories and replaces the target via an exclusive sibling
`.tmp` file. Use a dedicated output path in a trusted directory. A failed
check leaves any previous file in place. Treat only exit 0 as success.
Exit 1 signals rejected input or stale output. Exit 2 signals usage or I/O
failure. The CLI never executes the input or the generated module.

For name f, the public pair is `Generated.«f»` and `Generated.«f_eq»`.
Keywords are quoted. Names starting with an underscore or ending in
`_eq` use the stem `m!f!` to avoid internal names and collisions with
theorem names. The original spelling remains in the `declared` theorem.
Export distinct source names into a project.

For a separate Lake package use the same `lean-toolchain`, put the file
at `Generated/Pick.lean`, and add this dependency to the client's lakefile.toml.

```toml
[[require]]
name = "rzk-lean-core"
git = "https://github.com/higher-category-formalization/rzk-lean-core.git"
rev = "49491ced1f801ccc46e93f2241acea0d323fe3db"

[[lean_lib]]
name = "Generated"
```

Run `lake update` and `lake build Generated.Pick` from the client root.
A client file checked with `lake env lean Client.lean` can then use the result.

```lean
import Generated.Pick

example (x : Bool) : Generated.pick x (!x) = x :=
  Generated.pick_eq x (!x)

#print axioms Generated.pick_eq
```

The installed CLI regression is `bash tests/source/SelectorExport.sh "$PWD/.lake/build/bin/rzk-check"`
at the Core root. It is also part of `tests/source/Install.sh`.

### Test a separate Lake consumer

Run `bash tests/source/Install.sh` from a checkout with the checker pin
available in Git history. This clean regression builds the committed producer
in a temporary clone and installs the binary. The
[consumer test](tests/source/SelectorConsumer.sh) creates a second Lake root
with its own lean-toolchain, manifest and build directory. It uses the
producer repository only for local Git transport of the pinned dependency.
Lake checks out the precise revision from the example above. The test starts
without an ambient LEAN_PATH or access through the producer's Lake environment.

To repeat just the consumer test with a previously built executable, run

```sh
lake --wfail build rzk-check
bash tests/source/SelectorConsumer.sh "$PWD/.lake/build/bin/rzk-check"
```

The test prints both SHA-256 pairs and checks the imported proof bodies
and their axiom dependencies. It expects a missing module to fail, rejects
corrupted evidence and a stale manifest, and changes only the final x to y.
The first proof of `usePick` then fails against the regenerated module.
The second proves `Generated.pick x (!x) = !x` using the new
`Generated.pick_eq`. Both runs are for the bounded Bool interpretation.

## Check one supplied mRsk level assignment

[Instance.check](RzkSource/C1/UniverseInstance.lean) is a Lean API for
[resolved declarations](RzkSource/C1/LevelPlan.lean). Supply the earlier
exports newest first, the declaration, one natural number per declared
level in order, a strict height, and the grants for external assumptions.

```sh
lake --wfail build RzkSource.C1.UniverseInstance
lake env lean -DwarningAsError=true tests/source/c1/UniverseInstance.lean
```

For example, the same identity succeeds at level 0 with height 2 and at
level 1 with height 3. The second assignment fails at height 2.

```lean
import RzkSource.C1.UniverseInstance
open RzkSource.C1.Instance

def ident : Decl :=
  { key := { repository := "demo", revision := "r1", path := "Main.mrsk",
             name := "id", profile := "Decl 0.1" }
    names := ["u"]
    bounds := []
    body := .identity (some (.var 0)) (.var 0) (.var 0) .value }

#guard (check [] ident [0] 2 []).toOption.isSome
#guard (check [] ident [1] 3 []).toOption.isSome
#guard (check [] ident [1] 2 []).toOption.isNone
```

The fragment covers id, dependent pack, explicit up and down, a quoted
universe, Unit with conversion evidence, and authorized Unit or code
variables. Each import applies a whole earlier export to a level vector.
The selected key must match exactly and each edge must preserve the profile.
The trace keeps its source, arguments, original maxima and proof fields.
Use `recheck` with the current inputs to reject a stale cached result.

`check_sound` gives the instantiated constraints and checked C1 typing
for this assignment. Both the target and every written premise must fit
strictly below the height. An authorized variable remains in the context.
Reading bytes into these plans and applying ordinary term arguments
remain separate obligations.

## Check a resolved mRsk schema once

[Schema.check](RzkSource/C1/UniverseSchema.lean) accepts a resolved declaration,
its earlier environment and one assignment witnessing that its constraints
can be met. The same templates and whole-export calls are available as for
`Instance.check`. The symbolic check requires each substituted constraint
and annotation to follow from the caller's telescope. For example, an
identity with argument level `u` and result level `v` fails at the schema
stage even if the sample is `[2, 2]`, unless the bounds establish equality.

```sh
lake --wfail build RzkSource.C1.UniverseSchema
lake env lean -DwarningAsError=true tests/source/c1/UniverseSchema.lean
```

`Schema.check_sound` gives `Uniform`. Apply its `specialize` field to any
list of the declared length satisfying the original bounds. The resulting
`Specializes` proves replay and C1 typing for that list. For the dependent
pair `(A,x) : Σ(T : U u), El[u] T`, the field levels are `u+1` and `u`.
The same proof works when distinct symbolic levels coincide.

`Plan.height` gives a sufficient strict height for the specialized proof,
including conversion premises. It counts the transitive call vectors, so
even an unused argument can raise this bound. Supply the actual grants and
a sufficient height to `Specializes.instanceAt` to recover `Instance.Accepted`.
The checker keeps authorized hypotheses in the block. The
[constraint test](RzkSource/C1/SymbolicLevel.lean) is conservative, so a
failed symbolic obligation can still hold for a particular assignment.

The exporter may use this family of syntactic judgments once it has the
corresponding source and dependencies. Interpreting them still requires a
model with enough levels for each proof and the relevant comparison. There
is no single finite height for the unrestricted family of identities.

## Check an explicit mRsk section

[Section.check](RzkSource/C1/SectionElaboration.lean) reads one canonical
UTF-8 section in a supplied directed environment. Use LF, one space at
each printed separator and a final newline. This Lean API has no CLI flag.

```text
#import Lib
#section S
#variable (x : A)
#variable (y : A)
#define pick : A := Lib.relay.{0} x
#end S
```

The [tests](tests/source/c1/SectionElaboration.lean) supply the exact
environment for these bytes, including two earlier declarations and the
origin key `S.pick`. The public name after section exit is `pick`.
For each earlier entry supply the name, optional public qualifier,
optional section origin and visibility separately. An earlier section
`Other` exposing `pick` prevents another `pick`. A namespace exporting
`Other.pick` leaves `pick` free. Origins include repository, revision
and file path. All earlier declarations in the current file must be
visible. A hidden dependency can be reached only through its caller.
Imported chains cannot point back into the current file or revisit a
file after leaving it. Consecutive aliases in one file are permitted.
Hiding a name at a use site cannot fix duplicate public names in a
defining file. A grant and an earlier entry with the same original or
public address must agree on the whole declaration.
The prefix contains A : U n, a,b : El[n] A and an external term p supplied
by a checked projection to a or b. A may require a grant at this very
level. Section closure keeps that prefix and abstracts x then y, including
both annotations when the body is ⋆. A separate shape case uses one
`#variable [i : II]` and `#define pick : D := w i` to form a plain section.

```sh
lake --wfail build RzkSource.C1.SectionElaboration
lake env lean -j1 -DwarningAsError=true tests/source/c1/SectionElaboration.lean
```

Only a transparent identity or a whole-export alias to it can be imported.
Supply resolved declarations newest first. For a transparent export marked
`implicit:A`, the checker recovers A from the type El[n] A of an ordinary
argument, or accepts `Lib.relay.{0} {A := A} x`. An ordinary transparent
export instead takes `Lib.id.{0} A x`. No inference chooses a level.
At Unit the pattern cannot recover a code. Supply `{A := quote[0] Unit}`
or the positional `(quote[0] Unit)`. Both conversions are checked. The
supported lift uses an explicit `up[n] x` at expected type `Lift[n] A`.

The first argument to `check` limits the input byte count. Success gives
[Elaborates](RzkSource/C1/SectionSource.lean), the exact source positions,
import path, grants and insertion decisions, and [C1 replay](RzkSource/C1/SectionReplay.lean)
with typing and a bound on proof levels. Use `recheck` for untrusted
evidence. It recomputes against the current bytes and environment.
The claims are relative to the supplied prefix and resolved earlier
declarations. Imported file correspondence, arbitrary schema arguments,
modal elaboration and model interpretation remain open.

## Replay a forced function endpoint

The [C1 endpoint test](tests/c1/EndpointApplication.lean) uses a variable
section `η` of the plain interval extension from `f` to `λ _. b`. In the
open block with codes A and B, `a : El₀ A`, `b : El₀ B` and
`f : El₀ A → El₀ B`, the verifier checks `(η @ 0) a ≡ f a` and
`(η @ 1) a ≡ b`. Both equalities hold at `El₀ B`.

```sh
lake --wfail build RzkCore.C1.Levels
lake env lean -DwarningAsError=true tests/c1/EndpointApplication.lean
```

Use `verifyForcedInstance` for a selected occurrence with the exact inserted
term and type. Application congruence keeps one product annotation and
converts the right result to the left instance. The second endpoint also
uses ordinary β and transitivity. An incorrect position, a missing face
or an inadmissible tuple fails replay. These Lean certificates cover an
endpoint step of constant finality. Source elaboration, the contraction
proof and model interpretation remain open.

## Check the forward components map

[FinalityComponents](RzkSource/C1/FinalityComponents.lean) checks the first
map used in constant finality. For supplied levels u and v take A : U u,
B : U v, b : El B and f : T with T = El A → El B in that order.

```text
λ η. λ a. λ [i]. (η @ i) a
  : hom T f (λ _. b) → Π a : El A, hom (El B) (f a) b
```

```sh
lake --wfail build RzkSource.C1.FinalityComponents
lake env lean -DwarningAsError=true tests/source/c1/FinalityComponents.lean
```

[PlainHom](RzkSource/C1/PlainHom.lean) puts the two endpoint patches at
positions 0 and 1 on a fresh final coordinate. The verifier checks the
body on the entire interval. The left face uses the first patch and the
right face uses the second patch followed by ordinary β. Reversing an
occurrence fails replay. Attaching the original certificate to a term
with a different evaluation tuple fails Lean's type check.

`FinalityComponents.checked u v` proves the judgment for this annotated
template at the supplied levels. Inverse laws, the contraction argument,
and correspondence with mRsk source bytes remain open.

## Transpose a pointwise family of arrows

[FinalityTranspose](RzkSource/C1/FinalityTranspose.lean) uses the same
four standing declarations. Put `g = λ _. b` and `L = λ w. λ a. w a` on T.
The input P weakens to the result of the forward map above.

```text
P = Π a : El A, hom (El B) (f a) b
λ z. λ [i]. λ a. (z a) @ i  :  P → hom T (L f) (L g)
```

```sh
lake --wfail build RzkSource.C1.FinalityTranspose
lake env lean -j1 -DwarningAsError=true tests/c1/LambdaCongruence.lean
lake env lean -j1 -DwarningAsError=true tests/source/c1/FinalityTranspose.lean
```

`FinalityTranspose.checked u v .expanded` gives the endpoints
`λ a. f a` and `λ a. g a`. On the terminal face the verifier forces
`(z a) @ i` to b, then reverses β for `g a`. Ordinary abstraction
congruence checks a common product and the body equality under its binder.
`FinalityTranspose.checked u v .applied` also reverses β at T to give
the displayed applications of L. Both certificates type the whole interval.

The verifier checks the supplied derivations. A wrong patch or a missing
face entailment invalidates that derivation. The second form supplies an
input to v in [the one-sided proof](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/707#issuecomment-7630089798).

### Postcomposition in the induction motive

[FinalityPostcomposition](RzkSource/C1/FinalityPostcomposition.lean)
checks θ before the proposed induction on a path from identity to L.
Write H = hom T f g and D(k) = hom T (k f) (k g). The two live face
equations for h give the endpoints of the following map by congruence
in the argument of k.

```text
λ k. λ h. λ [i]. k (h @ i) : Π (k : T → T), H → D(k)
```

`checked` proves this typing at all supplied levels u and v. `applied`
checks the outer β step at both operators. At L the codomain is the
literal applied label from the transpose. At identity it still displays
the two applications of the identity function.

[FinalityIdentity](RzkSource/C1/FinalityIdentity.lean) uses ordinary β
and two typed insertions to compare D(id) with H, keeping the original
patch order. The intermediate type is hom T f (id g). After weakening
this comparison under h, `Identity.imageTyping` checks θ(id)(h) at H.

```sh
lake --wfail build RzkSource.C1.FinalityIdentity
lake env lean -j1 -DwarningAsError=true tests/source/c1/FinalityPostcomposition.lean
lake env lean -j1 -DwarningAsError=true tests/source/c1/FinalityIdentity.lean
```

The propositional equation θ(id)(h) = h, the path from identity to L,
the map v, its section law and the contraction remain open. These maps
use no η or FunExt. The source, installed CLI and model comparison for
constant finality need separate checks.

### Applying the forward map

[FinalityApplication](RzkSource/C1/FinalityApplication.lean) checks the
two ordinary applications that expose the component. Write s for the
forward map and h for an incoming section. The new variable a is
introduced after h.

```text
s h      ≡ λ a. λ [j]. (h @ j) a   : Π a, hom (El B) (f a) b
(s h) a  ≡ λ [j]. (h @ j) a        : hom (El B) (f a) b
```

`accept` replays the original map and the section with the same patch
requests. `sound` derives both equalities from those checked typings.
The left sides retain the exact applications and their weakened
annotations. `compute` also works when a preceding equality supplies
the lambda on the right. It preserves a dependent codomain by lifting
the projection under the binder before inserting the standing variable.
These are derived judgments using existing replay rules. To use the
second equality inside evaluation still requires congruence there.

```sh
lake --wfail build RzkSource.C1.FinalityApplication
lake env lean -j1 -DwarningAsError=true tests/source/c1/FinalityApplication.lean
```

### Evaluating the actual component

[FinalityEvaluation](RzkSource/C1/FinalityEvaluation.lean) starts with
the unreduced ordinary applications of s. For a free i, it proves

```text
((s h) a) @ i      ≡ (h @ i) a   : El B
λ a. ((s h) a) @ i ≡ L (h @ i)   : El A → El B
```

Apply λ z. z @ i to the equal sections, then compute both applications
by ordinary β. This supplies the comparison with the explicit redex
below. The outer directed abstraction and the neutral shape path
remain open.

```sh
lake --wfail build RzkSource.C1.FinalityEvaluation
lake env lean -j1 -DwarningAsError=true tests/source/c1/FinalityEvaluation.lean
```

### Directed β in the composite

[FinalityBeta](RzkSource/C1/FinalityBeta.lean) starts with the
component after its ordinary arguments have been inserted. Evaluate
it at a free coordinate i, keeping its bound j fresh. The two replay
theorems hold for all supplied levels u,v.

```text
(λ [j]. (h @ j) a) @ i ≡ (h @ i) a          : El B
λ a. ((λ [j]. (h @ j) a) @ i) ≡ L (h @ i)  : T
```

`pointChecked` uses the original component and both ordered patches.
`Rule.shapeBeta` checks a common extension label, the abstraction,
its body, context validity and the domain at the supplied tuple.
The same substitution acts on the term and its type. Weakening before
a bound shape block carries its guard along with it. `checked` lifts
the equation under λ a and reverses ordinary β at T.

```sh
lake --wfail build RzkSource.C1.FinalityBeta
lake env lean -j1 -DwarningAsError=true tests/c1/ShapeBeta.lean
lake env lean -j1 -DwarningAsError=true tests/source/c1/FinalityBeta.lean
```

The tests separate i and j before diagonal substitution. An abstraction
restricted to j ≤ 0 accepts zero and rejects a free i. A neutral
section has no β step. Checking the ordinary applications that expose
the component and lifting this comparison under the outer directed
abstraction remain open.

## Check evaluation at the identity

[YonedaEvaluation](RzkSource/C1/YonedaEvaluation.lean) checks this map in
the open directed context A : U u, a : El A, C : El A → U v.

```text
λ φ. φ a (λ [i]. a)
  : (Π z : El A, hom A a z → El (C z)) → El (C a)
```

```sh
lake --wfail build RzkSource.C1.YonedaEvaluation
lake env lean -DwarningAsError=true tests/source/c1/YonedaEvaluation.lean
```

The first application substitutes a for z in the hom and the value family.
The hom expands to the decoding of a quoted plain extension. The second
application uses the constant section after explicit El/quote conversion.
The [tests](tests/source/c1/YonedaEvaluation.lean) distinguish a and z
before substitution, then check the specialized type. A false-guard proof
on the terminal face fails replay even though reflexivity works there.

`YonedaEvaluation.checked u v` proves the annotated map at the supplied
levels. No covariance or Segal witness is needed for evaluation.

### Check the three mRsk declarations

[Examples 0.1 Y](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1993#issuecomment-7858163291)
writes `hom`, `id-hom` and `evid` in that order. The open body is
`φ a (id-hom A a)`. Use
[`Yoneda.Source.check`](RzkSource/C1/YonedaCheck.lean) on the original
UTF-8 bytes of one virtual directed module, `Y.mrsk`, without imports,
marks, locks or grants. It accepts the three canonical layouts (Unicode,
ASCII built-ins and mixed) and fresh local renamings in the
[fragment](RzkSource/C1/YonedaSource.lean). Keep the final LF. A changed
program can fail this particular comparison even when it is well typed.

```sh
lake --wfail build RzkSource.C1.YonedaCheck
lake env lean -j1 -DwarningAsError=true tests/source/c1/YonedaSource.lean
lake env lean -j1 -DwarningAsError=true tests/source/c1/YonedaProgram.lean
```

The [reader](RzkSource/C1/YonedaReader.lean) proposes names, byte spans,
bindings and insertions. The written relation checks the proposal against
the complete input. `check_sound` links all 29 uses to their C1 positions
and to nine replayed derivations with a strict height bound of 2.
`check_result` types the reconstructed ordinary application at the
reconstructed decoding of `C a`. Use `recheck` when reading cached evidence.

- [hom](RzkSource/C1/YonedaHom.lean) quotes the plain extension over
  the full interval. The two ordered patches are checked at distinct x, y.
- [id-hom](RzkSource/C1/YonedaIdentity.lean) decodes the earlier call
  and checks the constant section. The transformation type uses a, z
  before substituting a for z. The final argument retains the earlier
  definition applied to A and a.
- [evid](RzkSource/C1/YonedaProgram.lean) agrees with the expanded map
  above by typed equality. At supplied levels u, v the value is at v and
  the closed declaration is at max(u+1, v+1). Only the zero instance is
  read here, with value level 0 and closed level 1.

This Lean API leaves the installed driver unchanged. The inverse, both
laws, the degreewise comparison and the transport of the equivalence
remain open.

## Check explicit mark instructions

[MarkInstruction.check](RzkSource/C1/MarkInstruction.lean) takes scoped syntax
and verifier premises for an abstraction over one fresh coordinate. This is a
Lean API for the elaborator. It has no file syntax or CLI switch yet.

```sh
lake --wfail build RzkSource.C1.MarkInstruction
lake env lean -DwarningAsError=true tests/source/c1/MarkInstruction.lean
```

The postfix tag belongs to the entire extension. Plain takes no instruction.
On fixed and moving tags an omitted observer is reconstructed by lookup for
the literal fiber D. Otherwise supply an observer and its typing at D in the
extended telescope. The checker handles `line(r)` and `moving(E,s,r)` with
equality on the whole domain. An evaluation must have a moving label and
an admitted tuple, even for a constant observer. Only fixed permits
`base(d)`, with d at the parent and the equation to its weakening. This
branch requires no section of the projection. Missing instructions leave
the witness question open.

`check_sound` gives replay of the returned forest, the exact abstraction
typing and `Follows` for the chosen instruction. The boundary faces and
their agreements are checked separately from the guard. See the
[examples](tests/source/c1/MarkInstruction.lean) for the second projection,
weakened variable and counterexamples. General search and byte-level
correspondence remain open.

## Check a C1v1 project

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --c1-project tests/source/c1/example.rzkp
```

The [manifest](tests/source/c1/example.rzkp) lists at least two files, one
per line. Every position accepts either a plain `.rzk` or a literate
`.rzk.md` file. Use distinct simple module names, even across extensions.
Every module starts with `C1v1` in its active source. Each definition file
imports all earlier modules in manifest order and defines one fresh name.
The driver resolves paths relative to the manifest. This mode takes no
level or height flags.

The [first module](tests/source/c1/Section.rzk) declares the directed
signature `D P w`, one shape `i` and a section parameter
`s [j le i] : P (w j)`. These are explicit assumptions. The section has
a single tuple binder. In [Value](tests/source/c1/Value.rzk)
the argument of `s [i]` satisfies the domain constraint. The
[client](tests/source/c1/Client.rzk.md) uses that checked definition at
`P (w join i zero)`. The conversion uses the earlier typing tree as its
first premise. An index is `zero`, `one`, the declared shape name, or
`join` or `meet` followed by two such atoms. Definitions can apply the
section once or refer to a previous definition.

[The source proof](RzkSource/C1.lean) starts with the actual manifest and
ordered file bytes. It retains the full text revision including inactive
prose, the selected tokens, declaration keys, signature and verification
forests. `process_sound` proves the client's checked typing.
`process_imported` identifies the earlier entry and its proof occurrences
under the conversion. The reported reserve is computed from the written
forest. It supplies a syntactic bound only. General elaboration and
interpretation in a concrete model remain open. Diagnostics and token
spans use offsets in the original bytes.

Use `--c1-project --report MANIFEST` to print a JSON report from the same
check. It includes the full ordered source revision, raw byte token spans
and one ledger per definition. Each ledger lists the exact checked earlier
definitions used, ending at the declared section parameter. It also lists
the verified proof and conversion occurrence addresses and their support.
Exit status `1` covers invalid source and other check failures, `2`
covers usage and I/O errors, and `3` identifies a missing result family
or checker annotation. Status `4` is reserved for exhausted checker search.
The C1v1 source profile uses direct checking and replay, which require no
bounded search.

## Check an ordered project

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --project tests/source/project/pair.rzkp
lake env lean -DwarningAsError=true --run tests/source/Literate.lean
lake env lean -DwarningAsError=true --run tests/source/Project.lean
```

The G0.1 [manifest](tests/source/project/pair.rzkp) is UTF-8 with two
lines, `Base.rzk` followed by `Client.rzk.md` in the example. Use distinct
identifier stems, LF or CRLF and an optional final line ending. Both paths
are basenames relative to the manifest. The [first file](tests/source/project/Base.rzk)
is a checked ordinary definition. The [literate client](tests/source/project/Client.rzk.md)
contains the following active code across two fences.

```text
import Base
def use [j] : Π (T : U j) (z : T), T := λ (B : U j) (y : B), id [j] B y
```

The [extractor](RzkSource/Literate.lean) recognizes backtick and tilde fences
of length at least three with up to three leading spaces. The exact info
word `rzk` activates a block. Options on this tag and unclosed fences fail.
A closing run must use the same marker, be at least as long and have only
horizontal whitespace after it. Prose and unrelated fenced examples are
masked with spaces byte for byte, retaining line endings. All input must be
UTF-8. The ordinary lexer sees every active line at its original byte
offset. This is a restricted line grammar, independent of Markdown rendering.

The [client parser](RzkSource/ProjectSyntax.lean) consumes one import of the
first module by stem and one annotated declaration. In the final body
position it requires the earlier name, the client's declared level in
brackets and two local variables. The imported name must be unshadowed.
Both definitions use the same supplied level value and height. The
[checker](RzkSource/Project.lean) records the ordered bytes and uses
`SourceFiles.importsOK` on the file keys. For this local snapshot the
revision is the three length-framed UTF-8 texts, and the raw and extracted
fields use the text itself in place of hashes. Even a prose edit changes
the snapshot identity. Each run reads both files anew.

The checker weakens the earlier closed term into the client scope,
substitutes the first argument into its product family and replays both
applications. `FullVerify.run` checks both submissions with no authorized
assumptions. The only allowed dependency is the exact earlier judgment
at its original key. `Project.Checked` stores the computation equations,
including extraction, parsing, resolution and replay. `Project.Checked.sound`
gives the base source relation, extraction size, import order, bounded
derivations and exact client dependency closure with no assumptions.

For every successful check, [`Project.check_sound`](RzkSource/ProjectProof.lean)
proves `Project.Typed` on the original bytes. Its premises on the source are
independent relations for the [manifest](RzkSource/Manifest.lean), ordinary
definition, [line and byte selection](RzkSource/Literate.lean), complete
[client grammar and binding](RzkSource/Client.lean) and ordered snapshot.
The two [applications](RzkSource/Call.lean) retain the raw earlier body and
use the actual arguments in order. Both declarations have exact structural
classifiers and level inventories at the same assignment and height.
The client's signature appends the base inventory. The proof also connects
the generated certificates to the empty base and formation ledgers and to
one earlier proof use with no conversion uses or assumptions.

The [product test](tests/source/Product.lean) instantiates this implication
at level 0 and height 3. Changing `X Y` to `X X` keeps the length and can
still type check. The second occurrence now refers to the outer binder.
The revised document changes even the base key because the local revision
frames **all** original inputs. The old client's proof cannot use this new
predecessor. [Ordered tests](tests/source/Project.lean) also mix valuations,
heights, line endings and inactive prose, and reject missing or reversed entries.

Trust the OS to resolve paths and read the intended files, and the Lean
runtime to execute the checker faithfully. Sequential reads do not guarantee
an atomic snapshot or authenticate a checkout. The existing CLI label
`provisional J0.1` and key owner `local/J0.1` are retained for compatibility.
This is a one-way implication for the G0.1 pair. General elaboration and
source-linked certificates (#708) need further rules for larger projects,
local applications in projects and the remaining language. Composing those proofs with
validity in a concrete model (#703, #712), library coverage (#714) and the
rest of constant finality remain open.

## First dependency of constant finality

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --project tests/source/finality/product.rzkp
lake env lean -DwarningAsError=true --run tests/source/Product.lean
```

The first entry of the [BR-1 dependency order](tools/final-object/README.md)
is [product](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/00-common.rzk.md#L12-L15).
It has no earlier declaration uses or external assumptions.
[Constant finality](https://github.com/higher-category-formalization/rzk-formalizations/blob/d171b847b3e968dcc04bd3b42903b78b03f4ca1d/src/categories/01-final-objects.rzk.md#L8-L22)
takes [FunExt](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/03-equivalences.rzk.md#L845-L852)
explicitly, whose type uses [is-equiv](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/03-equivalences.rzk.md#L30-L33),
defined using product. That root argument remains required.

The [ported declaration](tests/source/finality/Common.rzk) spells out
the shared universe level and both ordinary type arguments. The new
Σ form is checked as the last expression of an ordinary definition's
λ body. The domain and family must be names. The family sees the new
binder as well as the two older names. The parser can also represent
a sum in an annotation, but checking that use is unsupported. The core
checks Σ formation at the maximum and encodes the result as a member of
the declared universe. The [client](tests/source/finality/Use.rzk.md)
exercises import and application and is only a test.

The [comparison](tests/source/Product.lean) checks the following BR-1
expressions in the empty context at level assignment `[0]`, height 3.
Here `u = univ (var 0)` uses the level variable and the other indices
are ordinary variables.

```text
type  pi u (pi u u)
body  lam u (lam u (sigma (var 1) (var 1)))
```

The first index denotes A before introducing x. The second denotes B
under x. A local project has its own source key. Its raw judgment,
assignment, height, empty prefix and dependency ledger are compared
with the BR-1 instance. The level remains a parameter, with each
requested instance checked separately. The installed program consumes
only the manifest and two local files. It neither reads a BR-1 plan nor
executes a historical checker.
The remaining dependency graph, independent source correspondence
and concrete interpretation stay open.

## Check local functions

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --functions tests/source/finality/comp.rzk
lake env lean -DwarningAsError=true --run tests/source/Functions.lean
bash tests/source/FunctionSwap.sh
```

The opt-in [G0.2 function profile](RzkSource/Functions/Parser.lean) uses
the G0.1 byte lexer and one explicit level. Both original G0.1 modes
retain their grammars. The complete grammar here is

```text
definition ::= "def" name "[" name "]" ":" "Π" binder+ "," type ":=" "λ" binder+ "," term EOF
binder     ::= "(" name ":" type ")"
type       ::= name | "U" name | "Π" binder "," type
term       ::= name | "(" term term ")"
```

The two telescopes have the same length and start in separate empty
scopes. A binder extends the scope of its tail only. A nested Π binds
its name only in its family. Local shadowing fails. The level name has
its own namespace. [Resolution](RzkSource/Functions/Resolve.lean)
retains all annotations and applications. Corresponding annotations
must agree exactly after resolution. There are no imports, schema
arguments, implicit insertions, conversions or Σ forms in this mode.

The [independent judgments](RzkSource/Functions/Judgment.lean) use the
newest binder at index zero. A variable at index n uses the stored type
weakened by n + 1. For each application the inferred function type must
be Π(A,B), the actual argument x must have type A and the result is
B[x]. This determines the next domain in a chain of applications.
For Π with domain and family classifiers l and k, the level inventory
is the domain inventory, max(l,k), the structural principal level
from L0.1, then the family inventory. A universe contributes its
successor and a decoded variable contributes its declared level.
The raw type determines this inventory uniquely.

[`Functions.checkFile_sound`](RzkSource/Functions/Check.lean) connects
success on the original bytes to complete syntax, scope, formation and
local typing, bounded admission at the given assignment with v + 1 < h,
and kernel derivations with closed replay for both trees. The
[generator](RzkSource/Functions/Synthesis.lean) also provides `Direct`
evidence restricting the rules in the emitted trees. Replay traverses
shared context proofs repeatedly and can grow exponentially with the
telescope. Use small trusted inputs for resource control. The larger
swap test runs natively.

The [composition port](tests/source/finality/comp.rzk) targets the
**second** BR-1 entry. The original
[basic-functions section](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/00-common.rzk.md#L40-L48)
declares A B C D E. Its closed entry in #699 uses A B C, then
g : B → C, f : A → B, z : A. D and E are unused. At [0]/3 the
[regression](tests/source/Functions.lean) compares the raw type and
body with those six binders, result C and body g (f z). Both use
ledgers and the schematic argument list are empty. Replacing f by g
passes syntax and resolution but the inner z has type A where B is
required. The port has its own bytes. General section processing,
historical source correspondence and the root with FunExt remain open.

The [swap test](tests/source/FunctionSwap.lean) uses a local parameter
at the polymorphic type of swap. Its second use must take B then A
to consume the first result. The test also changes the argument of a
dependent application after renaming, reorders proof children and tries
a captured family with the same instantiated result. It proves no
equation about swap. Referenced declarations, implicit arguments and
concrete model validity remain separate obligations.

## Check identity formation

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/endpoints.rzk
lake env lean -DwarningAsError=true --run tests/source/IdentityFormation.lean
```

The `--paths` profile retains the identity production introduced in G0.3
and the applied types introduced in G0.4.

```text
type ::= … | "[" "Id" type term term "]"
```

The first argument is the carrier. Both endpoints are ordinary local
terms in the same scope. No binder is introduced. Brackets belong to the
span of the whole type. The word `Id` remains an ordinary name outside
bracketed type and term constructors. The [fixture](tests/source/endpoints.rzk) uses
`[Id A a x]` where a and x have type A. Changing x to y of type B in
both telescopes passes syntax and resolution but fails at byte 116.
The checker first compares resolved annotations, then forms each
matching domain using the λ annotation for diagnostics. An endpoint
type mismatch points to its first byte. An ill-typed application within
an endpoint points to the failing subterm.

[`checkProfile_sound`](RzkSource/Functions/Check.lean) gives the
original-byte judgment and both closed replays in the selected profile.
For a carrier formed at l, `Forms.id` requires each written endpoint
at that carrier and appends l to the carrier's level inventory. The
[certificate](RzkSource/Functions/Synthesis.lean) supplies the carrier
proof, then the two endpoint proofs in order to the existing kernel
rule. `Allowed` restricts this ninth rule to the paths profile. The original
`Functions.checkFile` and `--functions` remain G0.2 specializations.

The [tests](tests/source/IdentityFormation.lean) also check a nested
identity with endpoint f x and the third domain of the
[BR-1 path-induction declaration](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/01-paths.rzk.md#L15-L23).
The domain Π(x:A), Π(p:Id A a x), U i appears under A and a in both
telescopes. The test stops at that domain.

## Decode an applied type family

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/family.rzk
lake env lean -DwarningAsError=true --run tests/source/FamilyDecoding.lean
```

G0.4 advances the opt-in `--paths` grammar by one production. Term
syntax and the G0.1 and G0.2 profiles are unchanged.

```text
type ::= … | "(" term term ")"
```

The application spans both parentheses. Its two terms resolve in the
current scope. Use ordinary application inference, including substitution
of earlier arguments. The inferred type of the entire application must
be a universe `U l`. Then the application itself is a type at level
`l`, with inventory `[l]`. The existing kernel `decode` rule takes
the typing proof of that same application as its only child.
[`Forms.app_iff`](RzkSource/Functions/Judgment.lean) states this
formation criterion. Both emitted trees are replayed as in G0.3.

The [example](tests/source/family.rzk) returns a member of `(C x)`.
Changing the codomain of C from `U i` to A in both telescopes leaves
`C x` well typed at A. Decoding fails at byte 98 of the edited file,
the opening parenthesis of the λ annotation. A partially applied
function returning a Π also fails here. In `((C x) p)`, the type of p
must agree with the domain after substituting x. The
[regression](tests/source/FamilyDecoding.lean) changes x to a different
variable and checks rejection at p, before decoding. It also tests a
forged application child and stale proofs.

This supports the result type of the fifth BR-1 entry.

## Check local reflexivity

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --paths tests/source/reflexivity.rzk
lake env lean -DwarningAsError=true --run tests/source/Reflexivity.lean
```

G0.5 adds one term production to `--paths`, including terms in type
annotations. Bare `refl` remains an ordinary identifier. The G0.1
and G0.2 profiles keep their existing grammars.

```text
term ::= … | "[" "refl" term "]"
```

Infer the point t in the current telescope. In this fragment its type
must be a local variable A declared in a universe `U l`. The inferred
type of `[refl t]` is `[Id A t t]`. [`Has.refl_iff`](RzkSource/Functions/Judgment.lean)
fixes both copies of the point. The kernel checks the formation proof
for A at l, then the typing proof for t at A. Reflexivity at a compound
carrier is outside this inference rule.

In the [example](tests/source/reflexivity.rzk), both a and x have
type A. Changing `[refl a]` to `[refl x]` changes both inferred
endpoints. At byte 73 the new identity fails to match the declared
`[Id A a a]`. The [regression](tests/source/Reflexivity.lean) also
alters the proof children while keeping the reflexivity node fixed.

In the fifth BR-1 entry, `((C a) [refl a])` is the type of the method
at the fixed starting point. The G0.5 diagnostic
checks all six domains using an auxiliary result and body.

## Check based elimination

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ind-path.rzk
lake env lean -DwarningAsError=true --run tests/source/BasedJ.lean
```

G0.6 adds one term production to `--paths`. A and C are local names.
The starting point a, method d, endpoint x and path p are terms.
The brackets distinguish the constructor from the ordinary name J.

```text
term ::= … | "[" "J" name term name term term term "]"
```

For `[J A a C d x p]`, require A declared in a universe, a : A and
C : Π(z:A), Π(q:[Id A a z]), U i. Recheck the start under the fresh
endpoint, form the path binder and check C applied to the two new
variables. The open family is `((C z) q)`, with C shifted past both
binders. In the original scope d must have type `((C a) [refl a])`,
x must have type A and p must have type `[Id A a x]`. The result is
`((C x) p)`. [`Has.based_iff` and `openMotive_subst`](RzkSource/Functions/Judgment.lean)
relate these terms to the raw eliminator. The source profile still has
one written level. The two kernel classifiers are supplied separately.

The [port](tests/source/finality/ind-path.rzk) spells the name
`indPath` because the identifier grammar excludes hyphens. At [0]
and height three the type and body match the fifth BR-1 entry,
[`ind-path`](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/01-paths.rzk.md#L15-L23).
The [regression](tests/source/BasedJ.lean) checks the seven proof
children at their own judgments. Replacing d by a in the term leaves
the declared type unchanged and fails at byte 227. Replacing the
endpoint proof by the start proof fails replay at the original node.

This checks an isolated, explicitly annotated declaration. The
historical bytes, ordered imports through the root with FunExt,
general motives, conversion by the computation rule, guarded families
and concrete model validity remain separate obligations.

## Return an identity type as a universe term

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-motive.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-motive.rzk
lake env lean -DwarningAsError=true --run tests/source/IdentityCode.lean
```

G0.7 adds one term production to `--paths`. The type production
from G0.3 still allows a general carrier type.

```text
term ::= … | "[" "Id" name term term "]"
```

In term position `[Id A x y]` requires a local A declared in `U i`
and two terms of type A. The inferred type is exactly `U i`.
[`Has.idCode_iff`](RzkSource/Functions/Judgment.lean) recovers all
three premises. The kernel's `encode` node takes a single formation
proof for the same identity at the same level. The checker replays both
closed trees. [`checkProfile_sound`](RzkSource/Functions/Check.lean)
recovers the judgment on the original input, assuming faithful file
reads and Lean execution.

The examples retain the six outer binders of
[`concat`](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/01-paths.rzk.md#L68-L72)
and [`ap`](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/01-paths.rzk.md#L450-L456).
Their final two binders and body give the motive supplied as the third
argument to `ind-path`. The first returns `[Id A x z1]`. Substituting
q1 for z1 in the body fails at byte 203 because q1 is a proof of
`[Id A y z1]`. The second returns `[Id B (f x) (f y1)]`, so both
applications must typecheck at B.

These diagnostics stop at the motive. The [G0.14 projects](#instantiate-a-named-path-dependency)
also check the complete declarations and their ordered `ind-path` uses.

## Pass a local family as an argument

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-argument.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-argument.rzk
bash tests/source/FunctionSwap.sh
```

G0.8 adds a term production to `--paths`.

```text
term ::= … | "[" "λ" "(" name ":" term ")" "," term "]"
```

In `[λ (x:D), b]` resolve D in the previous scope. Require a fresh x
and a universe membership proof for D. Decode D, extend the context
by x and infer b. The body must be another such abstraction or have a
universe as its inferred type. The result is the dependent product of
D and the inferred type of b. The kernel checks formation of the
domain and codomain and typing of the body in that order.

[`Inferred.localFamily`](RzkSource/Functions/Synthesis.lean) gives
the [independent binder rule](RzkSource/Functions/Judgment.lean) for
a local lambda. The outer declaration still uses its written Π and λ
telescopes. [`checkProfile_sound`](RzkSource/Functions/Check.lean)
recovers the original-byte judgment and closed replays under faithful
file reads and Lean execution.

Each example adds a consumer `use` after the six outer variables of
the corresponding BR-1 motive above. The argument is the third
argument of the historical call, shifted past this extra variable.
For example, the first file passes
`[λ (z1:A), [λ (q1:[Id A y z1]), [Id A x z1]]]`.
Replacing the final identity with z1 fails at the body at byte 293.
Changing only the path start y to x yields a well-typed family whose
domain fails at the application at byte 259. The
[native test](tests/source/LocalFamily.lean) also exchanges two valid
body certificates in the same context.

The consumer is a local variable. Neither file checks the complete
call to `ind-path`. Ordered references in both ledgers, conversion,
the finality root with FunExt, concrete validity and transfer remain
open.

## Check one β step at a declared result

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-method.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-method.rzk
bash tests/source/FunctionSwap.sh
```

G0.9 changes result checking in `--paths` without adding syntax.
First try the exact inferred type. For a written result
`([λ (z:D), B] a)`, one further check is available. Require D and B
to be universe members in their respective contexts and a to have
type D. The type inferred for the declaration body must be exactly
B with a substituted for z. No second reduction is attempted.

For example, p of type `[Id A x y]` checks against
`([λ (z:A), [Id A x z]] y)`. Changing only the final y to x keeps
the declared result well formed and fails at the comparison with p.
Using p as the argument fails earlier at the domain check.

[`Checks.redex_iff`](RzkSource/Functions/Judgment.lean) states the two
accepted alternatives independently of the proof tree. `Has.unique`
still applies to inference. The [certificate](RzkSource/Functions/Synthesis.lean)
uses the same four premises for typed Π β and for typing the substituted
code. Code congruence checks both formations, symmetry reverses the
type equality, and transport preserves the term at the written type.
The [native test](tests/source/MethodBeta.lean) replaces the proof
of y by a valid proof of x under the unchanged β node.

[`checkProfile_sound`](RzkSource/Functions/Check.lean) uses `checked`
for the source result judgment and `proofs` on the returned record for
the rule restrictions. Formation stays conversion-free. The body permits
one such conversion beneath the declaration lambdas. The functions
profile still supplies `localTyping` and `direct` by projection lemmas.
Both replays remain closed under faithful file reads and Lean execution.

The two examples specialize the outer binder of the corresponding
BR-1 motive at the fixed start, then apply the remaining abstraction to
reflexivity. The bodies are the fourth arguments p and `[refl (f x)]`.
These are method checks only.

## Check a two-argument motive at the declared result

```sh
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-applied.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-applied.rzk
```

G0.10 also accepts a written result of the form
`(([λ (z:D), [λ (q:E), B]] x) p)` in `--paths`. The first argument x
must be a local variable for this conversion. Substituting x preserves
the source constructors, so the checker can recheck the specialized
binder and body at their original spans. Under q, the substitution for
z is lifted. The second argument p must check at E with x for z.

The checker still tries the exact inferred type first.
[`Checks.motive_iff`](RzkSource/Functions/Judgment.lean) states the
additional comparison independently of certificate generation. Typed
Π β for the first binder gives equality of functions. `appCongr`
applies both to the same p. Transitivity with the second β step yields
the equality of codes used by the result transport. The claimed type
retains both applications. The [native test](tests/source/MethodBeta.lean)
replaces just the fixed argument proof by a valid proof for a different
point. The unchanged congruence rule rejects it.

The two declarations keep the six outer binders and check the method
at the full motive applied to the start and its reflexivity. They have
empty ledgers. The next check puts the method in its argument position.

## Check a method as the last supplied argument

G0.11 extends `--paths` at a final application whose declared result
is a product. If ordinary synthesis succeeds, the existing result check
runs unchanged. Otherwise the checker can handle `(((g x) M) d)` when
x is a local variable and M is a two-binder local family. The function
`((g x) M)` and d must each synthesize directly. The actual function
domain must equal `((M x) [refl x])`. Recheck this code, check d at
that domain by the G0.10 comparison, then apply the original function
to d. The substituted codomain must equal the written product exactly.

[`Checks.method_iff`](RzkSource/Functions/Judgment.lean) states the
source alternatives. The new certificate has an ordinary application
at its root and a converted method at its second child.
[`checkProfile_sound`](RzkSource/Functions/Check.lean) supplies the
bounded judgments and closed replays at the same limits. The native
test replaces the method with another valid converted term at the
same domain and checks that the unchanged parent rejects the proof.

The two examples bind a local variable of the exact `ind-path` type
after the six outer variables. The first four arguments are shifted
by one. The result still binds the endpoint and path. The installed
CLI suite exercises both examples and rejects changes to the start
and the method.

Each variable carries a proof of the entire preceding telescope.
For both local function profiles, [ContextReplay](RzkSource/Functions/ContextReplay.lean)
keeps successful context checks during one closed verification. Reuse
requires the same universe limits, conversion flag, judgment and shared
proof. Lean's `withPtrEq` checks the actual child on a miss. The theorem
`ContextReplay.agrees` proves equality with the original Boolean verifier
for every input tree, including malformed certificates. A regression
changes a context proof after a successful lookup, checking both an
alternative valid derivation and invalid proofs of shorter contexts.

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-slot.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-slot.rzk
```

Both local examples have empty ledgers.

## Supply the endpoint and path

```sh
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-call.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-call.rzk
```

G0.12 in `--paths` continues a checked method application through
ordinary dependent applications. Each further argument must synthesize
exactly at the current domain. Substitute that argument in the codomain
before checking the next one. For example, the last argument of
`concatCall` at z must have type `[Id A y z]`. Changing z to x leaves
q at the old type and fails at q. Supplying y and its reflexivity works
when the written result is changed to the corresponding application.

[`Continued`](RzkSource/Functions/Judgment.lean) starts with the G0.11
method judgment at a product. It uses only `Has` for later arguments.
`Continued.compatible` shows that direct inference, where available,
yields the same type. `ProfileTyped.checked` now uses `BodyChecks` to
admit the original `Checks` judgments and the continued calls beneath
the declaration binders. The functions profile still projects to `Has`.
The [native regression](tests/source/MethodBeta.lean) verifies the proof
of p separately and rejects it under the unchanged final application to q.

The two examples use the original six arguments under the additional
local binder. Their written results retain the unreduced motive applied
to the endpoint and path.

## Check the written identity at the return

```sh
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/concat-result.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/ap-result.rzk
```

G0.13 first tries the exact result. In these two calls the inferred
result is the supplied family applied to the actual endpoint variable
and path. The written types are `[Id A x z]` and `[Id B (f x) (f y)]`.
[`BodyChecks.returned`](RzkSource/Functions/Judgment.lean) requires this
exact application and a literal identity after both substitutions.
`MethodAt` ties the family to the method immediately before those
two arguments. Its second domain must be the path from the supplied
start to the fresh endpoint. A [longer call](tests/source/finality/second-family.rzk)
can keep its exact result but cannot switch to another family for
this conversion. Changing the inferred arguments fails even for a
constant family.

The [certificate](RzkSource/Functions/Synthesis.lean) uses the same
two product β steps as the method. Application congruence keeps the
path fixed under the first step. At the return, code congruence goes
forward and transports the whole call with its original method proof.
The [regression](tests/source/MethodBeta.lean) checks both formation
proofs independently and rejects the first in place of the second.

The single-file examples still have an extra local binder. The next
operation instantiates it in the certificate under the six outer binders.

## Substitute a checked earlier declaration

[`NamedSubstitution.extract`](RzkSource/Functions/NamedSubstitution.lean)
selects a lambda from a certificate by depth. For the two examples use
depth six and the key and value of the earlier `indPath` declaration.
`NamedSubstitution.check` replays the substitution at the supplied
limits and history. The four premises include formation of the domain
and codomain, typing of the open body and weakening of the exact
closed earlier judgment into the outer context.

* `letTerm` checks the substituted term at the substituted type. The
  proof ledger must contain just the earlier reference.
* `piBeta` checks equality from the application to this same term at
  this same type. Here the reference must occur only in conversion.
  Both runs reject extra assumptions or other dependencies.

`check_iff` specifies both original kernel runs. `sound` requires a
derivation of the earlier judgment, and `closed_sound` discharges it
from an assumption-free ordered run at the declaration key's bounds.
[`ContextReplay.footprint_agrees`](RzkSource/Functions/ContextReplay.lean)
proves exact agreement with kernel replay for every history, flag,
goal and proof. Reusing a shared context preserves repeated uses in
order, including any external assumptions. The cache keeps the most
recent successful proof for a context and comparison flag. On a pointer
miss the checker replays the new proof and updates the cache even when
the ledger is unchanged. This matters when separate parts of an enclosing
declaration rebuild the same context. The [project test](tests/source/PathsProject.sh)
duplicates the `indPath` parameter type and checks both possible callees.

```sh
bash tests/source/FunctionSwap.sh
```

The [native controls](tests/source/NamedSubstitution.lean) include a
type depending on the binder, a changed earlier judgment at the same
key, and a valid proof in the wrong child slot. At level zero and
height three the `concat` and `ap` results match the historical terms
and identity returns in the six-variable context, using a local key
for `indPath`.

## Check the enclosing declaration

[`Enclosing.prepare`](RzkSource/Functions/EnclosingInput.lean) takes a
checked local paths file, a proposed earlier definition and a caller-supplied
identifier. It removes the last parameter and synthesizes a new formation
proof for the substituted return in the smaller context.

[`Enclosing.run`](RzkSource/Functions/Enclosing.lean) verifies an ordered
prefix of ordinary certificates with no external assumptions. It checks
the new declaration against that prefix at the earlier key's assignment
and height. The remaining domains determine the local context, the outer
lambdas and the matching products. The entire type must form without
references. The typing proof uses the earlier definition once. The local
β comparison uses it once in conversion. Checking the typing leaf again
in isolation adds no third use.

`run_sound` derives the earlier judgment, both local judgments and the
closed formation and typing from a successful run. `Checked.ledger_exact`
relates the recorded dependencies to both kernel replays. The controls
above exercise both six-parameter declarations, including a reversed
identity return that forms independently and fails under the original
claim. At level zero and height three the complete closed judgments match
the historical `concat` and `ap` entries using a local dependency key.

At this layer the caller chooses the dependency and source identifiers.
The project checker below determines both from the files.

## Instantiate a named path dependency

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths-project tests/source/finality/concat.rzkp
.lake/build/bin/rzk-check --level 0 --height 3 --paths-project tests/source/finality/ap.rzkp
bash tests/source/PathsProject.sh "$PWD/.lake/build/bin/rzk-check"
```

G0.14 introduced ordered paths projects. It uses the [ordered manifest](#check-an-ordered-project) and its
literate selection rules. The first file provides one closed paths
definition. Active code in the second has the following grammar.

```text
Client ::= "import" Module Export "[" Level "]" "as" Slot Definition
```

Each of the four names is an identifier. The remaining definition uses
the same paths grammar as the base. For example, [Concat.rzk.md](tests/source/finality/Concat.rzk.md)
starts its code with `import Paths indPath [i] as ind`. This selects the
definition exported by [Paths.rzk](tests/source/finality/Paths.rzk) at the
client's level `i`. The base can name its level differently. The client
declaration must have a name distinct from the export and the slot.

Write `ind` as the last parameter of both the product and lambda. Give
it the actual type of the import. The body must apply that parameter to
at least one argument. The checker first checks the local definition,
including the two independently resolved telescopes. The project exports
the definition with that last parameter replaced by the earlier value in
both body and result. For [ap](tests/source/finality/Ap.rzk.md) this leaves
six arguments and the result `[Id B (f x) (f y)]`.

[`PathProject.check_sound`](RzkSource/Functions/PathProjectProof.lean)
links the manifest, original source and selected code to both checked
entries, the local β comparison and the closed typing and type formation.
Both keys include a length-framed revision of all three original texts.
Even changing inactive prose invalidates a stale reference. Each ledger
records one use of the earlier declaration. Neither entry has external
assumptions. The [native tests](tests/source/PathsProject.lean) exercise
both entries, changed snapshots and changed universe instances.

At level zero and height three, the two projects match the complete
`concat` and `ap` judgments and both ordered use lists in #699 after
translating the source identifiers. These are the sixth and seventh
BR-1 entries. Each project checks one import.
General section closure, a single ordered finality project with explicit
FunExt, concrete model validity and Lean transfer remain open.

## Return a dependent product code

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/homotopy.rzk
lake env lean -DwarningAsError=true --run tests/source/ProductCode.lean
```

G0.15 introduced a term in both `--paths` and `--paths-project`.
Both modes still require one written level.

```text
Term ::= ... | "[" "Π" "(" Name ":" Term ")" "," Term "]"
```

In `[Π (a:D), C]`, first check D in the existing scope at `U i`.
Check C at the same universe under the fresh point `a:D`. Decode both
codes at their own scopes, form the dependent product and encode it at
the original level. No universe lift is inserted. The unbracketed
product in an annotation keeps its existing formation rule.

The [homotopy example](tests/source/finality/homotopy.rzk) takes A and B
in `U i` and two functions f and g from A to B. Its value is the type
of pointwise equalities `[Π (a:A), [Id B (f a) (g a)]]`. Replacing the
inner identity with `(f a)` leaves a point of B where the checker expects
a universe member. This fails at byte 135. A changed right endpoint
can form a different product, but its proof cannot certify the first one.

[`Has.piCode_iff`](RzkSource/Functions/Judgment.lean) states the exact
local premises. `Has.code_formed` and `Has.piCode_inventory` recover the
formation level and ordered inventory. Here the product in the body
has inventory `[i, max i i, i, i, i]`, separate from the declared type's
inventory. `checkProfile_sound` and `PathProject.check_sound` still apply.
The [ordered controls](tests/source/PathsProject.sh) pass a product code
as an argument to the selected earlier definition.

At level zero and height three this example matches the eighth #699
entry, [homotopy](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/02-homotopies.rzk.md#L11-L22),
including the section variables A and B, both functions, the bound
point, and empty proof and conversion use lists. These eight examples
are checked separately.

## Check dependent sum codes

```sh
lake --wfail build rzk-check
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/has-section-open.rzk
.lake/build/bin/rzk-check --level 0 --height 3 --paths tests/source/finality/has-retraction-open.rzk
lake env lean -DwarningAsError=true --run tests/source/SumCode.lean
```

G0.16 adds the following term to both paths modes. Project keys use
the owner `local/G0.16`.

```text
Term ::= ... | "[" "Σ" "(" Name ":" Term ")" "," Term "]"
```

For `[Σ (x:D), C]`, check D at U i in the old scope and C at U i under
fresh x:D. The certificate decodes each term in its own context, forms
the dependent sum and encodes it at i. [`Has.sigmaCode_iff` and
`Has.sigmaCode_inventory`](RzkSource/Functions/Judgment.lean) give the
premises and ordered levels. The existing original-byte soundness
theorems `checkProfile_sound` and `PathProject.check_sound` apply.

The [section](tests/source/finality/has-section-open.rzk) and
[retraction](tests/source/finality/has-retraction-open.rzk) examples
follow [sHoTT](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/hott/03-equivalences.rzk.md#L12-L24).
For f : A → B both quantify over a map B → A. A section s compares
f ∘ s to the identity on B. A retraction r compares r ∘ f to the
identity on A. Each body has levels `[i, max i i, i, i, max i i, i, i]`.
Replacing the section condition with s fails at byte 505 because a
function is supplied where a code is required.

Here `comp`, `homotopy` and `identity` are ordinary parameters with
their full types. The local proofs have empty use lists. Substituting
the three earlier bodies gives the raw judgments of #699 entries nine
and ten at level zero and height three. Each historical entry records
all three dependencies in that order for both proof and conversion.
Replaying those imports together is still open. The count of individual
closed BR-1 matches stays at eight. Ordered finality with explicit FunExt,
concrete model validity and transfer remain open.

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

This spelling follows [G0.1](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1102#issuecomment-7688500843)
for [J0.1](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1100#issuecomment-7666320238).
[L0.1](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1101#issuecomment-7687922501) fixes the level rules.

```text
definition ::= "def" name "[" name "]" ":" "Π" binder+ "," atom ":=" "λ" binder+ "," atom EOF
binder     ::= "(" name ":" atom ")"
atom       ::= name | "U" name | "Σ" "(" name ":" name ")" "," name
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

## Check one bounded instance

Import [RzkSource.Check](RzkSource/Check.lean) and call
`RzkSource.checkFile bytes value height` on the original file bytes.
Run `lake env lean -DwarningAsError=true --run tests/source/Check.lean`
for the [executable examples](tests/source/Check.lean).

* This J0.1 slice requires two ordinary binders per telescope. The
  [resolver](RzkSource/Resolve.lean) checks the written level, forbids
  duplicate ordinary names within each telescope and resolves each
  annotation in the older scope. Π and λ names may differ. A written
  underscore is an ordinary identifier and never denotes a hole.
* The type and body have independent de Bruijn translations. Annotations
  must agree after resolution. There are no written level inequalities
  or schema arguments. The signature includes premise levels, raw
  product maxima and their simplified results. Both raw judgments pass
  `SchemaInstance.check` for the supplied level value and finite height.
* The checker constructs formation and typing certificates from the
  resolved expressions, using context extension, variable lookup,
  universe formation, decoding, encoding, Π, λ and the sum below. It replays both with
  `FullVerify.checker` and an empty dependency footprint. No user plan,
  imported claims, assumptions, implicit arguments or conversion search.
* A successful `Checked bytes value height` retains the parsed declaration,
  resolution witnesses, bounds and both certificates. `Checked.sound`
  gives the source derivation, resolution and both bounded `Derivable`
  judgments. Only the fixed instance is certified. The construction of
  certificates need not be trusted for either derivation.

[RzkSource.checkFile_sound](RzkSource/Correspondence.lean) starts with
`checkFile input v h = .ok r` for arbitrary bytes and limits. It proves
`Ordinary.Typed input v h r.decl r.claim r.level r.levels` and empty proof
and conversion ledgers on both returned trees. The independent judgment
combines the complete byte grammar, resolution, raw agreement of Π and λ
domains, the L0.1 inventory, exact leaf typing, admissibility and both closed
bounded kernel derivations. Replaying each generated λ exposes its body
premise. The leaf rule requires the weakened variable type or the universe
at the computed code level. The outer annotation forces `v + 1 < h`.

`Ordinary.Telescope.unique` fixes the classifier and ordered inventory
for a resolved ordinary claim. The executable test replaces the outer
classifier of the identity with a raw maximum of the same value. Kernel
replay accepts this alternative with the changed goal. The source judgment
rules it out. Recovering the prescribed choice requires inspecting the
success branch of synthesis, beyond what an arbitrary `Checked` supplies.

The identity succeeds at (0,2) and (1,3). At (1,2) the required successor
does not fit. The [changed body](tests/source/wrong-body.rzk) resolves to
variable 1 and passes scope checks. It fails body replay because A has
type U i where A was required. The same body succeeds with result U i.
A [second declaration](tests/source/trailing.rzk) fails during parsing.

The result assumes faithful I/O and Lean execution. Rejection makes no
claim of general nonderivability. The theorem covers ordinary declarations.
The [ordered project proof](#check-an-ordered-project) extends it to one
import. General elaboration (#708) and concrete model interpretation (#530)
remain separate obligations.

## What the code establishes

- [RzkCore](RzkCore) contains checked components for universe bounds, cubes, tope certificates, scope, substitution, bounded judgments and schematic instances. [Checking an ordered declaration history](RzkCore/Declarations.lean) uses a per-declaration verifier. [Indexed replay](RzkCore/Verify.lean) checks the [37 instantiated declarations for constant finality](tools/final-object/README.md#check-every-declaration) against an independently supplied source capture and trusted finite elaboration plan. Full-language elaboration and checking remain open.
- [Two interval sorts](tests/lattice/README.md) check bounded distributive lattice comparisons and the inclusion of directed points. Ordered cover is restricted to the directed sort.
- [Modal contexts](tests/modal/README.md) check accessibility at all three layers, typed substitution, dependent modal lets and head computation.
- [Locked case analysis](tests/modal/README.md#locked-case-analysis) checks generated modal methods, disjunction coverage and conversion on overlaps.
- [Resolved patterns](tests/patterns/README.md) translate tuple binders to typed projections and compile checked branches in constructor order.
- [Unindexed path constructors](tests/paths/README.md) check endpoint images, dependent methods and generated propositional computation types under explicit realization premises.
- [Semantics](Semantics) develops split comprehension, section reindexing and decoded universe interfaces. [Ordinary dependent types](Semantics/DependentTypes.lean) give the split data and derive stability of the section operations. [Local validity](Semantics/DependentValidity.lean) ties them to raw judgments at one valuation and height, assuming the relevant classifier closure and interpreter equations. [Examples](Semantics/Examples/DependentTypes.lean) exercise the same inputs in the kernel and in a two-level family model. [Initial soundness](Semantics/Initial.md) proves the [model contract](Semantics/Soundness.lean) for all current rules under explicit evaluation and realization hypotheses. The [conditional section](tools/final-object/README.md#conditional-interpretation-of-the-verified-root) extracts the denotation of the verified constant-finality term given a sound interpretation at the replay limits. The [raw bisimplicial data](Semantics/Bisimplicial.lean) still need a concrete interpretation with the required laws.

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
