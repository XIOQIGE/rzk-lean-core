#!/usr/bin/env bash
# Run natively because replay traverses shared context proofs at every use.
set -euo pipefail
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
lake --wfail build RzkSource:static RzkCore:static
for test in FunctionSwap LocalFamily MethodBeta NamedSubstitution PathsProject; do
  lake env lean -DwarningAsError=true -c "$scratch/$test.c" "tests/source/$test.lean"
  lake env leanc -O2 -o "$scratch/$test" "$scratch/$test.c" \
    .lake/build/lib/*_RzkSource.a .lake/build/lib/*_RzkCore.a
  "$scratch/$test"
done
