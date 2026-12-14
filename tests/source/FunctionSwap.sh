#!/usr/bin/env bash
# Run natively because replay traverses shared context proofs at every use.
set -euo pipefail
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
lake --wfail build RzkSource:static RzkCore:static
lake env lean -DwarningAsError=true -c "$scratch/swap.c" tests/source/FunctionSwap.lean
lake env leanc -O2 -o "$scratch/swap" "$scratch/swap.c" \
  .lake/build/lib/*_RzkSource.a .lake/build/lib/*_RzkCore.a
"$scratch/swap"
