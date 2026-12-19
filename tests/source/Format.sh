#!/usr/bin/env bash
# Compare stdout byte-for-byte in an isolated home. Run from the package root.
set -euo pipefail
cli=${1:?expected an absolute path to rzk-check}
[[ $cli == /* && -x $cli ]]
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
fixtures=$PWD/tests/source/format
source="$work/Sample input.mrsk.md"
cp "$fixtures/mixed.mrsk.md" "$source"
cd "$work"

run() {
  env -i HOME="$work" PATH="$work" "$cli" "$@"
}
reject() {
  local want=$1 msg=$2 status=0
  shift 2
  run "$@" >stdout 2>stderr || status=$?
  if [[ $status != "$want" || -s stdout ]] || ! grep -Fq "$msg" stderr; then
    cat stdout stderr >&2
    echo "expected status $want and $msg, got $status" >&2
    exit 1
  fi
}

for style in unicode ascii; do
  run format "--$style" "$source" >"$style.mrsk.md" 2>stderr
  test ! -s stderr
  cmp "$fixtures/$style.mrsk.md" "$style.mrsk.md"
  for next in ascii unicode; do
    run format "--$next" "$style.mrsk.md" >twice 2>stderr
    test ! -s stderr
    cmp "$fixtures/$next.mrsk.md" twice
  done
done
cmp "$fixtures/mixed.mrsk.md" "$source"

# A binder next to an identifier would fuse with the name in ASCII.
printf 'fΠ(x:A),gΣ[i:II],⟨Π[j:II],D⟩ᵐΠ(y:B),T' >tight.mrsk
printf 'f Pi(x:A),g Sigma[i:II],<Pi[j:II],D>^mPi(y:B),T' >want-ascii
printf 'f Π(x:A),g Σ[i:𝕀],⟨Π[j:𝕀],D⟩ᵐΠ(y:B),T' >want-unicode
for style in ascii unicode; do
  run format "--$style" tight.mrsk >spaced.mrsk
  cmp "want-$style" spaced.mrsk
  for next in unicode ascii; do
    run format "--$next" spaced.mrsk >twice
    cmp "want-$next" twice
  done
done

# A changed layout already invalidates the exact-source export, before any
# change of the selected binder. Generating fresh evidence restores verification.
printf '#define\tpick(A:U 0)(x:A)(y:A):A:=x\r\n' >in.mrsk
printf '#define pick (A : U 0) (x : A) (y : A) : A := x\r\n' >want
run export-lean in.mrsk --out Generated.lean
run format --ascii in.mrsk >out.mrsk
cmp want out.mrsk
reject 1 "stale or modified" verify-lean out.mrsk --out Generated.lean
run export-lean out.mrsk --out Generated.lean
run verify-lean out.mrsk --out Generated.lean
run format --unicode out.mrsk >twice
cmp want twice

# Syntactic formatting does not certify a name outside the telescope.
printf '#define pick (A : U 0) (x : A) (y : A) : A := z' >unknown.mrsk
run format --ascii unknown.mrsk >syntactic.mrsk
cmp unknown.mrsk syntactic.mrsk
reject 1 "unresolved" export-lean syntactic.mrsk --out Bad.lean
test ! -e Bad.lean

printf 'Π (9x : A), A\n' >bad.mrsk
reject 1 "byte 4: expected identifier" format --unicode bad.mrsk
printf 'x\377' >bad.mrsk
reject 1 "byte 1: invalid UTF-8" format --ascii bad.mrsk
printf '~~~rzk\nPi (x : A), A\n' >bad.mrsk.md
reject 1 "fence" format --ascii bad.mrsk.md
reject 2 "I/O error" format --ascii missing.mrsk
reject 2 "usage:" format --other in.mrsk
reject 2 "usage:" format --ascii file.lean
echo "mRsk formatter CLI checks passed"
