#!/usr/bin/env bash
# Test the installed native driver on mixed-extension manifests from disk.
set -euo pipefail
if [[ $# != 1 || $1 != /* || ! -x $1 ]]; then
  printf 'usage: bash tests/source/C1MixedManifest.sh /absolute/path/to/rzk-check\n' >&2
  exit 2
fi
cli=$1
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

# P = plain file, L = literate file. Each uses the same C1v1 source.
fixture() {
  local layout=$1 count i j path
  count=${#layout}
  mkdir "$layout"
  (
    cd "$layout"
    : >project.rzkp
    for ((i=0; i<count; i++)); do
      path="M$i.rzk"
      if [[ ${layout:i:1} == L ]]; then path+=.md; fi
      printf '%s\r\n' "$path" >>project.rzkp
      {
        if [[ $path == *.md ]]; then
          printf '説明 π\n```text\nnot active C1 source\n```\n```rzk\n'
        fi
        printf 'C1v1\n'
        for ((j=0; j<i; j++)); do printf 'import M%s\n' "$j"; done
        case "$i" in
          0) printf 'signature D P w\nshape i\nsection s [j le i] : P (w j)\n';;
          1) printf 'def v1 : P (w i) := s [i]\n';;
          *) printf 'def v%s : P (w join i zero) := v%s\n' "$i" "$((i-1))";;
        esac
        if [[ $path == *.md ]]; then printf '```\n'; fi
      } >"$path"
    done
  )
}

expect() {
  local status=$1 message=$2 project=$3 result=0 stream=err other=out
  "$cli" --c1-project "$project" >out 2>err || result=$?
  if [[ $status == 0 ]]; then stream=out; other=err; fi
  if [[ $result != "$status" || -s "$other" ]] || ! grep -Fq -- "$message" "$stream"; then
    printf 'expected exit %s and %s for %s, got %s\n' "$status" "$message" "$project" "$result" >&2
    cat out err >&2
    exit 1
  fi
}

for layout in PP LP PLP LL PLPLLPPLP; do
  fixture "$layout"
  expect 0 "${#layout} files," "$layout/project.rzkp"
done
expect 0 'checked v2 using M1.rzk.md.v1' PLP/project.rzkp

printf 'M0.rzk\nM0.rzk.md\n' >PLP/duplicate.rzkp
expect 1 'byte 0: duplicate module name' PLP/duplicate.rzkp
printf '../M0.rzk\nM1.rzk.md\n' >PLP/unsafe.rzkp
expect 1 'simple module name' PLP/unsafe.rzkp
printf 'M0.rzk\n' >PLP/too-short.rzkp
expect 1 'expected a signature module and at least one definition' PLP/too-short.rzkp

printf 'C1v1\nimport M1\nimport M0\ndef v2 : P (w i) := v1\n' >PLP/M2.rzk
expect 1 'M2.rzk: byte 0: expected C1v1 and all earlier imports in manifest order' PLP/project.rzkp
printf 'C1v1\nimport M0\nimport M1\ndef v2 : P (w join i zero) := v1\n' >PLP/M2.rzk
expect 0 'checked v2 using M1.rzk.md.v1' PLP/project.rzkp

printf '\377' >>PLP/M1.rzk.md
expect 1 'invalid UTF-8 in source' PLP/project.rzkp
printf 'Mixed-extension C1v1 native manifest tests passed\n'
