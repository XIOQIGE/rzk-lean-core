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

printf 'M0.rzk\r\nM0.rzk.md\r\n' >PLP/duplicate.rzkp
expect 1 'byte 8: duplicate module name' PLP/duplicate.rzkp
printf '../M0.rzk\nM1.rzk.md\n' >PLP/unsafe.rzkp
expect 1 'simple module name' PLP/unsafe.rzkp
printf 'M0.rzk\n' >PLP/too-short.rzkp
expect 1 'expected a signature module and at least one definition' PLP/too-short.rzkp

printf 'M0.rzk\nM2.rzk\nM1.rzk.md\n' >PLP/swapped.rzkp
expect 1 'M2.rzk: byte 15: expected a definition with an explicit family' PLP/swapped.rzkp
printf 'C1v1\nimport M0\ndef v2 : P (w i) := v1\n' >PLP/M2.rzk
expect 1 'M2.rzk: byte 15: expected C1v1 and all earlier imports in manifest order' PLP/project.rzkp
printf 'C1v1\nimport M1\nimport M0\ndef v2 : P (w i) := v1\n' >PLP/M2.rzk
expect 1 'M2.rzk: byte 12: expected C1v1 and all earlier imports in manifest order' PLP/project.rzkp
printf 'C1v1\nimport M0\nimport M1\ndef v2 : P (w join i zero) := v1\n' >PLP/M2.rzk
expect 0 'checked v2 using M1.rzk.md.v1' PLP/project.rzkp

# In a nonterminal literate module, preserve the checker failure until it is
# located. A bad argument takes precedence over a bad but formable fiber.
# Changing only the argument admits the tuple, so the next failure is distinct.
printf 'π inactive prose\r\n~~~rzk\r\n' >typed-prefix
typed_client() {
  cat typed-prefix >PLP/M1.rzk.md
  printf 'C1v1\r\nimport M0\r\ndef v1 : P (w %s) := s [%s]\r\n~~~\r\n' "$1" "$2" \
    >>PLP/M1.rzk.md
}
typed_client zero one
argument_offset=$(LC_ALL=C grep -abo '\[one\]' PLP/M1.rzk.md | cut -d: -f1)
expect 1 "M1.rzk.md: byte $((argument_offset + 1)): argument outside section domain" PLP/project.rzkp
typed_client zero i
fiber_offset=$(LC_ALL=C grep -abo 'w zero' PLP/M1.rzk.md | cut -d: -f1)
expect 1 "M1.rzk.md: byte $((fiber_offset + 2)): no comparison for the expected fiber" PLP/project.rzkp
typed_client i i
expect 0 'checked v2 using M1.rzk.md.v1' PLP/project.rzkp

printf '\377' >>PLP/M1.rzk.md
expect 1 'invalid UTF-8 in source' PLP/project.rzkp
printf 'Mixed-extension C1v1 native manifest tests passed\n'
