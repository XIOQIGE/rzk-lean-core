#!/usr/bin/env bash
# Check raw byte spans of aliases through the C1v1 driver.
set -euo pipefail
export LC_ALL=C
if [[ $# != 1 || $1 != /* || ! -x $1 ]]; then
  printf 'usage: bash tests/source/C1ReferenceOffset.sh /absolute/path/to/rzk-check\n' >&2
  exit 2
fi
cli=$1
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

# The unknown name also occurs in an import and an inactive fence.
printf '%s\r\n' ghost.rzk Mid.rzk.md Client.rzk >project.rzkp
printf '%s\n' C1v1 'signature D P w' 'shape i' 'section s [j le i] : P (w j)' >ghost.rzk
printf '%s\n' C1v1 'import ghost' 'import Mid' 'def v2 : P (w i) := v1' >Client.rzk
printf '%s\r\n' '説明 π' '~~~text' ghost '~~~' '~~~rzk' C1v1 'import ghost' \
  '~~~' '別段 σ' '~~~rzk' >prefix
printf '%s' 'def v1 : P (w i) := ' >>prefix
offset=$(wc -c <prefix)

write_mid() {
  cat prefix >Mid.rzk.md
  printf '%s\r\n' "$1" '~~~' >>Mid.rzk.md
}
expect() {
  local status=$1 message=$2 result=0 stream=err other=out
  "$cli" --c1-project project.rzkp >out 2>err || result=$?
  if [[ $status == 0 ]]; then stream=out; other=err; fi
  if [[ $result != "$status" || -s "$other" ]] || ! grep -Fq -- "$message" "$stream"; then
    printf 'expected exit %s and %s; observed exit %s\n' "$status" "$message" "$result" >&2
    cat out err >&2
    exit 1
  fi
}

write_mid 's [i]'
expect 0 'checked v2 using Mid.rzk.md.v1 (C1v1)'
write_mid ghost
expect 1 "Mid.rzk.md: byte $offset: unknown earlier definition 'ghost'"
write_mid @
expect 1 "Mid.rzk.md: byte $offset:"
printf 'C1v1 raw alias offset regression passed (byte %s)\n' "$offset"
