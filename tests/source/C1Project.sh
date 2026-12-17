#!/usr/bin/env bash
# Run a versioned project from real files outside the checkout.
set -euo pipefail
if [[ $# != 1 || $1 != /* || ! -x $1 ]]; then
  printf 'usage: bash tests/source/C1Project.sh /absolute/path/to/rzk-check\n' >&2
  exit 2
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/{bin,home,client}
install -m 755 "$1" "$scratch/bin/rzk-check"
cp -R tests/source/c1 "$scratch/client/"
cd "$scratch/client"
expect() {
  local status=$1 message=$2 result=0 stream=err other=out
  shift 2
  env -i HOME="$scratch/home" PATH="$scratch/bin" rzk-check "$@" >out 2>err || result=$?
  if [[ $status == 0 ]]; then stream=out; other=err; fi
  if [[ $result != "$status" || -s "$other" ]] || ! grep -Fq -- "$message" "$stream"; then
    printf 'expected %s and %s for %s, got %s\n' "$status" "$message" "$*" "$result" >&2
    cat out err >&2
    exit 1
  fi
}

project=c1/example.rzkp
client=c1/Client.rzk.md
value=c1/Value.rzk
cp "$client" client.orig
cp "$value" value.orig
check() { expect "$1" "$2" --c1-project "$project"; }

check 0 'checked transported using Value.rzk.atShape (C1v1)'
grep -F 'signature D P w, shape i, section s' out
grep -E '3 files, [1-9][0-9]* proof nodes, reserve 1$' out

# Git Bash, MSYS2 and Cygwin emulate /dev/full in their POSIX layer, which the
# native Windows checker cannot see. There a read-only stdout makes writes fail.
case $(uname -s) in
  MINGW* | MSYS* | CYGWIN*)
    status=0
    env -i HOME="$scratch/home" PATH="$scratch/bin" rzk-check --c1-project "$project" 1<"$project" 2>err || status=$?
    test "$status" = 2
    grep -Fq 'I/O error' err ;;
  *)
    if [[ -c /dev/full && -w /dev/full ]]; then
      status=0
      env -i HOME="$scratch/home" PATH="$scratch/bin" rzk-check --c1-project "$project" >/dev/full 2>err || status=$?
      test "$status" = 2
      grep -Fq 'I/O error' err
    fi ;;
esac

# Omitting the type is distinct from a rejected application at a stated type.
sed 's/ : P (w i)//' value.orig >"$value"
annotation_offset=$(LC_ALL=C grep -abo ':=' "$value" | cut -d: -f1)
check 3 "Value.rzk: byte $annotation_offset: missing explicit result family"
# A single changed argument violates j ≤ i. The requested type still forms.
sed 's/s \[i\]/s [one]/' value.orig >"$value"
argument_offset=$(LC_ALL=C grep -abo '\[one\]' "$value" | cut -d: -f1)
check 1 "Value.rzk: byte $((argument_offset + 1)): argument outside section domain"
# Restore the argument, change just the independently formed fiber.
sed 's/w i/w zero/' value.orig >"$value"
fiber_offset=$(LC_ALL=C grep -abo 'w zero' "$value" | cut -d: -f1)
check 1 "Value.rzk: byte $((fiber_offset + 2)): no comparison for the expected fiber"
cp value.orig "$value"
sed 's/join i zero/zero/' client.orig >"$client"
check 1 'no comparison for the expected fiber'
sed 's/atShape/missing/' client.orig >"$client"
check 1 "unknown earlier definition 'missing'"
sed 's/transported/atShape/' client.orig >"$client"
check 1 'duplicate definition name'
sed '/import Section/d' client.orig >"$client"
check 1 'all earlier imports in manifest order'
sed 's/C1v1/C1v2/' client.orig >"$client"
check 1 'expected C1v1'
cp client.orig "$client"
sed 's/atShape/renamed/' value.orig >"$value"
check 1 "unknown earlier definition 'atShape'"
cp value.orig "$value"
# No implicit change to the historical dialects or their level flags.
expect 1 'byte 0:' c1/Section.rzk
expect 1 'expected .rzk then .rzk.md' --project "$project"
expect 2 'usage:' --level 0 --height 3 --c1-project "$project"
printf '%s\n' ../Section.rzk Client.rzk.md >"$project"
check 1 'simple module name'
printf '%s\n' Section.rzk Missing.rzk Client.rzk.md >"$project"
check 2 'Missing.rzk: I/O error'

# Exercise two consecutive aliases through the installed CLI, not just the
# entry point taking already-loaded files. Relay is itself an imported entry.
project=c1/chain.rzkp
check 0 'checked transported using Relay.rzk.again (C1v1)'
grep -E '4 files, [1-9][0-9]* proof nodes, reserve 1$' out

# Change only the earlier export to another valid checked value. Relay must
# reject the changed type rather than re-use the previous proof.
sed 's/P (w i) := s \[i\]/P (w zero) := s [zero]/' value.orig >"$value"
fiber_offset=$(LC_ALL=C grep -abo 'w i' c1/Relay.rzk | cut -d: -f1)
check 1 "Relay.rzk: byte $((fiber_offset + 2)): no comparison for the expected fiber"
