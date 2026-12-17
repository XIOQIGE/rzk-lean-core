#!/usr/bin/env bash
# Exercise an installed checker from a client directory outside the checkout.
set -euo pipefail

if [[ $# != 1 || $1 != /* || ! -x $1 ]]; then
  printf 'usage: bash tests/source/Project.sh /absolute/path/to/installed/rzk-check\n' >&2
  exit 2
fi
checker=$1
fixtures=$(cd tests/source && pwd -P)
scratch=$(mktemp -d)
scratch=$(cd "$scratch" && pwd -P)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/{home,bin,client/project}
cp "$fixtures"/project/{pair.rzkp,Base.rzk,Client.rzk.md} "$scratch/client/project/"
cd "$scratch/client"

expect() {
  local want=$1 pattern=$2 status=0 output=err empty=out
  shift 2
  env -i HOME="$scratch/home" PATH="$scratch/bin" "$checker" "$@" >out 2>err || status=$?
  if [[ $want == 0 ]]; then
    output=out
    empty=err
  fi
  if [[ $status != "$want" || -s "$empty" ]] || ! grep -Eq -- "$pattern" "$output"; then
    printf 'expected status %s and %s matching %s for %s, got status %s\n' \
      "$want" "$output" "$pattern" "$*" "$status" >&2
    cat out err >&2
    exit 1
  fi
}

base=project/Base.rzk
client=project/Client.rzk.md
fixture="$fixtures/project/Client.rzk.md"
pair=(--project project/pair.rzkp)
success='checked use using Base[.]id'
# The checker prints the platform's path separator: project\Base.rzk on Windows.
case $(uname -s) in
  MINGW* | MSYS* | CYGWIN*) prefix='(^|.*[/\\])' ;;
  *) prefix='(^|.*/)' ;;
esac
base_location="${prefix}Base[.]rzk: byte [0-9]+:"
client_location="${prefix}Client[.]rzk[.]md: byte [0-9]+:"

expect 0 "$success" "${pair[@]}"
expect 0 "$success" --level 1 --height 3 "${pair[@]}"
expect 1 "$base_location .*universe bound" --level 1 --height 2 "${pair[@]}"

printf 'Client.rzk.md\nBase.rzk\n' >project/reversed.rzkp
expect 1 "${prefix}reversed[.]rzkp: byte [0-9]+: .*expected [.]rzk" \
  --project project/reversed.rzkp

mv "$base" Base.saved
expect 2 "${prefix}Base[.]rzk: I/O error" "${pair[@]}"
mv Base.saved "$base"

sed 's/^import Base$/import Missing/' "$fixture" >"$client"
expect 1 "$client_location .*unresolved import" "${pair[@]}"
sed '/^def use /s/id \[j\] B y/missing [j] B y/' "$fixture" >"$client"
expect 1 "$client_location .*unresolved declaration" "${pair[@]}"
sed '/^def use /s/id \[j\] B y/id [j] B B/' "$fixture" >"$client"
expect 1 "$client_location .*application typing failed" "${pair[@]}"
sed '/^def use /s/id \[j\] B y/id [k] B y/' "$fixture" >"$client"
expect 1 "$client_location .*unresolved level" "${pair[@]}"

active_start=$(LC_ALL=C grep -Fbo 'def use ' "$fixture")
bad_byte=$(( ${active_start%%:*} + 4 ))
sed 's/^def use /def @ /' "$fixture" >"$client"
expect 1 "${prefix}Client[.]rzk[.]md: byte $bad_byte: .*(unsupported character|expected end of input)" \
  "${pair[@]}"
sed '/^def use /s/$/ extra/' "$fixture" >"$client"
expect 1 "$client_location .*expected end of input" "${pair[@]}"
sed '$d' "$fixture" >"$client"
expect 1 "$client_location .*unclosed" "${pair[@]}"
cp "$fixture" "$client"
expect 0 "$success" "${pair[@]}"

# Reuse the exact same manifest and dependency path across edits.
cp "$fixtures/wrong-body.rzk" "$base"
expect 1 "$base_location .*body typing failed" "${pair[@]}"
cp "$fixtures/project/Base.rzk" "$base"
expect 0 "$success" "${pair[@]}"

# This dependency still checks on its own, but it now returns a type.
sed 's/), A :=/), U i :=/; s/), x$/), A/' "$fixtures/project/Base.rzk" >"$base"
expect 0 'checked id' "$base"
expect 1 "$client_location .*(body typing failed|application typing failed)" "${pair[@]}"
sed '/^def use /s/), T :=/), U j :=/' "$fixture" >"$client"
expect 0 "$success" "${pair[@]}"

cp "$fixtures/project/Base.rzk" "$base"
cp "$fixture" "$client"
expect 0 "$success" "${pair[@]}"
printf 'Installed project CLI checks passed\n'
