#!/usr/bin/env bash
# Exercise the installed G0.16 checker outside the checkout.
set -euo pipefail

if [[ $# != 1 || $1 != /* || ! -x $1 ]]; then
  printf 'usage: bash tests/source/PathsProject.sh /absolute/path/to/installed/rzk-check\n' >&2
  exit 2
fi
checker=$1
fixtures=$(cd tests/source/finality && pwd -P)
scratch=$(mktemp -d)
scratch=$(cd "$scratch" && pwd -P)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch"/{home,bin,client/finality}
cd "$scratch/client"
cp "$fixtures"/{Paths.rzk,Concat.rzk.md,Ap.rzk.md,concat.rzkp,ap.rzkp} finality/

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

base=finality/Paths.rzk
client=finality/Concat.rzk.md
other=finality/Ap.rzk.md
fixture=$fixtures/Concat.rzk.md
bounds=(--level 0 --height 3)
concat=("${bounds[@]}" --paths-project finality/concat.rzkp)
ap=("${bounds[@]}" --paths-project finality/ap.rzkp)
using='using Paths[.]indPath \(G0[.]16, i=0, height=3\)$'
location='Concat[.]rzk[.]md: byte [0-9]+:'
ap_location='Ap[.]rzk[.]md: byte [0-9]+:'

expect 0 "checked concat $using" "${concat[@]}"
expect 0 "checked ap $using" "${ap[@]}"
expect 1 'Paths[.]rzk: byte 13: type scope or universe bound failed' \
  --level 1 --height 2 --paths-project finality/concat.rzkp
expect 2 'usage:' --paths-project --paths finality/concat.rzkp
expect 2 'usage:' --paths-project

printf 'Concat.rzk.md\nPaths.rzk\n' >finality/reversed.rzkp
expect 1 'reversed[.]rzkp: byte 0: expected [.]rzk' "${bounds[@]}" --paths-project finality/reversed.rzkp
expect 2 'missing[.]rzkp: I/O error' --paths-project finality/missing.rzkp
mv "$base" Paths.saved
expect 2 'Paths[.]rzk: I/O error' "${concat[@]}"
mv Paths.saved "$base"
mv "$client" Concat.saved
expect 2 'Concat[.]rzk[.]md: I/O error' "${concat[@]}"
mv Concat.saved "$client"

# The level is bound by the client, even when the base calls its level j.
sed 's/\[i\]/[j]/; s/U i/U j/g' "$fixtures/Paths.rzk" >"$base"
expect 0 "checked concat $using" "${concat[@]}"
sed '/^import /s/\[i\]/[j]/' "$fixture" >"$client"
expect 1 "$location .*unresolved level" "${concat[@]}"
cp "$fixtures/Paths.rzk" "$base"
sed 's/^import Paths/import Missing/' "$fixture" >"$client"
expect 1 "$location .*unresolved import" "${concat[@]}"
sed 's/^import Paths indPath/import Paths missing/' "$fixture" >"$client"
expect 1 "$location .*unresolved declaration" "${concat[@]}"

sed 's/^def concat /def indPath /' "$fixture" >"$client"
expect 1 "$location .*import shadowed by client declaration" "${concat[@]}"
sed 's/^def concat /def ind /' "$fixture" >"$client"
expect 1 "$location .*import shadowed by client declaration" "${concat[@]}"
sed 's/as ind$/ind/' "$fixture" >"$client"
expect 1 "$location .*expected as" "${concat[@]}"

# Both telescopes must end in the named slot.
sed 's/as ind$/as elim/' "$fixture" >"$client"
expect 1 "$location .*expected final parameter" "${concat[@]}"
sed '/^  :=/,$!s/(ind:/(elim:/' "$fixture" >"$client"
expect 1 "$location .*expected final parameter" "${concat[@]}"
sed '/^  :=/,$s/(ind/(elim/g' "$fixture" >"$client"
expect 1 "$location .*expected final parameter" "${concat[@]}"
sed 's/as ind$/as elim/; s/(ind/(elim/g' "$fixture" >"$client"
expect 0 "checked concat $using" "${concat[@]}"

# The application (f x) checks locally but does not use the imported slot.
sed 's/\[Id B (f x) (f y)\]/B/; /((ind A)/s/.*/    (f x)/' "$fixtures/Ap.rzk.md" >"$other"
sed -n '/^def /,/^~~~/ { /^~~~/!p; }' "$other" >unused.rzk
expect 0 'checked ap \(G0[.]16,' "${bounds[@]}" --paths unused.rzk
expect 1 "$ap_location .*expected application of final parameter" "${ap[@]}"
cp "$fixtures/Ap.rzk.md" "$other"

# Duplicate the entire dependent type in both telescopes. The locally
# well-typed proxy and the imported parameter have different indices.
sed '/^    (ind:/ {
  h
  s/(ind:/(proxy:/
  s/,$//
  p
  g
}' "$fixtures/Ap.rzk.md" >"$other"
grep -q '(proxy:' "$other"
expect 0 "checked ap $using" "${ap[@]}"
sed 's/((ind A)/((proxy A)/' "$other" >proxy.rzk.md
mv proxy.rzk.md "$other"
sed -n '/^def /,/^~~~/ { /^~~~/!p; }' "$other" >proxy.rzk
expect 0 'checked ap \(G0[.]16,' "${bounds[@]}" --paths proxy.rzk
expect 1 "$ap_location .*expected application of final parameter" "${ap[@]}"
cp "$fixtures/Ap.rzk.md" "$other"

# The result offset counts all the original prose, fence, import and UTF-8 bytes.
sed 's/\[Id A x z\]/[Id A z x]/' "$fixture" >"$client"
expect 1 'Concat[.]rzk[.]md: byte 291: application result differs from the declared type' "${concat[@]}"
sed '/((ind A)/s/$/ extra/' "$fixture" >"$client"
expect 1 "$location .*expected end of input" "${concat[@]}"
cp "$fixture" "$client"

# Same name and telescope, but the dependency returns x : A instead of C x p.
sed 's/((C x) p)$/A/; s/\[J A a C d x p\]/x/' "$fixtures/Paths.rzk" >"$base"
expect 0 'checked indPath \(G0[.]16,' "${bounds[@]}" --paths "$base"
expect 1 "$location .*expected a closed dependency at the final domain" "${concat[@]}"
cp "$fixtures/Paths.rzk" "$base"
expect 0 "checked concat $using" "${concat[@]}"
expect 0 "checked ap $using" "${ap[@]}"
# The ordered client can pass a dependent product code as a universe argument.
printf 'Codes.rzk\nUse.rzk.md\n' >codes.rzkp
printf 'def keep [i] : Π (T:U i), U i := λ (T:U i), T\n' >Codes.rzk
cat >Use.rzk.md <<'EOF'
~~~rzk
import Codes keep [j] as k
def useCode [j] : Π (T:U j)(k:Π(X:U j),U j), U j
  := λ (T:U j)(k:Π(X:U j),U j), (k [Π (x:T), [Id T x x]])
~~~
EOF
expect 0 'checked useCode using Codes[.]keep' "${bounds[@]}" --paths-project codes.rzkp
sed 's/\[Π/\[Σ/' Use.rzk.md >sum.rzk.md
sed 's/\[Id T x x\]/x/' Use.rzk.md >bad.rzk.md
mv bad.rzk.md Use.rzk.md
expect 1 'product code: expected a codomain in the same universe' "${bounds[@]}" --paths-project codes.rzkp

mv sum.rzk.md Use.rzk.md
expect 0 'checked useCode using Codes[.]keep' "${bounds[@]}" --paths-project codes.rzkp
sed 's/\[Id T x x\]/x/' Use.rzk.md >bad.rzk.md
mv bad.rzk.md Use.rzk.md
expect 1 'sum code: expected a codomain in the same universe' "${bounds[@]}" --paths-project codes.rzkp

printf 'Installed paths project CLI checks passed\n'
