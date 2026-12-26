#!/usr/bin/env bash
# Invoke from the Core checkout with an installed producer. Install.sh supplies
# a fresh build of the committed revision. No consumer code lives in Core.
set -euo pipefail
cli=${1:?expected an absolute path to the installed rzk-check}
[[ $cli == /* && -x $cli ]]
repo=$(git rev-parse --show-toplevel)
producer=$(git rev-parse HEAD)
pin=49491ced1f801ccc46e93f2241acea0d323fe3db
git cat-file -e "$pin^{commit}"
toolchain=$(cat lean-toolchain)
[[ $toolchain == leanprover/lean4:v4.35.0 ]]

work=$(mktemp -d)
work=$(cd "$work" && pwd -P)
[[ -n $work && $work != / ]]
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{bin,home,consumer}
install -m 755 "$cli" "$work/bin/rzk-check"
# Run the compiler without Lake. Run the consumer with a clean home and the
# installed Lean toolchain, with no ambient package or search-path overrides.
sysroot=$(lean --print-prefix)
if command -v cygpath >/dev/null; then sysroot=$(cygpath -u "$sysroot"); fi
gitbin=$(dirname "$(command -v git)")
client() {
  env -i HOME="$work/home" PATH="$sysroot/bin:$gitbin:/usr/bin:/bin" LEAN_NUM_THREADS=2 lake "$@"
}
cd "$work/consumer"
printf '%s\n' "$toolchain" >lean-toolchain
# Local Git transport is enough for CI. Lake must still fetch the exact pin
# into its own packages directory. Never use the producer as a path dependency.
cat >lakefile.toml <<TOML
name = "selector-client"
version = "0.1.0"

[[require]]
name = "rzk-lean-core"
git = '''$repo'''
rev = "$pin"

[[lean_lib]]
name = "Generated"

[[lean_lib]]
name = "Client"
TOML
echo "producer $producer, checker $pin, $toolchain"
client --version
client update
dep=.lake/packages/rzk-lean-core
[[ $(git -C "$dep" rev-parse HEAD) == "$pin" ]]
test ! -e "$dep/.lake/build"
test ! -e .lake/build

src=Pick.mrsk
out=Generated/Pick.lean
generate() {
  env -i HOME="$work/home" PATH="$work/bin" rzk-check "$1" "$src" --out "$out"
}
reject() {
  local want=$1 reason=$2 status=0
  shift 2
  "$@" >"$work/log" 2>&1 || status=$?
  if [[ $status != "$want" ]] || ! grep -Eiq "$reason" "$work/log"; then
    cat "$work/log" >&2
    echo "expected status $want and $reason, got $status" >&2
    exit 1
  fi
  echo "rejected as expected: $(grep -Ei -m1 "$reason" "$work/log")"
}
program() {
  printf '#define pick (A : U 0) (x : A) (y : A) : A := %s\n' "$1" >"$src"
}
consumer() {
  cat >Client.lean <<LEAN
import Generated.Pick

theorem usePick (x : Bool) : Generated.pick x (!x) = $1 :=
  Generated.pick_eq x (!x)

theorem usePickGen {α : Type} (x y : α) : Generated.pick x y = $2 := by simp
LEAN
}
cat >Audit.lean <<'LEAN'
import Client
import Lean

#print axioms Generated.pick.accepted
#print axioms Generated.pick_eq
#print axioms usePick
#print axioms usePickGen

open Lean in
run_cmd do
  let env ← getEnv
  for (thm, dep) in [(``usePick, ``Generated.pick_eq),
                     (``usePickGen, ``Generated.pick_eq),
                     (``Generated.pick_eq, ``RzkSource.C1.Selector.Checked.denote_eq),
                     (``Generated.pick.accepted, ``RzkSource.C1.Selector.Source.check_sound)] do
    let some (.thmInfo info) := env.find? thm | throwError "missing theorem {thm}"
    unless info.value.getUsedConstants.contains dep do
      throwError "{thm} does not use {dep}"
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {thm}"
    logInfo m!"checked proof dependency {thm} -> {dep}"
LEAN

audit() {
  generate verify-lean
  sha256sum "$src" "$out"
  client --wfail build Client
  client env lean -DwarningAsError=true Audit.lean
}

program x
consumer x x
reject 1 'unknown module|object file.*does not exist' client env lean Client.lean
generate export-lean
audit
cp "$out" "$work/left"
sed 's/\.left⟩/.right⟩/' "$work/left" >"$out"
reject 1 'stale or modified' generate verify-lean
reject 1 'type mismatch' client env lean "$out"
cp "$work/left" "$out"

# Edit only the source occurrence. The old module still exists, but is stale.
program y
reject 1 'stale or modified' generate verify-lean
generate export-lean
generate verify-lean
client --wfail build Generated.Pick
reject 1 'type mismatch' client env lean -DwarningAsError=true Client.lean
consumer '(!x)' y
audit
echo "Two-root mRsk selector acceptance passed"
