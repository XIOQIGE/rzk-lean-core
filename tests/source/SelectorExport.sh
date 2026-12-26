#!/usr/bin/env bash
# Run from the package root with an absolute path to the installed checker.
set -euo pipefail
cli=${1:?expected an absolute path to rzk-check}
[[ $cli == /* && -x $cli ]]
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
src="$work/Pick input.mrsk"
out="$work/Generated/Pick.lean"
base='#define pick (A : U 0) (x : A) (y : A) : A := '
run() {
  local status=$1 message=$2 mode=$3 got=0
  env -i HOME="$work" PATH="$work" "$cli" "$mode" "$src" --out "$out" \
    >"$work/stdout" 2>"$work/stderr" || got=$?
  local stream=stderr other=stdout
  if [[ $status == 0 ]]; then stream=stdout; other=stderr; fi
  if [[ $got != "$status" || -s "$work/$other" ]] || ! grep -Fq "$message" "$work/$stream"; then
    cat "$work/stdout" "$work/stderr" >&2
    echo "$mode: expected $status and $message, got $got" >&2
    exit 1
  fi
}
fresh() { lake env lean -DwarningAsError=true "$1"; }
bad_module() {
  if fresh "$1" >"$work/diagnostic" 2>&1; then
    echo "unexpected valid module $1" >&2
    exit 1
  fi
  grep -Ei 'type mismatch|application type mismatch|invalid .*argument' "$work/diagnostic" >/dev/null ||
    { cat "$work/diagnostic" >&2; exit 1; }
}

printf '%sx\n' "$base" >"$src"
run 0 exported export-lean
cp "$out" "$work/Left.lean"
run 0 exported export-lean
cmp "$out" "$work/Left.lean"
run 0 verified verify-lean
fresh "$out"
cp "$out" "$work/Use.lean"
cat >>"$work/Use.lean" <<'LEAN'
example (x y : Bool) : Generated.pick x y = x := Generated.pick_eq x y
#print axioms Generated.pick.accepted
#print axioms Generated.pick_eq
LEAN
fresh "$work/Use.lean"

# The generated selector is generic in the carrier type: both binders are
# exported for an arbitrary α : Type, and the equation is a simp lemma.
cp "$out" "$work/Generic.lean"
cat >>"$work/Generic.lean" <<'LEAN'
example {α : Type} (x y : α) : Generated.pick x y = x := by simp
example {α : Type} (x y : α) : Generated.pick x y = x := by rw [Generated.pick_eq]
#check Generated.pick
#check Generated.pick_eq
LEAN
fresh "$work/Generic.lean"
cp "$out" "$work/NoSimp.lean"
cat >>"$work/NoSimp.lean" <<'LEAN'
attribute [-simp] Generated.pick_eq
example {α : Type} (x y : α) : Generated.pick x y = x := by simp
LEAN
if fresh "$work/NoSimp.lean" >"$work/nosimp.log" 2>&1; then
  echo "expected the simp proof to fail without the generated attribute" >&2
  exit 1
fi
if ! grep -Eq 'simp.*made no progress' "$work/nosimp.log"; then
  echo "expected the failure to be simp made-no-progress" >&2
  cat "$work/nosimp.log" >&2
  exit 1
fi

# Same bytes and name, different evidence. Test the manifest and the kernel.
sed 's/\.left⟩/.right⟩/' "$work/Left.lean" >"$out"
run 1 'stale or modified' verify-lean
bad_module "$out"
sed 's/ x y = x :=/ x y = y :=/' "$work/Left.lean" >"$out"
bad_module "$out"
cp "$work/Left.lean" "$out"
printf '%sx\r\n' "$base" >"$src"
run 1 'stale or modified' verify-lean
printf '%sy\n' "$base" >"$src"
run 1 'stale or modified' verify-lean
run 0 exported export-lean
run 0 verified verify-lean
grep -F ' x y = y :=' "$out"
fresh "$out"

# No partial output, no overwritten pending file, and no success on old data.
cp "$out" "$work/Right.lean"
printf 'occupied' >"$out.tmp"
run 2 'I/O error' export-lean
grep -Fx occupied "$out.tmp"
printf '%sz\n' "$base" >"$src"
run 1 unresolved export-lean
run 1 unresolved verify-lean
printf '\377' >"$src"
run 1 utf8 export-lean
printf '#define bad» (A : U 0) (x : A) (y : A) : A := x\n' >"$src"
run 1 unexpected export-lean
printf '%sx\n#eval IO.println "injected"\n' "$base" >"$src"
run 1 unexpected export-lean
cmp "$out" "$work/Right.lean"
rm -- "$out.tmp"

# A Lean keyword is a legal source name. CRLF is part of the revision.
printf '#define theorem (T : U 0) (b : T) (a : T) : T := a\r\n' >"$src"
run 0 exported export-lean
run 0 verified verify-lean
grep -F 'Generated.«theorem_eq»' "$out"
fresh "$out"

# Generated stems must not collide with internal Lean names or each other.
cp "$work/Left.lean" "$work/Names.lean"
for name in _hyg _root_ Bool pick_eq; do
  printf '#define %s (A : U 0) (x : A) (y : A) : A := x\n' "$name" >"$src"
  run 0 exported export-lean
  sed '/^import /d' "$out" >>"$work/Names.lean"
done
cat >>"$work/Names.lean" <<'LEAN'
#check Generated.«m!_hyg!»
#check Generated.«m!_root_!»
#check Generated.Bool_eq
#check Generated.pick_eq
#check Generated.«m!pick_eq!»
LEAN
fresh "$work/Names.lean"

# Check the byte budget in the kernel, including a long whitespace prefix.
printf '%209s%sx' '' "$base" >"$src"
test "$(wc -c <"$src")" -eq 256
run 0 exported export-lean
fresh "$out"
printf ' ' >>"$src"
run 1 'at most 256' export-lean
printf '%sx' "$base" >"$src"

# A failed rename must not delete the directory or leave a pending file.
out="$work/NonFile.lean"
mkdir "$out"
run 2 'I/O error' export-lean
test -d "$out"
test ! -e "$out.tmp"
echo 'mRsk selector export checks passed'
