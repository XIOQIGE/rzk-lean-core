#!/usr/bin/env bash
# Exercise the committed revision, with a new build directory and isolated runtime.
set -euo pipefail

repo=$(git rev-parse --show-toplevel)
revision=$(git -C "$repo" rev-parse HEAD)
scratch=$(mktemp -d)
scratch=$(cd "$scratch" && pwd -P)
trap 'rm -rf -- "$scratch"' EXIT
git clone -q --local --shared --no-checkout -- "$repo" "$scratch/checkout"
cd "$scratch/checkout"
git switch -q --detach "$revision"
test -z "$(git status --porcelain)"
test ! -e .lake
pin=$(cat lean-toolchain)
lean --version | grep -F "version ${pin##*:v},"
lake --wfail build rzk-check
mkdir -p "$scratch"/{bin,home,client}
install -m 755 .lake/build/bin/rzk-check "$scratch/bin/rzk-check"
cp -R tests/source/finality "$scratch/client/"
cp tests/source/{identity,renamed,wrong-body,trailing,endpoints,family,reflexivity}.rzk "$scratch/client/"
test -z "$(git status --porcelain)"

bash tests/source/Project.sh "$scratch/bin/rzk-check"
bash tests/source/PathsProject.sh "$scratch/bin/rzk-check"
bash tests/source/C1Project.sh "$scratch/bin/rzk-check"
bash tests/source/C1MixedManifest.sh "$scratch/bin/rzk-check"
bash tests/source/SelectorExport.sh "$scratch/bin/rzk-check"
bash tests/source/Format.sh "$scratch/bin/rzk-check"
bash tests/source/SelectorConsumer.sh "$scratch/bin/rzk-check"
lake env lean -DwarningAsError=true --run tests/source/c1/OrderedProject.lean "$scratch/bin/rzk-check"
cd "$scratch/client"
cp identity.rzk 'my input.rzk'
printf 'import Other\n' > unsupported.rzk
printf '%s' 'def id [i] : Π (A : U i) (x : A), A := λ (A : U i) (x : A), x' > mutable.rzk
expect() {
  local want=$1 text=$2 status=0
  shift 2
  env -i HOME="$scratch/home" PATH="$scratch/bin" rzk-check "$@" >out 2>err || status=$?
  if [[ $status != "$want" ]]; then
    printf 'expected status %s, got %s for %s\n' "$want" "$status" "$*" >&2
    cat out err >&2
    exit 1
  fi
  if [[ $want == 0 ]]; then
    test ! -s err
    grep -F -- "$text" out
  else
    test ! -s out
    grep -F -- "$text" err
  fi
}

# An open sum over maps B → A checks the two different composites.
section=finality/has-section-open.rzk
retraction=finality/has-retraction-open.rzk
for v in 0 1; do
  expect 0 "checked hasSectionOpen (G0.16, i=$v, height=3)" --level "$v" --height 3 --paths "$section"
  expect 0 "checked hasRetractionOpen (G0.16, i=$v, height=3)" --level "$v" --height 3 --paths "$retraction"
done
expect 1 'byte 20: type scope or universe bound failed' --level 1 --height 2 --paths "$section"
expect 1 'byte 482: expected identifier' --functions "$section"
sed 's/(s:\[Π/(f:[Π/' "$section" >sum-capture.rzk
sed 's/(y:B)/(y:s)/' "$section" >sum-scope.rzk
sed 's/\[Π (y:B), A\]/f/' "$section" >sum-domain.rzk
sed 's/((((homotopy .*/s]/' "$section" >sum-point.rzk
sed 's/B) f) s/B) s) f/' "$section" >sum-order.rzk
expect 1 "byte 487: duplicate binder 'f'" --paths sum-capture.rzk
expect 1 "byte 496: unresolved variable 's'" --paths sum-scope.rzk
expect 1 'byte 489: sum code: expected a domain in a universe' --paths sum-domain.rzk
expect 1 'byte 505: sum code: expected a codomain in the same universe' --paths sum-point.rzk
expect 1 'byte 543: application argument type mismatch' --paths sum-order.rzk

# Product codes use the older scope for the domain and the extended one for the result.
homotopy=finality/homotopy.rzk
expect 0 'checked homotopy (G0.16, i=0, height=3)' --level 0 --height 3 --paths "$homotopy"
expect 0 'checked homotopy (G0.16, i=1, height=3)' --level 1 --height 3 --paths "$homotopy"
expect 1 'byte 14: type scope or universe bound failed' --level 1 --height 2 --paths "$homotopy"
expect 1 'byte 124: expected identifier' --functions "$homotopy"
sed 's/(a:A)/(a:a)/' "$homotopy" >scope.rzk
sed 's/(a:A)/(f:A)/' "$homotopy" >capture.rzk
sed 's/(a:A)/(a:f)/' "$homotopy" >domain.rzk
sed 's/\[Id B (f a) (g a)\]/(f a)/' "$homotopy" >point.rzk
sed 's/(g a)/a/' "$homotopy" >endpoint.rzk
expect 1 "byte 131: unresolved variable 'a'" --paths scope.rzk
expect 1 "byte 129: duplicate binder 'f'" --paths capture.rzk
expect 1 'byte 131: product code: expected a domain in a universe' --paths domain.rzk
expect 1 'byte 135: product code: expected a codomain in the same universe' --paths point.rzk
expect 1 'byte 147: identity code: right endpoint type mismatch' --paths endpoint.rzk

# Identity formation checks both endpoints without changing older profiles.
expect 0 'checked first (G0.16, i=0, height=3)' --level 0 --height 3 --paths endpoints.rzk
expect 0 'checked first (G0.16, i=1, height=3)' --level 1 --height 3 --paths endpoints.rzk
expect 1 'universe bound' --level 1 --height 2 --paths endpoints.rzk
sed 's/Id A a x/Id A a y/g' endpoints.rzk >right.rzk
sed 's/Id A a x/Id A y x/g' endpoints.rzk >left.rzk
expect 1 'byte 116: identity formation: right endpoint type mismatch' --paths right.rzk
expect 1 'byte 114: identity formation: left endpoint type mismatch' --paths left.rzk
expect 1 'byte 53: expected identifier' --functions endpoints.rzk
expect 1 'byte 53: expected identifier' endpoints.rzk
expect 2 'usage:' --functions --paths endpoints.rzk
expect 2 'usage:' --paths --project endpoints.rzk
expect 2 'usage:' --paths
expect 2 'missing.rzk: I/O error' --paths missing.rzk

# Only a universe-valued application can be decoded as a type.
expect 0 'checked member (G0.16, i=0, height=3)' --level 0 --height 3 --paths family.rzk
expect 0 'checked member (G0.16, i=1, height=3)' --level 1 --height 3 --paths family.rzk
expect 1 'universe bound' --level 1 --height 2 --paths family.rzk
sed 's/Π(z:A),U i/Π(z:A),A/g' family.rzk >nonfamily.rzk
expect 1 'byte 98: type formation: application does not have a universe type' --paths nonfamily.rzk
expect 1 'byte 50: expected identifier' --functions family.rzk
expect 1 'byte 35: expected identifier' family.rzk

# The point of reflexivity comes from the written term.
expect 0 'checked same (G0.16, i=0, height=2)' --paths reflexivity.rzk
expect 0 'checked same (G0.16, i=1, height=3)' --level 1 --height 3 --paths reflexivity.rzk
expect 1 'universe bound' --level 1 --height 2 --paths reflexivity.rzk
sed 's/refl a/refl x/' reflexivity.rzk >other-point.rzk
expect 1 'byte 73: local term does not have the declared result type' --paths other-point.rzk
expect 1 'byte 37: expected identifier' --functions reflexivity.rzk

# Based elimination, with the same final type in both method tests.
expect 0 'checked indPath (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ind-path.rzk
expect 0 'checked indPath (G0.16, i=1, height=3)' --level 1 --height 3 --paths finality/ind-path.rzk
expect 1 'byte 13: type scope or universe bound failed' --level 1 --height 2 --paths finality/ind-path.rzk
sed 's/J A a C d x p/J A a C a x p/' finality/ind-path.rzk >wrong-method.rzk
expect 1 'byte 227: J: method type mismatch' --paths wrong-method.rzk
expect 1 'byte 51: expected identifier' --functions finality/ind-path.rzk

# The motive returns a type as a term of U i. Keep that result fixed.
expect 0 'checked concatMotive (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-motive.rzk
expect 0 'checked apMotive (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-motive.rzk
sed 's/Id A x z1/Id A x q1/' finality/concat-motive.rzk >wrong-code.rzk
expect 1 'byte 203: identity code: right endpoint type mismatch' --level 0 --height 3 --paths wrong-code.rzk

# Check an encoded identity as a family argument in both telescopes.
cat >nested-code.rzk <<'EOF'
def nested [i] :
  Π (A:U i)(x:A)(F:Π(T:U i),U i)(b:(F [Id A x x])), (F [Id A x x])
  := λ (A:U i)(x:A)(F:Π(T:U i),U i)(b:(F [Id A x x])), b
EOF
expect 0 'checked nested (G0.16, i=1, height=3)' --level 1 --height 3 --paths nested-code.rzk

# The abstraction is a local argument. Distinguish a bad terminal body
# from a valid abstraction over a different based path.
expect 0 'checked concatArgument (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-argument.rzk
expect 0 'checked apArgument (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-argument.rzk
sed 's/\[Id A x z1\]/z1/' finality/concat-argument.rzk >point-body.rzk
expect 1 'byte 293: family abstraction: expected a type-valued body' --level 0 --height 3 --paths point-body.rzk
sed 's/Id A y z1/Id A x z1/' finality/concat-argument.rzk >other-path.rzk
expect 1 'byte 259: application argument type mismatch' --level 0 --height 3 --paths other-path.rzk

# One typed beta step under the declaration telescope.
expect 0 'checked concatMethod (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-method.rzk
expect 0 'checked apMethod (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-method.rzk
cat >vary.rzk <<'EOF'
def vary [i] :
  Π (A:U i)(x:A)(y:A)(p:[Id A x y]), ([λ (z:A), [Id A x z]] y)
  := λ (A:U i)(x:A)(y:A)(p:[Id A x y]), p
EOF
expect 0 'checked vary (G0.16, i=0, height=3)' --level 0 --height 3 --paths vary.rzk
sed 's/z]] y)/z]] x)/' vary.rzk >wrong-reduct.rzk
expect 1 'byte 121: result conversion: beta reduct differs from inferred type' --level 0 --height 3 --paths wrong-reduct.rzk
sed 's/z]] y)/z]] p)/' vary.rzk >wrong-argument.rzk
expect 1 'byte 77: application argument type mismatch' --level 0 --height 3 --paths wrong-argument.rzk

# A typed step under a fixed second argument.
expect 0 'checked concatMethod (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-applied.rzk
expect 0 'checked apMethod (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-applied.rzk
cat >motive.rzk <<'EOF'
def method [i] : Π (A:U i)(x:A)(y:A)(p:[Id A x y]), (([λ (z:A), [λ (w:A), [Id A x z]]] y) x) := λ (A:U i)(x:A)(y:A)(p:[Id A x y]), p
EOF
expect 0 'checked method (G0.16, i=0, height=3)' --level 0 --height 3 --paths motive.rzk
sed 's/ y) x)/ x) x)/' motive.rzk >wrong-point.rzk
expect 1 'byte 135: result conversion: motive reduct differs from inferred type' --level 0 --height 3 --paths wrong-point.rzk
sed 's/ y) x)/ p) x)/' motive.rzk >bad-point.rzk
expect 1 'byte 90: application argument type mismatch' --level 0 --height 3 --paths bad-point.rzk

# Check the method at the domain after specialization.
expect 0 'checked concatSlot (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-slot.rzk
expect 0 'checked apSlot (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-slot.rzk
cat >slot.rzk <<'EOF'
def slot [i] :
  Π(A:U i)(x:A)(y:A)(use:Π(a:A),Π(C:Π(z:A),Π(w:[Id A z z]),U i),Π(d:((C a) [refl a])),Π(v:A),A), Π(t:A),A
  := λ(A:U i)(x:A)(y:A)(use:Π(a:A),Π(C:Π(z:A),Π(w:[Id A z z]),U i),Π(d:((C a) [refl a])),Π(v:A),A),
    (((use x) [λ(z:A), [λ(w:[Id A z z]), A]]) x)
EOF
expect 0 'checked slot (G0.16, i=0, height=3)' --level 0 --height 3 --paths slot.rzk
sed 's/) p)$/) q)/' finality/concat-slot.rzk >wrong-method.rzk
expect 1 'byte 535: result conversion: motive reduct differs from inferred type' --level 0 --height 3 --paths wrong-method.rzk
sed 's/(ind A) y/(ind A) p/' finality/concat-slot.rzk >wrong-start.rzk
expect 1 'byte 483: application argument type mismatch' --level 0 --height 3 --paths wrong-start.rzk

# Continue the same method through an exact endpoint and path.
expect 0 'checked concatCall (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-call.rzk
expect 0 'checked apCall (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-call.rzk
sed 's/ p) z) q)/ p) x) q)/' finality/concat-call.rzk >stale-path.rzk
expect 1 'byte 517: application argument type mismatch' --level 0 --height 3 --paths stale-path.rzk
sed 's/ p) z) q)/ p) z) p)/' finality/concat-call.rzk >other-path-proof.rzk
expect 1 'byte 517: application argument type mismatch' --level 0 --height 3 --paths other-path-proof.rzk
sed 's/ p) z) q)/ q) z) q)/' finality/concat-call.rzk >bad-call-method.rzk
expect 1 'byte 511: result conversion: motive reduct differs from inferred type' --level 0 --height 3 --paths bad-call-method.rzk
sed 's/]]] z) q)/]]] y) [refl y])/' finality/concat-call.rzk >bad-call-result.rzk
expect 1 'byte 204: application result differs from the declared type' --level 0 --height 3 --paths bad-call-result.rzk

# The endpoint and path now specialize the family at the return as well.
expect 0 'checked concatResult (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/concat-result.rzk
expect 0 'checked apResult (G0.16, i=0, height=3)' --level 0 --height 3 --paths finality/ap-result.rzk
sed 's/\[Id A x z\]/[Id A z x]/' finality/concat-result.rzk >reversed.rzk
expect 1 'byte 206: application result differs from the declared type' --level 0 --height 3 --paths reversed.rzk
sed 's/\[Id B (f x) (f y)\]/[Id B (f x) (f x)]/' finality/ap-result.rzk >constant.rzk
expect 1 'byte 203: application result differs from the declared type' --level 0 --height 3 --paths constant.rzk

# Composition requires explicit function mode. Keep both older modes separate.
expect 0 'checked comp (G0.2, i=0, height=3)' --level 0 --height 3 --functions finality/comp.rzk
expect 0 'checked comp (G0.2, i=1, height=3)' --level 1 --height 3 --functions finality/comp.rzk
expect 1 'byte 10: type scope or universe bound failed' --level 1 --height 2 --functions finality/comp.rzk
sed 's/(g (f z))/(g (g z))/' finality/comp.rzk >inner.rzk
expect 1 'inner.rzk: byte 212: application argument type mismatch' --functions inner.rzk
expect 1 'byte 59: expected identifier' finality/comp.rzk
expect 1 'expected identifier' --functions finality/Common.rzk
expect 2 'usage:' --project --functions finality/comp.rzk
expect 2 'usage:' --functions --project finality/comp.rzk
expect 2 'usage:' --functions
expect 2 'missing.rzk: I/O error' --functions missing.rzk

# The first BR-1 dependency, in isolation and at an imported use.
product=(--level 0 --height 3 --project finality/product.rzkp)
expect 0 'checked product (provisional J0.1, i=0, height=3)' --level 0 --height 3 finality/Common.rzk
expect 0 'checked useProduct using Common.product' "${product[@]}"
expect 0 'checked useProduct using Common.product' --level 1 --height 3 --project finality/product.rzkp
expect 1 'universe bound' --level 1 --height 2 --project finality/product.rzkp
cp finality/Common.rzk original.rzk
sed 's/), B$/), x/' original.rzk >finality/Common.rzk
expect 1 'Common.rzk: byte 73: type formation' "${product[@]}"
mv original.rzk finality/Common.rzk
expect 0 'checked useProduct using Common.product' "${product[@]}"

expect 0 'my input.rzk: checked id (provisional J0.1, i=0, height=2)' 'my input.rzk'
expect 0 "checked identity'2 (provisional J0.1, _level2=1, height=3)" --level 1 --height 3 renamed.rzk
expect 1 'identity.rzk: byte 8: type scope or universe bound failed' --level 1 --height 2 identity.rzk
expect 1 'wrong-body.rzk: byte 62: body typing failed' wrong-body.rzk
expect 1 'trailing.rzk: byte 64: expected end of input' trailing.rzk
expect 1 'unsupported.rzk: byte 0: expected def' unsupported.rzk
expect 0 'mutable.rzk: checked id' mutable.rzk
printf '\377' >> mutable.rzk
expect 1 'mutable.rzk: byte 63: invalid UTF-8' mutable.rzk
cp identity.rzk mutable.rzk
printf 'import Other' >> mutable.rzk
expect 1 'mutable.rzk: byte 64: expected end of input' mutable.rzk
expect 2 'missing.rzk: I/O error' missing.rzk
expect 2 '.: I/O error' .
expect 2 'usage:' --level -1 --height 2 identity.rzk
expect 2 'usage:' identity.rzk trailing.rzk
expect 2 'usage:'
# Detect a buffered output failure before reporting successful completion.
# Git Bash, MSYS2 and Cygwin emulate /dev/full in their POSIX layer, which the
# native Windows checker cannot see. There a read-only stdout makes writes fail.
case $(uname -s) in
  MINGW* | MSYS* | CYGWIN*)
    status=0
    env -i HOME="$scratch/home" PATH="$scratch/bin" rzk-check identity.rzk 1<identity.rzk 2>err || status=$?
    test "$status" = 2
    grep -F 'I/O error' err ;;
  *)
    if [[ -c /dev/full && -w /dev/full ]]; then
      status=0
      env -i HOME="$scratch/home" PATH="$scratch/bin" rzk-check identity.rzk >/dev/full 2>err || status=$?
      test "$status" = 2
      grep -F 'I/O error' err
    fi ;;
esac
echo "Installed CLI checks passed on $revision"
