#!/bin/sh
set -eu
export LC_ALL=C
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
lean --version
case "$(lean --version)" in
  *"version 4.36.0,"*) ;;
  *) echo "Expected the toolchain in lean-toolchain" >&2; exit 1 ;;
esac
base=$(CDPATH= cd -- "$src/../m2_dec08" && pwd)
deps=${M2_MATHLIB_DIR:-"$base/.lake/packages/mathlib"}
env_root=$base
if test -n "${M2_MATHLIB_DIR:-}"; then env_root=$deps; fi
rev=$(git -C "$deps" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
echo "mathlib $rev"
# lake's search path can be relative to its project. Resolve it there.
LEAN_PATH=$(cd "$env_root" && lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
export LEAN_PATH
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
# Rebuild the two directly imported frozen modules from tracked source.
# Their axiom reports are part of the baseline and are captured here separately.
for mod in Complementary Gain; do
  echo "building frozen dependency $mod"
  (cd "$src/../m2_bayes_continuum" && LEAN_PATH="$out:$LEAN_PATH" lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean") > "$out/$mod.log" || { cat "$out/$mod.log"; exit 1; }
  LEAN_PATH="$out:$LEAN_PATH" leanchecker -v "$mod"
done
for file in *.lean; do
  mod=${file%.lean}
  echo "building $mod"
  LEAN_PATH="$out:$LEAN_PATH" lean -DwarningAsError=true -o "$out/$mod.olean" "$file"
  LEAN_PATH="$out:$LEAN_PATH" leanchecker -v "$mod"
done
echo 'PASS: all local sources compiled and replayed'
