#!/bin/sh
set -eu
export LC_ALL=C
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
lean --version
case "$(lean --version)" in *"version 4.36.0,"*) ;; *) exit 1;; esac
base=${M2_MATHLIB_DIR:-"$src/../m2_dec08/.lake/packages/mathlib"}
env_root=${M2_MATHLIB_DIR:-"$src/../m2_dec08"}
rev=$(git -C "$base" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
echo "mathlib $rev"
LEAN_PATH=$(cd "$env_root" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for m in Closure Energy Frequency Geometry Tube; do
    echo "building $m"; lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
    leanchecker -v "$m"
done
echo "PASS: five source modules compiled and kernel-replayed"
