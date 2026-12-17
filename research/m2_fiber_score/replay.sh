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
prior=${M2_PIECE_BUDGET:-"$src/../m2_piecewise_score/PieceBudget.lean"}
# Fix the exact inherited source before it can participate in the new kernel replays.
test "$(git hash-object "$prior")" = 721b536c5499a4a442cef000c1a46da5fd370171
echo "building frozen PieceBudget"
if ! (cd "$(dirname -- "$prior")" && lean -DwarningAsError=true -o "$out/PieceBudget.olean" "$(basename -- "$prior")") > "$out/PieceBudget.log"; then
  cat "$out/PieceBudget.log"; exit 1
fi
leanchecker -v PieceBudget
for m in AffineChart FiberMix KeptBudget TargetFibers; do
    echo "building $m"; lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
    leanchecker -v "$m"
done
echo "PASS: four new source modules compiled and kernel-replayed"
