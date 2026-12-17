#!/bin/sh
set -eu
export LC_ALL=C
dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$dir"
lean --version
case "$(lean --version)" in *"version 4.36.0,"*) ;; *) exit 1;; esac
base=${MATHLIB_DIR:-"$dir/.lake/packages/mathlib"}
env_root=${MATHLIB_DIR:-"$dir"}
rev=$(git -C "$base" rev-parse HEAD)
test "$rev" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
echo "mathlib $rev"
LEAN_PATH=$(cd "$env_root" && lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
echo "building IdentityBudget"
lean -DwarningAsError=true -o "$out/IdentityBudget.olean" IdentityBudget.lean
leanchecker -v IdentityBudget
echo "PASS: one module compiled and kernel-replayed"
