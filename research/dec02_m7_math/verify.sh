#!/usr/bin/env bash
# Compile all proofs from source; compare full kernel transcripts and archived scores.
set -euo pipefail
cd "$(dirname "$0")"
lean_cmd=${LEAN:-lean}
"$lean_cmd" --version
[[ $("$lean_cmd" --short-version) == 4.19.0 ]]
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir"
for mod in Assignment Pilot Quantized Exchange Shared OneWindow; do
    echo "Building $mod.lean"
    "$lean_cmd" --trust=0 -DwarningAsError=true -o "$build_dir/$mod.olean" "$mod.lean" > "$build_dir/$mod.axioms.txt"
    test -s "$build_dir/$mod.olean"
    diff -u "$mod.axioms.txt" "$build_dir/$mod.axioms.txt"
    cat "$build_dir/$mod.axioms.txt"
done
python3 --version
python3 check_assignment.py --check
python3 check_exchange.py --check
python3 check_shared.py --check
