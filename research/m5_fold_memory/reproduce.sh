#!/usr/bin/env bash
# Run from any directory. The full check uses the sibling Lean project lock.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:---full}
case "$mode" in
  --full|--std|--kernel-all) ;;
  *) echo "usage: $0 [--full|--std]" >&2; exit 2 ;;
esac

if [[ "$mode" == "--full" ]]; then
  # Fetch missing locked dependencies and compile proof modules.
  lake build FoldMemory
  exec lake env bash ./reproduce.sh --kernel-all
fi

# Compile each source again in dependency order; capture #print axioms even
# when Lake's incremental build has no work to do. Do not change stored logs.
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
export LEAN_PATH="$objects${LEAN_PATH:+:$LEAN_PATH}"
lean --version
modules=(Hall Boundary Loads Refinement LateQueries Examples FoldCover GridRisk Threshold)
if [[ "$mode" == "--kernel-all" ]]; then
  modules+=(Scalar Cubic Uniform)
fi
for module in "${modules[@]}"; do
  echo "=== $module.lean ==="
  lean -DwarningAsError=true -o "$objects/$module.olean" "$module.lean" | tee "$objects/$module.axioms"
done
python3 - "$objects" "${modules[@]}" <<'PYVERIFY'
from pathlib import Path
import re
import sys

outputs = Path(sys.argv[1])
permitted = {"propext", "Classical.choice", "Quot.sound"}
verified = 0
for module in sys.argv[2:]:
    source = Path(module + ".lean").read_text()
    declarations = re.findall(r"^(?:private )?theorem (\w+)", source, re.M)
    requested = re.findall(r"^#print axioms (?:\w+\.)*(\w+)\s*$", source, re.M)
    if sorted(declarations) != sorted(requested):
        sys.exit(f"{module}: some theorem declarations lack an axiom audit")
    lines = (outputs / (module + ".axioms")).read_text().splitlines()
    reported = []
    for line in lines:
        entry = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])", line)
        if not entry:
            sys.exit(f"{module}: unrecognized Lean output: {line}")
        reported.append(entry[1].rsplit(".", 1)[-1])
        dependencies = set(entry[2].split(", ")) if entry[2] else set()
        if dependencies - permitted:
            sys.exit(f"{module}: unexpected axioms: {dependencies - permitted}")
    if sorted(reported) != sorted(requested):
        sys.exit(f"{module}: missing or unexpected axiom output")
    verified += len(reported)
print(f"Checked axiom output for {verified} declarations across {len(sys.argv)-2} modules.")
PYVERIFY
python3 check.py > "$objects/checks.json"
cmp "$objects/checks.json" evidence/checks.json
echo "Python rational and exhaustive checks match evidence/checks.json."
