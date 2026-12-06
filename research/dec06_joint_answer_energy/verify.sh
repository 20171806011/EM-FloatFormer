#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" --version
"${LEAN:-lean}" --trust=0 -DwarningAsError=true Budget.lean > "$tmp/axioms"
diff -u lean-axioms.txt "$tmp/axioms"
if [[ $# == 0 ]]; then
 curl -fsSL --max-time 25 'https://raw.githubusercontent.com/20171806011/EM-FloatFormer/f29375cb9487c0f6182da27cdebdd99614a0a79c/research/dec06_wiar_shaped_update/results.json' -o "$tmp/prior.json"
fi
python3 budget.py --prior "${1:-$tmp/prior.json}" > "$tmp/results"
diff -u results.json "$tmp/results"
