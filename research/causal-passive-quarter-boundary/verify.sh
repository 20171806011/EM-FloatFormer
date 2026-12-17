#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
mode=${1:---quick}
[[ $# -le 1 && ( $mode == --quick || $mode == --fresh ) ]] || exit 2
src=${PASSIVE_Q_DIR:-../lv5-passive-q-20261213}
rig=${PASSIVE_RIGIDITY_DIR:-../lv5-passive-rigidity-20261213}
if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256
[[ "$(cat lean-toolchain)" == 'leanprover/lean4:v4.36.0' ]]
tmp=$(mktemp -d)
cleanup() {
  rm -f -- "$tmp/exact.json" "$tmp"/{Grid,Bounds,Bins,Split,Canonical,Realize,Rigidity,Witnesses,Pareto,Joint,Quarter}.{olean,txt,lean}
  rmdir -- "$tmp"
}
trap cleanup EXIT
for m in Grid Bounds Bins; do
  [[ -f "$src/$m.lean" && ! -L "$src/$m.lean" ]]
  cp -- "$src/$m.lean" "$tmp/$m.lean"
done
for m in Split Canonical Realize Rigidity Witnesses Pareto Joint; do
  [[ -f "$rig/$m.lean" && ! -L "$rig/$m.lean" ]]
  cp -- "$rig/$m.lean" "$tmp/$m.lean"
done
(cd "$tmp" && sha256sum -c -) < Q_INPUTS.sha256
(cd "$tmp" && sha256sum -c -) < R_INPUTS.sha256
cp -- Quarter.lean "$tmp/Quarter.lean"
if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' "$tmp"/*.lean; then
  echo "Unapproved proof shortcut or option" >&2
  exit 1
fi
cpu=$(awk '/^Cpus_allowed_list:/ {split($2,c,/[-,]/); print c[1]}' /proc/self/status)
[[ "$cpu" =~ ^[0-9]+$ ]]
nice -n 19 prlimit --as=134217728 -- taskset -c "$cpu" python3 -I -B exact.py > "$tmp/exact.json"
cmp "$tmp/exact.json" exact.json
echo "PASS: exact.json reproduced"
limited() { nice -n 19 prlimit --as=2999984128 -- taskset -c "$cpu" "$@"; }
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=4096 MALLOC_ARENA_MAX=1
export MIMALLOC_ARENA_EAGER_COMMIT=0 MIMALLOC_RESERVE_OS_MEMORY=0
export MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ARENA_RESERVE=64M
unset LEAN_SYSROOT LEAN_PATH
root=$(limited lean --print-prefix)
export LEAN_SYSROOT="$root" PATH="$root/bin:$PATH" LEAN_PATH="$tmp"
version=$(limited "$root/bin/lean" --version)
[[ "$version" == *"version 4.36.0,"* ]]
[[ "$version" == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
[[ -x "$root/bin/leanchecker" ]]
echo "$version"
prev=Init
for spec in Grid:9 Bounds:8 Bins:27 Split:6 Canonical:3 Realize:9 Rigidity:6 Witnesses:10 Pareto:11 Joint:10 Quarter:12; do
  mod=${spec%:*}
  n=${spec#*:}
  case "$mod" in
    Grid|Bounds|Bins) prefix=PassiveGrid. ;;
    Quarter) prefix=PassiveGrid.Rigidity.Quarter. ;;
    *) prefix=PassiveGrid.Rigidity. ;;
  esac
  [[ "$(grep '^import ' "$tmp/$mod.lean")" == "import $prev" ]]
  [[ "$(grep -c '^theorem ' "$tmp/$mod.lean")" == "$n" ]]
  cmp <(awk -v ns="$prefix" '/^theorem / {print "#print axioms "ns$2}' "$tmp/$mod.lean") <(grep '^#print axioms ' "$tmp/$mod.lean")
  (cd "$tmp" && limited "$root/bin/lean" -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.txt")
  if [[ "$mod" == Quarter ]]; then cmp AXIOMS_Quarter.txt "$tmp/$mod.txt"; fi
  [[ "$(wc -l < "$tmp/$mod.txt")" -eq "$n" ]]
  if grep -Ev "^'PassiveGrid\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\])$" "$tmp/$mod.txt"; then
    echo "Unexpected axiom report: $mod" >&2
    exit 1
  fi
  echo "PASS: $mod -t0, $n named theorem reports"
  if [[ "$mode" == --fresh || "$mod" == Quarter ]]; then
    (cd "$tmp" && limited "$root/bin/leanchecker" -v "$mod")
  fi
  prev=$mod
done
if [[ $mode == --fresh ]]; then
  (cd "$tmp" && limited "$root/bin/leanchecker" --fresh -v Quarter)
fi
echo "PASS: quarter boundary $mode"
