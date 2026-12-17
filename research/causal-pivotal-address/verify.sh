#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
umask 077
mode=${1:---fresh}
[[ $# -le 1 && ( $mode == --fresh || $mode == --quick ) ]] || exit 2
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$here"
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256
[[ "$(cat lean-toolchain)" == 'leanprover/lean4:v4.36.0' ]]
if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
new=(PivotSums:10 PivotLists:5 PivotHigh:5 PivotLow:5 PivotGame:3 PivotCount:5 PivotLower:5 PivotUpper:7 PivotThreshold:3 PivotExactCode:5 PivotExact:6 PivotMajority:5 PivotParity:9 PivotConjugacy:3 PivotTangent:4 PivotMoment:5 PivotControl:6)
tmp=$(mktemp -d)
tmp=$(cd "$tmp" && pwd -P)
cleanup() {
  rm -f -- "$tmp/exact.json"
  for spec in "${new[@]}"; do
    mod=${spec%:*}
    rm -f -- "$tmp/$mod.olean" "$tmp/$mod.lean" "$tmp/$mod.txt"
  done
  rmdir -- "$tmp"
}
trap cleanup EXIT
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
cd "$tmp"
prev=Init
check() {
  local src=$1 ns=$2 spec mod n
  shift 2
  for spec in "$@"; do
    mod=${spec%:*}
    n=${spec#*:}
    # No input object code or checkout-local tooling is loaded.
    cp -- "$src/$mod.lean" "$mod.lean"
    grep -E "  $mod[.]lean$" "$src/SHA256SUMS" | sha256sum -c -
    if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' "$mod.lean"; then
      echo "Unapproved proof shortcut or option" >&2
      exit 1
    fi
    [[ "$(grep '^import ' "$mod.lean")" == "import $prev" ]]
    [[ "$(grep -c '^theorem ' "$mod.lean")" == "$n" ]]
    cmp <(awk '/^theorem / {print $2}' "$mod.lean") <(grep "^#print axioms $ns[.]" "$mod.lean" | awk -F. '{print $NF}')
    limited "$root/bin/lean" -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt"
    cmp "$src/AXIOMS_$mod.txt" "$tmp/$mod.txt"
    [[ "$(wc -l < "$tmp/$mod.txt")" -eq "$n" ]]
    if grep -Ev "^'$ns\\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot\\.sound|Classical\\.choice)(, (propext|Quot\\.sound|Classical\\.choice))*\\])$" "$tmp/$mod.txt"; then
      echo "Unexpected axiom report: $mod" >&2
      exit 1
    fi
    echo "PASS: $mod -t0, $n named theorem reports match"
    limited "$root/bin/leanchecker" -v "$mod"
    prev=$mod
  done
}
check "$here" Pivotal "${new[@]}"
if [[ $mode == --fresh ]]; then
  limited "$root/bin/leanchecker" --fresh -v PivotControl
fi
echo "PASS: pivotal address $mode"
