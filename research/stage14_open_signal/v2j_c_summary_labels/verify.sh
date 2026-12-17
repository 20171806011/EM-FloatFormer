#!/usr/bin/env bash
# Offline Lean 4.36.0 on Linux. Supply an installed toolchain bin/ as LEAN_BIN_DIR.
set -eo pipefail
cd "$(dirname "$0")"
ulimit -c 0
if [[ -n "$LEAN_BIN_DIR" ]]; then
  export PATH="$LEAN_BIN_DIR:$PATH"
fi
set -u
case "$#" in
  0) extra=() ;;
  1) [[ "$1" == --fresh ]] || exit 2; extra=(--fresh) ;;
  *) exit 2 ;;
esac
sha256sum -c SHA256SUMS
[[ "$(cat lean-toolchain)" == "leanprover/lean4:v4.36.0" ]]
[[ "$(grep -c '^theorem ' CacheColors.lean)" == 20 ]]
[[ "$(grep -c '^#print axioms ' CacheColors.lean)" == 20 ]]
[[ "$(grep '^import ' CacheColors.lean)" == "import Init" ]]
if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' CacheColors.lean
then
  echo "Unapproved proof shortcut or option" >&2
  exit 1
fi

cpu=$(awk '/^Cpus_allowed_list:/ {split($2,c,/[-,]/); print c[1]}' /proc/self/status)
[[ "$cpu" =~ ^[0-9]+$ ]]
limited() { prlimit --as=2999984128 -- taskset -c "$cpu" "$@"; }
limited python3 -I -B -S check.py
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=4096 MALLOC_ARENA_MAX=1
export MIMALLOC_ARENA_EAGER_COMMIT=0 MIMALLOC_RESERVE_OS_MEMORY=0
export MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ARENA_RESERVE=64M
unset LEAN_SYSROOT LEAN_PATH
root=$(limited lean --print-prefix)
export LEAN_SYSROOT="$root" PATH="$root/bin:$PATH"
version=$(limited "$root/bin/lean" --version)
echo "$version"
[[ "$version" == *"version 4.36.0,"* ]]
[[ "$version" == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
[[ -x "$root/bin/leanchecker" ]]
scratch=$(mktemp -d)
cleanup() {
  rm -f -- "$scratch/CacheColors.olean" "$scratch/recomputed.txt"
  rmdir -- "$scratch"
}
trap cleanup EXIT
export LEAN_PATH="$scratch"
limited "$root/bin/lean" -j1 -s4096 -M1536 -t0 -DwarningAsError=true \
    -o "$scratch/CacheColors.olean" CacheColors.lean > "$scratch/recomputed.txt"
cmp AXIOMS.txt "$scratch/recomputed.txt"
[[ "$(wc -l < "$scratch/recomputed.txt")" -eq 20 ]]
if grep -Ev "^'CacheColors\\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot\\.sound|Classical\\.choice)(, (propext|Quot\\.sound|Classical\\.choice))*\\])$" "$scratch/recomputed.txt"
then
  echo "Unexpected axiom report" >&2
  exit 1
fi
echo "PASS: -t0; 20 theorem reports match; allowed axioms only"
limited "$root/bin/leanchecker" "${extra[@]}" -v CacheColors
echo "PASS: official Lean checker replay"
