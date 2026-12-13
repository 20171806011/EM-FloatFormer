#!/usr/bin/env bash
set -eo pipefail
cd "$(dirname "$0")"
ulimit -c 0
if [[ -n "$LEAN_BIN_DIR" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
set -u
case "$#" in
  0) mode=--fresh ;;
  1) mode="$1"; [[ "$mode" == --fresh || "$mode" == --quick ]] || exit 2 ;;
  *) exit 2 ;;
esac
sha256sum -c SHA256SUMS
[[ "$(cat lean-toolchain)" == "leanprover/lean4:v4.36.0" ]]
[[ "$(grep '^import ' ForkCert.lean)" == "import Init" ]]
[[ "$(grep '^import ' ForkRank.lean)" == "import ForkCert" ]]
if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' ForkCert.lean ForkRank.lean
then
  echo "Unapproved proof shortcut or option" >&2
  exit 1
fi
cpu=$(awk '/^Cpus_allowed_list:/ {split($2,c,/[-,]/); print c[1]}' /proc/self/status)
[[ "$cpu" =~ ^[0-9]+$ ]]
limited() { prlimit --as=2999984128 -- taskset -c "$cpu" "$@"; }
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=4096 MALLOC_ARENA_MAX=1
export MIMALLOC_ARENA_EAGER_COMMIT=0 MIMALLOC_RESERVE_OS_MEMORY=0
export MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ARENA_RESERVE=64M
unset LEAN_SYSROOT LEAN_PATH
root=$(limited lean --print-prefix)
export LEAN_SYSROOT="$root" PATH="$root/bin:$PATH"
version=$(limited "$root/bin/lean" --version)
[[ "$version" == *"version 4.36.0,"* ]]
[[ "$version" == *"commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,"* ]]
[[ -x "$root/bin/leanchecker" ]]
scratch=$(mktemp -d)
cleanup() {
  rm -f -- "$scratch/ForkCert.olean" "$scratch/ForkRank.olean" \
    "$scratch/ForkCert.txt" "$scratch/ForkRank.txt"
  rmdir -- "$scratch"
}
trap cleanup EXIT
export LEAN_PATH="$scratch"

check_module() {
  local module="$1" num="$2"
  [[ "$(grep -c '^theorem ' "$module.lean")" == "$num" ]]
  [[ "$(grep -c '^#print axioms ' "$module.lean")" == "$num" ]]
  limited "$root/bin/lean" -j1 -s4096 -M1536 -t0 -DwarningAsError=true \
      -o "$scratch/$module.olean" "$module.lean" > "$scratch/$module.txt"
  cmp "AXIOMS_$module.txt" "$scratch/$module.txt"
  [[ "$(wc -l < "$scratch/$module.txt")" -eq "$num" ]]
  if grep -Ev "^'$module\\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot\\.sound|Classical\\.choice)(, (propext|Quot\\.sound|Classical\\.choice))*\\])$" "$scratch/$module.txt"
  then
    echo "Unexpected axiom report for $module" >&2
    exit 1
  fi
  echo "PASS: $module -t0; $num named theorem reports match; allowed axioms only"
}

echo "$version"
check_module ForkCert 24
check_module ForkRank 30
if [[ "$mode" == --fresh ]]; then
  limited "$root/bin/leanchecker" --fresh -v ForkRank
else
  limited "$root/bin/leanchecker" -v ForkCert ForkRank
fi
echo "PASS: official Lean checker replay $mode"
