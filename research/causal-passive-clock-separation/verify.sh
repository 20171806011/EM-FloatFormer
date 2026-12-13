#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
mode=${1:---quick}
[[ $# -le 1 && ( $mode == --quick || $mode == --fresh ) ]] || exit 2
if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256 POSITIVE_PREREG.sha256
[[ "$(cat lean-toolchain)" == 'leanprover/lean4:v4.36.0' ]]
[[ "$(grep '^import ' P4.lean)" == 'import Init' ]]
[[ "$(grep '^import ' P4Source.lean)" == 'import P4' ]]
if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' P4.lean P4Source.lean; then
  echo "Unapproved proof shortcut or option" >&2
  exit 1
fi
tmp=$(mktemp -d)
cleanup() {
  rm -f -- "$tmp"/{cpu.json,positive.json,P4.olean,P4Source.olean,P4.txt,P4Source.txt}
  rmdir -- "$tmp"
}
trap cleanup EXIT
for spec in exact:cpu positive:positive; do
  out="${spec#*:}.json"
  nice -n 19 prlimit --as=134217728 -- python3 -I -B "${spec%:*}.py" > "$tmp/$out"
  cmp "$tmp/$out" "$out"
  echo "PASS: $out reproduced"
done
cpu=$(awk '/^Cpus_allowed_list:/ {split($2,c,/[-,]/); print c[1]}' /proc/self/status)
[[ "$cpu" =~ ^[0-9]+$ ]]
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
for spec in P4:42 P4Source:20; do
  mod=${spec%:*}
  n=${spec#*:}
  [[ "$(grep -c '^theorem ' "$mod.lean")" == "$n" ]]
  cmp <(awk '/^theorem / {print "#print axioms P4."$2}' "$mod.lean") <(grep '^#print axioms ' "$mod.lean")
  limited "$root/bin/lean" -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt"
  cmp "AXIOMS_$mod.txt" "$tmp/$mod.txt"
  [[ "$(wc -l < "$tmp/$mod.txt")" -eq "$n" ]]
  if grep -Ev "^'P4\\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot\\.sound|Classical\\.choice)(, (propext|Quot\\.sound|Classical\\.choice))*\\])$" "$tmp/$mod.txt"; then
    echo "Unexpected axiom report: $mod" >&2
    exit 1
  fi
  echo "PASS: $mod -t0, $n named theorem reports match"
  limited "$root/bin/leanchecker" -v "$mod"
done
if [[ $mode == --fresh ]]; then
  limited "$root/bin/leanchecker" --fresh -v P4Source
fi
echo "PASS: P4 & P4+ $mode"
