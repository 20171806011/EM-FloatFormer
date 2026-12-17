#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -c 0
mode=${1:---fresh}
[[ $# -le 1 && ( $mode == --quick || $mode == --fresh ) ]] || exit 2
if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256
[[ "$(cat lean-toolchain)" == 'leanprover/lean4:v4.36.0' ]]
if grep -En '\<(sorry|admit|axiom|unsafe|native_decide|extern|run_tac|set_option)\>' *.lean; then
  echo "Unapproved proof shortcut or option" >&2
  exit 1
fi
tmp=$(mktemp -d)
cleanup() {
  rm -f -- "$tmp/exact.json" "$tmp"/{Pigeon,Register,Arithmetic,Source,Reach,Model,Star,Cube,Lower,Bank,Counting,Edges,Persistence,Result}.{olean,txt}
  rmdir -- "$tmp"
}
trap cleanup EXIT
nice -n 19 prlimit --as=134217728 -- python3 -I -B exact.py > "$tmp/exact.json"
cmp "$tmp/exact.json" exact.json
echo "PASS: exact.json reproduced"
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
prev=Init
for spec in Pigeon:3 Register:9 Arithmetic:11 Source:15 Reach:5 Model:6 Star:6 Cube:6 Lower:10 Bank:15 Counting:11 Edges:10 Persistence:6 Result:3; do
  mod=${spec%:*}
  n=${spec#*:}
  [[ "$(grep '^import ' "$mod.lean")" == "import $prev" ]]
  [[ "$(grep -c '^theorem ' "$mod.lean")" == "$n" ]]
  cmp <(awk '/^theorem / {print $2}' "$mod.lean") <(grep '^#print axioms Rolling[.]' "$mod.lean" | awk -F. '{print $NF}')
  limited "$root/bin/lean" -j1 -s4096 -M1100 -t0 -DwarningAsError=true -o "$tmp/$mod.olean" "$mod.lean" > "$tmp/$mod.txt"
  cmp "AXIOMS_$mod.txt" "$tmp/$mod.txt"
  [[ "$(wc -l < "$tmp/$mod.txt")" -eq "$n" ]]
  if grep -Ev "^'Rolling\\.[A-Za-z_.0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot\\.sound|Classical\\.choice)(, (propext|Quot\\.sound|Classical\\.choice))*\\])$" "$tmp/$mod.txt"; then
    echo "Unexpected axiom report: $mod" >&2
    exit 1
  fi
  echo "PASS: $mod -t0, $n named theorem reports match"
  limited "$root/bin/leanchecker" -v "$mod"
  prev=$mod
done
if [[ $mode == --fresh ]]; then
  limited "$root/bin/leanchecker" --fresh -v Result
fi
echo "PASS: rolling one-flip widths $mode"
