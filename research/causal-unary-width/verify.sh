#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
umask 077
mode=${1:---fresh}
[[ $# -le 1 && ( $mode == --fresh || $mode == --quick ) ]] || exit 2
here=$(cd "$(dirname "$0")" && pwd -P)
base=$(cd "${ROLLING_DIR:-$here/../causal-rolling-width}" && pwd -P) || {
  echo "Set ROLLING_DIR to the pinned causal-rolling-width directory." >&2
  exit 1
}
alphabet=$(cd "${ALPHABET_DIR:-$here/../causal-alphabet-compiler}" && pwd -P) || {
  echo "Set ALPHABET_DIR to the pinned causal-alphabet-compiler directory." >&2
  exit 1
}
autonomous=$(cd "${AUTONOMOUS_DIR:-$here/../causal-autonomous-compiler}" && pwd -P) || {
  echo "Set AUTONOMOUS_DIR to the pinned causal-autonomous-compiler directory." >&2
  exit 1
}
cd "$here"
sha256sum -c SHA256SUMS
sha256sum -c PREREG.sha256
(
  cd "$base"
  echo '7dab8538bd779f898a82daab0f6d996059f5410bff6391343286d8767d9d217c  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
(
  cd "$alphabet"
  echo 'f035924be61325f84ef552e7a00e48f27452c45ee67d07239b085eb512e02dfb  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
(
  cd "$autonomous"
  echo 'e50cab35876d7edd0afe7340a201702e63cb4d75218ef758bbfe07b696226483  SHA256SUMS' | sha256sum -c -
  sha256sum -c SHA256SUMS
)
cmp lean-toolchain "$autonomous/lean-toolchain"
[[ "$(cat lean-toolchain)" == 'leanprover/lean4:v4.36.0' ]]
cmp lean-toolchain "$base/lean-toolchain"
cmp lean-toolchain "$alphabet/lean-toolchain"
if [[ -n "${LEAN_BIN_DIR:-}" ]]; then export PATH="$LEAN_BIN_DIR:$PATH"; fi
old=(Pigeon:3 Register:9 Arithmetic:11 Source:15 Reach:5 Model:6 Star:6 Cube:6 Lower:10 Bank:15 Counting:11 Edges:10 Persistence:6 Result:3)
inherited=(Pack:6 Slots:5 Block:6 Swap:3 Compiler:5 Sandwich:7)
auto=(Toggle:8 RotorPhase:8 Automaton:7 PreludeKey:5 RowWrite:7 Invariant:5 Advance:4 Autonomous:5 NoClock:8 PhaseCell:5 ClockBoundary:5)
new=(Eventual:8 FirstReturn:7 OddPeriod:6 Relabel:12 Tour:7 ClosePrefix:5 Lasso:5 Realize:7 UnaryCost:10 BinaryWitness:5)
tmp=$(mktemp -d)
tmp=$(cd "$tmp" && pwd -P)
cleanup() {
  rm -f -- "$tmp/exact.json"
  for spec in "${old[@]}" "${inherited[@]}" "${auto[@]}" "${new[@]}"; do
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
check "$base" Rolling "${old[@]}"
check "$alphabet" Bridge "${inherited[@]}"
check "$autonomous" Rotor "${auto[@]}"
check "$here" OrbitU "${new[@]}"
if [[ $mode == --fresh ]]; then
  limited "$root/bin/leanchecker" --fresh -v BinaryWitness
fi
echo "PASS: exact unary one-write width $mode"
