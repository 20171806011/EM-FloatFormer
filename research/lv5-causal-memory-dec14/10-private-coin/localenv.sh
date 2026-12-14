root="$(cd .. && pwd)"
export LEAN_BIN="$root/m2-tools/lean-4.36.0-linux/bin"
export PATH="$LEAN_BIN:$PATH"
lib="$root/m2-tools/mathlib4/.lake"
export LEAN_PATH="$(printf '%s:' "$lib"/packages/*/.lake/build/lib/lean)$lib/build/lib/lean:$PWD/build"
export LEAN_NUM_THREADS=2
export MATHLIB_ROOT="$root/m2-tools/mathlib4"
