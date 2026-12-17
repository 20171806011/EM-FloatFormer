#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bin="$(realpath "$1")"
file="$(realpath "$2")"
fixture="$(realpath "$3")"
port="${PORT:-18363}"
export LD_LIBRARY_PATH="$(dirname "$bin")${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
tmp=$(mktemp)
"$bin" -m "$file" --host 127.0.0.1 --port "$port" -c 4096 -np 1 -t 4 -tb 4 -ngl 0 > "$tmp" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; rm -f "$tmp"' EXIT
for _ in $(seq 1 60); do
  if curl -fsS "http://127.0.0.1:$port/health" >/dev/null 2>&1; then break; fi
  if ! kill -0 "$pid" 2>/dev/null; then cat "$tmp" >&2; exit 1; fi
  sleep .25
done
python3 odds.py "$fixture" "http://127.0.0.1:$port"
