#!/usr/bin/env bash
set -euo pipefail
# Args: llama-server executable, downloaded GGUF, directory emitted by Export.py.
cd "$(dirname "$0")"
bin="$(realpath "$1")"
model="$(realpath "$2")"
fixture="$(realpath "$3")"
port="${PORT:-18362}"
export LD_LIBRARY_PATH="$(dirname "$bin")${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
log=$(mktemp)
"$bin" -m "$model" --host 127.0.0.1 --port "$port" -c 4096 -np 4 -t 4 -tb 4 -ngl 0 > "$log" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; rm -f "$log"' EXIT
for _ in $(seq 1 60); do
  if curl -fsS "http://127.0.0.1:$port/health" >/dev/null 2>&1; then break; fi
  if ! kill -0 "$pid" 2>/dev/null; then cat "$log" >&2; exit 1; fi
  sleep .25
done
python3 pilot.py "$fixture" "http://127.0.0.1:$port"
