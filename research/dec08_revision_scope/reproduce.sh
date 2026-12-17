#!/usr/bin/env bash
set -euo pipefail
server="${1:?path to llama-server}"
model="${2:?path to pinned Qwen GGUF}"
prefix="${3:-trial}"
port="${PORT:-18117}"
model_sha=74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db
printf '%s  %s\n' "$model_sha" "$model" | sha256sum -c
"$server" -m "$model" --host 127.0.0.1 --port "$port" -t 6 -tb 6 -c 4096 -np "${NP:-4}" -ngl 0 >"$prefix.server.log" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true' EXIT
ready=false
for _ in {1..100}; do
    if curl -fsS "http://127.0.0.1:$port/health" >/dev/null 2>&1; then ready=true; break; fi
    if ! kill -0 "$pid" 2>/dev/null; then tail -30 "$prefix.server.log"; exit 1; fi
    sleep .2
done
"$ready"
python3 run.py "http://127.0.0.1:$port" "$prefix.json" "${@:4}" > "$prefix.summary.json"
cat "$prefix.summary.json"
