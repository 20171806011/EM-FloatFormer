#!/usr/bin/env bash
set -euo pipefail
server="${1:?llama-server b6113}"
model="${2:?pinned Qwen GGUF}"
data="${3:?pinned parent results.json}"
tag="${4:-trial}"
port="${PORT:-18089}"
printf '%s  %s\n' 74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db "$model" | sha256sum -c
"$server" -m "$model" --host 127.0.0.1 --port "$port" -t 4 -tb 4 -c 4096 -np 1 -ngl 0 >"$tag.server.log" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true' EXIT
ready=false
for _ in {1..90}; do
  if curl -fsS "http://127.0.0.1:$port/health" >/dev/null 2>&1; then ready=true; break; fi
  if ! kill -0 "$pid" 2>/dev/null; then tail -30 "$tag.server.log"; exit 1; fi
  sleep .2
done
"$ready"
python host.py "http://127.0.0.1:$port" "$data" "$tag.tokens.json" "${5:-full}" > "$tag.json"
cat "$tag.json"
