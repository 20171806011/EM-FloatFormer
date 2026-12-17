#!/usr/bin/env bash
# Arguments: path of pinned model and llama-server; work outputs in current directory.
set -euo pipefail
model=$(realpath "$1"); server=$(realpath "$2")
printf '%s  %s\n' 74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db "$model" 51b81cb3721298c1bf00c5c809d6b28790e1c7467595ff2ddf3c22b2706f2118 "$server" | sha256sum -c -
port=${PORT:-18776}
"$server" -m "$model" -c 1024 -t 4 -tb 4 -np 1 --host 127.0.0.1 --port "$port" --no-warmup >server.log 2>&1 & pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
ok=0
for _ in $(seq 1 60); do kill -0 "$pid" || exit 1; if curl -fsS --noproxy '*' "http://127.0.0.1:$port/health" >/dev/null 2>&1 ; then ok=1;break;fi;sleep .5;done
test "$ok" = 1
LLAMA_URL="http://127.0.0.1:$port" python3 infer.py
