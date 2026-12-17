#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=${1:-"$PWD/.inference"}
mkdir -p "$work"; cd "$work"
[[ -f model.gguf ]] || curl --retry 3 -fLsS -o model.gguf https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/resolve/9217f5db79a29953eb74d5343926648285ec7e67/qwen2.5-0.5b-instruct-q4_k_m.gguf
[[ -f llama.zip ]] || curl --retry 3 -fLsS -o llama.zip https://github.com/ggml-org/llama.cpp/releases/download/b6113/llama-b6113-bin-ubuntu-x64.zip
printf '%s  %s\n' 74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db model.gguf 89fb505b9c8fc3e99e41ece50eeec651ec0ebc57b4e8e269373615405540029e llama.zip | sha256sum -c -
[[ -x runtime/build/bin/llama-server ]] || unzip -q llama.zip -d runtime
printf '%s  %s\n' 51b81cb3721298c1bf00c5c809d6b28790e1c7467595ff2ddf3c22b2706f2118 runtime/build/bin/llama-server | sha256sum -c -
port=${PORT:-18750}
runtime/build/bin/llama-server -m model.gguf -c 1024 -t 4 -tb 4 -np 1 --host 127.0.0.1 --port "$port" --no-warmup >server.log 2>&1 & pid=$!
trap 'kill "$pid" 2>/dev/null || :' EXIT
for _ in $(seq 1 60); do curl -fsS --noproxy '*' "http://127.0.0.1:$port/health" >/dev/null 2>&1 && break; sleep 0.5; done
LLAMA_URL="http://127.0.0.1:$port" no_proxy=127.0.0.1 OUT="${OUT:-run}" python3 "$src/run.py"
LLAMA_URL="http://127.0.0.1:$port" no_proxy=127.0.0.1 OUT="${OUT:-run}" python3 "$src/generative.py"
python3 "$src/audit.py" "${OUT:-run}" > "${OUT:-run}/audit.json"
