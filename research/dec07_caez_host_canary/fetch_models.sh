#!/usr/bin/env bash
set -euo pipefail
dest="${1:?directory for local model files}"
mkdir -p "$dest"
curl -fsSL --max-time 120 --max-filesize 120000000 'https://huggingface.co/QuantFactory/SmolLM2-135M-Instruct-GGUF/resolve/476854d/SmolLM2-135M-Instruct.Q4_K_M.gguf?download=true' -o "$dest/smollm.gguf"
curl -fsSL --max-time 150 --max-filesize 550000000 'https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/resolve/9217f5db79a29953eb74d5343926648285ec7e67/qwen2.5-0.5b-instruct-q4_k_m.gguf' -o "$dest/qwen.gguf"
(cd "$dest"; sha256sum -c -) <<'SHAS'
8030f04528538d47bda434f6f0bdf3952c40a58123e4d5e755332f23731a8684  smollm.gguf
74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db  qwen.gguf
SHAS
