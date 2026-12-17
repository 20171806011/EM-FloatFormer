# Reproduction

These inputs are generated, so no recording, account or API key is required.
Recorded environment: Linux x86-64, GCC 14, Python 3.12, CPU-only.
Use the model from the official Qwen publisher, not a chat service.

```bash
git clone --depth 1 --branch b6113 https://github.com/ggml-org/llama.cpp
test "$(git -C llama.cpp rev-parse HEAD)" = a0552c8beef74e843bb085c8ef0c63f9ed7a2b27
cmake -S llama.cpp -B build -G Ninja -DGGML_NATIVE=OFF -DLLAMA_CURL=OFF -DCMAKE_BUILD_TYPE=Release
cmake --build build --target llama-server -j 8
curl -fL 'https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/resolve/9217f5db79a29953eb74d5343926648285ec7e67/qwen2.5-0.5b-instruct-q4_k_m.gguf' -o qwen.gguf
sha256sum -c preflight.sha256
bash reproduce.sh "$PWD/build/bin/llama-server" qwen.gguf measured
python3 audit.py pack measured.jsonl local-output.json > local-summary.json
python3 audit.py score outputs.json > rescored.json
diff -u results.json rescored.json
```

The SHA-256 of the model is checked by `reproduce.sh`. It runs the loopback
server and tears it down before exit. Change `PORT` if 18089 is busy. Replay
uses CPU-only execution, four concurrent requests and greedy generation.
Backend/library differences could change a greedy choice close to a tie.
Scoring the published output artifact does not require model weights.
