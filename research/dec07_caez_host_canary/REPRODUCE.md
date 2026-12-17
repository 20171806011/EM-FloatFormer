# Reproduce the canary without republishing CAEZ data

1. Download the archive ranges from the official ETH source using the fetch script in the [pinned timing replay](https://github.com/20171806011/EM-FloatFormer/tree/afe3f7acc9944d569f23ffb7be0b96f757833d2c/research/dec07_timing_replay). The decoder pins range lengths, ETags and hashes and does not execute pickle globals.
2. Use Python 3.12 with NumPy 2.3.5 on a local machine. Generate the small **private** fixture in a local temporary directory. Use only aggregate results outside that directory.
3. Fetch the two pinned models and use the published Ubuntu x64 CPU [llama.cpp b6113](https://github.com/ggml-org/llama.cpp/releases/tag/b6113) binary. The archive SHA-256 is 89fb505b9c8fc3e99e41ece50eeec651ec0ebc57b4e8e269373615405540029e (llama-b6113-bin-ubuntu-x64.zip). The server version used is b6113, commit a0552c8b.

```bash
python export.py /path/to/local/caez-timing-replay-ranges > /tmp/model-gain-fixture.private.json
bash fetch_models.sh /path/to/local/models
bash run.sh /path/to/llama-server /path/to/local/models/smollm.gguf /tmp/model-gain-fixture.private.json > /tmp/smol-gain.json
bash run.sh /path/to/llama-server /path/to/local/models/qwen.gguf /tmp/model-gain-fixture.private.json > /tmp/qwen-gain.json
cmp smol.json /tmp/smol-gain.json
cmp qwen.json /tmp/qwen-gain.json
lean --trust=0 -DwarningAsError=true Comparison.lean | cmp - lean.log
```

Models: [QuantFactory SmolLM2-135M-Instruct Q4_K_M](https://huggingface.co/QuantFactory/SmolLM2-135M-Instruct-GGUF/tree/476854d) and [official Qwen2.5-0.5B-Instruct GGUF Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67). Both are frozen; no adaptation, GPU, temperature search, or remote inference. The server hardware and quantization libraries can affect last-digit logit values; the code's decisions always come from the two observed label-token log probabilities. It stops rather than imputing missing token data.

Source: ETH Zurich IIP Group [CAEZ-WIFI-OFFICE-2WEEKS](https://iip.ethz.ch/datasets/caez.html#caez-wifi-office-2weeks), under [the CAEZ license](https://iip.ethz.ch/datasets/caez/caez-dataset-license.html). Cite Frederik Zumegen and Christoph Studer, *A Software-Defined and Distributed Wi-Fi Channel-State Information Acquisition Testbed*, Asilomar 2024. The code preserves only summary statistics and public range identity information. It does not republish real prompts, coordinates, samples, or whole data bytes.
