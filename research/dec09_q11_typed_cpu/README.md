# Q11 typed CPU pilot: two output fields, no consistent physical answer

The same synthetic matched coordinate fixture was shown to one frozen **Qwen2.5-0.5B-Instruct Q4_K_M** via a typed text adapter. All **8/8** intact replies were literally `S1:HI ANS:NO`: the two expected fields were present but disagreed. This is a **protocol-consistency failure**, not eight identified numerical mistakes. It leaves **zero scorable physical answers or directional pairs** under the locked rule. On this interface the test fails before it can establish task-aligned evidence use.

This is **not** the published Stage 10 Qwen3.5-4B dynamic-gate host or its carrier, a new RF recording, or a held-out-device test. The inputs describe one toy synthetic family from the [pinned eight-row Stage 10 codec fixture](https://github.com/20171806011/EM-FloatFormer/tree/4de215cb4fa461aedec3ce6b8e84b3edea78d9f0/research/dec09_q11_stage10_archive). The adapter prints all 16 complex window coefficients, the public status fields, and a fixed P1 rule. It does not compute the deciding magnitude, give the answer, or expose row IDs to the host. Using typed text rather than tensor injection is a change of interface; intact prompts used 521–524 tokens here, not Stage 10's native prompt budget. The fixture has equal old/safe *physical* bytes by design, so even a perfect host response here would not demonstrate choosing the old rather than the safe window.

## Locked procedure

- [Local GGUF model](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67), full SHA-256 `74a4da8c9fdbcd15bd1f6d01d621410d31c6fc00986f5eb687824e7b93d7a9db`; [llama.cpp b6113](https://github.com/ggml-org/llama.cpp/releases/tag/b6113), binary and library digests pinned in lock.json. Existing local files only; no downloads, paid inference or GPU. The local runtime reported 0/25 layers offloaded to GPU.
- At **04:14:16 UTC** the fixture, controls, decoding parameters and scoring code were locked (lock SHA-256 `036bf03fcbdc6fab129a84b76a885a97fdd4be70a33d2e43a1b36b3555bb8868`); first request batch started **04:14:26 UTC**. This is a local pretreatment lock, not external preregistration.
- One isolated chat request per row, 18 total: 8 intact, 8 with both coordinates replaced by MISSING (two distinct status-only messages), and 2 format controls that directly supply the qualitative outcome. Greedy, temperature zero, seed 19011, 24-token generation cap, prompt cache disabled, four CPU threads, loopback only. All calls ended normally with stop, not truncation. No reprompt, output repair, selection among renderings, alternate scoring, or external paired decoding.

## What the locked scorer saw

| Condition | n | Malformed / missing field | Two fields disagree | Consistent but wrong physical label | Exact |
|---|---:|---:|---:|---:|---:|
| Typed intact host | 8 | 0 | **8** | None scorable | 0 |
| Status-only host | 8 | **8** | 0 | No physical answer supplied | — |
| Provided-outcome format check | 2 | **2** | 0 | Not a physical question | 0 |
| Direct signed-byte rule oracle | 8 | 0 | 0 | 0 | **8** |
| Deterministic status proxy | 8 | 0 | 0 | 4 | **4** |

The status-only outputs were all just `S1:LO`, with no ANS. The provided-outcome controls each echoed the supplied bare `HI` or `LO`, ignoring the required pair; this confirms that format failure also occurs without a physical calculation. Counting either lone field as an answer would be a different unregistered evaluation. The exact integer oracle flips 0→1 on all four physical pairs, and never on nuisance or status pairs. The proxy changes 0→1 on all four status pairs and on none of the physical pairs. The host had no scoreable pairs of any kind; its raw literal string was also invariant across all intact factors.

The result distinguishes **absence of a usable, internally consistent emitted answer** from **an isolated physical-computation error**. It does not locate the failure inside the host or rule out physically relevant information in internal activations or another output interface. It is also not a pass on the status negative controls merely because malformed outputs were invariant. A useful next rung is to separately validate a task-appropriate emission protocol on a fresh fixture before drawing a numeric-readout conclusion; changing the grammar after seeing these outputs would be a new experiment.

## Reproduction

Archive-only, from this directory:

    sha256sum -c SHA256SUMS
    python3 -B audit.py run1/raw.jsonl | cmp - summary.json

To replay, provide an existing local model and CPU b6113 binary/library directory matching lock.json. No network fetch is required or performed:

    python3 -B run.py --model /path/to/model.gguf --runtime /path/to/llama/bin --out run_replay --port 18111
    python3 -B audit.py run_replay/raw.jsonl | cmp - summary.json

The run refuses changed model, runtime or locked prompt/scoring hashes and refuses an existing output directory. The archived raw outputs have SHA-256 `bf1a240dd52dd5fa242b95d6f6f390a288eb8e7cfd5d901a4869be60f7af0752`. This study is an executed audit on a frozen model, with no new Lean theorem.
