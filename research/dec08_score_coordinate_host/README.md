# The host sees a score difference, but will not reliably compare signed scores

A frozen Qwen2.5-0.5B host answered **A on all 480 prompts**, whether
the radio-derived scores were present, absent, or swapped. But its
first-token probabilities changed with the numbers: a two-pass
swap-based reader recovered the larger score in **56/60** pairs
in the original format. Subtracting 40 dB from both scores preserves
every correct answer, yet the same reader dropped to **13/60**.
For the 36 pairs that became two negative numbers, it chose the
larger **absolute** value every time, thus the lower signed score.

| Evidence presented to host | Greedy, both orientations | Two-pass swap score |
|---|---:|---:|
| Original dB decimals | 60/120 | 56/60 |
| Integer millidecibels | 60/120 | 50/60 |
| Both numbers minus 40 dB | 60/120 | 13/60 |
| Both scores erased | 60/120 | All 60 ties (30/60 half-credit) |

This outcome separates three things: whether the model is
numerically sensitive at all, whether it emits the correct label,
and whether it respects the fact that a shared change of reference
does not change the ranking. A good result on one does not imply a
good result on the others. For production, run the signed comparison
outside the language host; use the host to express and cite the
result. This experiment is not evidence that the host has read raw
RF, identified meteors, or learned calibrated confidence.

## Protocol

- Use all 60 non-tied pairs from the
  [pinned BRAMS timing pilot](https://github.com/20171806011/EM-FloatFormer/blob/91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing/results.json),
  one selected optical-window score compared with each of its six
  same-file offsets for ten events. Use only the two strongest-station
  scalar scores; neither the event name nor the optical/sham identity
  is exposed. The target is the deterministic larger recorded score
  in the serialized three-decimal values, not the optical identity.
  There are ten event groups, not 60 independent recordings.
- Compare both A/B input orders. Let L be the raw first-token log odds
  of A over B. Score the sign of L in the original order minus L in the
  reversed order; this needs two calls per decision and removes any
  additive constant bias. Both label tokens were in the top 40 in
  every call; no grammar or logit bias was applied. Subtracting the
  single erased prompt's log-odds bias instead gives only 60/120 in
  every format. The sign-stratified breakdown and erase-centering
  are secondary diagnostics.
- Option-label bias is known
  ([Zheng et al., ICLR 2024](https://proceedings.iclr.cc/paper_files/paper/2024/hash/54dd9e0cff6d9214e20d97eb2a3bae49-Abstract-Conference.html)).
  This extends the project's earlier
  [score-level probe](https://github.com/20171806011/EM-FloatFormer/blob/d0866809b41c9c4e514938ca0512b28f8cb3cc3b/research/dec06_host_logodds/README.md)
  to an explicit invariant numeric re-expression. It is a one-prompt,
  one-checkpoint behavior result; the absolute-value pattern does not
  establish the internal algorithm, nor a result for a 4B host.

## Reproduce

CPU-only llama.cpp b6113, commit a0552c8beef74e843bb085c8ef0c63f9ed7a2b27.
Use the official
[Qwen2.5-0.5B-Instruct Q4_K_M GGUF](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67).
The script verifies the GGUF SHA-256. Download the pinned pilot JSON
linked above as `parent.json`; its digest is checked by the parser.

```sh
bash reproduce.sh /path/to/llama-server qwen.gguf parent.json rerun
python host.py score token_scores.json > rescored.json
cmp results.json rescored.json
python diagnostics.py parent.json token_scores.json > rechecked.json
cmp diagnostics.json rechecked.json
bash reproduce.sh /path/to/llama-server qwen.gguf parent.json subset subset
python audit.py parent.json token_scores.json subset.tokens.json
```

One full model pass over 480 prompts and a second 32-prompt subset
were run; all repeated subset label strings and logged odds matched
exactly to recorded precision. Offline rescoring is deterministic.
No new theorem, Lean proof, full-precision comparison, or energy
measurement is claimed.
