# Q11 single-label follow-up: emission is valid; physical direction still does not move

A prospectively locked follow-up removed the redundant output fields from the [previous two-field typed CPU pilot](https://github.com/20171806011/EM-FloatFormer/tree/48a4a1d31fa8cef81802afb1f38cd07bc6a6afb9/research/dec09_q11_typed_cpu). On the same eight complete inputs, all new replies were valid bare **HI**, yielding **4/8** correct but **0/4** correct physical-direction flips. The supplied-answer control was **2/2 grammatical, 1/2 correct**: a supplied HI elicited LO. Thus syntax is no longer the blocking issue in this arm, yet correct label behavior is not reliable even when the physical calculation is removed. There is no basis to attribute failure specifically to waveform evidence extraction or internal numerical representation.

## Lock and scope

One new experiment, not a repair or rescore of the original replies (which remain `S1:HI ANS:NO` in all eight intact cases). The eight main **user** messages are identical byte-for-byte, as are the independent target labels. Only the system's output instruction changes from two fields to the single uppercase word HI or LO; the two supplied-answer controls request the same new contract. No computed amplitude, outcome hint, worked example, bias or output constraint was added to the intact cases. No status-only arm or alternative prompts were tried here; the factorial intact rows already include crossed status bundles.

The experiment was locally locked at **04:16:21 UTC**, SHA-256 `e141bb9b4467227cc89c9384089b23de74b52daa284bd24cced369f887537a40`; the request batch started at **04:16:29 UTC**. The old lock, old and new messages, scorer, runner, truth, local model and runtime file digests are sealed. Used the same pre-existing [Qwen2.5-0.5B-Instruct Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67) on CPU llama.cpp b6113, four threads, greedy, cache disabled, one isolated call per row, no downloads, GPU or paid endpoint. All ten replies ended naturally, not at the token cap. Surrounding whitespace is the only normalization; no defaulting invalid strings to LO.

## Exact raw outcomes and matched counts

| Arm | Total | Valid HI/LO | Correct among valid | Raw text |
|---|---:|---:|---:|---|
| Intact typed inputs | 8 | 8 | 4 | `HI` ×8 |
| Supplied LO | 1 | 1 | 1 | `LO` |
| Supplied HI | 1 | 1 | 0 | `LO` |

| Matched change (4 pairs each) | Frozen CPU host | Independent integer oracle | Deterministic status proxy |
|---|---|---|---|
| Target amplitude low → high | 4 HI→HI | **4 LO→HI** | 2 LO→LO, 2 HI→HI |
| Nuisance amplitude low → high | 4 HI→HI | 2 LO→LO, 2 HI→HI | 2 LO→LO, 2 HI→HI |
| Fallback → accepted scalar status bundle | 4 HI→HI | 2 LO→LO, 2 HI→HI | 4 LO→HI |

There are no unscorable pairs in this arm. The integer oracle is 8/8 correct and the status proxy is 4/8; the latter gets half for a different reason than the host. No nuisance or status effects are observed, but constant HI also needs neither coordinate, status nor calculation; invariance alone is not evidence of correct use. The small supplied-answer control does not support a clean causal subtraction of “format errors” from “physical errors.”

This closes prompt tuning for this frozen small-host/text route. A new diagnostic should use a separately authorized host/interface with a documented typed response contract and a predeclared, balanced supplied-answer gate that verifies **both** label validity and its semantics before physical evaluation. An enum or tool return can guarantee syntax, not correct label binding. To claim native Stage 10 behavior, it would also need the actual frozen carrier/interface and matched physical cases in its supported modes. The present pilot uses one synthetic coordinate family, a typed text projection, byte-identical old/safe windows, and one frozen host; it does not test window selection, RF generalization or other models.

## Reproduce without tuning

    sha256sum -c SHA256SUMS
    python3 -B audit.py run1/raw.jsonl | cmp - summary.json

A replay, if independently desired, requires already-present matching local assets and makes only loopback requests:

    python3 -B run.py --model /path/to/model.gguf --runtime /path/to/llama/bin --out run_replay --port 18112
    python3 -B audit.py run_replay/raw.jsonl | cmp - summary.json

Raw outputs SHA-256 `b886db99dcf8d97cf7d58d1bf9de52aff05ba405e7a06df8e135e4a10d09cd36`. This empirical arm has no new Lean claim.
