# Fresh CPU test: can a frozen host read a local revision when the correct fact is already present?

**Not reliably in one pass on this controlled two-record interface.** A frozen [Qwen2.5-0.5B-Instruct Q4_K_M](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct-GGUF/tree/9217f5db79a29953eb74d5343926648285ec7e67) was shown two fictional records, Lark and Moss. Each initially carries A or B. The instruction replaces the value of exactly one key with A or B; a replacement can leave its value unchanged. Both current keys are queried separately. These are **newly generated prompts and fresh model evaluations**, not the 85 archived radio-derived episodes; no radio measurements enter this study.

**Design.** Exhaust the 4 initial states × 2 replacement keys × 2 replacement values: 16 logical cases, eight final pairs unequal, eight actual changes. Three arms hold the instruction, key names, answer alphabet and query template fixed. *History* gives old records plus replacement; the host must apply it. *Snapshot* supplies an externally computed, updated two-key dictionary. *Routed* supplies just the externally selected correct dictionary entry. This is a controlled ablation of work done outside the host; a deterministic parser can solve the task exactly in all arms. The displays change with the external computation, so do not infer an architecture-level cause from their difference.

| Input | Distinct prompts | Both right: one call per field | Both right: paired swap | Final labels unequal, one call → paired |
|---|---:|---:|---:|---:|
| History | 32 | 4/16 | 8/16 | 0/8 → 2/8 |
| Updated two-key snapshot | 8 | 0/16 | 16/16 | 0/8 → 8/8 |
| Routed single fact | 4 | 4/16 | 16/16 | 0/8 → 8/8 |

**One call.** All arms got 16/32 individual fields right. On both history and routed input the host always preferred A. The scoring protocol compares first-token log probabilities for the two bare labels under equal positive bias; does not sample a prediction. As a separately specified secondary check, ordinary unconstrained greedy chat (12-token cap) returned a literal A or B on all 44 distinct prompts, matching the preferred label on every prompt. In particular the result is not an artifact of discarding a correct verbal explanation. For “Current records: Moss: B” followed by “What is the current label of Moss?”, the single-fact greedy reply was A.

**Paired swap is an external readout, not native success.** After the primary analysis, apply the [previously published swap rule](https://github.com/20171806011/EM-FloatFormer/blob/9f1dab850107f4fcba801a519b94f100517f0332/research/dec08_host_binding_relation/README.md): compare the A-minus-B log odds for the original prompt against the same odds when every displayed data label is swapped, preserving record names and the instruction. The sign of the difference predicts the original label, with no ties here. This is two invocations per field, four per two-key episode before reuse, and needs the ability to rewrite the data labels. It uses **no oracle “same/different” bit**, fitted weights or test-time truth. All globally swapped cases were already present by design. This post-hoc diagnostic separates a strong letter preference from signal remaining in the scores on this interface. The original history remains imperfect even after the swap: the edited key is correct in 14/16, the untouched key in 10/16.

**Scope.** Enumerated cases are not independent recordings. The 16/16 control scores correspond to eight distinct dual-key prompts and only four distinct single-key prompts. No robustness across alternate field names, prompt phrasings, hosts, arbitrary histories, numerical calculation or physical data follows. This is empirical, with no new mathematical result or Lean claim.

## Reproduce
Use an x86-64 Linux host, python3 (standard library), bash, curl, sha256sum and unzip. No GPU or paid endpoint. From this directory, choose an empty **outside-repository scratch directory** (download ~505 MB). Server binds to loopback.
```sh
bash reproduce.sh /tmp/emff-host-replay
diff -u summary.json /tmp/emff-host-replay/run/summary.json
diff -u audit.json /tmp/emff-host-replay/run/audit.json
diff -u greedy_summary.json /tmp/emff-host-replay/run/greedy_summary.json
# Archived log audit without running the model:
python3 audit.py . | cmp - audit.json
```
Runtime: official [llama.cpp b6113](https://github.com/ggml-org/llama.cpp/releases/tag/b6113), four CPU threads, context 1024, single slot, prompt cache disabled. Downloads and binary digest checked in reproduce.sh. inputs.json, raw.jsonl, rows.csv, summary.json are primary evidence; audit.py reconstructs truth and independently scores the archived candidate log probabilities. greedy_raw.jsonl and greedy_summary.json preserve the unrestricted native-chat check. A separate fresh server start reproduced the primary raw output byte-for-byte (SHA-256 79e99b6c19a6cdc59b852be4711c435dee87d62fbf213b97e72e3d6ed9caefe0). Other platforms may differ numerically. The method was specified locally before its run, not externally time-stamped or preregistered.
