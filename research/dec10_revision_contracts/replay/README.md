# Q13: a keyed write can protect the wrong answer

An offline counterfactual on **two pinned, non-interchangeable BRAMS fixtures** tests a specific design: given a trustworthy address but an imperfect language readout, write only the addressed field. The question is not whether external typed storage can implement an exact update (already shown), but whether routing an **already archived, fallible answer** through a write gate improves the joint report. We additionally test a label-swap consistency check that never sees the new ground truth. No training, new generation, waveform collection, or external-model calls.

## 1. With an explicitly correct old two-field cache

[Source: 85 paired station-score rows and the archived Qwen history logits](https://github.com/20171806011/EM-FloatFormer/tree/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope). The named target gets new target-minus-background evidence. Its stable partner is 37 rows ahead cyclically; its original target-window score remains in force. Use the original 0.001 dB rounding and two A/B orientations (85 × 2 = 170 episodes). Only 12 source winners actually reverse (24 orientations). The original history prompt **provides a scripted correct initial summary**. We give this same old cache to every policy, not a supposed independently successful host. All model outputs below are forced choices from both bare label logprobs, not successful free-text generation.

| Update policy | Categorical: both right /170 | Repairs / mistaken changes vs hold | Numeric: both right /170 | Repairs / mistaken changes vs hold |
|---|---:|---:|---:|---:|
| Keep initial answers | 146 | 0 / 0 | 146 | 0 / 0 |
| Regenerate both fields | 81 | 7 / 72 | 52 | 1 / 95 |
| Write named field from host | 153 | 18 / 11 | 86 | 12 / 72 |
| Write only if both A/B orientations agree; else keep initial | **158** | **12 / 0** | **126** | **0 / 20** |
| Write named field using exact record semantics | 170 | 24 / 0 | 170 | 24 / 0 |

For the agreement check we query the target in both label dictionaries, translate the second answer back, and accept the proposed target value only if they agree. The two responses were already logged; deployment would cost two target judgments per source rather than one. This is not two independent corroborating measurements. In this setup a mistaken change vs hold means **the complete two-field prediction** went from right to wrong; for regeneration that need not be a mistaken edit to the named field. The numeric and categorical arms encode the same score winner but categorical explicitly gives the answer; numeric requires comparing the signed scores.

Said without counting two orientations as two independent findings: with categorical evidence, agreement rewrites six correct reversals, misses six and makes zero damaging edits among 73 unchanged winners. With numeric evidence, exactly the same gate misses all 12 reversals and makes ten damaging edits among those 73. **Invariance to A/B renaming is not a correctness certificate** for the numeric comparison. In the categorical arm, simply reading its certified winner directly still dominates the gated host.

## 2. With a fallible previous host answer

[Source: 16 digital worlds on four real parent recordings, with 32 directed edits, archived exact prompts and greedy responses](https://github.com/20171806011/EM-FloatFormer/tree/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision). All policies start with the **actual two historical snapshot answers**, not a corrected prior. Each answer must match its whole `A@NN`/`B@NN` record (label and evidence tile), after trimming whitespace. Wrong format is wrong. For each edge, reuse exactly the same before-state, named field, archived after-candidates and scoring targets. “Local” takes the addressed candidate from that same arm, not a model rerun with the other field hidden. The snapshot already had the patch resolved; this is not the same interface as history.

| Post-edit policy (same old host for all) | Both fields right vs detector /32 | Both fields right vs digital planting /32 | Both before **and** after, detector / planting |
|---|---:|---:|---:|
| Keep old host answers | 0 | 0 | 0 / 0 |
| Regenerate both, history | 10 | 4 | 2 / 0 |
| Write named history answer, keep other old host answer | **4** | **3** | 2 / 0 |
| Regenerate both, snapshot | 12 | 10 | 2 / 0 |
| Write named snapshot answer, keep other old host answer | 12 | 10 | **6 / 4** |
| Write exact addressed detector patch, keep other old host answer | **22** | **14** | 12 / 8 |
| Read both current detector fields directly | 32 | 18 | 12 / 8 |

**The write address is correct but the unchanged host value need not be.** Against detector outputs the old host's untouched field was right on 22/32 edges. Regenerating both from history lost 3 formerly right untouched answers but repaired 10 formerly wrong ones; a strict lock permitted neither. On the exact addressed-detector arm the other 10 stale errors survive even though every new addressed value is written correctly. Conversely, with the snapshot candidate the lock leaves aggregate post-edit pair accuracy unchanged while raising complete, correct before-and-after trajectories from 2 to 6 relative to the detector (0 to 4 relative to the planting). Endpoint accuracy alone misses this distinction.

“Exact” means direct use of **original instrument scoring, not a planted-truth oracle**. The detector can be wrong: its two complete current records match the planting on just 18/32 edges. All-direct starts with the same fallible host answers and uses its two detector fields only at the after step; its trajectory score therefore differs from the original paper's comparator, which used exact readout at *both* steps. We do not feed planted labels into a write rule.

## Interpretation and access boundary

These are paired, post-hoc engineering diagnostics on existing outputs. The label arms reused the same 85 sources (not 170 independent trials); cyclic partners and recordings are reused. The typed edges reuse vertices, prompts and four short parent recordings, and concern digitally injected targets, not naturally annotated meteor identity. Across the two fixtures the task, prompt, output format and scoring all change along with prior quality; no across-fixture estimate isolates the causal effect of prior quality. Within each fixture/prompt arm, the gate comparison holds its stored outputs fixed. We do not claim a learned safe controller, population rates, statistical significance, or a theorem. A concrete next blind contrast is to vary prior correctness *within* one strictly held-out recording protocol and separately score allowed repairs, collateral losses, and complete trajectories before treating an unchanged cache entry as trusted.

## Reproduce

Python 3.8+ stdlib; no model weights, GPU, or third-party dependencies. Five small original public files are recovered from the fixed commits by `fetch_inputs.py`; it verifies file bytes before using them.

```sh
python3 -B fetch_inputs.py                      # fetches pinned public artifacts when absent
sha256sum -c INPUTS.sha256
python3 -B replay.py --tsv | cmp - results.tsv
python3 -B replay.py --ledger | sha256sum -c LEDGER.sha256
# Optional: regenerate a full per-policy/episode JSONL for audit
python3 -B replay.py --ledger > ledger.jsonl
```

The score generator joins raw numbers to target addresses and pairs independently of upstream scoring functions; the typed generator keys each saved response by its full original prompt and checks that all 78 are covered. The pinned parent scoring scripts were also rerun as baseline checks. `results.tsv` includes the actual reversal and opposite-winner subsets (not the same thing), the four typed recording groups, preserved/corrupted/corrected fields and trajectories. This report introduces no new mathematical proof and claims no new Lean coverage.
