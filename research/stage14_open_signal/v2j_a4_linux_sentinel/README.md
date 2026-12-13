# V2-J A4 · First Linux native diagnostic arm

**PARTIAL / DIAGNOSTIC_HISTORY_ONLY.** The separate [A3 Linux input reference](https://github.com/20171806011/EM-FloatFormer/blob/ffab07274c6257bd8c02bd90a24166f8c556977e/research/stage14_open_signal/v2j_a3_linux_reference/RESULT.md) is the input anchor. The original R5 historical incompatibility and NO_GO are kept. This result is one actual CPU fit, not the complete five-seed panel, not fresh confirmation, not encoder selection, and not a model, C-line or deployment pass.

## First locked arm

C25 + S_absorb, TIMING / full116 / seed 2241900. Exactly 4,096 frozen training members, 40 epochs × 32 AdamW steps, **1,280/1,280** updates. The same frozen FP32 readout served the FP32 and once-rounded BF16 inputs. The three slices each have 512 pairs; a pair counts only when both members pass.

| Slice | Linux W FP32 / BF16 | Prior Windows-derived target floor (context only) | Linux mean signed half-width error FP32 / BF16 (samples) |
|---|---:|---:|---:|
| P | 432 / 432 | 465 | −61.906 / −61.913 |
| ID | 512 / 512 | 502 | −0.721 / −0.723 |
| H (historical held templates) | 424 / 424 | 444 | −85.232 / −85.235 |

The counts are below the old scalar target on P and H but are **not matched comparisons with Windows**. Do not infer the cause or treat an identical count as byte equality. Negative signed error means the model reports intervals that are too narrow; it is already present in FP32 and therefore is not unique to BF16. An independent evaluator checks the same source records rather than inferring member matches from counts. Other seeds, TIMING direct, FREQ, AMP/C5 and length-ablation comparisons are not scored in this sentinel. Multi-seed B, L, all host gates and missing arm metrics remain null in the [aggregate](SENTINEL_SUMMARY.json).

## Reproducibility and costs

1. Freeze [engine](engine/FREEZE.md), [scoring](scoring/README.md) and the first ordered arm. Run the original bounded Linux process, retaining CAS-like no-overwrite local receipts. A CPU-only synthetic control and negative tests ran before authorization. The actual process rebuilt the exact A3 training input, completed one arm, froze the readout, then regenerated and checked each evaluation slice before scoring.
2. The process exited 0 after 277.658 s wall and 910.616 summed CPU seconds. A single worker used the original 2,999,984,128 B Linux address-space cap; peak address space 1,915,314,176 B; peak RSS 1,310,666,752 B. These are separate quantities; not Windows committed memory. No GPU, 0 CU, no Fresh, no Phase 3A and no concurrent arms. The figures describe this run; they do not bound subsequent arms.
3. A separate read-only audit anchored the single arm against the actual receipt, A3, source and private sidecars, then exported the exact one-arm snapshot to the scoring process. Arm receipt SHA-256: `1bc7bb2ba77ca23d193b194b89d87fdf3c8f1852eaefba1673bd2cb883a883e0`; one-arm ordered receipt-list digest: `c7595495d78f8090b816c1db1b91a76d4e498c9a2c274c06fd5a73774add447c`. The published summary contains only aggregate scores and moments plus explicit nulls. No private checkpoints, input bytes, per-member predictions, operational permits or ledger were exported.

There is no public command that can simply launch this arm. The documentation describes the controlled interface and audits; it is not authority to launch another fit or overwrite arm #1. The remaining diagnostics are a separate stage; stronger evidence requires a new independent panel.
