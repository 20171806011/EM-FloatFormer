# V2-J A4 · Second Linux TIMING/full116 fit

**2 of 35 historical fits · DIAGNOSTIC_HISTORY_ONLY · NO_GO.** On P, the second fit passed 51 more synthetic pairs than the first at each input precision. The net change hides 61 gains and 10 losses. On H, every predicted half-width was below its target for both seeds and both precisions. These observations do not identify the cause or justify selecting a seed.

## What changed

Arm 02 (seed 2242900) used the same Linux model design, inputs and fit protocol as [arm 01](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/README.md) (2241900): C25 + S_absorb, TIMING/full116, 4,096 training instances, 40 epochs × 32 AdamW steps. This was a separate fit, not a copy of the first readout. Each seed's frozen FP32 readout was evaluated on FP32 inputs and once-rounded BF16 inputs.

Each slice contains 512 synthetic pairs. A pair passes only when both endpoints of both instances are within 128 samples of their targets, inclusively. W counts passing pairs. Signed half-width error is predicted minus target half-width, averaged over all 1,024 instances.

| Slice | Arm 01 W, FP32 / BF16 | Arm 02 W, FP32 / BF16 | Arm 02 mean signed half-width error, FP32 / BF16 (samples) |
|---|---:|---:|---:|
| P (promotion) | 432 / 432 | 483 / 483 | −52.805 / −52.816 |
| ID (same regime) | 512 / 512 | 512 / 512 | −3.379 / −3.384 |
| H (historical held templates) | 424 / 424 | 435 / 436 | −80.091 / −80.095 |

Within arm 02, the FP32 and BF16 pass sets coincide on P and ID. On H, exactly one pair passed only with BF16 and none passed only with FP32. This comparison uses paired decisions, not just total counts. It says nothing about byte equality.

## Descriptive cross-seed replay

| Slice and precision | Passed both | Arm 01 only | Arm 02 only | Failed both |
|---|---:|---:|---:|---:|
| P, each precision | 422 | 10 | 61 | 19 |
| ID, each precision | 512 | 0 | 0 | 0 |
| H, FP32 | 382 | 42 | 53 | 35 |
| H, BF16 | 383 | 41 | 53 | 35 |

The comparison uses the sealed order within each slice. An independent review matched both order digests, signals, targets and windows to A3 across all four slices including training (20/20), checked the original order of nine evaluation columns (9/9), and reconstructed all 12 prediction associations. It did not regenerate identifiers. The two precision rows and two seeds reuse the same synthetic instances.

The reviewer also compared the recorded endpoint errors individually using exact integer ratios: right error < left error for 1,024/1,024 H instances **in each** of the four seed/precision cells. Equivalently, every signed half-width error was strictly negative. This is a direct aggregate count, not an inference from equality of rounded means. It does not show that both endpoints moved inward or that any particular mechanism was responsible.

## Accounting and limits

Arm 02 completed 1,280/1,280 updates in one Linux CPU worker, exit 0. Elapsed time was 267.282 s and summed CPU time 886.981 s. Peak address space was 1,938,079,744 B under a 2,999,984,128 B limit; peak RSS was 1,324,236,800 B. No GPU, 0 CU.

The two historical fits used 2,560 updates. Including the single A4 synthetic pretrial update gives 2,561 of 44,800, leaving 42,239. The balance covers at most 32 more complete 1,280-step fits, with 1,279 steps left over. Under this inclusive accounting a complete 35-fit panel would exceed the limit by one. This calculation does not authorize a run, a truncated fit or any change to the [frozen protocol](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/scoring/README.md).

The [original scoring adapter](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/scoring/a4_panel.py#L137-L148) accepts one or 35 receipts, not two. This two-arm summary is descriptive only. Five-seed B, L and worst W remain null. The R5 historical incompatibility and NO_GO stand. No matched Windows test, independent parent-group confirmation, arm selection, host gate, Fresh access or Phase 3A admission.

## Check the public aggregates

[ARM02_SUMMARY.json](ARM02_SUMMARY.json) contains the reported floating-point moments, counts, resource totals and receipt digests. The following offline check validates file integrity, arithmetic and the ordered receipt-list digest. It cannot reproduce training or independently verify sealed measurements. No private records, per-instance outputs, weights or operational permissions are included.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -S - <<'PY'
import hashlib, json
from pathlib import Path
if not __debug__:
    raise RuntimeError("assertions required")
s = json.loads(Path("ARM02_SUMMARY.json").read_bytes())
for row in s["slices"].values():
    assert set(row["sealed_order_pass_counts"]) == {"fp32", "bf16"}
    for q, t in row["sealed_order_pass_counts"].items():
        assert sum(t.values()) == 512
        assert t["both"] + t["arm01_only"] == row["arm01_W"][q]
        assert t["both"] + t["arm02_only"] == row["arm02_W"][q]
b = s["accounting"]
assert b["historical_updates_cumulative"] + b["A4_synthetic_pretrial_updates"] == b["updates_including_pretrial"] == 2561
assert b["inclusive_limit"] - b["updates_including_pretrial"] == b["remaining_updates"] == 42239
assert divmod(b["remaining_updates"], b["historical_updates_arm02"]) == (b["whole_arms_at_most"], b["residual_after_whole_arms"]) == (32, 1279)
r = s["receipt_sha256"]
raw = json.dumps([r["arm01"], r["arm02"]], separators=(",", ":")).encode()
assert hashlib.sha256(raw).hexdigest() == r["ordered_list"]
print("Public aggregate checks passed")
PY
```
