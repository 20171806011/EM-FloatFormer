# V2-J A4 · Fourth Linux TIMING/full116 fit

**4 of 35 historical fits · DIAGNOSTIC_HISTORY_ONLY · NO_GO.** On the H slice, arm 04 had less negative mean half-width error than arm 01 but passed 59 fewer synthetic pairs at each precision. Mean absolute center error also rose. The endpoint rule tests both errors together. Of 166 failed instances per precision, 149 had each error within 128 samples but exceeded 128 when their magnitudes were added.

## Results

Arm 04 (seed 2244900) used the same Linux C25 + S_absorb design and TIMING/full116 protocol as [arm 01](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/README.md), [arm 02](https://github.com/20171806011/EM-FloatFormer/blob/3ee3dbcaf5afee3add500eafee6030617ff3caa6/research/stage14_open_signal/v2j_a4_linux_arm02/README.md) and [arm 03](https://github.com/20171806011/EM-FloatFormer/blob/7f93e5918671e4d14ecea81295aa724971edfb08/research/stage14_open_signal/v2j_a4_linux_arm03/README.md). The new fit used 4,096 training instances and 40 epochs × 32 AdamW steps. Its frozen FP32 readout evaluated FP32 and once-rounded BF16 inputs.

Each slice has 512 synthetic pairs. W counts pairs for which both endpoints of both instances are within 128 samples of their targets, inclusively. Entries show FP32 / BF16.

| Slice | Arm 01 W | Arm 02 W | Arm 03 W | Arm 04 W |
|---|---:|---:|---:|---:|
| P, promotion | 432 / 432 | 483 / 483 | 477 / 477 | 419 / 419 |
| ID, same regime | 512 / 512 | 512 / 512 | 512 / 512 | 512 / 512 |
| H, historical held templates | 424 / 424 | 435 / 436 | 410 / 409 | 365 / 365 |

Within arm 04 the paired pass masks agreed between precisions on every slice. This was checked directly. It does not imply identical predictions.

## Why a smaller width bias can coexist with fewer passes

For signed endpoint errors l and r (prediction minus target), center error c=(l+r)/2 and half-width error h=(r−l)/2 satisfy max(|l|, |r|)=|c|+|h|. The original endpoint test therefore requires |c|+|h| ≤ 128 on each instance. The table gives means over all 1,024 H instances in samples.

| Arm | Mean signed half-width error, FP32 / BF16 | Mean absolute center error, FP32 / BF16 |
|---|---:|---:|
| 01 | −85.232 / −85.235 | 10.951 / 10.949 |
| 04 | −74.562 / −74.565 | 21.368 / 21.372 |

Independent review counted 1,024/1,024 strictly negative half-width errors on H at each arm 04 precision. This is a direct count, not an inference from rounded means. At each precision, 166 H instances failed: 17 had only |h| above 128, 149 had neither magnitude above 128 but their sum above 128, and none had |c| above 128. Those 166 failures occurred in 147 failed pairs, so 19 pairs failed on both instances and 128 on one. This describes the scoring arithmetic; it does not identify what caused the model errors.

## Arm 01 versus arm 04

Independent review matched the sealed order within each slice. These descriptive pair counts were calculated separately for FP32 and BF16. Both precisions yield the table below. Equal table entries need not denote identical underlying pairs: the [arm 01 precision check](https://github.com/20171806011/EM-FloatFormer/blob/7f93e5918671e4d14ecea81295aa724971edfb08/research/stage14_open_signal/v2j_a4_linux_arm03/README.md) found two changed P verdicts despite equal W.

| Slice | Both passed | Arm 01 only | Arm 04 only | Neither |
|---|---:|---:|---:|---:|
| P | 382 | 50 | 37 | 43 |
| ID | 512 | 0 | 0 | 0 |
| H | 342 | 82 | 23 | 65 |

## Accounting and limits

Arm 04 completed 1,280 updates in one Linux CPU worker, exit 0. Wall time was 276.549587 s and summed CPU time was 921.324017 s. Peak address space was 1,915,113,472 B under a 2,999,984,128 B limit. Peak RSS was 1,294,700,544 B. No GPU, 0 CU.

Four historical fits consumed 5,120 updates. Including the single A4 synthetic pretrial update gives 5,121 of 44,800, leaving 39,679. That covers at most 30 complete 1,280-step fits with 1,279 updates left over. Under this accounting 35 fits would exceed the limit by one. No new run or rule change is authorized here.

The [original scoring adapter](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/scoring/a4_panel.py#L137-L148) accepts one or 35 receipts. This four-arm report is descriptive only. Five-seed B, L and worst W remain null. The original R5 incompatibility and NO_GO stand. There was no matched Windows test, independent parent-group confirmation, arm selection, host gate, Fresh access or Phase 3A admission.

## Offline aggregate check

[ARM04_SUMMARY.json](ARM04_SUMMARY.json) contains aggregate counts, moments and receipt digests. The following checks integrity, arithmetic and the ordered receipt-list digest. It cannot reproduce sealed measurements or training. No instance identifiers, predictions, weights or launch permissions are included.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -S - <<'PY'
import hashlib, json
from pathlib import Path
if not __debug__:
    raise RuntimeError("assertions required")
s = json.loads(Path("ARM04_SUMMARY.json").read_bytes())
assert set(s["slices"]) == {"P", "ID", "H"}
for row in s["slices"].values():
    t = row["arm04_pair_pass_by_input_precision"]
    assert sum(t.values()) == 512
    assert t["fp32_only"] + t["bf16_only"] == row["arm04_pair_disagreements_between_precisions"] == 0
    for q in ("fp32", "bf16"):
        assert t["both"] + t[q + "_only"] == row["arm04_W"][q]
        x = row["sealed_order_arm01_vs_arm04"][q]
        assert sum(x.values()) == 512
        for arm in ("arm01", "arm04"):
            assert x["both"] + x[arm + "_only"] == row[arm + "_W"][q]
h = s["slices"]["H"]
for q in ("fp32", "bf16"):
    f = h["arm04_failed_instance_counts"][q]
    assert sum(v for k,v in f.items() if k != "total") == f["total"] == 166
    failed_pairs = 512 - h["arm04_W"][q]
    assert (f["total"] - failed_pairs, 2*failed_pairs - f["total"]) == (19, 128)
b = s["accounting"]
assert b["historical_updates_cumulative"] + b["A4_synthetic_pretrial_updates"] == b["updates_including_pretrial"] == 5121
assert b["inclusive_limit"] - b["updates_including_pretrial"] == b["remaining_updates"] == 39679
assert divmod(b["remaining_updates"], b["historical_updates_arm04"]) == (b["whole_arms_at_most"], b["residual_after_whole_arms"]) == (30, 1279)
r = s["receipt_sha256"]
raw = json.dumps([r[f"arm{i:02d}"] for i in range(1, 5)], separators=(",", ":")).encode()
assert hashlib.sha256(raw).hexdigest() == r["ordered_list"]
print("Public aggregate checks passed")
PY
```
