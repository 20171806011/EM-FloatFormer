# V2-J A4 · Third Linux TIMING/full116 fit

**3 of 35 historical fits · DIAGNOSTIC_HISTORY_ONLY · NO_GO.** On H, the third fit passed 410 of 512 synthetic pairs with FP32 inputs and 409 with BF16 inputs. Only one pair changed verdict between precisions. Every predicted half-width on H was below its target, including those within the endpoint tolerance.

## Results

Arm 03 (seed 2243900) used the same Linux C25 + S_absorb design and TIMING/full116 protocol as [arm 01](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/README.md) and [arm 02](https://github.com/20171806011/EM-FloatFormer/blob/3ee3dbcaf5afee3add500eafee6030617ff3caa6/research/stage14_open_signal/v2j_a4_linux_arm02/README.md). It fit a new readout on 4,096 synthetic training instances for 40 epochs × 32 AdamW steps. Both evaluations used that frozen FP32 readout. The precision tags refer to FP32 and once-rounded BF16 inputs.

W counts pairs for which both endpoints of both instances are within 128 samples of their targets, inclusively. Each slice has 512 synthetic pairs. The mean signed half-width error is the predicted half-width minus its target, averaged over all 1,024 instances. All columns list FP32 / BF16.

| Slice | Arm 01 W | Arm 02 W | Arm 03 W | Arm 03 signed mean (samples) |
|---|---:|---:|---:|---:|
| P, promotion | 432 / 432 | 483 / 483 | 477 / 477 | −55.940 / −55.946 |
| ID, same regime | 512 / 512 | 512 / 512 | 512 / 512 | −3.852 / −3.854 |
| H, historical held templates | 424 / 424 | 435 / 436 | 410 / 409 | −84.983 / −84.986 |

The H count difference (BF16 minus FP32) was +1 in arm 02 and −1 in arm 03. These are separate seed summaries. No cross-seed pairing, overlap, or causal effect is inferred.

**Arm 01 precision check.** An independent review of the sealed arm 01 records found that P's equal totals (432 / 432) concealed two changed verdicts. One pair passed only with FP32 and another only with BF16. On ID and H, the two precision pass sets agreed. These counts supplement the original arm 01 summary; the marginal counts alone could not establish them.

**Arm 03 precision check.** The paired precision check found no verdict changes on P or ID. On H, 409 pairs passed both evaluations, one passed only with FP32, and 102 failed both. The independent review also checked the sign of the individual half-width errors on H: 1,024 of 1,024 were strictly negative at each precision. This is a direct count, not a deduction from rounded means. It does not establish that both endpoints moved inward or explain why the widths were underestimated.

## Accounting and limits

Arm 03 completed 1,280 updates in one Linux CPU worker, exit 0. Wall time was 289.985744 s and summed CPU time was 970.252339 s. Peak address space was 1,904,463,872 B under a 2,999,984,128 B limit. Peak RSS was 1,309,749,248 B. No GPU, 0 CU.

Three historical fits consumed 3,840 updates. Including the single A4 synthetic pretrial update gives 3,841 of 44,800, leaving 40,959. The balance covers at most 31 complete 1,280-step fits with 1,279 updates left over. Completing 35 under this accounting would exceed the limit by one. This is not authorization for further work or a rule change.

The [original scoring adapter](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/scoring/a4_panel.py#L137-L148) accepts one or 35 receipts. This three-arm report is descriptive only. Five-seed B, L and worst W remain null. The original R5 incompatibility and NO_GO stand. There was no matched Windows test, independent parent-group confirmation, arm selection, host gate, Fresh access or Phase 3A admission.

## Offline aggregate check

[ARM03_SUMMARY.json](ARM03_SUMMARY.json) records the reported moments and counts. The following checks file integrity, within-arm arithmetic, update accounting and the ordered receipt-list digest. It cannot independently reproduce the sealed measurements or rerun training. No instance identifiers, predictions, weights or launch permissions are included.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -S - <<'PY'
import hashlib, json
from pathlib import Path
if not __debug__:
    raise RuntimeError("assertions required")
s = json.loads(Path("ARM03_SUMMARY.json").read_bytes())
assert set(s["slices"]) == {"P", "ID", "H"}
for row in s["slices"].values():
    for arm in ("arm01", "arm03"):
        t = row[arm + "_pair_pass_by_input_precision"]
        assert all(type(n) is int and n >= 0 for n in t.values())
        assert sum(t.values()) == 512
        for q in ("fp32", "bf16"):
            assert t["both"] + t[q + "_only"] == row[arm + "_W"][q]
        assert t["fp32_only"] + t["bf16_only"] == row[arm + "_pair_disagreements_between_precisions"]
b = s["accounting"]
assert b["historical_updates_cumulative"] + b["A4_synthetic_pretrial_updates"] == b["updates_including_pretrial"] == 3841
assert b["inclusive_limit"] - b["updates_including_pretrial"] == b["remaining_updates"] == 40959
assert divmod(b["remaining_updates"], b["historical_updates_arm03"]) == (b["whole_arms_at_most"], b["residual_after_whole_arms"]) == (31, 1279)
r = s["receipt_sha256"]
raw = json.dumps([r["arm01"], r["arm02"], r["arm03"]], separators=(",", ":")).encode()
assert hashlib.sha256(raw).hexdigest() == r["ordered_list"]
print("Public aggregate checks passed")
PY
```
