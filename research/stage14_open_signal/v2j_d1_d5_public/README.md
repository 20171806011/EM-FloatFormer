# V2-J D1–D5 | What one Linux timing result can tell us

**PARTIAL · DIAGNOSTIC_HISTORY_ONLY · NO_GO.** The [pinned A4 summary](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/SENTINEL_SUMMARY.json) covers C25 + S_absorb, TIMING/full116, seed 2241900. One frozen FP32 readout saw FP32 and once-rounded BF16 inputs. Both gave 432, 512 and 424 successful pairs out of 512 on P, ID and H respectively. A pair needs both members to pass.

These notes analyze the public snapshot and synthetic examples. They do not report another fit, authorize a run, select a model or establish a physical cause.

| Note | Result and scope |
|---|---|
| [D1 · Width](D1/D1.md) | Error magnitude is not a member count. Two synthetic H fixtures per precision distinguish exact moments from rounded reports. |
| [D2 · Pair overlap](D2/README.md) | Equal margins allow 0–160 flips on P and 0–176 on H, in steps of two. ID permits none. The actual P/H overlaps are unknown. |
| [D3 · Accounting](D3/README.md) | Under a 44,800-step budget, counting the A4 synthetic step leaves the complete 35-arm schedule one step short. This is conditional arithmetic, not a live ledger. |
| [D4 · Mechanisms](D4/README.md) | A fixed shared clipping window alone cannot explain P/H. With companion errors, distinct mechanisms reproduce the published counts and moments. |
| [D5 · Cache](D5/README.md) | A two-query integer example shows why matching branch order or a shared-code reference can miss faults. No host-model inference follows. |

## Reproduce

From this directory, use Bash, Python 3.10+ without optimization and standard checksum/comparison tools. The parent directory must contain the public evidence at [523eae920b8dc69e90185380dca08dee08d02ca5](https://github.com/20171806011/EM-FloatFormer/tree/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal): the [A4 tree](https://github.com/20171806011/EM-FloatFormer/tree/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel), [A3 summary](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a3_linux_reference/RUN_SUMMARY.json), [R5 admission](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a_guarded_archive/linux_r5/admission_negative.json) and [R5 offline evidence](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a_guarded_archive/linux_r5/offline_evidence.json). D3 checks their hashes without importing repository code.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -ISB D1/d1.py ../v2j_a4_linux_sentinel/SENTINEL_SUMMARY.json | cmp - D1/test.txt
python3 -ISB D2/d2_pairs.py
python3 -ISB D3/d3.py .. | cmp - D3/result.json
python3 -ISB D4/d4_static_clip.py | cmp - D4/clip_results.txt
python3 -ISB D4/d4_equivalence.py | cmp - D4/equivalence_results.txt
python3 -ISB D5/d5.py | cmp - D5/results.txt
```

**Packaging log.** The five reviewed sets are unchanged, including their original manifests where present. No path redactions were needed. Only this index and the top-level SHA256SUMS were added. The latter covers all files except itself, with paths relative to this directory.
