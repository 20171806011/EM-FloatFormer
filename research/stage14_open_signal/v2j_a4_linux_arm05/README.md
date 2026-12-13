# V2-J A4 · Fifth Linux TIMING/full116 fit

**Arm 05 only · DIAGNOSTIC_HISTORY_ONLY · NO_GO.** On the H slice, 507 of 512 synthetic pairs passed at each input precision. The half-width predictions still tended to be too small: 994 of 1,024 were below target and 30 were above it at each precision. None equaled the target.

## Single-fit results

The Linux C25 + S_absorb fit used the [frozen TIMING/full116 protocol](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/scoring/README.md), seed 2245900, 4,096 training instances and 40 epochs × 32 AdamW steps. One frozen FP32 readout evaluated FP32 and once-rounded BF16 inputs.

Each slice contains 512 synthetic pairs. W counts a pair only if both endpoints of both instances fall within 128 samples of their targets, inclusively. Signed half-width error is predicted minus target half-width, averaged over all 1,024 instances. Entries show FP32 / BF16.

| Slice | W out of 512 | Mean signed half-width error (samples) |
|---|---:|---:|
| P, promotion | 511 / 511 | −7.590 / −7.606 |
| ID, same regime | 512 / 512 | +11.645 / +11.645 |
| H, historical held templates | 507 / 507 | −42.557 / −42.563 |

A direct comparison found zero pair verdict changes between precisions on all three slices. This does not imply identical predictions. The H sign counts came from an independent check of the recorded errors, not from rounded averages. Matching sign counts alone do not establish that the same instances had the same signs. A negative error can still pass the endpoint test.

## Accounting and scope

Arm 05 completed 1,280 updates in one Linux CPU worker, exit 0. Wall time was 253.722542 s and summed CPU time was 839.995939 s. Peak address space was 1,903,329,280 B under a 2,999,984,128 B limit. Peak RSS was 1,310,474,240 B. No GPU, 0 CU.

Cumulative historical updates: 6,400. Including the single A4 synthetic pretrial update gives 6,401 of 44,800, leaving 38,399. This covers at most 29 whole 1,280-step fits with 1,279 updates left over. These figures do not authorize a new or truncated fit.

This is a descriptive report for one fit. It does not report cross-seed statistics, select a seed, or replace the [original scoring adapter](https://github.com/20171806011/EM-FloatFormer/blob/523eae920b8dc69e90185380dca08dee08d02ca5/research/stage14_open_signal/v2j_a4_linux_sentinel/scoring/a4_panel.py#L137-L148). B, L and worst W are null here. The R5 historical incompatibility and NO_GO stand. There was no matched Windows test, independent parent-group confirmation, host gate, Fresh access or Phase 3A admission.

## Offline checks

Run `sha256sum -c SHA256SUMS` in this directory. In [ARM05_SUMMARY.json](ARM05_SUMMARY.json), each four-cell precision table must sum to 512. Its two marginal pass counts must reproduce W. Each H sign-count table must sum to 1,024.

To verify the ordered receipt digest, take the four arm digests in order from the [previous public summary](https://github.com/20171806011/EM-FloatFormer/blob/04f702de0e158a229fde76f26126761de5e5353a/research/stage14_open_signal/v2j_a4_linux_arm04/ARM04_SUMMARY.json), append the arm 05 digest, and SHA-256 hash the resulting JSON string array as UTF-8 without spaces or a trailing newline. These checks verify public consistency only. They cannot reproduce training or independently verify the underlying observations. No per-instance data, weights or operational permissions are included.
