# DICHASUS-0157: the same frozen three-question replay after recovery

**GO_RECORD_LEVEL_DUAL_REFERENCE_ONLY.** A classical receiver read each held-out CSI record once, kept one integer angle/range pair per blind slot, and answered unseen combinations of bearing, nearer-pair, and maximum lateral-offset queries. Both external references passed the prespecified gates. This was one new acquisition in the same instrumented lab, **not** a language-model, independent multi-site, or calibration-freshness result.

## Frozen before data

Source: [University of Stuttgart DaRUS, file 68408](https://doi.org/10.18419/DARUS-2202/6); see the [published original blocked package and full protocol](https://github.com/20171806011/EM-FloatFormer/tree/f8c70daacaffd66140e716fa681797bcdf5edaf0/research/causal-ebq-run5). That earlier attempt remains `NETWORK_BLOCKED`, with zero scores, and was not revised. The December 13 21:06 UTC retry used the same source and exact 40 originally specified byte ranges, no replacements. The original prelocks and package manifest all matched. The receipt records 42 SHA-256s: 40 framed records totaling 10,506,280 bytes and two public metadata files. An independent parser verified all 80 TFRecord CRC32C checks. The receiver accepted only exact HTTP 206 Range responses; the receipt is local, not a server signature or whole-file hash. No raw CSI, reference tracks, or per-frame answers are provided in this result package.

## Results (locked gates; same answer table)

After sorting whole rows by record time (all 39 adjacent file-order gaps were negative), the first eight frames were reserved for reference admission and 32 for test. The registered held-out instruments agreed to at most 0.046038 m horizontally. All test locations were distinct for each instrument; no repeated-and-discordant observations were detected by the fixed test. The two instruments agreed on all 16 nearer-pair labels, all 10 wide-gap memberships, and all eight lateral winners. This does not establish independent reference freshness or identity of all instrument errors.

| Prespecified question | Leica MS60 | LiDAR |
|---|---:|---:|
| Bearing MAE (degrees) | 2.998095 | 3.406427 |
| Bearing within 15° | 31/32 | 30/32 |
| Nearer pair | 16/16 | 16/16 |
| Nearer pair, ≥1 m reference gap | 10/10 | 10/10 |
| Lateral winner | 6/8 | 6/8 |
| Lateral within 0.75 m of winner | 8/8 | 8/8 |
| All questions correct within that quartet under exact winner and 15° rules | 6/8 | 5/8 |

Five of eight quartets passed jointly under both references. No nonidentity cyclic shift matched the actual alignment on bearing MAE, wide pairs, exact lateral winners or complete quartets for either reference. These are related diagnostic shifts, not independent samples or a permutation p-value. Dropping campaign calibration increased bearing MAE to 7.611965° and 7.989853°, respectively. Despite this regression, the uncalibrated arm also met all three original criteria on both references. The best in-sample monotone time-only bearing errors (using truth to fit the control) were 12.50° and 12.85°, below the 15° bearing threshold. Thus neither calibration necessity nor evidence use follows just from passing the original thresholds. The alignment comparison tests more than that; more general shortcuts are not ruled out. An independently isolated replay with fresh random slot and query order reproduced the complete report byte-for-byte, exit 0.

Withholding Leica preserves the receiver answers byte-for-byte but invalidates dual-reference assessment. A separate hidden-chart counterfactual makes two physically interpreted sign labels inconsistent with identical local readout; this demonstrates a framing ambiguity, not a real channel intervention or a tested model refusal. All three questions share a common position latent. The denominator is **one acquisition**, not 56 independent queries. These data provide a classical comparator for a future true-host test; they do not provide the host result or an actual new observation selected by a model.

## CPU reproduction

Use a new copy of the exact protocol linked above and an input directory outside it, containing only the 40 prescribed payloads and the two public metadata files. Copy `INPUT_RECEIPT.json` to that protocol directory as `pinned.json` for frozen replay. Preserve both prelocks. The provided receipt is sufficient to compare an independently authorized copy of the bytes without treating a newly sampled panel as the same panel.

```bash
sha256sum -c PRECOMMIT.sha256 ANALYSIS.sha256
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I -B run.py /path/to/exact/input > replay.json
cmp replay.json /path/to/FROZEN_RESULT.json
```

Official raw-retrieval procedures and license attribution are in the original protocol. No scoring thresholds were revised after recovery.
