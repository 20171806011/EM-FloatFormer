# A frozen prefix can improve source routing without making the read safe

**Q8/Q9 recorded replay, NO_GO.** With one optional receiver read,
a preregistered prefix-based source switch lowered average held-parent
prediction error relative to a fixed read on **both** tested collection
dates. It nevertheless degraded three held parents relative to the
fixed read, and degraded **11 of 13** relative to keeping the cache.
Even with the routed source, the same-key archived observation did
not beat one from the preceding key on either date. Keep the negative
safety decision; do not tune the threshold on these results.

## Same offered evidence, different committed source

Use all 13 named stationary parents of Mitchell et al.'s
[POWDER RSS v2 archive](https://zenodo.org/records/10962857): three
on 2022-04-25 and ten on 2022-11-23. Fit separately on the *other*
complete date. No receiver/archive suffix value in the held date is
available to its chooser. Each arm sees the same first eight records
of the fixed six receivers (48 RSS values), then stores **15 bytes**:
six signed little-endian 16-bit means at 0.01 archive units plus six
3-bit route indices in a three-byte word (six bits zero). The
opposite-date trained slopes are a common external table, and
the uncompressed prefix is not part of the retained state.

The fixed arm selects the training-best source per target using
the [Dec 8 locked transfer baseline](https://github.com/20171806011/EM-FloatFormer/blob/e6a9f8cc1e8861441a3b3278c4f150621c3cc1b4/research/dec08_powder_receiver_transfer/PROTOCOL.md).
The routed arm uses the same slopes and changes only that source
when **both chronological prefix halves** improve by at least 10%,
centered with their opposite half's cache means. The route is fixed
at the prefix's eighth archive key, before all scored suffix rows.
Each arm reads exactly one non-target source at the scoring key.
Each target is a separately budgeted use of the same saved state,
not simultaneous extra measurements available to one prediction.
Target values are held by the scorer. The preceding-key control
uses the same committed routed source and slope and a naturally
recorded earlier value from the **same** parent, always after the
prefix cutoff; there is no fabricated noise.

This tests whether prior observed evidence should change the choice
of source, not another rerun of always-read-aligned versus lagged.
The archive date was not a predictive input (used only to separate
train/test campaigns).

## Full held-parent results

MSE is measured in squared archive RSS units, weighting complete
recording parents equally and then all six target receivers. The
two one-read arms score identical targets. Cache-only is kept as a
separate harm/abstention reference, not a budget-equivalent chooser.

| Holdout | Parents / suffix records | Fixed one-read | Routed one-read | Routed preceding-key | Cache only |
|---|---:|---:|---:|---:|---:|
| April (fit November) | 3 / 140 | 15.476 | **13.247** | 13.239 | 13.823 |
| November (fit April) | 10 / 722 | 39.307 | **35.077** | 34.623 | 26.850 |

- **Switches:** 51/78 parent × target routes (13 in April, 38 in
  November) and 3,350/5,172 actual forecast decisions. Compared
  with the fixed read, 2,003 forecast losses improved, 1,822 tied,
  and 1,347 worsened. Individual rows are not independent.
- **Against fixed:** episode-equal MSE fell 14.4% in April and
  10.8% in November, but regressions occurred on April
  `stationary2` (+1.925, 2 suffix records) and November
  `stationary11` (+3.172, 68) and `stationary8` (+2.798, 64).
  Those counts are not dropped or reweighted after scoring.
- **Against keeping the cache:** worse on 2/3 April and 9/10
  November parents; the November episode-equal error was 30.6%
  higher than cache-only. The aggregate improvement over the
  weaker fixed arm is real on this replay, but does not justify
  mandatory readout updates.
- **Recency:** actual preceding-key median lag is 4 s on each
  date (ranges 3–89 and 3–230 s). The age control does not
  prove that old data are better physically, but the replay
  does not establish a beneficial effect of exact archive-key
  alignment for the chosen source either.

The frozen pass rule required strictly better episode-equal MSE
on **both** dates against fixed, no full-parent regression against
fixed, and no full-parent regression against cache-only. Only
the first part passed. Score-side best source per parent is
reported solely as a hindsight opportunity, never a policy.

## Lineage, blind scope, and reproduction

Every parent is keyed by the SHA-256 of its public ZIP member;
no record keys are shared across these stationary parents on
either date, and the two training/holdout date sets are disjoint.
The chooser input directory physically contains only opposite-date
training data and each held parent's first eight values; the held
suffix lives in separately staged score files. The immutable
decision log records archive keys of the eight prefix observations,
the last key at decision time, the numeric source commitments, and
checksums of 15-byte states. The scorer verifies every first scored
and permitted preceding key is strictly later. These are archive
keys, not independent receiver timestamps or a synchronized raw-RF
attestation. As the dataset notes, RSS is device-relative and
uncalibrated. Two dates and small grouped panels do not establish
repeatable gains on new hardware/day, real physical propagation
accuracy, or population significance. This is a controlled replay,
not a live acquisition or a globally secret dataset; the prior
historical baseline outcomes are disclosed.

The chooser code and 10% rule were frozen before any held suffix
payoff, and all routes and source hashes were committed before
scoring. An independent partition/replay reproduced both commitment
and result byte-for-byte. No raw waveforms, held states, suffix
RSS, or source coordinates are released; no new capture/model
or physical energy claim.

```sh
curl -fL https://zenodo.org/records/10962857/files/separated_data.zip -o powder-input.zip
sha256sum -c prescore.sha256
python -B locked_replay.py partition powder-input.zip local-partitions
mkdir -p chooser-local scorer-local
mv local-partitions/training-* local-partitions/held-prefix-* chooser-local/
mv local-partitions/scorer-only-* scorer-local/
python -B locked_replay.py prepare chooser-local private-plan.json rerun-commit.json | cmp - locked-before-score.json
cmp rerun-commit.json decision_commitment.json
python -B locked_replay.py score scorer-local private-plan.json rerun-commit.json | cmp - registered_result.json
```

See [the frozen protocol](PROTOCOL.md), [timestamp-causal decision
commitments](decision_commitment.json) and [full paired aggregate
results](registered_result.json). Requires only Python/NumPy.
