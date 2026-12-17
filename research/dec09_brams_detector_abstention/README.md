# BRAMS: the detector's no-move flag did not discriminate edits within a recording

**Negative result.** Across the pinned BRAMS typed-revision archive, refusing to report when the detector stayed at its old label and tile looks helpful: exact edited-current correctness rises from **20/32 (62.5%) to 20/24 (83.3%)**. But it merely drops all eight directed edits of one parent recording and none of the other parents. A trivial gate that keeps the same number of intervention bundles per parent scores exactly the same. The fully held-parent threshold rule does not abstain on any of the 32 cases.

This is detector abstention, not host patching. The gate sees the edited detector record before and after a commanded digital edit, and only counts how many of its label and tile coordinates moved. Its primary target is the independently planted **current** edited record; it does not ask whether both before and after match, which would make a stable detector prediction a tautological failure on an edit that truly changed. No waveform, host, or detector run was repeated.

## Coverage and paired source comparison

All 32 directed transitions from the [fixed typed-revision archive](https://github.com/20171806011/EM-FloatFormer/blob/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/fixtures.json) are included. The two directions of each physical injection contrast form one bundle. Four bundles per parent, four separate source files from two receiver sites and two dates. The paired baseline chooses the same number of bundles as each gate in each parent, uniformly without replacement. Table entries for that comparator are exact finite expectations, not estimates of a wider population.

| Rule | Coverage of directed edits | Edited current exactly correct | Same-coverage within-parent expected correct | Both current records exactly correct | Both: within-parent expected correct |
|---|---:|---:|---:|---:|---:|
| Always report | 32/32 | 20/32 | 20 | 18/32 | 18 |
| Report when either coordinate moves | 24/32 | 20/24 | 20 | 18/24 | 18 |
| Report only when both move | 20/32 | 18/20 | 18 | 17/20 | 17 |
| Train on other three parents, test on each held parent | 32/32 | 20/32 | 20 | 18/32 | 18 |

The first motion gate kept every bundle in `16-BEGENT`, `16-BEHASS` and `17-BEGENT`, and none in `17-BEHASS`. The latter has 0/8 exact edited-current records but four correct edited labels without correct citation tiles. Rejecting the whole parent was not evidence of detecting individual unreliable edits or of knowing that all answers were wrong. The second motion gate additionally dropped two inverse-paired bundles from `16-BEHASS`. All four bundles there have exactly one correct direction, so **any** matched pair of bundles gives the same edited-current success count. The prespecified held-parent chooser picked threshold 1 on the first three listed parents and threshold 0 on `17-BEHASS`. When the troublesome parent was withheld, training included no detector no-ops and its equal-utility alternatives were broken in favor of reporting more. The archive contains just one such failure group. None of these observations estimates how a gate will behave on a new station, time, or revision type.

A detector move flag also requires independently knowing that the requested change should have physical consequences. In an ordinary new calibration, the true answer may legitimately remain the same. This pilot does not justify a blanket policy that no motion implies no valid answer.

## What was and wasn't archived before truth

- The typed file retains both packed selected candidates and patch address. Its [preparation code](https://github.com/20171806011/EM-FloatFormer/blob/34cfb6f11b08920fceaf97eaf9bddfbc72f393dd/research/dec09_brams_typed_revision/prepare.py) computes argmax over two bins in 32 tiles per half and returns only the winner index. The archived codes support the movement flag but cannot recover any power, runner-up, score difference, tie, or SNR. A commanded digital injection gain is not the detector's confidence.
- The [held-out localization archive](https://github.com/20171806011/EM-FloatFormer/blob/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858/research/dec09_brams_localizer_holdout/results.json) emits per-file outcome **aggregates** for the reader arms. It does not retain a pretruth per-half score or a world-level agreement among those arms that can be joined to these typed cases.
- The [station-choice scores](https://github.com/20171806011/EM-FloatFormer/blob/8c5254a497281b9f18b3d8a17451982b973e37ee/research/dec08_brams_station_choice/scores.csv) concern an optical-time routing and contrast task, not the planted label-and-tile detector target; they cannot supply missing candidate scores for these episodes.
- Language-host likelihoods or reply syntax indicate nothing directly about whether the underlying selector's evidence is trustworthy.

**Next useful export.** Before revealing truth, retain the winner score, the best candidate of a *different label*, and the best candidate at a *different tile* (with candidate identities and parent/excerpt/episode/score-version binding). These are separate risks: a winner may be strong in one and nearly tied in the other, yet produce the same packed winner. For independent verification of the maxima, save the 64 scores per half or use an independently trusted front-end attestation. Three reported values alone cannot certify that a candidate was not omitted. `margin_contract.py` validates only the proposed trusted export shape and computes two normalized separations; its synthetic self-test demonstrates the two distinct risks with the same winning coordinate. **There is no measured margin-abstention score yet.** Hold out a whole parent (preferably whole dates as more are collected) when real margins are available.

## Reproduce

    python -B abstain.py --download | cmp - result.json
    # Or, with the one pinned fixture cached in upstream/:
    python -B abstain.py | cmp - result.json
    python -B margin_contract.py --self-test

The only input is the original 10,180-byte fixture JSON, SHA-256 `ec1dad3d44c9dfc9de2213e7e628e33bf29675466fad2202c6300bc71404ac17`. The script independently checks its record packing and source-keyed planted targets, and keeps all rule choices and exact matched-coverage reference distributions in `result.json`. See `PROTOCOL.md` for the locked endpoints and split. No mathematical theorem or Lean run is claimed for this reanalysis.
