# Freeze the sign forecast before the offered receiver window

This is a new temporal question on an existing public replay, not a previously
unseen acquisition. The three MovementAAL groups are three distinct room-pair
and anchor arrangements in the publisher's description. Devices and walking
subjects need not be different. We distinguish three propagation deployments;
do not infer independent statistical subjects from the trajectories.

Verify the original UCI MovementAAL archive SHA-256
c657ee8635275145b11c9e4ed3b4647b876f8acb638e61e7b1a6a18f27e0472a.
Take all and only complete traces with at least 24 archival time steps. Clock
alignment means archived row index, not independently verified subpacket time.
The corridor-transition class and path labels are unused. The target is two
binary labels: does the mean released RSS at anchor 3, and separately anchor
4, over indices 17–24 exceed the corresponding **fit-deployment** median?
The truth is instrument-reported RSS for those anchors, not an external room
or human-motion label. Strict > at equality.

Prior interface: first 16 rows, all four anchors. Nothing from rows 17 onward
enters the held-deployment forecast. One optional postcommit read is the
eight recorded anchor-2 values at indices 17–24. The two target anchors'
values are scored but never supplied as the test observation. Shifted windows
and access to separate candidates are not in the menu. Preserve the matched
Dec 7 receiver-panel semantics. As in that study the readout uses per-window
mean, population standard deviation, first-half mean, second-half mean,
last-minus-first and 15 nearest fitted neighbors to produce two marginal
votes; each arm sees only permitted features. Scale by the corresponding fit
environment's positive standard deviations, dropping strictly constant axes.
Ties between neighbors use their public within-fit archive order. Ties between
votes use the lower label (binary votes are odd).

Fixed ordered folds (fit, calibration, test)=(1,2,3), (2,3,1), (3,1,2).
The first is the headline fold; the other two are prespecified split rotation,
not extra independent replications. Neither test prefix nor test suffix fits
anything. RSS classification truth thresholds, distance scaling and labels
used in the nearest neighbors are all fit-environment only. The calibration
group alone is used to fit the following tiny profiles of signed revision
benefit. No hyperparameter sweeps, Bayesian priors taken from the held
settings, pre-test outcome screening, stopping, or retuning.

Signed revision target D = 1{one-read panel exactly correct} -
1{no-read panel exactly correct}, taking values -1, 0, 1. The “old confidence”
is the exact proportion of old 15 neighbors matching the old candidate's
*joint* pair. Define LOW_OLD as confidence below 1/2. Define HIGH_DRIFT as
greater than or equal to the calibration group median of the absolute difference
between anchor-2 means of old rows 9–12 and 13–16. Both are available before
the optional read. The two-level confidence-only forecaster_CAL bins by
LOW_OLD; the main forecaster additionally bins in HIGH_DRIFT. An unconditional
calibration-only profile and the explicit simple RAW_LOW gate are controls.

For each calibration bin with histogram (damage, zero, help), use fixed
pseudo-counts (1,6,1). For a held prefix predict gain if n≥12 and
20·(help−damage)≥n+8; predict harm if n≥12 and its sign reverse satisfies the
same inequality; otherwise abstain. The division-free test is a fixed 0.05
mean-gain margin. Read only on a positive sign. At abstention or predicted
harm keep old and pay zero optional reads. The RAW_LOW comparator reads
iff LOW_OLD. Never-read and always-read are absolute reference policies.
Always-read spends the read even if the answer later stays identical. Do
not deduce that late rollback saves a read.

Before any withheld suffix scores are computed, the partitioner materializes
each fold's fit, calibration and held-prefix JSON in an input-only directory;
the held candidate and targets are separate. The pure prepare operation is
run on these chooser-only files and writes exact model/commitment digests and
all three forecasts before the score stage. The scorer does not fit or change
the choices. It checks the precommitted model, eligible row IDs and identical
old prefix digests, and applies the frozen modeled action. This is a procedural
replay lock, not a cryptographic attestation that the historic public data
were unknown; the original project already explored these environments.

Report by complete held deployment: actual helps/harms/ties for the offered
read, signed declarations and counts, optional reads, exact panel correctness,
and gain relative to kept old. The prespecified descriptive promotion rule
is main net ≥0 in every held deployment, >0 at least once, and main net ≥
confidence-only net each deployment. Passing would still only be eligibility
for an independent replication. No inferential p-values or pooling rows as
independent deployments. Budget differences will be prominent, not hidden.
