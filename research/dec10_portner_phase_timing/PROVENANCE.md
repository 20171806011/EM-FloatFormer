# Provenance, distinction from earlier work and replay

## File and target qualification

Fabian Portner, Arash Asadi, Francesco Gringoli, and Matthias Hollick:
[Data and Code for "Same Signal, Different Story", v4](https://doi.org/10.4121/48e1331b-91df-4e1a-906b-b0a0e9d16c74.v4).
The [4TU release record](https://data.4tu.nl/v2/articles/48e1331b-91df-4e1a-906b-b0a0e9d16c74)
specified MIT; the [paper](https://arxiv.org/abs/2605.26836) describes the
cabled splitter, receiver clock/phase nuisance and controlled digital
precoding. The exact original [methodology.zip](https://data.4tu.nl/file/48e1331b-91df-4e1a-906b-b0a0e9d16c74/8bc92a10-dca9-45c4-aedf-55da0bdb020e?download=1)
size is 7,093,536 bytes; SHA-256
9e36612b6769ade7d96349ad0a4b42d18eac25fb018e03c769e4fdca2e8d42aa.
Its original Parquet keys and member hashes are identified in our
[qualification audit](https://github.com/20171806011/EM-FloatFormer/commit/c9ddc423f2c23bda3ded6a080fe1a4b15015abbe).
No raw file, row, packet identity, MAC address, or exact capture timestamp
is included here.

The actual February 6 archive labels are **modified_idx=-16,
scale=2, schedule_name=idx_16_run**. This describes a declared localized
change; it does not specify a nonzero phase change or a complex
coefficient in the emitted analog waveform. The old [cross-receiver
experiment](https://github.com/20171806011/EM-FloatFormer/commit/093d5f2e60bded9f45edd790b362baf93adf14a8)
used the scale label to form an **amplitude** command target, testing a
different-date predictor, not giving a positive phase label. It did not
apply a clock offset trained only in the early warm-up and score held
nearest-pair identities.

The [earliest public methodology source](https://github.com/nzqo/sensession/blob/97c0ea5f5cd2459342542c00b1ee873a385eba60/experiments/_20_methodology.py#L16-L41)
and [pinned current source](https://github.com/nzqo/sensession/blob/8f7e1fc68a62c606f36a3c48804e78e3a2fb0075/experiments/_20_methodology.py#L16-L41)
show that a recipe can put the label scale=2 beside a complex mask
2.5 exp(i pi/2). This recipe uses **method_idx_16**, unlike the archive's
**idx_16_run**, and the public source snapshots postdate acquisition. We found no archived TX I/Q,
independent run-to-code binding, or actual complex coefficient for the
February file. Thus the raw label does not turn this into a packetwise
phase-positive benchmark, but also does **not** prove the realized
perturbation was pure amplitude. No subsequent use of the script value
as a truth label is justified. The separate phase sweep is not this
small archive and was not downloaded.

## What is new, and what is only descriptive

The authors measured phase sanitation, familiar spectral distortions
and single-tone sensitivity. The project previously measured magnitude
transfer and a same-index timing check. This diagnostic is not either
analysis: it preselects a three-tone local phase statistic and two
nearby controls with disjoint support from the **edited tone**, compares
same-shot values at a fixed common threshold, and tests the migration
of an old time offset. The two controls need not be disjoint from the
touched stencil; overlap is allowed outside the edited tone.

The exact packet alignment uses collection, fixed receiver choice,
shared frame filter and original header key, with an additional
receiver-reported timestamp check. Timestamp-only matching is restricted
to the named collection and the nearest decision uses timestamps alone.
The identities are read only for post-match comparison. “Host-time”
means the timestamp field in the saved capture stream, not an
independent RF clock. The warm-up timestamps trained the two offsets;
the phase references used only the first half of warm-up in each
Intel receiver. This is **old-target calibration**, not uncalibrated
transfer. The archive is one physical deployment, so 999 matches are
not 999 independent deployments or a population accuracy estimate.

The original gate in [PROTOCOL.md](PROTOCOL.md) and the values in
EXACT.json are kept unchanged. Since the phase target lacked positive
ground-truth provenance, the script's NO_GO is not a scientific error
rate; it describes its prespecified rules only. In particular the
after-vs-before control contrast is neither a demonstrated “false
alert” about the actual field nor identified as an emitter or receiver
fault. [ADJUDICATION.json](ADJUDICATION.json) is the admissible
evidence status and supersedes no computed number.

## Replay and the decoder-only fix

There is no changed protocol. Initial reader hash
49c497d160b2622a5aaf4c78025c88ae05cd3371fc5e89ae3f34bb6222e26b19 used the
smaller fastparquet dependency but returned None for triple-nested
csi_phase and failed before computing any calibration phasor or score.
We replaced it with the same PyArrow version used by the earlier
project experiment and converted Arrow/Pandas tone arrays to the
same Python list indexing. The thresholds, stencils, splitting,
pairing and output were untouched. This replacement was pinned before
successfully reading any numeric phases in this study:
[BEFORE_VALUES.sha256](BEFORE_VALUES.sha256). The separate successful
calibration then produced [CALIBRATION.json](CALIBRATION.json) before
invoking score. Both are deterministic fixed-data calculations, not
proof of retrospective data inaccessibility: the archive's Parquet
has one row group; data load can contain held rows but the fit command
uses only the explicitly selected old prefix.

Python 3.12.16, Linux x86-64, NumPy 2.3.5, Pandas 2.2.3 and PyArrow 21.0.0
were used. No host or paid model, no follow-up measurements, no new Lean
claim. Use the exact archived file pinned above; dependencies are
installable separately from the archived data. With the packages on
Python's path:

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c BEFORE_VALUES.sha256
sha256sum -c CALIBRATION.sha256
sh replay.sh /path/to/methodology.zip
~~~
