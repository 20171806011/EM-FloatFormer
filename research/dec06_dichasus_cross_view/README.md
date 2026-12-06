# One physical array can predict some of the change at another

On sparse slices of two test runs, telling a model what the wall-side
array just observed reduced mean squared error on the window-side
array's power change by **6.9% and 14.7%** compared with predicting no
change. The same model fed a one-block-offset wall reading instead
performed worse than predicting no change in both runs. The correctly
aligned arm did not win in two of the six individual ranges.

| Test run | No change | Fit-run mean | Matched wall evidence | One-block-offset evidence |
| --- | ---: | ---: | ---: | ---: |
| 0d52, same configured gain | 0.37738 | 0.37999 | **0.35131** | 0.41605 |
| 0d53, configured gain 4 dB lower | 0.29380 | 0.29116 | **0.25071** | 0.32047 |

Units are dB squared. Evidence here is the wall array's change from the
first to the second two-frame window, not the contemporaneous target
array. The target is the corresponding window array's change. One
intercept/slope fit sees both labels only in run 0d51. At test time
the window array's future power is sealed until scoring. Its own
earlier power provides the reference when translating a predicted
difference to an absolute prediction; there is no learned position,
phase, label, or target-side lookahead input. The one-block offset arm
is a stress control, not a deployable reading or a randomization test.

## Data and time order

[DaRUS 2218 v1.0](https://doi.org/10.18419/darus-2218) is a fixed room
with two physically separate 16-antenna arrays observing the same robot
transmitter (50 MHz dataset). The hardware is shared across runs. The
official specification says runs 0d53–57 use a 4 dB lower configured gain
than 0d51–52. This is not a new device or an unseen array test, and a
log-power difference cancels a constant scale offset in an ideal
measurement. The test does not establish invariance to a physical
calibration shift, or any result about absolute phase or full CSI.

Each run contributes 45 nonoverlapping four-record blocks, from three
16 MiB byte ranges at the fixed byte quartiles. These are records from
one run per test column, not 45 independent experiments or a full-run
average. Within a range, there were 9–14 backward timestamp steps in the
first 60 validated records as stored on disk. We sorted each range by
its decoded timestamp before constructing the blocks. This repaired
ordering, not any missing frames. Spacing is variable and byte ranges
are not ordered by physical time. Both views of an individual record
remain paired. The change from the first-pass strict ordering check was
made on timestamps before scoring the prediction. See [protocol](PROTOCOL.md)
and [per-range data](results.json). Individual ranges can disagree with
the aggregate, so they are shown rather than pooled away.

## Reproduce without full recordings

`bash verify.sh` downloads nine 16 MiB byte ranges and the official spec
(~144 MiB, not three multi-GB files). Checks HTTP Content-Range and all
SHA-256 inputs. Also accepts a directory previously populated with
`bash fetch.sh`. Code verifies TFRecord length/payload CRC32C, protobuf
layout, float tensor dimensions and physical antenna assignment.
No TensorFlow needed (Python 3 and NumPy; tested 3.12.16 / 2.3.5).
No source data redistributed. This is an empirical transfer test, no
new mathematical theorem. Next meaningful extension: seal a richer
target (e.g. frequency-resolved power) and change receiving geometry
or dataset, rather than selecting a better slice from these runs.
