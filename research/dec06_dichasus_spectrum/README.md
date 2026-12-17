# Cross-array evidence did not transfer to spectral shape

The earlier broadband pilot found a gain from correctly paired readings.
In two untouched runs of the same room campaign, adding four bands of
correctly paired wall-side changes **did not** improve window-side spectral
shape over a predictor that saw only the two arrays' past. It raised
shape MSE by 11.3% and 10.9% versus that past-only fit. The paired model
also lost to its offset control on this target in both runs. There is no
evidence here that the four-band detail transferred.

| Sealed target / test run | Predict no change | Past only | + matched broadband | + matched broadband and bands | Offset broadband and bands |
| --- | ---: | ---: | ---: | ---: | ---: |
| Spectral shape / 0d54 | 0.28018 | **0.23855** | 0.25587 | 0.26551 | 0.24396 |
| Spectral shape / 0d56 | 0.09324 | 0.09720 | 0.10657 | 0.10780 | **0.08853** |
| Broadband / 0d54 | 0.40678 | 0.41594 | 0.36111 | **0.35890** | 0.59927 |
| Broadband / 0d56 | **0.42984** | 0.43177 | 0.67003 | 0.71569 | 0.53744 |

All MSEs are in squared dB. Broadband is a different target, not a
fallback declared after testing. Its positive result in 0d54 did not
repeat in 0d56, even with the known time pairing and the same nominal
configured gain in both test runs. The result challenges two
assumptions at once: shared power change does not mean transferable
spectral detail, and a useful snapshot from another array in one run
does not mean the same update will help in the next run.

## Design

Fit all coefficients on prior runs 0d51–53 only. Test on unviewed 0d54
and 0d56, with no test coefficient tuning. Use identical three
16 MiB quartile slices and first 60 CRC-checked frames per slice as
the earlier pilot; sort by the official timestamp within each slice.
Divide the native 1024 coefficient indices into four equal groups;
array band power is mean squared complex magnitude. For the shape
target, center each frame's four band dB values by their mean and
score the two-window difference. This removes any exactly uniform
dB shift, without measuring absolute phase or asserting each index
band's physical center frequency.

The past context is the initial two-frame window from each array; the extra wall input is
the observed difference to the next two wall records. Offset input
cycles wall-side change features by one four-frame block within a
slice without altering the past context or target. It is a stress
control, neither a deployable inference procedure nor a significance
test. There are 135 fit blocks, 45 blocks per test run and 15 per
slice. Same room and hardware, sparse slices, not independent
blocks or generalization to unseen devices. A weak linear model
failing does not imply no feature can transfer.

## Reproduce

Run `bash verify.sh`, or pass two local range directories in
train/test order (parent `fetch.sh`, here `fetch_new.sh`).
Checks HTTP ranges and pinned SHA-256, verifies TFRecord CRC32C, and
byte-compares replay results. Data: [DaRUS 2218 V1.0](https://doi.org/10.18419/darus-2218).
Only ranged reads (240 MiB total), no source records redistributed.
Python 3 and NumPy, no TensorFlow. [Protocol](PROTOCOL.md) and [slice
scores](results.json). This is an empirical falsification of the
tested transfer rule, not an impossibility theorem.
