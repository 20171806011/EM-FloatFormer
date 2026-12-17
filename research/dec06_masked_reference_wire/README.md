# A 34-byte masked-reference canary for host evidence dependence

A host that reads only status fields must not pass this benchmark.
The **same observed bytes** occur with opposite expected answers when
either the old calibration reference or new physical coordinates are
absent. The runner checks this as a byte identity, not a model-fitting
result. It produces separate shuffled inputs and scoring labels for a
future frozen-host comparison.

## Result and careful interpretation

The fixed test groups are the 56 hard cross-path pairs (32 distinct
anchors) from [the hallway holdout](../dec06_hallway_cache_holdout/README.md).
The underlying DICHASUS dc31–34 CSI recordings and tachymeter positions
are real. Both candidate ordering and the calibration polarity are
**synthetic, fully crossed interventions on the readout**, not measured
polarity changes. See [the dataset](https://dichasus.github.io/datasets/data/dichasus-dcxx/)
and the [instrument's calibration tutorial](https://dichasus.github.io/tutorials/tutorial/calibration/).
Protocol fixed before the first result in this run: PROTOCOL.md
(SHA-256 1b1e215f1ab7be8feaab360c87a7ed0f36a7acadd5bfac00af935fa86700ea49).

| Arm (224 rows per arm; just 56 base groups) | Forced binary vs. unmasked readout | Forced binary vs. nearer by geometry | Strict parser answers |
|---|---:|---:|---:|
| Full coordinates + old reference | 224 | 148 | 224 |
| Only old reference + status | 112 | 112 | 0 |
| Only coordinates + status | 112 | 112 | 0 |
| All evidence erased | 112 | 112 | 0 |
| Swap ordered candidate coordinates, fixed label | 0 | 76 | 224 |
| Wrong old reference, fixed label | 0 | 76 | 224 |

Null forced guesses always choose first. On each missing-modality arm
the code verifies a fixed-point-free pairing of identical records and
opposite unmasked readout truth. The reference-only and erased pairs
hold polarity fixed and exchange order; coordinates-only also
switches the hidden polarity so the entire eight coordinates match.
Hence any binary policy that sees only those bytes is limited to
exactly 50% expected oracle accuracy on the balanced pairs, including
randomized decoders with coins independent of the scoring row. A policy
that sees both modalities is not thereby guaranteed to be physically
correct: the full direct decoder restores every reference-defined
answer, but only 37/56 original comparisons agree with positional
truth. The 224 rows are not independent observations or a new field test.

## Wire and use

Little-endian eight signed float32 margins (array by frequency
quartile), then one reference byte and one two-flag availability byte.
A reference of 1 preserves the sign, 0 reverses it when the reference
is available. Flag 1 means new coordinates were provided; flag 2 means
old reference was provided. This matches Stage 10's 32+2 byte count, **not
its existing field semantics or parser**. There is no learned model in
this run, no extra receiver measurement, and no energy result.
The readout test is a prerequisite for attributing success to the
language host rather than a shortcut.

Use the same one-turn query template for each row. Feed the wire
(or an exact decimal unpacking with identical formatting rules), not
row IDs, arm labels, source files, row order, base group, previous answers
or filenames. Run each row in a fresh model context. Report both score
accordance and physical accuracy, plus abstentions; aggregate by base
group, not by 224 independent samples. In the controlled swap and wrong
reference arms the answer should reverse relative to the corresponding
full arm; that is a mechanism check, not increased geometric accuracy.
The exporter separates files to keep truth away from inference, not as a
cryptographic secret from someone with benchmark source code and inputs.

## Reproduction

From this directory, use checksum-verified public source ranges named in
the sibling hallway experiment. Its fetch script and SHA-256 manifest
are both pinned in this branch; canary.py itself validates each range
against the manifest after parsing. With Python 3, NumPy, and Lean 4.19.0:

```sh
export OPENBLAS_NUM_THREADS=1
lean --trust=0 -DwarningAsError=true Wire.lean > /tmp/masked-wire-lean.log
cmp /tmp/masked-wire-lean.log lean.log
python3 canary.py /path/to/dcxx-byte-ranges > /tmp/masked-wire-result.json
cmp /tmp/masked-wire-result.json results.json
python3 Export.py /path/to/dcxx-byte-ranges /path/to/new-eval-directory
```

Lean checks five Boolean statements: restoration, the two distinct
label flips, equal readout after joint reversal, and exactly one error
on opposed targets. The 34-byte serialization, CSI arithmetic, and
counterfactual pairing on actual recorded cases are checked by
executed Python, not modeled as IEEE arithmetic in Lean.
