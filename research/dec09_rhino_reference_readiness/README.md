# Before naming the peak: an independent lab reference audit

**Result: `BLOCKED_NO_ABSOLUTE_PATH_SCORE`.** This is a data/geometry result on a distinct public laboratory campaign, not an RF-model result. The published pose files certify nominal path separation in some controlled orientations and geometric collision in others. They do not independently certify the exact physical path of a held RF peak.

## Source and what qualifies

[Mohr et al., Rhino](https://doi.org/10.71758/refodat.72) is a lab channel measurement of a fixed transmitter/receiver for each placement and two metallic spheres carried by a controlled mechanism. The [publisher documentation](https://ems-tu-ilmenau.github.io/dataset/rhino/) releases complex CFR separately from TX/RX and sphere positions. The [measurement protocol](https://doi.org/10.1049/iet-map.2019.0991) uses an independently read motor angle encoder synchronized to the collection clock; the encoder does not estimate a location from received RF peaks. It also distinguishes a common time reference from RF phase coherence. The registry metadata states CC BY 4.0. The published results directory contains RF estimators, not independent labels.

The official documented [MyCoRe read API](https://www.mycore.de/documentation/interfaces/interface_rest_v2/) exposed the public archive. A normal Range response confirmed that the complex CFR file exists and is 4,600,901,448 bytes. We did not download it in full, decode a held CFR array, or score a radio path. Four individually hashed pose files total 1,313,168 bytes. No camera, participant or vehicle records were required. The scope is laboratory path attribution, not a tracking application.

What the pose files actually contain:

- One transmitter xyz; 36 receiver positions with a labeled angle axis.
- A 15,600-row xyz trace for each sphere with **no angle axis**. Their timestamp and index arrays agree exactly: indices 0–15,599 and elapsed time 0–0.998336 s at 64 µs intervals. This establishes an internal join between the two provided representative trajectories. It does not identify each RF run's actual encoder timebase or phase.
- The documentation explicitly represents sphere positions as shared across angles because the physical trajectories were similar. A separate sphere file is therefore stronger than fitting labels from RF, but weaker than independent encoder timestamps for every held run.
- Neither the checked source descriptions nor these pose files provide a run-bound delay-zero/cable and receiver-group-delay receipt with an uncertainty or traceable record of how the released CFR origin removed them. A shared sampling clock or an apparent early peak does not supply that receipt. A common unknown offset cancels from *differences*, not absolute path labels.

## What the independent geometry does decide

Compute the direct candidate from the distance between TX and RX, and the two reflected candidates from the distance via each sphere's center; divide the lengths by c. These are geometry predictions, not assertions that a specular contribution was visible or dominant. The audited nominal inverse bandwidth is 6.25 ns (160 MHz). The operational clear-group margin is 12.5 ns for every pair, not an impossibility theorem for high-resolution estimators.

| Geometry candidate, angle | Direct vs either sphere ≥12.5 ns | All three pairwise ≥12.5 ns | Maximum minimum pairwise delay gap |
|---|---:|---:|---:|
| 0° | 9,149/15,600 | 1,855/15,600 | 13.548 ns |
| 10° | 8,401/15,600 | 1,083/15,600 | 13.128 ns |
| 20° | 6,919/15,600 | 0/15,600 | 12.242 ns |
| 180° | 0/15,600 | 0/15,600 | 0.160 ns |

At 180°, **even the largest difference between the direct and either sphere candidate is just 2.254 ns**, and no geometry row separates them by one nominal cell. That is an abstention/control configuration for this metric. It is not evidence that a reflection is absent. At 20°, the distinct question "direct or reflected group" remains testable in some geometry rows even though assigning three separate path identities is not. Leave this denominator split visible; otherwise a classification claim silently drops the hardest question.

## Acceptance rule for a later bounded replay

1. Obtain a publisher-authenticated held angle/run-to-encoder join, or an independently bounded offset and pose error from its representative trace. Use hardware run IDs and explicit time origin/units; not equality of nominal indices, changing carrier phase, or RF peak alignment. Obtain a before-holdout injected loop/reference receipt mapping the receiver timestamp to propagation delay, or an equivalent calibrated aperture/time-zero record, with stated error.
2. Freeze geometry and uncertainty intervals before opening waveform windows. Inflate each interval for its position, center/scatterer uncertainty and timestamp mapping error. Treat a covariance/shared clock explicitly rather than two independent shifts. Require strict separation beyond the disclosed solver resolution after including both uncertainty radii. Mark all collisions and missing joins `ABSTAIN`, including the 180° geometry control. Lock held whole angle-run IDs and the small set of row ordinals with this geometry-only condition. Report eligible/declared coverage even if no eligible rows.
3. On the same admissible data and same candidate count, compare matched geometry to a wrong mechanically registered epoch from the same angle (chosen by frozen geometry alone and itself clear), leaving direct reference unchanged. Freeze a fixed low-dimensional solver on independent calibration/development data. Hold a frequency sub-band or tones before fit. Report paired tone-fit effect, unchanged direct-anchor check, and separate waveform evidence for support in each candidate interval; don't equate support with path absence or exclusive origin. For a causal reflection label, also require a controlled reflector-off/on or blocked/unblocked capture at matched pose or equivalent independent physical path detector.
4. Score only those claims the evidence supports: nominal path separation, consistency with a candidate, and independently verified physical origin are distinct. The [MCPD phase/fit/range split](https://github.com/20171806011/EM-FloatFormer/commit/1538f6bb517119bf61fbadb92052edac3a074b5b) and [DICHASUS support audit](https://github.com/20171806011/EM-FloatFormer/commit/cf6352b20dd85a16937ecffc9d643fd1aba3ea24) remain frozen; their calibration values cannot be imported.

The smallest missing input is **one independently calibrated run-bound receipt for two otherwise matched already-recorded laboratory placements**, linking capture, mechanical time origin, delay zero and uncertainty. That's different from requesting more frequencies, paths, models, or uniformly sampled raw. No substitution with synthetic or peak-inferred truth.

## Reproduce

With Python 3.12, NumPy 2.3.5 and h5py 3.15.1, from this isolated directory:

    mkdir -p source private
    python -B access_probe.py
    python -B public_files.py
    python -B readiness.py | cmp - readiness.json
    lean DelayReceipt.lean | cmp - lean-axioms.txt

The public-files probe requests only four small pose objects, a 512-byte CFR Range and an XML directory listing. Pose digest, units, dimensions and internal timestamp correspondence are checked before calculation. Only code, source receipts and aggregate geometry are included. The four Lean 4.19 kernel-checked integer interval/origin facts concern the decision contract, not the data release or electromagnetic modeling. No fresh recording, host or model was run.
