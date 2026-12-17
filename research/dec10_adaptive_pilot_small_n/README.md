# Where can feedback first save pilot energy?

We close the gap for three and four channels, following the [two-/seven-channel result](https://github.com/20171806011/EM-FloatFormer/tree/c1b25b2c809143ffa9a73f6d135fb35db8428e5d/research/dec10_adaptive_pilot_energy).

In the same registered-output model, each shot has a resetting additive zero of radius B (possibly unbounded), independent admissible local errors of radius η, and pilot-only cost linear in absolute half-gap. Put T=η+min(B,η), or T=2η if B is unbounded. Feedback may choose arbitrary signed probes based on all previous readings. We require exact sign recovery and the energy budget on every allowed history.

- [Three channels](three/README.md): no adaptive saving. Exact infimum 3T/κ with equal gains. The [weighted extension](three/WEIGHTED.md) proves the exact infimum TΣ 1/κᵢ for unequal gains too.
- [Four channels](four/README.md): no adaptive saving with equal gains. Exact infimum 4T/κ. The small-cost adversary keeps a six-world set with the shape of an L times a free bit, rather than forcing the entire uncertainty set to remain a cube.
- The thresholds are strict: equality does not suffice with closed error intervals.
- Seven channels already have a strict separation when B≥η>0 and the gains are equal. Thus in that regime the first strict advantage occurs at five, six or seven channels. This result does not decide between them.

## Verification

Use Lean 4.19.0, commit 6caaee842e94, with Std:

```sh
set -eu
(cd three && lean --trust=0 -DwarningAsError=true PilotThree.lean > replay.txt && diff -u lean-axioms.txt replay.txt)
(cd four && lean --trust=0 -DwarningAsError=true SmallPilot.lean > replay.txt && diff -u lean-axioms.txt replay.txt)
(cd four && python3 verify_shapes.py > replay.tsv && diff -u shape-counts.tsv replay.tsv)
```

The three-channel equal-gain, unbounded-bias integer model is checked end to end for arbitrary well-founded raw-report decision trees. Continuous proofs, arbitrary prices, and bounded-bias extensions in the three-channel note are written proofs. The four-channel integer lemmas check the core report overlap and budget inequalities; the adaptive policy composition and passage to real amplitudes are written proofs. The local-shape script uses exact integers; it is neither a minimax solver nor experimental data.
