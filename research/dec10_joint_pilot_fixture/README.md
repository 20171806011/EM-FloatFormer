# Two near-degenerate blocks: phase and a shared baseline reverse the joint-pilot choice

**Decision.** With unit total incident energy and exactly two scalar power reports, subdividing the same pilot across separate acquisitions and sending it as one joint shot are equivalent for independent detector channels. A fixed **coherent 50/50 mixer changes the answer twice**: simultaneous in-phase calibration loses one pair of worlds even with a perfect meter, but a quadrature joint pilot beats separate calibration at larger bounded absolute error. A common unknown baseline can take away that quadrature advantage. The same measurement count does not imply the same observation.

This is a finite exact-rational CPU fixture built on [the two near-degenerate block witnesses and bound](https://github.com/20171806011/EM-FloatFormer/commit/95e7e8267a8c48b9237f3e6c81de3dc2f004768a). It is not a claim about optimal arbitrary schedules, unknown joint transfer, or a new physical recording. The effort is independent of any generalized joint-pilot theorem.

## Frozen experiment

[Protocol and expected verdicts](protocol.json), SHA-256 `363c94f3f06dcfbeff9098d9d66a26648a0fa0c61ca0aa65b7d17ad2164b6a9a`, were saved before running the harness. A world is two independent orientations of the same four-port passive reciprocal near-degenerate fixture. In the prior exact simulation, either orientation of each block was consistent with the same old noisy coherent common-mode and balanced-power receipts. Hence all four combinations `--,-+,+-,++` start feasible. Each bit determines which of that block's indexed original windows would be decisive. Neither target intervention is revealed to the calibration decoder.

Use a separate W3-only calibration excitation on each block; the W3-to-output-1 amplitude is `d x_s`, with `x_+=(4+2i)/5`, `x_-=(1+2i)/5`, and d the same known unit phase in both blocks. Leave unused inputs matched/inactive. For both protocols, each block receives E=1/2 on its pilot, so total E=1. Record exactly **two** power scalars:

- **Separate:** two shots; each turns on only its assigned block, and records its assigned detector as one scalar. Ignore the other output.
- **Joint:** one shot energizing both blocks with relative phase 0 or π/2; record the two detector powers in parallel. This is one acquisition, **not** one scalar measurement.

In the ideal receiver each block's selected output goes directly to its own detector. In the coupling control, route the two coherent fields through a known lossless 50/50 hybrid before detecting power. The downstream ideal matched mixer takes `(a,b) -> ((a+b)/sqrt(2),(a−b)/sqrt(2))`; it does not change the upstream transfers. On separate shots it halves the designated detector's power. The two proportional fields in the joint shot yield `( |x_s + exp(iθ)x_t|²/4, |x_s − exp(iθ)x_t|²/4 )`; the common d cancels. A known bounded error acts on each reported power, not on the drive amplitude or phase. For each pair of candidate worlds, test whether their permitted report boxes intersect; the primary endpoint passes only if **both bits** are determined at every allowed report. The largest per-coordinate center separation for each pair gives an exact comparison with twice the absolute-error radius; equality is ambiguous. The harness emits a concrete common-report witness when overlap exists.

## CPU observations

| Readout / schedule | Minimum pair separation in max-coordinate norm | Both bits with ±0.02 scalar error | Both bits with ±0.10 |
|---|---:|---:|---:|
| Two independent channels, any of the three recipes | 0.30 | yes | yes |
| Fixed coherent mixer, separate calls | 0.15 | yes | no |
| Same mixer, joint + same phase | 0 (alias) | no | no |
| Same mixer, joint + 90° phase | 0.24 | yes | yes |

With the hybrid, the coincident in-phase reports in `-+` and `+-` are both `(0.41, 0.09)`: exchanging the two upstream fields preserves the magnitude of each sum and difference. When driven at 90°, the four outputs in `--,-+,+-,++` order are `(0.10,0.10), (0.37,0.13), (0.13,0.37), (0.40,0.40)`. The difference of the two detector powers now preserves the direction of the mixed orientation. The positive result relies on **known** relative pilot phase, accurate drive energies and receiver channel registration; an unknown phase that the calibration cannot bound is not a free resource. Likewise no conclusion is drawn for unequal allocated energies, other choices of combiner, extra snapshots, or arbitrary meters. In the completely independent detector case one shot just saves shot overhead, not source energy or scalar receipts.

**Shared baseline control.** Interpret the received vector as the noiseless powers plus a constant b shared by both reports, with `|b|≤0.15`, plus residual componentwise error at most 0.01. This is a two-dimensional feasible set, not a claim that these disturbances are independent samples. The exact set-intersection check leaves the quadrature's mixed pair distinguishable but restores the `--/++` ambiguity: `(0.10,0.10)+0.15` and `(0.40,0.40)−0.15` produce `(0.25,0.25)` without any residual error. A known dark/reference reading can restrict b, but it consumes a **third** scalar if not already independently available. No such reader is silently included in the two-scalar budget.

## Real measurement availability, not validation

I rechecked the checksum and contents of the same small [Podbregar & Blatnik VNA archive on Zenodo](https://doi.org/10.5281/zenodo.23262762) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). Its six `measured/` CSVs are **separate** drives of the Σ or Δ port of three fabricated devices (D1–D3), not simultaneous drives on a shared downstream mixer. They supply calibrated magnitudes and inter-output phase differences within each individual excitation. They do not supply the calibrated same-output phase difference across the two drives, joint acquisition traces, cross-shot/common-offset receipts, or both indexed edit outcomes. No simulated CSV has been used as measured evidence.

A useful quantitative check: replay the measured D1 output-2 magnitudes at the earlier fixed 10.008 GHz row. If a *coherent* simultaneous two-input operation were allowed, magnitudes alone would permit theoretical half-energy equal-weight power anywhere from **0.000066 to 0.94291** as the unreported relative phase varies. This envelope is a calculation conditional on linear superposition, **not a measured range** and not the two-block fixture. Therefore the existing genuinely measured records cannot adjudicate the simulated alias or choose between same-phase and quadrature joint calibration. The smallest useful new capture is independent dark/gain verification plus the two separately energized controls and concurrent 0°/90° two-block shots at the same confirmed energy, keeping both edited labels sequestered. Stop at simulation until those receipts exist.

## Reproduce and scope

```sh
A=research/dec10_joint_pilot_fixture
BASE=research/dec10_multiport_stability_fixture/verify.py
curl -fL 'https://zenodo.org/records/23262762/files/GCPW_rat_race.zip?download=1' -o /tmp/gcpw-rat-race.zip
python "$A/verify.py" --base-fixture "$BASE" --measured-zip /tmp/gcpw-rat-race.zip | diff -u "$A/cpu-result.json" -
lean --trust=0 -DwarningAsError=true "$A/JointPilot.lean" | diff -u "$A/lean-axioms.txt" -
(cd "$A" && sha256sum -c SHA256SUMS)
```

Omit `--measured-zip` for a standard-library-only replay of the simulated outcomes; the measured section will be null. The exact finite arithmetic, reference protocols and all pairwise noisy midpoint checks run on CPU. Seven fixed-point Lean 4.19 declarations (all axiom-free) verify the scaled centers and differences, the in-phase alias, the budget-error reversal and the shared-offset alias. The physical mixer assumptions, normalization convention, analog metrology, reader feasibility-set search, and applicability to field recordings are not consequences of the Lean witness.
