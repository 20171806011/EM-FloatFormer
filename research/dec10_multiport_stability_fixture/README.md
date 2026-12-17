# Q12/Q16: a precisely identifiable four-port combiner can still hide the decisive input

**Result.** Introduce a fixed ~0.002 rad phase shift at just one port of a passive reciprocal square. The two opposite transfer settings now have **different exact calibrated common-mode outputs**. Yet their entire balanced power sweeps are still identical, and a single common-mode report is consistent with both settings if each complex reading may err by 0.001. The tested attenuations strongly select different input windows. An independent one-port calibration at unit incident power separates the two by **0.60 in output power**; if both active input powers must be at least 10%, the 90/10 split gives the largest possible power gap, **0.48**. More equal-power intensities separate them by zero.

This extends the [exact balanced power alias](https://github.com/20171806011/EM-FloatFormer/commit/657ab9e81e986ffc7218c430d0fbcb8235f159ff) and [square-block criterion](https://github.com/20171806011/EM-FloatFormer/commit/9d6ae45b9396e4fafe21354be1cf8457f76a244a). It is a concrete near-degenerate CPU counterexample plus an external VNA receipt check. They are separate evidentiary levels.

## Controlled simulated receiver

Use four registered ports, keeping their physical IDs fixed. Let `A+=(x+,y+;y+,x+)` with `x+=(4+2i)/5`, `y+=(1−2i)/5`. Let `A−=(x−,y−;y−,x−)` with `x−=(1+2i)/5`, `y−=(4−2i)/5`. Embed each A in the off-diagonal blocks of a four-port square, with zero self blocks. In both worlds apply the same input/output reference-plane phase shift `U -> D U D` at W3, with `D=diag(1,1,d,1)`, `d=(999999+2000i)/1000001`. At the fixed external reference planes this can represent a matched reciprocal phase section installed on W3 in both worlds, not a relabeling or a post-hoc rephasing of uncertain meter reports. Both exact matrices remain complex symmetric, unitary, and have exactly the prescribed eight support entries.

The balanced power law depends on each row's norm and its off-diagonal complex products. Those values agree algebraically for both matrices after the same shift; direct rational replay also checks all 256 four-port settings from {1,i,−1,−i}. The complex common vector, by contrast, differs on outputs 1 and 2: `c1+−c1−=(3/5)(d−1)` and `c2+−c2−=−(3/5)(d−1)`. Outputs 3 and 4 agree between the worlds; in each world their row sums are respectively d and 1. Hence the exact square needs no extra read under the previous block theorem. But its maximum per-port common gap is only **0.0011999994** coherent voltage units. At absolute per-port complex error radius **0.001**, the same vector of midpoints, just **0.0005999997** from either truth at the differing ports, is a legal complete report. The entire old archive can therefore agree. This is worst-case bounded error, not a claim about repeated unbiased stochastic noise.

Lock the task before scoring: start with one unit incident wave at each port; attenuate W3 or W4 by exactly 1/2 without changing any other input or the device, and call the edited window decisive if output 1 power drops by more than 3/8. Direct exact power evaluation gives:

| Setting | W3 drop | W4 drop | Decisive |
|---|---:|---:|---|
| + | 0.5992000008 | 0.1492000008 | W3 |
| − | 0.1492000008 | 0.5992000008 | W4 |

Both worlds have the same old power (approximately 0.9984000016), and each label's strict margin is at least **0.2242000008**. Thus it is the physical explanation that is hard to know, not a binary threshold placed precariously on a drop.

## Which independent read to buy

For a separate, calibrated pilot with total incident power at most 1, only W3 and W4 contribute to output 1. Both worlds have the same cross term and differ by `(3/5)(p3−p4)` when the input powers are `p3,p4`. This permits explicit comparison without looking at the held edit:

| Pilot / observable | Maximal or exhibited world-to-world gap | Qualification |
|---|---:|---|
| Equal-power separate output powers (arbitrary phases) | 0 | More such sweeps cannot help in this family. |
| Single W3 drive, output 1 power | 0.60 (0.80 vs 0.20) | Highest possible gap among unit-energy single-output power pilots; no coherent reference needed if the unused input is matched/zero. |
| 90/10 W3/W4 drive, output 1 power | 0.48 (0.74 vs 0.26 in the de-embedded phase convention) | Optimal when both have at least 0.10 power; requires independently known input powers and the phase/cross-term convention for the stated threshold. |
| Separate, equal-power coherent differential pilot, signed output-1 real quadrature | 0.8485281374 voltage units | With inputs proportional to `(conj(d),−1)` on W3/W4 and certified common phase reference. This is **not** an extra intensity. |

A certified absolute power meter error strictly below 0.30 suffices for the one-port pair (at 0.30 the midpoint is already possible). If a different device is used for the new read, linear stability, termination/reference-plane consistency and actual incidence must be recorded separately. The holdout label should come from physically repeating the original baseline and the two indexed edits, not from labeling a convenient calibration run or an unvalidated cross-port simulator.

## Public measured receipts: useful but not a real-world validation of the alias

I verified the published ZIP checksum for [Podbregar & Blatnik, *Measured and simulated S-parameters of three X-band GCPW 180-degree rat-race couplers*, Zenodo v1](https://doi.org/10.5281/zenodo.23262762), licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The authors publish on-board TRL-calibrated VNA data for **separate** sum input (port 1) and difference input (port 4), alongside separate files labeled as HFSS simulation. I read only rows nearest the predeclared 10 GHz from the six files under `measured/` and converted through dB to normalized power. No simulation files informed the following table; the processed columns and rounding are mine:

| Fabricated unit | Frequency | Output-2 power from a unit port-1 drive | From unit port-4 drive | Difference |
|---|---:|---:|---:|---:|
| D1 | 10.008 GHz | 0.463604 | 0.479372 | −0.015769 |
| D2 | 10.008 GHz | 0.456430 | 0.477357 | −0.020927 |
| D3 | 10.008 GHz | 0.458969 | 0.466358 | −0.007389 |

These measured contrast magnitudes are much smaller than the ideal simulated 0.60. The archive verifies that the recommended style of separately excited read exists, not that a specific instrument would resolve those contrasts under a particular error budget. It does **not** provide full complex joint excitation results, an absolute error budget, a coherent common-mode receipt matching this synthetic model, matched edits, or a known exactly lossless square. The phase data in these CSVs compare outputs 2 and 3 **within** each excitation, not absolute same-output phase **across** the two files; I did not reconstruct a phase-referenced matrix from them. The [DICHASUS public multi-array dataset](https://dichasus.inue.uni-stuttgart.de/datasets/data/dichasus-cf1x-part1/) is better for synchronized field-view prediction, but the publisher's phase-calibration warning for distant arrays and the absence of these independently controlled paired port excitations make it a different validation task. No large field dataset was downloaded.

## Reproduce and check scope

```sh
cd research/dec10_multiport_stability_fixture
curl -fL 'https://zenodo.org/records/23262762/files/GCPW_rat_race.zip?download=1' -o /tmp/gcpw-rat-race.zip
python verify.py --measured-zip /tmp/gcpw-rat-race.zip | diff -u cpu-result.json -
lean --trust=0 -DwarningAsError=true NearDegenerate.lean | diff -u lean-axioms.txt -
sha256sum -c SHA256SUMS
```

Omit `--measured-zip` to replay the exact rational simulation alone. The six fixed-instance Lean declarations certify the scaled phase norm, both altered row products and norms, the nonzero exact common separation, the legal common midpoint at the specified radius, strictly opposite edit decisions, and the independent single-input power gap. All six checked with no axioms. Direct matrix unitarity, the 256 sampled powers and external VNA processing are separately reproduced in Python; the uncountably many equal-power settings follow from the unchanged row norms and products, and metrology/data provenance are not entailed by the Lean file.
