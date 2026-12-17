# Q2: Which physical units survive an uncalibrated clock?
 
**Two well-placed independent timestamp receipts recover instantaneous Hz as accurately as even a complete timestamp oracle. Three (not two) are needed to attain that same Hz guarantee and the optimal absolute timestamp guarantee together**, provided the speed prior is not already the bottleneck.

This is an exact worst-case statement for a bounded-error `C^{1,1}` inverse phase clock, not a learned result. The full complex old record can be the same in two worlds with different physical Hz, even if its unwrapped phase as a function of sample index is known perfectly. Once an SI reference can bind times to *identified phase events*, the best frequency-only design brackets the target; it does not spend an anchor on it. The additional center anchor buys an equally robust absolute epoch, not a better frequency estimate.

See [model, proof and limits](THEOREM.md) and [actual Lean coverage](COVERAGE.md). `verify.py` checks concrete exact-rational examples, not hardware data. No RF capture, new training, energy claim, undocumented clock access or paid resource was needed.

## Position in the project

- [Coherent coordinate and affine clock scale](https://github.com/20171806011/EM-FloatFormer/tree/75455d65a2441f4d3242a8d4e2c7c41de29bbf1f/research/dec09_q2_coherent_coordinates) and [cross-clock integer aliases](https://github.com/20171806011/EM-FloatFormer/tree/7ee46673594a1715e15e506a4bf3ab1ae1487997/research/dec09_q2_cross_clock_alias) study other clock/phase ambiguity classes; this analysis conditions on already alignment-resolved turns and adds local nonparametric drift.
- [Drifting clock vs. physical step](https://github.com/20171806011/EM-FloatFormer/tree/eabd65a60eee416f2e48d7c77556ea873ebe320c/research/dec09_q2_drifting_clock_step) and [uncertain-area extension](https://github.com/20171806011/EM-FloatFormer/tree/2d6a4ab2aca484ff939151d4ddce5594e331e7ed/research/dec10_q2_uncertain_area) design a *phase* observation to distinguish specified physical alternatives. Here we place *SI timestamp* observations to estimate two quantities for a whole function class.
- The square-root error from bounded-noise numerical differentiation is classical. See [Levant (1998)](https://doi.org/10.1016/S0005-1098(97)00209-4) and the causal formulation of [Seeber & Haimovich (2023)](https://doi.org/10.1016/j.automatica.2022.110725). We do not claim general numerical differentiation novelty. The contribution here is the operational distinction between cycles-per-sample, seconds and Hz, the finite symmetric aperture with an exact reciprocal risk and prior clipping, and the separate count needed when the same evidence must certify Hz *and* absolute time.

## Replay

Use Lean 4.36.0 and built mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with their binaries and dependency build paths on `PATH` and `LEAN_PATH` respectively. From this directory:

```sh
set -o pipefail
./replay.sh | diff -u LEAN_CHECK.txt -
```

This compiles and double-checks the Lean modules, prints exact axiom dependencies and runs Python 3 standard-library-only rational checks. The frozen output is [LEAN_CHECK.txt](LEAN_CHECK.txt).
