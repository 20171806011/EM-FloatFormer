# LV5 robustness: memory under uncertain calibration

This companion to the [reverse-frontier release](https://github.com/20171806011/EM-FloatFormer/tree/83e20cbf7efd1f1ae64e90532674d671cd24decc/research/lv5-reverse-frontier-dec14) contains two distinct studies.

- [Online near resonance](01-near-resonance/README.md): reversing the order of two of the same three noise levels can change the required third-boundary width from seven to eight labels. With one unknown crossover, the two orders can require different widths even when each calibrated instance individually needs seven. The many-block result has a horizon-dependent perturbation radius. See the [verification inventory](01-near-resonance/VERIFICATION.md) for which parts are Lean-checked, CPU-tested, or written proofs.
- [Voltage preflight](02-voltage-preflight/README.md): branch-average calibration and four conditional frequency windows can miss a synthetic defect with a mean score of 0.077198 bit, below the 0.08-bit target. The preflight distinguishes that defect from the independent nominal-dither assumption and separates population bounds from finite-sample assurance. The original preregistration is unchanged.

Neither study reports physical measurements. The online example uses nats; the voltage comparison uses bits. Run `sha256sum -c SHA256SUMS` before the per-study replays.
