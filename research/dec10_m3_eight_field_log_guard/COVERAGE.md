# Verification coverage

- Lean 4.36.0, mathlib of the same version, no sorry/custom axioms in the seventeen printed declarations. No single all-in-one Gaussian minimax theorem is asserted.
- `idxStep, noCarry, zIdxStep, resYStep, resZStep, moveXYZ`: fine-digit shift, signed quotients, three residual ingredients.
- `wShift, bothDiffStay, wRemainderStays, anchorStays, actionCap`: coarse-digit translation, local clipping and action algebra. The elementary j-step Euclidean no-carry test and inversion of F on full tiles are written.
- `pointRisk, integralRisk`: likelihood window lower bound for arbitrary measurable (integrable-risk) readers; not merely a classifier/nearest-center inequality.
- `gaussianWindowSq, gaussianWindowDensity, asymptoticCoefficient, cellVolume`: normal density window estimate, conversion to the spacing constant and exact balanced cell-volume factor.
- Not formalized end to end: guarded domains have positive volume, source charts/integrals pair by a piecewise translation, conversion to the physical Gaussian law, limit arguments, and invoking baseline achievability.
- `verify.py` is an exact rational finite test, not a sparse-data argument and not a proof of the limiting value. SHA manifest omits itself and compilation products.
