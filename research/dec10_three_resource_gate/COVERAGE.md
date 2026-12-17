# Independent kernel / CPU reproduction

Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Add Lean tools to PATH and the compiled mathlib/dependency libraries to LEAN_PATH. Run **bash replay.sh**; it compiles with warnings as errors, replays all three modules in leanchecker, and compares the dependency-free Fraction experiment to CHECK.json. The archived log is LEAN_CHECK.txt. Its 31 audited declarations use only the standard axioms propext, Classical.choice and Quot.sound; no admitted theorem or solver axiom.

| Module | Verified statements |
|---|---|
| WalshRisk.lean (12) | Exact squared-risk identities for complete old evidence without Z, old Y omitted with actual Z, affine vs quadratic, unit-score antipode lower bound even for arbitrary readers; matching irreducible/affine minima and exact protected Z=0 output. |
| Calibration.lean (12) | Two-dimensional geometry, exact perpendicular and bisector witnesses, compatible antipodes with one or two real bounded replies on a common zero path, upper by orthogonal controls, and minimax lower against adaptive two directions. |
| Patch.lean (7) | Proper closed-axis-report intersection, sharp conditional average gain, opposed still-compatible second coefficient, zero-only uniformly non-worsening update including threshold equality, and exact (positive) uniform-per-cell optimal gain. |

The physical realizability, time/authorization separation of the three ports, interpretation of the tuple of readout minima as a complete interface schedule, and transfer to a future actual measured setup are stated separately as written connections. The conditional expectation here is the uniform eight-case controlled fixture, not an actual deployment distribution. The exact rational replay checks the eight cases across nine slope choices and 81 affine readers per choice, 49 two-direction pairs across nine radius/noise settings including exact and noninformative regimes, and small conditional-release witnesses including the closed threshold. A genuine raw observation, independently metered calibration feedback, or blinded host evaluation was not performed.
