# Quadratic readout and cache cost

The first milestone is [QUADRATIC_THEOREM.md](QUADRATIC_THEOREM.md): in the
original continuous one-read Gaussian model, arbitrary quadratic readers
require and attain coefficient 1. Actions and coefficients may depend on
the complete message, query and precision, with no action-gap or coefficient
bound. This does not settle unrestricted continuous-query cost.

Reproduce from repository root with Lean 4.24.0 and pinned Mathlib:

```bash
bash research/quadratic_readout/check.sh /absolute/path/to/mathlib4
python3 research/quadratic_readout/check_quadratic.py
```

The checker compiles in a fresh temporary directory, prints dependency
versions and all axiom outputs, and rejects errors or sorryAx. The Python
entry point includes the actual one-read encoder/decoder interface,
Gaussian polynomial quadrature and positive-volume original-source boxes.
Formal/written/numerical boundaries are recorded in VERIFICATION.md.
