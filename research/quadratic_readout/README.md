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

The follow-up [FIXED_DEGREE.md](FIXED_DEGREE.md) proves the written bound
N(4d-3) epsilon >= 3/(8192 ln 2), with uniform constants. Fixed-degree
readers still have coefficient 1; a 7/8 family needs growing polynomial
degree. The same Lean entry point also compiles DegreeCost.lean. Additional
exact rational diagnostics:

```bash
python3 research/quadratic_readout/check_degree.py
```

The final successful build has 63 axiom outputs: 49 declarations in the
new modules and 14 inherited declarations, using only propext,
Classical.choice and Quot.sound. The protocol and root-partition assembly
have explicit written boundaries; this is not a claim of end-to-end
operational formalization. NEXT_TASK.md asks for a quantitative
Gaussian-safe polynomial realization or a stronger degree lower bound.
