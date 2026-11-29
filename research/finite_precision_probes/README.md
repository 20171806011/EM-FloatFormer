# Finite coefficient precision, then mechanism probes

Fixed baseline: 802b9ea3e34f0f433cbeb0c99989f2fe8b7cd996.
Independent branch: research/phase2-finite-precision-probes.

**First milestone:** the SAME three-query cache has a raw polynomial
reader in the fixed physical-observation Chebyshev basis, optimal degree
exponent 1/4, and O(log(1/epsilon)) bits per dyadic coefficient. The full
Gaussian risk, including the polynomial's growth outside the interpolation
interval, is controlled. [REPRESENTATION.md](REPRESENTATION.md) contains
the complete written proof; [FORMAL_COVERAGE.md](FORMAL_COVERAGE.md) marks
the actually compiled boundary. There is no end-to-end Lean claim.

This excludes interpreting the previous high-precision Taylor/monomial
evaluator as evidence that every coefficient representation needs enormous
precision. It does NOT make the generated coefficient vector free memory:
persistent sample bits stay unchanged, while temporary generated storage
is O(n log(1/epsilon)). All sample-selected constants are in the dyadic
physical-Y polynomial; no exact affine parameter is silently retained.

[MACHINE.md](MACHINE.md) gives a separate explicit finite-word interface.
Central inputs use range-checked integer Clenshaw evaluation; out-of-range
inputs carry a flag and return zero. That engineering branch has its own
paid tail risk and is not mislabeled a raw polynomial on all real Y.
At r=2^-14 the executed interface uses 44-bit coefficient numerators,
128-bit registers and 256-bit products. These widths grow with precision;
no fixed-width all-scale hardware guarantee is asserted.

```bash
bash research/finite_precision_probes/check.sh /absolute/path/to/pinned/mathlib4
python3 research/finite_precision_probes/check_precision.py --cert-only
python3 research/finite_precision_probes/check_precision.py
python3 research/finite_precision_probes/check_precision.py --case 3 --dps 80 --mp-risk --audit-coefficients
python3 research/finite_precision_probes/check_precision.py --case 3 --unrounded-risk
```

[VERIFICATION.md](VERIFICATION.md) records actual versions, full Gaussian
Hermite-energy tests, the independent whole-array MP coefficient audit,
and the limits of numerical versus kernel evidence. The next mechanism-
probe experiment is specified in [NEXT_TASK.md](NEXT_TASK.md); no proposed
probe/circuit mechanism is assumed proved by the representation theorem.
