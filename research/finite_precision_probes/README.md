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
and the limits of numerical versus kernel evidence. The following mechanism result is separate from that representation theorem.

## Second milestone: the right operation can still need a different probe

[PROBES.md](PROBES.md) proves a quantitative separation in a SPECIFIED
restricted tree-probe dictionary with smooth linear mechanisms and a full
continuous task law. With N=1024 mechanisms, unit Gaussian calibration
noise and 100 probes on both sides, every preselected policy has patch
risk at least 823/1024, while adaptive probing has risk at most 0.2. Both
retain the same per-sample cache and deployed reader capacity, and the
adaptive correct patch uses 10 separately counted global mechanism bits.
The dictionary restriction and growing task dimension are essential scope.

A four-mechanism example identifies an indistinguishable pair and one
legal probe whose likelihoods differ. Average transfer is carefully
separated from safe improvement in EVERY unseen direction: the latter
forces the correct support, and finite positive-noise Gaussian feedback
cannot promise it with certainty for all mechanisms. The actual scalar
integrals, isotropic-risk identity, posterior algebra and zero-loss
transfer lemma are included in the new Lean coverage; the full tree and
sequential Gaussian assembly remain written.

```bash
python3 research/finite_precision_probes/check_tree_probes.py
```

The finite experiment reports exact small-tree regressions and noisy
Monte Carlo results separately. [PROBLEM_MAP.md](PROBLEM_MAP.md) connects
these results to state loss, readout limits and mechanism identification.
[NEXT_TASK.md](NEXT_TASK.md) now asks whether noisy backtracking can remove
the extra log log N probe factor. The logarithmic arithmetic-circuit
candidate is preserved separately and remains unverified.
