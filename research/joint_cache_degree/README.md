# Joint cache and raw-polynomial reader: the leading frontier

Baseline: 26ad918a6271e9748bd0c623c00ce19a00f9e77a. Independent branch:
research/phase2-joint-cache-degree. No main or prior research branch is changed.

**New written theorem, arbitrary encoders:** in the original continuous
source and one-read Gaussian model, sigma=epsilon^(1/4), any finite cache
of N complete messages and raw polynomial readers of uniform degree d>=1
with both endpoint MSEs <=epsilon satisfy

    N epsilon [1+log(1/epsilon)+sqrt(d)] >= c.

Thus at (7/8+o(1)) log2(1/epsilon) cache bits, the degree exponent has
liminf at least 1/4. The previous raw-polynomial upper attains 1/4 for
the three queries {0,1/2,1}. Joint redesign therefore CANNOT reach the
previously conjectured 1/8, or any exponent strictly below 1/4. This is
about the raw-polynomial class, not unrestricted nonlinear readers.
The theorem has a complete written proof; it is NOT end-to-end Lean.

[UNIVERSAL_DEGREE.md](UNIVERSAL_DEGREE.md) gives the coefficient-uniform
Fourier argument. It allows arbitrary measurable message cells, seeds
and message/query-dependent actions, including equal or arbitrarily
close endpoint actions. Only two endpoint queries are needed below.
[TRADEOFF.md](TRADEOFF.md), already published as the first milestone
at d990eb376e45fe096c40c8fbcaa8180dea787523, provides the matching
redesigned upper family. Together they give the optimal leading frontier

    gamma = 2(1-beta),  7/8 <= beta <= 1,

where beta counts cache bits relative to log2(1/epsilon), and gamma is
polynomial degree's power exponent. At beta=1 direct target storage
also permits degree zero. Subleading logarithms are not matched, and
an arbitrary protocol need not have a degree exponent limit.

[LOCALISATION.md](LOCALISATION.md) is an additional actual-cell width/
fragmentation certificate. It does not supply the universal theorem by
assuming all cells have a special geometry.

Every deployed reader is a real polynomial on ALL Gaussian outcomes.
All coefficients and its action are chosen from the complete message
and query BEFORE the one read. All sample-dependent stored information
is counted. No clipping, extra read, hidden coefficient channel or free
block index is used.

## Reproduce

```bash
bash research/joint_cache_degree/check.sh /absolute/path/to/pinned/mathlib4
python3 research/joint_cache_degree/check_joint_reader.py --cert-only
python3 research/joint_cache_degree/check_joint_reader.py --dps 500
python3 research/joint_cache_degree/check_joint_reader.py --dps 700 --case 0
python3 research/joint_cache_degree/check_spectral_tail.py --powers 18 19
```

[VERIFICATION.md](VERIFICATION.md) records actual commands, versions,
full Gaussian tests and the finite FFT diagnostic. [FORMAL_COVERAGE.md](FORMAL_COVERAGE.md)
separates compiled mathematical lemmas from the written Fourier/protocol
assembly. [PROBLEM_MAP.md](PROBLEM_MAP.md) explains the scope in the
state/inference/computation problem, and [NEXT_TASK.md](NEXT_TASK.md)
specifies a new falsifiable coefficient-precision test. Conjectures and
numerical checks are not used as proofs.
