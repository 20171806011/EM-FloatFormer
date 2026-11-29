# Polynomial degree of the preserved three-query address cache

Baseline e835381d3d012ca1179c471c65778d40841b7f26; independent branch
research/phase2-polynomial-address-degree.

First milestone: UPPER_BOUND.md gives an explicit raw-polynomial realization
of the UNCHANGED tau=1/2 three-query cache, with degree
O(epsilon^(-1/4) sqrt(log(1/epsilon))). The proof accounts for the entire
Gaussian distribution twice: the uncut trigonometric reader's linear tail,
and the polynomial substitution's global L2 remainder. There is no new
cache, read, clipping or observation-dependent branch.

From repository root:

```bash
bash research/polynomial_address_degree/check.sh /absolute/path/to/pinned/mathlib4
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 900 --sources 3
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 1100 --sources 3 --case 6
python3 research/polynomial_address_degree/check_moment_identity.py
```

The complete Gaussian conditional risks use ALL finite Hermite energies of
the raw polynomial. The degree certificate is an exact integer inequality.
Finite MP source-point diagnostics do not replace the uniform written proof.
VERIFICATION.md separates compiled declarations, written steps and numerical
evidence. The parent report's general-encoder degree lower bound is inherited,
not re-proved as a new result. This folder's first milestone is archived
before the proposed repeated-cache-orbit lower-bound follow-up.
