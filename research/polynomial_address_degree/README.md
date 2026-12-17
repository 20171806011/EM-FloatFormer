# The preserved 7/8 cache needs polynomial degree exponent 1/4

Baseline e835381d3d012ca1179c471c65778d40841b7f26; independent branch
research/phase2-polynomial-address-degree. The first upper milestone was
published at 7d33f8454083c996d727430b4202b43741ec0e8c before this follow-up.

For the UNCHANGED tau=1/2 tangent plus two-residue cache, three questions
{0,1/2,1}, one Gaussian read and sigma=epsilon^(1/4), the minimum uniform
RAW polynomial degree satisfies

    c epsilon^(-1/4)/sqrt(log(1/epsilon)) <= D_cache(epsilon)
      <= C epsilon^(-1/4)sqrt(log(1/epsilon)).

Thus log D_cache/log(1/epsilon) tends to 1/4. The logarithmic factors are
not matched. The lower bound permits ANY complete-message/query-dependent
action and polynomial coefficients, including independent pre-read seeds.
The upper bound keeps the original 7/8 leading cache bits with no added
read, clipping or observation-dependent branch.

New fact: a compact address can require increasingly complicated reading.
Excluded: the old cache can attain the arbitrary-encoder degree exponent
1/8. Reconsider: jointly design the cache and its reader instead of keeping
this cache fixed. The arbitrary-encoder lower exponent is still 1/8; this
result does not determine the best degree among all 7/8 encoders or the
unrestricted continuous-query rate.

- [UPPER_BOUND.md](UPPER_BOUND.md): finite cosine smoothing, uncut Gaussian
  tail, global Taylor L2 replacement and unchanged cache accounting.
- [ORBIT_LOWER.md](ORBIT_LOWER.md): exact cache orbits, arbitrary-action
  cancellation, actual polynomial roots and positive-source-mass integral.
- [VERIFICATION.md](VERIFICATION.md): actual Lean builds, complete axiom
  outputs, exact formal/written boundary and numerical limitations.
- [NUMERICS.md](NUMERICS.md): entire-Gaussian raw-polynomial risk and exact
  integer degree certificates; finite regressions are not source proofs.
- [PROBLEM_MAP.md](PROBLEM_MAP.md): state loss, reader insufficiency and
  probe mechanism ambiguity, with distinct information/operation budgets.
- [NEXT_TASK.md](NEXT_TASK.md): a falsifiable joint cache/reader conjecture
  and concrete stopping conditions.

From repository root:

```bash
bash research/polynomial_address_degree/check.sh /absolute/path/to/pinned/mathlib4
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 900 --sources 3
python3 research/polynomial_address_degree/check_reader.py --bits 14 --dps 1100 --sources 3 --case 6
python3 research/polynomial_address_degree/check_moment_identity.py
python3 research/polynomial_address_degree/check_orbits.py --bits 32 40 --dps 100
```

The build uses Lean 4.24.0 / pinned Mathlib f897ebc. It checks 92 declarations
(29 new this turn, 63 inherited) with no sorryAx in the accepted output.
These are actually compiled core lemmas, not an end-to-end formal proof
of the operational theorem; the remaining analytic and measure-theoretic
assemblies are itemized explicitly. Historical source/recording limitations
in SOURCES.md remain unchanged. No paper, learned host or hardware claim.
