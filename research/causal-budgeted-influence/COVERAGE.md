# Proof boundary and independent checks

The formal statement count is **194 named theorems in 24 modules**, including the aggregate. Of these, 44 are scalar lemmas carried over from the [previous cube-stopping package](https://github.com/20171806011/EM-FloatFormer/blob/e95b6db5288fc215f67325e0b979a59ed6a5f6a2/research/causal-cube-stopping/README.md) with local imports and namespace adjusted; 150 are additional statements. Definitions, tests, numerical examples and citations are not counted as theorem declarations.

## Lean coverage

| Modules | Scope |
|:--|:--|
| [Event](Event.lean), [Mixed](Mixed.lean), [Rules](Rules.lean) | Finite binary event trees, deterministic choice trees, pathwise legality, score, Bellman recursion, upper bound and attainment. |
| [Flood](Flood.lean), [Saturation](Saturation.lean) | Stable profiles at full supply, tent bound, coordinate witness, zero strength and equality with the unlimited recursion when $r+s\ge n$. |
| [Potential](Potential.lean), [Parabola](Parabola.lean), [Shift](Shift.lean), [Finite](Finite.lean) | Joint profile induction at $w=r+2s$, charge cancellation, explicit all-tree lower bound with shift $9$ and no analytic hypotheses. |
| [Counts](Counts.lean), [Quorum](Quorum.lean), [Quota](Quota.lean) | Commuting Bernoulli recurrences, balanced odd majority, trailing dummy bit, threshold upper proxy, exact pre case, and exact comparison with the coordinate if $r+s\le(m+1)/2$ for odd majority length $m$. |
| [One](One.lean), [Rigid](Rigid.lean), [Dichotomy](Dichotomy.lean) | One-pre interpolation, rigidity at the two extremes, no common balanced optimizer for $0<\lambda<1$ and $n\ge3$. |
| [Integer](Integer.lean), [Neighbor](Neighbor.lean), [Bridge](Bridge.lean), [Threshold](Threshold.lean), [Transpose](Transpose.lean) | Reused integer recurrences, parity, threshold inversion and stable split proof. No graph theorem assumed. |
| [Cascade](Cascade.lean), [Expand](Expand.lean), [Hard](Hard.lean) | Composition of the numerical projection/enlargement recurrences, tree-size induction, simultaneous exact extremizer for all masses and both budgets at $\lambda=1$. |
| [Replay](Replay.lean) | One-pre charge identity at partial strength, realizable finite bound, and universal legal-strategy iff numerical threshold for full control. |

The independent-randomness interpretation and purification of randomized choices are finite conditioning arguments in prose. The Lean tree semantics use weighted expectations, not a measure-theoretic construction of random variables. The identification of the two numerical operations with cube sections, vertex neighbourhoods and simplicial ordering is explained in [HARD.md](HARD.md). The scalar composition theorem does not depend on those identifications. The current package does not import the prior package's graph-level Lean development.

The **Gaussian profile, smooth inequalities and asymptotic statements including uniformity, derivatives of the limiting bounds and the second-order comparison** are written mathematics, not a kernel proof. The generic profile induction is machine checked; its smooth verification is not. Conversely the elementary all-tree bound and exact threshold range do not rely on asymptotics.

## Exact computation

[oracle.py](oracle.py) produces [EXACT.json](EXACT.json) using Python integers and fractions. Assertions must be enabled. No random samples or floating-point decisions occur.

1. **Two recursions.** [mixed.py](mixed.py) flattens the grid in increasing pre, then post, order. At positive strength $a/b$, a height-$t$ value with budgets $(i,j)$ is represented with denominator $2^t b^{i+j}$. A separate `Fraction` recursion on labelled truth masks explicitly tries both pre orientations and all four post decision patterns. The latter checks 27,800 entries (1,112 event/strength rows, depths 0 through 3), including the actual zero-strength law. At $\lambda=1/2$, all 65,812 labelled events at depths 1 through 4 also check response-vector multiplicities and the 12,948 balanced trees check both equality characterizations.
2. **Small non-symmetric masses.** [finite.py](finite.py) enumerates through depth 5 at all fair masses and $0\le r,s\le6$. In each mass class merge only identical complete response vectors. Combining independent left and right choices multiplies their multiplicities; sums recover the binomial counts at every mass. The 15, 16 and 17 success classes at depth 5 respectively represent 565,722,720, 601,080,390 and 565,722,720 distinct labelled events. Records include exact minima, their multiplicities and example masks. Bit $i$ of a mask denotes success on the zero-padded binary word for $i$, read most significant bit first.
3. **Checks with and without overflow.** The eight rows per depth use the right derivative at zero and strengths $2^{-80},1/10,1/2,3/4,9/10,1-2^{-80},1$. Across all depths these produce 4,033 mass-vector classes and 197,617 budget entries, of which 116,462 have $r+s>t$. For each class check saturation equality across every fully supplied pair and the explicit finite lower bound. If $G$ is the excess and $L=\lambda w x(1-x)-wG$, the square-root inequality is tested by $L\le0$ or $L^2\le(t+9)G^2$ after checking $G\ge0$.
4. **Derivative is a separate quantity.** In integer rows only, the label `right_derivative_at_zero` means $2^t$ times the right derivative internally, reported after division by $2^t$. At zero all choices agree at the baseline, so the right derivative of their maximum is the maximum of derivatives. Pre contributes the absolute child-count difference, post adds the signed count difference on a triggered proposal. The derivative checks use the divided-through bounds. They do not assign a positive gain at $\lambda=0$.
5. **Seven positions.** For strengths $2^{-80},1/2,3/4,1$ and the right derivative at zero, retain just the coordinatewise nondominated vectors within each fixed mass through depth 6. This preserves exact minima because every parent entry is nondecreasing in every relevant child entry, including in the derivative recursion at fixed masses. The pre and post grids $0\ldots4$ are closed under every budget subtraction. The unpruned and pruned minima are cross-checked through depth 5. At depth 7 evaluate the root at **63, 64, 65 successes out of 128**, checking 2,483,893 remaining child-vector pairs in total. This covers the minima over all labelled events by dominance, not by visiting every labelled mask individually. A table of coordinatewise minima need not be realized by one vector. No multiplicities are inferred after pruning.
6. **Full-control geometry.** [cube.py](cube.py) builds simplicial truth masks directly by combinations, expands by toggling every coordinate, counts sections, and checks both opposite reading orders. Across depths 0 through 8, all masses, and $0\le r,s\le8$, there are 42,120 budget/mass/depth cases, 518 projection-enlargement identities and 518 cross-checks against the independent stopping-charge recurrence.
7. **Quantitative comparisons.** [window.py](window.py) uses adjacent binomial coefficients and an exact product polynomial for the majority probability. There are 2,004 comparisons with a separate small direct sum; 360 equality checks in the proved exact range or the pre-only case; 2,060 further upper checks, 1,545 strict. The 41 larger comparisons (through $n=65{,}535$) all satisfy the actual-majority attainment condition. Each reported endpoint is rounded **outward** to twelve decimal places. For $w>0$ the normal-to-coordinate ratio is
$$
 w\sqrt{2/(\pi n)}\int_0^1\exp(-t x^2)\,dx,\qquad t=\lambda^2w^2/(2n).
$$
Odd and even Taylor polynomials through degrees 99 and 100 in $t$ bracket the integral by the sign of the exponential remainder. Alternating bounds on the arctangent series in Machin's identity and integer square roots give rational outer bounds on the prefactor. These comparisons test the two explicit witnesses, not the unknown exact minimax at large $n$.

## Reproduction

Use Python 3.10+ and Bash. Full checking needs an already built Lean 4.36.0 / mathlib toolchain. The recorded Linux x86-64 release commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The mathlib source archive root identifies commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the archive SHA-256 is `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` and its `lake-manifest.json` SHA-256 is `11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5`. Set `M2_TOOLS` to the parent directory of `lean-4.36.0-linux` and `mathlib4`, or supply absolute `PATH` and `LEAN_PATH` entries to the executables and prebuilt libraries. `MATHLIB_ROOT` can override the mathlib location. No network or installation is performed.

```sh
bash verify.sh --cpu    # payload hashes, regenerate exact records in memory
bash verify.sh          # also build and replay every local module
bash verify.sh --fresh  # also recheck the transitive closure of Replay
```

The modules are built in an isolated temporary directory with `--trust=0 -DwarningAsError=true`. Named theorem axiom reports allow only `propext`, `Classical.choice` and `Quot.sound`. Each local module, including the aggregate, has a `leanchecker -v` replay. The final `leanchecker --fresh -v Replay` starts from an empty Lean kernel environment, not a separately implemented kernel. The banner is compared byte-for-byte; another platform build may differ.

[LEAN.txt](LEAN.txt) contains axiom and local replay results. [FRESH.txt](FRESH.txt) records the Lean-only regeneration with fresh transitive replay. The maintainer flag `--emit-lean` skips checksums and CPU regeneration and is not full verification. [SHA256SUMS](SHA256SUMS) is an integrity manifest, not an authenticity signature.
