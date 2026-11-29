# Reproducible controls and rejected reasoning

All measurements below are **synthetic Gaussian samples**, not hardware, SDR,
LLM, 4B/9B/27B recordings or evidence about those systems. Seed 2026113001;
4,096 independent trials for the main controls; standard deviation nu=1.
Main controls instantiate all M independent symbols and the cache before J.
Every raw sample is generated and charged; final confirmation uses fresh noise.
Empirical errors are finite counts, not certified risk bounds.

## Same raw-call budget: N=256, M=4096

| Protocol | Cache bits | Raw calls | Observed error |
|---|---:|---:|---:|
| address | 8 | 8 | 0.003906 |
| blind | 0 | 8 | 0.484863 |
| store_first_bits | 8 | 8 | 0.496338 |
| full_content | 4096 | 0 | 0.000000 |
| refreshed_block | 8 | 8 | 0.502197 |

The address and first-eight-content protocols use exactly the same cache and
read budgets. The latter is an explicit weak content code, not an optimizer over
all content encoders. The universal limitation comes from the proved inequality.
The full-content row is a separately labeled zero-read endpoint. The refreshed
block row keeps the address but destroys physical persistence of the old target.

## Coarse address plus adaptive elimination

The theorem's conservative schedule uses fixed target delta=1/4. The following
costs include all false windows, repetitions and final sign confirmation.

| Cache bits | Candidate windows | Raw calls | Fresh final calls | Observed error | Analytic error upper |
|---:|---:|---:|---:|---:|---:|
| 0 | 256 | 22188 | 6 | 0.009277 | 0.151664 |
| 2 | 64 | 5442 | 6 | 0.005859 | 0.150429 |
| 4 | 16 | 1272 | 6 | 0.007324 | 0.145543 |
| 8 | 1 | 6 | 6 | 0.007324 | 0.049787 |

The analytic upper is the explicit sum of Gaussian phase/confirmation bounds,
not a fitted extrapolation. The general bound is linear in candidate-group size
at fixed noise and target risk. Constants are intentionally conservative.
The N=1 and non-power-of-two integer budgets are also audited, not excluded.

## One-shot false positives

Using eight reads per window and returning the sign of the largest absolute
average is not an adequate uniform fixed-risk search as the group grows.
These rows each use 1,024 trials and L*8 actual samples.

| Windows L | Wrong location | Sign error |
|---:|---:|---:|
| 1 | 0.000000 | 0.003906 |
| 16 | 0.230469 | 0.112305 |
| 256 | 0.587891 | 0.287109 |
| 4096 | 0.821289 | 0.404297 |

The asymptotic statement for this specific decoder follows because the maximum
of L-1 independent absolute Gaussian noise averages diverges, whereas the true
window's score has a fixed tight distribution. Conditional on picking a false
window, its noise sign is symmetric and independent of the target. The error
therefore tends to 1/2. This does not prove a limitation of all fixed-budget
or all nonadaptive readouts. Adaptive halving is the constructive control.

## Leakage falsifies unqualified address necessity

N=4096, b=0, the same fixed window read 128 times; every row has the same budget.
The changed mean is (1_(a=A)+e)X_J. e=0 is the original sensor, e>0 is explicitly
an altered sensor with detectable off-window information.

| Leakage e | Observed error | Robust lower at this budget |
|---:|---:|---:|
| 0.0 | 0.508789 | 0.468750 |
| 0.005 | 0.475098 | 0.440466 |
| 0.2 | 0.009521 | 0.000000 |

The lower includes sqrt(K)e/(2nu) and becomes vacuous when leakage is detectable.
The no-address improvement in the last row is predicted by the changed model,
not a violation of the exact-miss theorem. Independent position drift and a
smooth continuous realization are not established in this discrete fixture.

## Finite exhaustive checks and invalid shortcuts

- N=3, M=2, B=2, K=1: all 4,096 joint encoders and all 9 message-to-window
  paths, 36,864 pairs total. The maximum hit fraction is exactly 2/3.
  The checked general Lean cardinality lemma supplies the all-N,B,K statement.
- The actual XOR table verifies that a miss may determine a content bit. This
  refutes conditional-independence reasoning; the lower uses unconditional
  coupling instead.
- M=4, one bit, no reads: enumerate all two-word codebooks and assign every
  source word to its closest reconstruction. Exact optimum error is 5/16;
  the conservative MGF lower is approximately 0.205647.
- 108 integer budget cases include N=1,2,3,5,37,257,4096, cache budgets beyond
  the address endpoint, delta=1/4 and 1/16. They test ceilings, phase termination,
  all charged samples and risk allowances. The general recurrence remains
  a written step, not a theorem inferred from these finite cases.
- Three failed Lean attempts are retained with matching source snapshots and
  explicitly rejected. Only the final clean build is accepted.

There is no remaining runtime or publication permission blocker. Unformalized
operational connections are listed in FORMAL_COVERAGE.md. This round freezes
at delivery; these boundaries are not a new agenda or an automatic continuation.
