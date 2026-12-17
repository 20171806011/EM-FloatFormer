# Formal coverage, without an end-to-end claim

The accepted entry point is `check.sh`. It copies exact sources into a fresh
stage, uses pinned Mathlib, runs Lean 4 on each file, prints every listed axiom
dependency, and rejects errors, sorryAx and Lean.ofReduceBool. Failed attempts
are kept under evidence with matching `.lean.txt` snapshots where applicable;
their outputs are NOT accepted proofs.

## New checked components

Comparison.lean (12 declarations):
- actual equal-variance Gaussian log density ratio and its integral on R;
- its uniform one-step KL upper;
- actual full-real Gaussian square-root-density integral;
- recursive nonnegative integrals over real observation histories and their
  affinity lower, uniformly in arbitrary history-dependent mean functions;
- scalar conversion from the affinity/TV inequality, KL accumulation arithmetic;
- two-comparison budget, true-basis replay residual, half-risk budget;
- exact rational regression constants for the missing-length counterexample.

Approximation.lean (13 declarations):
- exact finite feature cardinality, adjacent-cell partition/nonnegativity,
  tensor partition, and positive-partition uniform error;
- Mathlib's actual real-segment Taylor remainder (including endpoints);
- explicit coordinate count, integer order and mesh bounds;
- rank/error reduction, closed error budget, actual rank-squared call budget;
- equivalence of the logarithmic parameter to every real eta in (0,1].

## Written connections still outside the new Lean artifact

1. Construction of general standard-Borel adaptive policy/seed/cache kernels;
   product-density identification of the recursive real-history affinity;
   Tonelli/conditional KL assembly for those kernels; general Pinsker or
   density Cauchy--Schwarz, data processing and bounded-loss TV transfer.
   The component integrals are formal; the whole operational comparison is
   NOT advertised as one end-to-end Lean theorem.
2. Multivariable ray-derivative/multi-index Taylor identification, construction
   of all global hat supports from the adjacent-cell formula, and compact-domain
   extension/segment handling. Explicit formulas and proof are in PROOF.md.
3. Existence of a maximum-volume legal action tuple by compactness, reduction
   to its public linear span, and its Cramer coefficient bound. The baseline
   checks the determinant replacement algebra/variance and transcript induction;
   the maximum-attainment and general Gaussian-kernel realization stay written.
4. Translation from comparison inequalities to optimal limsup/liminf exponents.
   No existence of an optimal rate limit, sharp rank overhead, running-time
   bound or finite arithmetic implementation is claimed.

## Inherited checks

The entry reruns six GaussianProbe and fourteen Geometry declarations from
baseline 70eac1cf. They are inherited, not twenty new results. Their original
operational boundaries remain in research/noise_geometry/FORMAL_COVERAGE.md.
Only the accepted final log and matching source hashes determine the counts.
Numerical regressions are separately labeled and never replace these proofs.

## Boundary extension

Boundary.lean adds eight component declarations: width/monotonicity of the
power amplitude, an actual logarithm/square-root bound, the explicit polynomial
noise floor, normalized two-read risk and preselected cost, the two-atom
unbounded-loss arithmetic, and the conditional truncation risk budget.
The joint C^s gluing/non-C^(s+1) proof and the full-source covering/conditioning
are written in BOUNDARIES.md, with baseline guard and miss lemmas inherited;
we do not claim a newly formalized smoothness or probability model here.
Thus this extension brings new declarations to 33; the original combined entry has 53
axiom outputs including the same 20 inherited. Numerical boundary checks remain
finite tests with an explicit subtraction-precision limit. The all-scale noise
floor is audited logarithmically when actual doubles cannot resolve the signal.

## Subsequent true-node Chebyshev appendix

`check_chebyshev.sh` is a SECOND independent clean entry using the same Lean and
Mathlib pins. It adds 13 declarations, so the union is 46 new declarations plus
20 inherited (66 distinct accepted axiom outputs). The original 53-output entry
and its source hashes remain unchanged.

Chebyshev.lean proves legal node actions, a finite sine-telescoping identity,
ACTUAL root-grid cosine sums, diagonal and off-diagonal DCT Gram identities,
finite frame energy, the actual interpolation-weight energy equality and bound,
tensor energy, Gaussian variance-room arithmetic, and bounded-mode/finite-tail
inequalities. The DCT grid identities are proved from real trigonometry; they
are not assumed frame hypotheses in the final weight theorem.

Remaining written connections: uniqueness/interpolation and the full integer
alias reduction; uniform Fourier representation and integration by parts;
infinite-tail limits and multidimensional shell counts; analytic contour shift;
and the operational Gaussian construction already described in the main
coverage. The Gaussian no-clipping argument uses the previously checked core;
it is not a new end-to-end probability-kernel Lean theorem. The dK+d-1 exact
universal pool and its adaptive Gaussian projection induction are DEFERRED and
neither formalized nor used by any reported theorem.
