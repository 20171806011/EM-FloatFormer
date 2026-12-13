# P4+ · Strict positivity without changing an observable test

This is the extension declared in POSITIVE_PREREG.md after the original P4 CPU
result. It is not a new choice of scoring criterion. It tests whether the
counterexample depends on zeros in the hidden joint matrices.

Scale the following four matrices by 1/192:

    A = [14  2; 70 10]    B = [10 70;  2 14]
    L = [45  3; 21 27]    H = [27 21;  3 45].

Every element is at least 1/96. The sum before scaling has all four elements
equal to 96, so the stationary prior is again 1/2. At physical posterior z:

| symbol | probability | next physical posterior |
|---|---:|---:|
| A | (1+4z)/12 | 1/8 |
| B | (5−4z)/12 | 7/8 |
| L | 1/4 | 1/16+z/2 |
| H | 1/4 | 7/16+z/2 |

These are obtained by row multiplication and normalization. All maps are
strict contractions and the sum of Lipschitz constants is 1. Now put
z=1/8+3x/4. At this z every symbol has exactly its P4 probability at x,
and the P4+ update gives exactly the transform of the P4 updated posterior.
The prior is fixed by the transform. Induction transfers **all** stationary
finite-word probabilities, and injectivity transfers the entire posterior
equality relation, including comparisons across times. In particular every
bound for the report problem in README.md holds unchanged here.

The affine transform is not onto the entire prior interval. The two
*pure* hidden starts therefore need a separate likelihood test: the first
A or B can contribute a factor of at most 5 (sharp), and destroys all
earlier dependence; the L,H probabilities never depend on z. This also
shows why the pure-start constants 3 and 5 cannot be identified from the
stationary observable law alone. This last comparison concerns these two
specified physical realizations, not a likelihood constant defined by
taking the best among all realizations.

Direct integer products verified all 21,845 stationary word probabilities
and posterior correspondences through seven letters, plus 43,688 pure-start
updates. See positive.json and P4Source.lean for separate finite and symbolic
checks. Positive matrix entries do not imply every symbol carries equal
information: the rank-one A,B updates still reset the posterior completely.
No perturbative stability or minimal-realization claim is made.
