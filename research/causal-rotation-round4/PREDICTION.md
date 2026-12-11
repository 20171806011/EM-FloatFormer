# Fourth-round finite holdout: a new rational rotation

This prediction is to be read from Git before any exact table enumeration
of this instance. It uses finite binary inputs; it does not predict the
continuous asymptotic clock exponent.

T=3, each u_t∈{0,1}, X_0=0, X_t=R'X_{t−1}+e₁u_t, Z=X_3/3.
R' is rotation with cosine 187999/312001 and sine 249000/312001
(the half-angle parameter is 249/500). The only probes are e₁,e₂,
at most one read after the query, closed uniform support radius σ=1/8
(adversarial noise, not a random draw). Uniform target error ≤1/16
for both queries. Deterministic free writes; public charging is peak
layer width and autonomous charging counts the union of physically
reachable states including the initial state. Only a termination flag,
not a step number, is given to the autonomous policy.

**Predictions.** Exact optimum 2 public states and 3 autonomous
states. The short-horizon no-read control has 7 states in either
clock model. For a separate exact periodic right-angle rotation with
the same inputs/radii, postselection can use 1 in either model.

**Reason without an oracle.** The third-round rotation R has half-angle
parameter 1/2. Its T=3 binary coordinate differences lie on a 1/75
grid. Every absolute grid value is at least 1/300 from the receipt
comparison threshold 1/4, and at least 1/200 from the target
comparison threshold 1/8. For t=1/2, t'=249/500, the exact squared
difference of rotation operators is
4(t−t')²/[(1+t²)(1+t'²)] < 1/90000. For any two words of three bits,
the difference of their Z differences after changing rotation has
Euclidean norm at most (2+1)/3 times ||R−R'||, by telescoping the
rotations and the input differences of magnitude at most 1. This
changes no pairwise probe or answer comparison at the two thresholds.
Thus every terminal two-question label has exactly the same menu as
in the previous T=3 binary fixture, hence 2 versus 3 is transferred
without using a table enumerator for R'. For no read, in the original scaled grid the y gap can be ≤9 only
if the first two input differences are both zero or opposite. In the
latter case only the pair 101 and 010 is close in x as well; in the
former case distinct final bits differ by 25 in x. Thus the only
compatible distinct pair is 101/010 and exactly 7 terminal labels
suffice. The public machine can store the prefix and merge that pair.
For the stationary machine assign the seven internal three-bit-trie
nodes (depth 0, 1 or 2) distinct physical labels. Map the leaves to the
same seven labels as their target class; leaves receive no new input,
so all transition rows are assigned just once. The union is at most 7,
and the seven terminal classes force equality. For the right-angle rotation each queried value
lies on a 1/3-spaced lattice, so its direct noisy reading suffices.

**Independent replay.** Use rational arithmetic to construct the
eight target worlds directly from R' and the three input words.
Enumerate deterministic public and stationary tables for W=1 and 2,
and stationary W=3, with initial state 0 by renaming. For each
reached terminal label and query, test all permitted probes via
actual intersection of reconstructed receipt/answer intervals.
No assumption about parity, previous witnesses or equivalence to R
is allowed in the oracle. Return exact feasible widths, one witness
per claim and exhaustive state counts. The verification of the
no-read and periodic controls may use direct exact checks because
their sizes follow from the stated constructions. A mismatch of
even one integer count falsifies the preregistered prediction;
retain it without rewriting this file.

